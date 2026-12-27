import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s29693 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 8560226100085774745656) (lf 57349)) (node (lf 85835946946058649289785356) (lf 702645109988229144) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8412634141899923931268) (lf 1135024765921837108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 6789140486433576091660) (lf 1925349) (lf 1925349))) (node (node (lf 1122313) (lf 3539291) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 85764860084252) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443753096) (lf 828747552714588168) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 7969885230639977381902) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 123156242333724) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 123155905888286) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610133) (lf 936838892849070116) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310323383) (lf 8560262110191096102934) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100615582834823) (lf 123158390030390) (lf 100615582834823) (lf 100615582834823)) (node (lf 1007659) (lf 15032762412) (lf 1007659) (lf 1007659)) (node (lf 123709622493385) (lf 6124994647185017716744) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178765) (lf 9002758795676143108132) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3408193) (lf 9002947964452679057476) (lf 1597579)) (node (lf 122606218043535) (lf 918817891967893528) (lf 122606218043535) (lf 122606218043535)) (node (lf 1035937878814244998) (lf 138553498976310) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315726437) (lf 8560117989505461846028) (lf 7315726437) (lf 7315726437))) (node (node (lf 1006739467) (lf 3211631) (lf 1006739467) (lf 1006739467)) (node (lf 11068316684945203691532) (lf 123155771670556) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130305886871693) (lf 1107962482402443276) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030076637231) (lf 1107966880112705556) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 29139004497941) (lf 123158389833758) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 1008918477320847390) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 1044936279022436408) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986683961) (lf 936839987327189024) (lf 7986683961) (lf 7986683961))) (node (node (lf 13745439023113) (lf 112161125417036) (lf 13745439023113) (lf 13745439023113)) (node (lf 499757) (lf 123159530078252) (lf 499757) (lf 499757)) (node (lf 1810635) (lf 8560027915313891016712) (lf 1810635) (lf 1810635)) (node (lf 3211543) (lf 7674737337554715590692) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000343173) (lf 3408201) (lf 8707908152260916215888) (lf 10000343173)) (node (lf 1466531) (lf 1008906382290108440) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 1008922878454431820) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 675618011578810382) (lf 15906676901) (lf 15906676901))) (node (node (lf 10537246859) (lf 878287699444989976) (lf 10537246859) (lf 10537246859)) (node (lf 12148170899) (lf 1008918477186629660) (lf 12148170899) (lf 12148170899)) (node (lf 52232238784527) (lf 936833944576983060) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941713) (lf 8560172037099036901396) (lf 1941713) (lf 1941713))) (node (node (lf 117108525703317) (lf 15033983016) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076626847213796245654) (lf 15032746024) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103366625961301253300994070) (lf 1071965571220619334) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056435) (lf 936856480001851424) (lf 2056435) (lf 2056435))) (node (node (lf 84628054252200188107194376) (lf 15033024579) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325175) (lf 109956397858862) (lf 17114325175) (lf 17114325175)) (node (lf 15101305037) (lf 7305793433487435923464) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 8707908128071660404772) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2617368583) (lf 3473749) (lf 2617368583) (lf 2617368583)) (node (lf 30239724199943) (lf 1135023664531144728) (lf 30239724199943) (lf 30239724199943)) (node (lf 119310502125705) (lf 17047486542) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257831) (lf 8560027918612425900046) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961593105863866925062) (lf 123155503407128) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93091568025198314593337380) (lf 86864371712030) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712333) (lf 114359611818016) (lf 1712333) (lf 1712333)) (node (lf 139104664461525) (lf 8560027923010472411158) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47830836387863) (lf 10939383854) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639465) (lf 954873077803057192) (lf 3825639465) (lf 3825639465)) (node (lf 1777753) (lf 1099009159217447022) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 1062977062656868384) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 138552827101251) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 7527091336166825705524) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 8781695088973470040072) (lf 14967038111) (lf 14967038111)) (node (lf 3457321) (lf 8560226090190170095654) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 9076770962947600744504) (lf 77978150488493595035746308)) (node (lf 103914386137229) (lf 711652306692849688) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834058006599) (lf 139654889635892) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925351) (lf 7969732107153134878732) (lf 1925351) (lf 1925351))) (node (node (lf 9740205143286557491204) (lf 3195235) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 57728185999369) (lf 900805692213231644) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772246155) (lf 1044920334828765192) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 8560226076996030562318) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570224147) (lf 138548934631452) (lf 5570224147) (lf 5570224147)) (node (lf 9002857884217955877012) (lf 810734799580200990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632900) (lf 828753601303609382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144050111280234678) (lf 828752495148040224) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 118208171532435) (lf 139651064447030) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 139650056749100) (lf 1548459) (lf 1548459)) (node (lf 1008925627905638600) (lf 9076473698983914684424) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3326221) (lf 7969822192339821985828) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3178821) (lf 8707908145663846449220) (lf 1089541)) (node (lf 999903581552459918) (lf 138548666007576) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 44535120453701) (lf 1008918480139419720) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852630117) (lf 8560172032700990390284) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 1008905283046899740) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 828747553117241358) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503516619794991923246) (lf 7305649324896429572116) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46732801187861) (lf 139648580476958) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 123155906150430) (lf 105015777091735) (lf 105015777091735)) (node (lf 9002984002601856041108) (lf 891820488761327684) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852597337) (lf 1098969576328445984) (lf 7852597337) (lf 7852597337))) (node (node (lf 48930482233367) (lf 123158993141827) (lf 48930482233367) (lf 48930482233367)) (node (lf 4094009373) (lf 138552827101228) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 7305658325498614562824) (lf 1827019) (lf 1827019)) (node (lf 3424537) (lf 8781541981979301953572) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3539277) (lf 8781713156148537688168) (lf 11074117765)) (node (lf 29140078338053) (lf 7896107267041817853976) (lf 29140078338053) (lf 29140078338053)) (node (lf 57730333810761) (lf 1135024767532449868) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 891790796242812942) (lf 1892455) (lf 1892455))) (node (node (lf 13758472325) (lf 89620398571544) (lf 13758472325) (lf 13758472325)) (node (lf 8929043885775664726162) (lf 123155771932700) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929465358) (lf 828744803063103510) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986913395) (lf 9076897043945958047764) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626117) (lf 10939121708) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655861) (lf 15032762408) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881991) (lf 1098992666072973339) (lf 122610110881991) (lf 122610110881991)) (node (lf 1139548161054703804) (lf 936857579513495584) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 101715094462601) (lf 17046986830) (lf 101715094462601) (lf 101715094462601)) (node (lf 516129) (lf 123158993141806) (lf 516129) (lf 516129)) (node (lf 16980353237) (lf 9002893888271801679880) (lf 16980353237) (lf 16980353237)) (node (lf 3195173) (lf 8781713118765142343716) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 4765048839) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 1144031963297529880) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455598217) (lf 139653010849876) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781959) (lf 9076536752677232869390) (lf 16577781959) (lf 16577781959))) (node (node (lf 86871016292486) (lf 139648177823768) (lf 86871016292486) (lf 86871016292486)) (node (lf 101716973740197) (lf 918821190502776862) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843409) (lf 134150821412896) (lf 1843409) (lf 1843409)) (node (lf 1135041812513980596) (lf 7231871356900223533078) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47832446984211) (lf 15033983022) (lf 47832446984211) (lf 47832446984211)) (node (lf 466969) (lf 139651399090216) (lf 466969) (lf 466969)) (node (lf 5973401673) (lf 7674476113383164837896) (lf 5973401673) (lf 5973401673)) (node (lf 3449251) (lf 1071986461069115424) (lf 3449251) (lf 3449251))) (node (node (lf 221195) (lf 16913268803) (lf 221195) (lf 221195)) (node (lf 97926681115943860034904130) (lf 1008916279773954100) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1013431976714764496) (lf 639588115048153100) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457325) (lf 8707908129171172032550) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 7674737355146901635140) (lf 1335429)) (node (lf 990895282651873420) (lf 7895918115857467949080) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98530627489893313900199942) (lf 1144024268729286710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990891) (lf 9002749775282748817420) (lf 1990891) (lf 1990891))) (node (node (lf 9740205152083657170948) (lf 3211625) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 10920940896786378424328) (lf 138548934410268) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 44535388872717) (lf 738675560435449868) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930162339885) (lf 8781713106670514438158) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14161191059) (lf 89620801224734) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 1008906382692761630) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726246480931749908) (lf 1044926383417786406) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986913385) (lf 972867685371379744) (lf 7986913385) (lf 7986913385))) (node (node (lf 6715326495144419672198) (lf 109962102161480) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564827) (lf 123158724673580) (lf 1564827) (lf 1564827)) (node (lf 1008925627905540248) (lf 936823494652723208) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260687) (lf 9002839860469435924516) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 8560226107782356140102) (lf 4630585349)) (node (lf 2214846489) (lf 123155503235096) (lf 2214846489) (lf 2214846489)) (node (lf 48933703852103) (lf 123158724722760) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564517) (lf 8707800028486463782924) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852390) (lf 1135007172124917788) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707800064226900869260) (lf 891797947900542990) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139654017663206) (lf 6789149498030877360148) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 83418980840614172431630340) (lf 10939121704) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669463) (lf 1135023664933797918) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106587207) (lf 1044942876092203076) (lf 48934106587207) (lf 48934106587207)) (node (lf 860217) (lf 936849882931986464) (lf 860217) (lf 860217))) (node (node (lf 31338296188949) (lf 138552156905548) (lf 31338296188949) (lf 31338296188949)) (node (lf 138551150149788) (lf 17047715884) (lf 138551150149788) (lf 138551150149788)) (node (lf 1728667) (lf 7231952413996934955016) (lf 1728667) (lf 1728667)) (node (lf 3473693) (lf 8560226089090658467876) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3539279) (lf 13221798021) (lf 13221798021)) (node (lf 98967120789636) (lf 1008918476918194200) (lf 98967120789636) (lf 98967120789636)) (node (lf 99135754527527676485877828) (lf 139654889832524) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927751) (lf 1071934784021987342) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 819738699561877528) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 1135023664799580188) (lf 29140480991253) (lf 29140480991253)) (node (lf 1513254010252525640) (lf 91269867290656) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16577880243) (lf 1098960780235374614) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822122132367603810436) (lf 15033720876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825655833) (lf 963869282075574312) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164759) (lf 1062977065811017832) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310388959) (lf 1098987168514752544) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 119307280490633) (lf 123159530987604) (lf 119307280490633) (lf 119307280490633)) (node (lf 565315) (lf 123159530078254) (lf 565315) (lf 565315)) (node (lf 16980353181) (lf 9002902895471056437256) (lf 16980353181) (lf 16980353181)) (node (lf 3162407) (lf 7674674288259443916838) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3539287) (lf 13355786375) (lf 13355786375)) (node (lf 126455045701766) (lf 711654505716105244) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107668971721) (lf 139654889914454) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274537) (lf 8560036925811680657422) (lf 7047274537) (lf 7047274537))) (node (node (lf 1171593) (lf 107212853018652) (lf 1171593) (lf 1171593)) (node (lf 103916265447573) (lf 139648580255774) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309199059) (lf 138005219033120) (lf 16309199059) (lf 16309199059)) (node (lf 2023543) (lf 7969822184643240591382) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546404981246148614) (lf 954862087988478004) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717040857240) (lf 138552692867112) (lf 101717040857240) (lf 101717040857240)) (node (lf 5973286937) (lf 8559928836122088685576) (lf 5973286937) (lf 5973286937)) (node (lf 3383707) (lf 6789149506826970382372) (lf 3383707) (lf 3383707))) (node (node (lf 1269899) (lf 17047486531) (lf 1269899) (lf 1269899)) (node (lf 97926681115943859833552900) (lf 1135019268363616308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709823844560) (lf 738667307118886924) (lf 123709823844560) (lf 123709823844560)) (node (lf 3408175) (lf 7674728341350577111096) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 9076689904751377694788) (lf 1335431)) (node (lf 34636831121423) (lf 83565971046424) (lf 34636831121423) (lf 34636831121423)) (node (lf 118210990497927) (lf 1135019268497834038) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990819) (lf 7674593209172499939340) (lf 1990819) (lf 1990819))) (node (node (lf 13490004101) (lf 3178861) (lf 13490004101) (lf 13490004101)) (node (lf 24741897609229) (lf 138548934443036) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 882790748511567884) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484325) (lf 7674521155976508391444) (lf 16980484325) (lf 16980484325))) (node (node (lf 1220629) (lf 107212987547678) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 1135017067863932958) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771141) (lf 882806692436803640) (lf 134704738771141) (lf 134704738771141)) (node (lf 974937) (lf 1098968476816801824) (lf 974937) (lf 974937))) (node (node (lf 7896026205551489900678) (lf 138551888207944) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1400987) (lf 117653516173356) (lf 1400987) (lf 1400987)) (node (lf 1007709) (lf 1107960283042938888) (lf 1007709) (lf 1007709)) (node (lf 3522835) (lf 7969876235535350530084) (lf 3522835) (lf 3522835)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 8560262136579375169606) (lf 2483200005)) (node (lf 319523) (lf 7896017195049270280216) (lf 319523) (lf 319523)) (node (lf 48933166964745) (lf 1144031966518755400) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241477) (lf 8781713105571002810380) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 1008916278163341340) (lf 3691421747) (lf 3691421747)) (node (lf 44535523139599) (lf 1071941932995690510) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040927441) (lf 8707691946493453205524) (lf 16040927441) (lf 16040927441))) (node (node (lf 99516339626131) (lf 112163272884264) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968320663) (lf 1144031963700183070) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 972886381565771846) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007731) (lf 1071957873766367264) (lf 1007731) (lf 1007731))) (node (node (lf 31338296188937) (lf 117653516173347) (lf 31338296188937) (lf 31338296188937)) (node (lf 4228309039) (lf 139650056749102) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 8707691939896383438856) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 9076734923155465437220) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543577607) (lf 3342673) (lf 1543577607) (lf 1543577607)) (node (lf 1026919682161262724) (lf 123155503497240) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 110514274869385) (lf 123159664312398) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 7231862345302922264590) (lf 6912794663) (lf 6912794663))) (node (node (lf 43433863536647) (lf 954846689523949592) (lf 43433863536647) (lf 43433863536647)) (node (lf 64325255864357) (lf 1144031963565965340) (lf 64325255864357) (lf 64325255864357)) (node (lf 184723389907016) (lf 107762541953056) (lf 184723389907016) (lf 184723389907016)) (node (lf 7852564533) (lf 7231862349700968775702) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230220957885309060) (lf 17046986796) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825655833) (lf 123157516566568) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571222) (lf 1108015258624950299) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1148555359906676926) (lf 1062963868517138464) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 972861642219094152) (lf 139652205404244) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1614019) (lf 139652338729006) (lf 1614019) (lf 1614019)) (node (lf 15101321431) (lf 9002947931467330224136) (lf 15101321431) (lf 15101321431)) (node (lf 3309863) (lf 7674728331454972461094) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (node (lf 22542605918217) (lf 7895918118056491204636) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 698139315229851656) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257865) (lf 7305739393590442262542) (lf 15638257865) (lf 15638257865))) (node (node (lf 1712269) (lf 107212853329948) (lf 1712269) (lf 1712269)) (node (lf 134702591025301) (lf 139648580288542) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158341) (lf 882795697320525860) (lf 64327135158341) (lf 64327135158341)) (node (lf 65427854778423) (lf 8560181045397803286550) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 118207768879251) (lf 138550546030644) (lf 118207768879251) (lf 118207768879251)) (node (lf 516139) (lf 17047715880) (lf 516139) (lf 516139)) (node (lf 119311441764505) (lf 7305577260705321746440) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293449) (lf 7969741127546529169444) (lf 3293449) (lf 3293449))) (node (node (lf 33537319477261) (lf 17047716035) (lf 33537319477261) (lf 33537319477261)) (node (lf 117111478853765) (lf 139650056962100) (lf 117111478853765) (lf 117111478853765)) (node (lf 843843) (lf 1062926485121400844) (lf 843843) (lf 843843)) (node (lf 3522863) (lf 7674737348549831868472) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 90117) (lf 3522869) (lf 8707800052675719594040) (lf 90117)) (node (lf 85837127663781805736280084) (lf 1008892088638734360) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412670170696942895236) (lf 1144031965176578100) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 7231862344203410636812) (lf 1990885) (lf 1990885))) (node (node (lf 22541666164741) (lf 3318163) (lf 22541666164741) (lf 22541666164741)) (node (lf 31338833158153) (lf 85764994301980) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302231115) (lf 882790748243132424) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 8560181040999756775438) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422724115) (lf 123155771842588) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424759972) (lf 138549068677150) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995510293) (lf 1130517866685792292) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204310192311) (lf 9076770944255903072278) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118207768879239) (lf 138550680248374) (lf 118207768879239) (lf 118207768879239)) (node (lf 94905178124558540946620442) (lf 963869282075574316) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622493337) (lf 6789077433839769534472) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195149) (lf 7231952429390097743908) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3440961) (lf 9076734940747651481668) (lf 1335443)) (node (lf 855771350710796430) (lf 963853888912687128) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486466154191170060422) (lf 139653010604086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 8707691942095406694412) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885787659) (lf 3285391) (lf 2885787659) (lf 2885787659)) (node (lf 11068532865973856059428) (lf 138548934459420) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 121510062301381) (lf 85221680873486) (lf 121510062301381) (lf 121510062301381)) (node (lf 61029808201775) (lf 6125057704176870785044) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 46731190542357) (lf 138549405138974) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 1135019266887221278) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 1062950677531951160) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958569) (lf 1044926379994693664) (lf 958569) (lf 958569))) (node (node (lf 31337759301653) (lf 112163272900684) (lf 31337759301653) (lf 31337759301653)) (node (lf 499741) (lf 138552692867116) (lf 499741) (lf 499741)) (node (lf 2056413) (lf 8707601867903835865096) (lf 2056413) (lf 2056413)) (node (lf 3277079) (lf 7969885242734605287460) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 8781713142954398154832) (lf 11074084997)) (node (lf 1351717) (lf 7527172385566955733016) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 1135023668020805708) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 6051207674188580175886) (lf 16443547845) (lf 16443547845))) (node (node (lf 13758472331) (lf 734173610880778264) (lf 13758472331) (lf 13758472331)) (node (lf 16308936883) (lf 1135019266753003548) (lf 16308936883) (lf 16308936883)) (node (lf 61028331806735) (lf 1044920335634071572) (lf 61028331806735) (lf 61028331806735)) (node (lf 1908945) (lf 7674737328758622568468) (lf 1908945) (lf 1908945))) (node (node (lf 99516071190661) (lf 16912769064) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 17046011944) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 1044949473161969744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056427) (lf 1044942872669356064) (lf 2056427) (lf 2056427))) (node (node (lf 84122774184073) (lf 15033983054) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325151) (lf 123158724673582) (lf 17114325151) (lf 17114325151)) (node (lf 16980386013) (lf 7674728314962298044424) (lf 16980386013) (lf 16980386013)) (node (lf 3244321) (lf 8781695104366632828964) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4764852231) (lf 3490133) (lf 4764852231) (lf 4764852231)) (node (lf 56628540203047) (lf 1144030863785885720) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147913) (lf 17047715918) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 8707601871202370748430) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961593105864873598982) (lf 123158389784600) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 93091568025198314593337364) (lf 86864505929758) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206729) (lf 127553751547936) (lf 15101206729) (lf 15101206729)) (node (lf 139104664461493) (lf 8707601875600417259542) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832447000599) (lf 15032762403) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 963880277192015912) (lf 3825639449) (lf 3825639449)) (node (lf 48934106603593) (lf 630578716770140168) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260675) (lf 1071984262045827104) (lf 3260675) (lf 3260675))) (node (node (lf 237595) (lf 139652338729027) (lf 237595) (lf 237595)) (node (lf 46734412161093) (lf 1008906384169156660) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 9076842994153359736840) (lf 17114587295) (lf 17114587295)) (node (lf 3375405) (lf 8707800042780114944038) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 8707908139066776682552) (lf 1106053)) (node (lf 846763051944411276) (lf 7379409281792660979736) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630687948871) (lf 900819986267308086) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990887) (lf 8560027917512914272268) (lf 1990887) (lf 1990887))) (node (node (lf 9740205152082650513412) (lf 3309923) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10920940896786378440740) (lf 918820090991149084) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1053954476615417994) (lf 1062934733338279944) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943787) (lf 8707800029585975410702) (lf 16040943787) (lf 16040943787))) (node (node (lf 82814444134824463330082835) (lf 139648446259228) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857885867424645268) (lf 1008905283181117470) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 882796796832153638) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1112522164304265398) (lf 882795691481792544) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985488007) (lf 918844280247222339) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548443) (lf 123157516566572) (lf 1548443) (lf 1548443)) (node (lf 8265118743802991411352) (lf 738665108095631368) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3162383) (lf 8560118002699601379364) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3195205) (lf 9076843027138708570180) (lf 872488965)) (node (lf 8191210140077751713934) (lf 139648177635352) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 48933166964805) (lf 1135019269705793608) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 7674737324360576057356) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 1135006072613273628) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 828740405016592398) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648378493358686254) (lf 7674584206371291693076) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 46732801122309) (lf 139651064250398) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802505339063) (lf 138549068939294) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 891820486613844036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852597305) (lf 1107976775717404704) (lf 7852597305) (lf 7852597305))) (node (node (lf 31337759301641) (lf 123158994116684) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058205) (lf 139652338729004) (lf 12685058205) (lf 12685058205)) (node (lf 2056415) (lf 7674593206973476683784) (lf 2056415) (lf 2056415)) (node (lf 3375389) (lf 9002902910864219226148) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3359055) (lf 9076861061328427384936) (lf 13221601413)) (node (lf 55528894341157) (lf 1008916277894905880) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852041) (lf 1144031966787190860) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944167) (lf 936826793187606542) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758603405) (lf 810737553325326360) (lf 13758603405) (lf 13758603405)) (node (lf 1482805) (lf 138548934721564) (lf 1482805) (lf 1482805)) (node (lf 100949364644899552838074382) (lf 972859991139221526) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577896691) (lf 738672804677025814) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670533) (lf 100066497314860) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813337) (lf 900818886352863272) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415303) (lf 1098992666543030352) (lf 135804250415303) (lf 135804250415303)) (node (lf 1139548161054572732) (lf 972886377069330464) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 119307280507017) (lf 17046290499) (lf 119307280507017) (lf 119307280507017)) (node (lf 466977) (lf 15033024558) (lf 466977) (lf 466977)) (node (lf 14832803997) (lf 7674737322161552801800) (lf 14832803997) (lf 14832803997)) (node (lf 3227941) (lf 9076861023945032040484) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120685952352403462) (lf 138553498730520) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906181) (lf 139654889898068) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 7231871352502177021966) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722761) (lf 734173611149213724) (lf 9597722761) (lf 9597722761)) (node (lf 134702322573477) (lf 86866653413406) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 135247849324571) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513849524) (lf 7305658333195195957270) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 47832447049751) (lf 16912769070) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107974297) (lf 954875276826345512) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973401625) (lf 6051171642093026263048) (lf 5973401625) (lf 5973401625)) (node (lf 3482023) (lf 1108015258624950304) (lf 3482023) (lf 3482023))) (node (node (lf 1286299) (lf 16913268931) (lf 1286299) (lf 1286299)) (node (lf 97926090784102505085681668) (lf 1144024268595068980) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709958095064) (lf 6051171644292049518604) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506477) (lf 8781713119864653971494) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 7969885260326791331908) (lf 1597573)) (node (lf 8117414155484147122316) (lf 1008893188150378520) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217785703672605851654) (lf 7822338321638029361206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 9076536751577721241612) (lf 1925315) (lf 1925315))) (node (node (lf 10268778631) (lf 3228009) (lf 10268778631) (lf 10268778631)) (node (lf 3154485291) (lf 139648446038044) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 747674512212148236) (lf 59928820162573) (lf 59928820162573)) (node (lf 1639370194860933196) (lf 9076861011850404134926) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 12013723795) (lf 89620801241118) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 1135007172259135518) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400518164) (lf 1062940781927301158) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986913369) (lf 1044925280483049504) (lf 7986913369) (lf 7986913369))) (node (node (lf 7895918115861830975622) (lf 109964249645128) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056383) (lf 138551887462444) (lf 2056383) (lf 2056383)) (node (lf 1008925627771322520) (lf 972852292208558088) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3326223) (lf 9076626836764408348708) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 8707800060372300988486) (lf 1409392645)) (node (lf 2214830105) (lf 138548666023960) (lf 2214830105) (lf 2214830105)) (node (lf 57729796874311) (lf 139651399139400) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 9076734909961325903884) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328842320922066958) (lf 1144014371379658780) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854109071898132620) (lf 936833944174329870) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960233) (lf 7674674278363839266836) (lf 16040960233) (lf 16040960233))) (node (node (lf 86321931657363) (lf 109962102112296) (lf 86321931657363) (lf 86321931657363)) (node (lf 100617327796375) (lf 1144030864188538910) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 1062957274601717828) (lf 65426915254343) (lf 65426915254343)) (node (lf 729145) (lf 972878680487821344) (lf 729145) (lf 729145))) (node (node (lf 48930482233365) (lf 139651667558467) (lf 48930482233365) (lf 48930482233365)) (node (lf 516151) (lf 963869282075574318) (lf 516151) (lf 516151)) (node (lf 1663131) (lf 7305739390291907379208) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 8707800041680603316260) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3178833) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125356406513826) (lf 1135019266484568088) (lf 125356406513826) (lf 125356406513826)) (node (lf 114912455614661) (lf 963886874261880910) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 1107963581577822222) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603750411) (lf 918817891968114712) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987412517) (lf 1144030864054321180) (lf 64324987412517) (lf 64324987412517)) (node (lf 1513254010252525640) (lf 101158828113947) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 9224480056519836713138) (lf 1107967979624333334) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230220957885309074) (lf 15032934444) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 466999) (lf 123157382332456) (lf 466999) (lf 466999)) (node (lf 122609976533143) (lf 1071984265065775208) (lf 122609976533143) (lf 122609976533143)) (node (lf 1148555360443678942) (lf 1107994367903711264) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 119309428007061) (lf 138552693514324) (lf 119309428007061) (lf 119309428007061)) (node (lf 581699) (lf 139652204494894) (lf 581699) (lf 581699)) (node (lf 6376054863) (lf 7969930263337716285448) (lf 6376054863) (lf 6376054863)) (node (lf 3211559) (lf 8560118003799113007142) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3178841) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981061849222) (lf 7379409283991684235292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311039013001) (lf 17047716064) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258153) (lf 8707610878401625505806) (lf 7047258153) (lf 7047258153))) (node (node (lf 1712271) (lf 89620667007004) (lf 1712271) (lf 1712271)) (node (lf 134702859493557) (lf 963857187447603230) (lf 134702859493557) (lf 134702859493557)) (node (lf 14295916691) (lf 747687708499165220) (lf 14295916691) (lf 14295916691)) (node (lf 7986896983) (lf 9076680872263355498518) (lf 7986896983) (lf 7986896983))) (node (node (lf 84023517546408279781031942) (lf 123157383241780) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416630936) (lf 139652338729000) (lf 12416630936) (lf 12416630936)) (node (lf 12691760790363645214744) (lf 8707502788712033533960) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178761) (lf 7231871364596804927524) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 17047486659) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 963869282075787316) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 882782497342226444) (lf 843877) (lf 843877)) (node (lf 3440943) (lf 8560172056890246201400) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 7969930296323065118788) (lf 1597575)) (node (lf 86441664369572614550798358) (lf 810731499300388888) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 127007083520135) (lf 123157516763190) (lf 127007083520135) (lf 127007083520135)) (node (lf 1597603) (lf 8707610877302113878028) (lf 1597603) (lf 1597603))) (node (node (lf 13490135177) (lf 3195245) (lf 13490135177) (lf 13490135177)) (node (lf 59926403964941) (lf 139648446070812) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939107644646129676) (lf 936833944040112140) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484301) (lf 738671705165398036) (lf 16980484301) (lf 16980484301))) (node (node (lf 29139004465171) (lf 123155905798174) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855654) (lf 1144024267118673950) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307415701) (lf 891813891691561016) (lf 119311307415701) (lf 119311307415701)) (node (lf 974905) (lf 1107975676205760544) (lf 974905) (lf 974905))) (node (node (lf 7896026205551422750854) (lf 138551887462467) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227824150015983770) (lf 15033024556) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 104576584825608356753915930) (lf 6125057697579801018376) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195157) (lf 8560172045895129923620) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 9076843028238220197958) (lf 4630683653)) (node (lf 1351843) (lf 1008905282778464280) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 138553499123784) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 9076861010750892507148) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797112474035109892) (lf 15033983011) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3557187603) (lf 1135017067729715228) (lf 3557187603) (lf 3557187603)) (node (lf 52232238784583) (lf 1130534357884059662) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958121) (lf 9002839851673342902292) (lf 1958121) (lf 1958121))) (node (node (lf 117108525670547) (lf 10939383848) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 138553498779678) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641372183) (lf 1044943975603830854) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007723) (lf 1098979471933243424) (lf 1007723) (lf 1007723))) (node (node (lf 48930482233353) (lf 117653516173379) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228309023) (lf 900819985864507438) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 8781478916191355863048) (lf 6241820701) (lf 6241820701)) (node (lf 3440927) (lf 8560262117887677497380) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 138548666286104) (lf 1368103) (lf 1368103)) (node (lf 119311039013063) (lf 138552827101262) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040927463) (lf 7305649321597894688782) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863667727) (lf 963853888912908312) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325255864341) (lf 138553498763292) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556937) (lf 107760394469408) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852433461) (lf 7305649325995941199894) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237015) (lf 17046200364) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 139650190983208) (lf 3825639465) (lf 3825639465)) (node (lf 9076770979996205891734) (lf 1108015261108060268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9408965512754617893054) (lf 1107999865461932064) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 972878684850667668) (lf 123159664312387) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1630403) (lf 16913268782) (lf 1630403) (lf 1630403)) (node (lf 17114603743) (lf 9076734907762302648328) (lf 17114603743) (lf 17114603743)) (node (lf 3326247) (lf 8707745999584586399782) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3440987) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241189) (lf 1008893188418813980) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 85221278220296) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 8560117990604973473806) (lf 15638241481) (lf 15638241481))) (node (node (lf 1712265) (lf 954852741669879836) (lf 1712265) (lf 1712265)) (node (lf 134702859460773) (lf 900806791724908574) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135158293) (lf 891802890870751259) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310421719) (lf 7969930271034297679894) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 87421443301511) (lf 139650056871988) (lf 87421443301511) (lf 87421443301511)) (node (lf 417835) (lf 112155286683692) (lf 417835) (lf 417835)) (node (lf 123709622509769) (lf 7674512142180183867400) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326217) (lf 8560036937906308562980) (lf 3326217) (lf 3326217))) (node (node (lf 51129505521677) (lf 702645107438092312) (lf 51129505521677) (lf 51129505521677)) (node (lf 117111747289221) (lf 1008922876843819060) (lf 117111747289221) (lf 117111747289221)) (node (lf 843811) (lf 1071933684510359564) (lf 843811) (lf 843811)) (node (lf 3375413) (lf 8560181064089500958776) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 8781587028970692018232) (lf 155653)) (node (lf 85837127663781805736280076) (lf 1134992878205108248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8412670172895966150788) (lf 138553498959924) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 7305649320498383061004) (lf 1876163) (lf 1876163))) (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999397) (lf 810733698323644444) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302214667) (lf 936833943771676680) (lf 5302214667) (lf 5302214667)) (node (lf 15906726091) (lf 8707754993589701623822) (lf 15906726091) (lf 15906726091))) (node (node (lf 5570207763) (lf 123158389817372) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759956) (lf 139648580304926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327672045589) (lf 1044925283906158628) (lf 64327672045589) (lf 64327672045589)) (node (lf 1144050111280365782) (lf 9076861016248450646038) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 118209782161559) (lf 138550679461942) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564861) (lf 123157382332460) (lf 1564861) (lf 1564861)) (node (lf 119311307448473) (lf 7305586267904576503816) (lf 119311307448473) (lf 119311307448473)) (node (lf 3244301) (lf 7305739405685070168100) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3522881) (lf 8560262135479863541828) (lf 1597587)) (node (lf 999886538786652302) (lf 123155503185944) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1035945575395639430) (lf 139654889652278) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 9002839847275296391180) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885804043) (lf 3309935) (lf 2885804043) (lf 2885804043)) (node (lf 11068532865973856059404) (lf 139648446087196) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306155323589) (lf 738668406630473742) (lf 130306155323589) (lf 130306155323589)) (node (lf 1648378493627318350) (lf 6789140490831622602772) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 46732801155093) (lf 138549068849182) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669491) (lf 1144026466141962270) (lf 135802102669491) (lf 135802102669491)) (node (lf 8117540287063797563540) (lf 1071957876786708536) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 958553) (lf 1062940778772611104) (lf 958553) (lf 958553))) (node (node (lf 18143619768329) (lf 963882476215304259) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094074925) (lf 139652204494892) (lf 4094074925) (lf 4094074925)) (node (lf 1810587) (lf 8781388844198808289288) (lf 1810587) (lf 1810587)) (node (lf 3375385) (lf 8560181053094384680996) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 9076861048134287851600) (lf 13221568645)) (node (lf 29140078370853) (lf 900803493592891416) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166948361) (lf 1144030867275546700) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 738668406630514702) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479093899) (lf 878288798956634136) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282388627) (lf 1144026466007744540) (lf 12282388627) (lf 12282388627)) (node (lf 61028197523471) (lf 1062934734143586324) (lf 61028197523471) (lf 61028197523471)) (node (lf 130857723298000) (lf 8560226080294565445652) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 117108257235077) (lf 16913031208) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 112155286683688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038389123694614) (lf 1062963871671484496) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664527037) (lf 1062957271447273504) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 101715094462613) (lf 16912769102) (lf 101715094462613) (lf 101715094462613)) (node (lf 139650796011678) (lf 112155421147182) (lf 139650796011678) (lf 139650796011678)) (node (lf 15101304989) (lf 7969876220142187741192) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 9003056033251550101540) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2617434119) (lf 3539285) (lf 2617434119) (lf 2617434119)) (node (lf 88858040197222780681601030) (lf 1008923974476415000) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311039013061) (lf 1008923978502946900) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911047) (lf 8781388847497343172622) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671480971) (lf 138549405089816) (lf 10671480971) (lf 10671480971)) (node (lf 93091568007182266614972436) (lf 819741997224230942) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101206729) (lf 129752774836256) (lf 15101206729) (lf 15101206729)) (node (lf 139104664330421) (lf 8781388851895389683734) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 30238650327059) (lf 15033720878) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825541145) (lf 123158724673576) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 6051162634893771505672) (lf 5973401685) (lf 5973401685)) (node (lf 3293443) (lf 1099005860212703264) (lf 3293443) (lf 3293443))) (node (node (lf 253979) (lf 139652339621974) (lf 253979) (lf 253979)) (node (lf 55531042086981) (lf 7527172400960118521908) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890961617) (lf 8781713103371979554824) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391789) (lf 8781587019075087368230) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 9003056044246666379320) (lf 1138821)) (node (lf 990878240020267148) (lf 7526983234382605828120) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 47834057990151) (lf 1008916279908171830) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892547) (lf 8707601870102859120652) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869319544422404) (lf 3342691) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 89464347826474012186542088) (lf 954848888546983964) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1679437) (lf 1098963530357309448) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 8560262105793049591822) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 139651064234012) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1135006072747491358) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 891803996086911014) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050110474928310) (lf 891802890870751264) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 118208171532423) (lf 918844288233209928) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 138550679355436) (lf 1564851) (lf 1564851)) (node (lf 1008925627905638552) (lf 747672307484590088) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3211535) (lf 8707691955289546227748) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 9076861041537218084932) (lf 1409359877)) (node (lf 18144022470681) (lf 900803493190025240) (lf 18144022470681) (lf 18144022470681)) (node (lf 57729259987013) (lf 1144026468960534600) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 8560181039900245147660) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 1144013271868014620) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 882790748645785614) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718443) (lf 7969732111551181389844) (lf 17114718443) (lf 17114718443))) (node (node (lf 83417800140907063963435012) (lf 10939105320) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107859607) (lf 139648580567070) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834291348) (lf 936856485035114564) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852466233) (lf 882806686598234144) (lf 7852466233) (lf 7852466233))) (node (node (lf 48929945346057) (lf 138552156643404) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980091061) (lf 16913268780) (lf 16980091061) (lf 16980091061)) (node (lf 1826971) (lf 8560036922513145774088) (lf 1826971) (lf 1826971)) (node (lf 3391773) (lf 9076689887159191650340) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 9076870070726705397868) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 1135017067461279768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874249) (lf 138553499156556) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 1044913185855111182) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093893) (lf 810731500307120152) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638579237) (lf 139648446349340) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 1062934734277804054) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 828744798566613014) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136348821) (lf 112163272884268) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825655861) (lf 918833285130780712) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 1044953871208480856) (lf 119311441649815) (lf 119311441649815)) (node (lf 1139548160517701820) (lf 1044943972181000224) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 119309428007063) (lf 963886874261880899) (lf 119309428007063) (lf 119309428007063)) (node (lf 1441185969646010400) (lf 17046290478) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 16980353229) (lf 7969885227341442498568) (lf 16980353229) (lf 16980353229)) (node (lf 3260709) (lf 9003083054849314373668) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3473751) (lf 10134560903) (lf 10134560903)) (node (lf 100066766635142) (lf 139653010358296) (lf 100066766635142) (lf 100066766635142)) (node (lf 119310502109321) (lf 138553499238486) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 7305658328797149446158) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171597) (lf 878288799225069596) (lf 1171597) (lf 1171597)) (node (lf 134702322573461) (lf 123155905839134) (lf 134702322573461) (lf 134702322573461)) (node (lf 5704933395) (lf 135250333057056) (lf 5704933395) (lf 5704933395)) (node (lf 1103514964915290292) (lf 7231952421693516349462) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84022336846697872777953286) (lf 819754099167117364) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416630964) (lf 123158993141800) (lf 12416630964) (lf 12416630964)) (node (lf 5973385289) (lf 6124958618387998687240) (lf 5973385289) (lf 5973385289)) (node (lf 3514795) (lf 1108016358136594464) (lf 3514795) (lf 3514795))) (node (node (lf 1302683) (lf 17047486499) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 7896125296833490157620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958095056) (lf 6051198665889813790732) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522861) (lf 9076861025044543668262) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 8560181070686570725444) (lf 1138823)) (node (lf 1302559) (lf 1134993977716752408) (lf 1302559) (lf 1302559)) (node (lf 98531217821732469624815622) (lf 7896125297933001785398) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 7231871351402665394188) (lf 1925283) (lf 1925283))) (node (node (lf 13490004103) (lf 3309929) (lf 13490004103) (lf 13490004103)) (node (lf 3154468875) (lf 963856087935975452) (lf 3154468875) (lf 3154468875)) (node (lf 59928551661581) (lf 828747552983023628) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 6051207677487115059220) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14161207443) (lf 810737553727979550) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 900806792127774750) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 1098969578946330662) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913337) (lf 1062939679260966944) (lf 7986913337) (lf 7986913337))) (node (node (lf 7896026205551489900690) (lf 123158724673603) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1466539) (lf 139651399090220) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 1044909887320227848) (lf 778333) (lf 778333)) (node (lf 3358995) (lf 7305793448880598712356) (lf 3358995) (lf 3358995)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 9002947965552190685254) (lf 2483134469)) (node (lf 1297054836638056472) (lf 139648177651736) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 44535120453641) (lf 1008922878185996360) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 8707908114877520871436) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852366) (lf 7527172387765978988572) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854109071898083468) (lf 1044920335231418382) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960209) (lf 7969822183543728963604) (lf 16040960209) (lf 16040960209))) (node (node (lf 99516071190675) (lf 109955995164712) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418967) (lf 1008923974879068190) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 1071964473856475204) (lf 48934106488855) (lf 48934106488855)) (node (lf 7047159865) (lf 1044936275599491104) (lf 7047159865) (lf 7047159865))) (node (node (lf 31337759285257) (lf 139651668533324) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 123157382332462) (lf 516143) (lf 516143)) (node (lf 9224371956932425629850) (lf 7674674271766769500168) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522845) (lf 8781587017975575740452) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3211601) (lf 1105927) (lf 1105927)) (node (lf 125355399856260) (lf 1144026465739309080) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502125765) (lf 123159530078286) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798663) (lf 6125057700878335901710) (lf 7986798663) (lf 7986798663))) (node (node (lf 43432789794827) (lf 107212584894488) (lf 43432789794827) (lf 43432789794827)) (node (lf 33538930286629) (lf 1008923974744850460) (lf 33538930286629) (lf 33538930286629)) (node (lf 184723389923404) (lf 101165472088096) (lf 184723389923404) (lf 184723389923404)) (node (lf 2007157) (lf 6125057705276382412822) (lf 2007157) (lf 2007157))) (node (node (lf 7822230218758660702340) (lf 15033983020) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772715033) (lf 138550545121320) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116066455) (lf 1071986464089030764) (lf 135804116066455) (lf 135804116066455)) (node (lf 1148555360443678910) (lf 972891874627551264) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 119309428007049) (lf 138552692867139) (lf 119309428007049) (lf 119309428007049)) (node (lf 614467) (lf 123159664312366) (lf 614467) (lf 614467)) (node (lf 6376054815) (lf 8560226073697495678984) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 8707691956389057855526) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3277145) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981061849222) (lf 7526983236581629083676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906121) (lf 129752774959212) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047028777) (lf 8781397854696597929998) (lf 7047028777) (lf 7047028777))) (node (node (lf 1155209) (lf 810737553593761820) (lf 1155209) (lf 1155209)) (node (lf 101716973625493) (lf 123155905871902) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 828752501791981604) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 7674737329858134196246) (lf 7986667575) (lf 7986667575))) (node (node (lf 87421443301523) (lf 123157382455348) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416614552) (lf 16913268776) (lf 12416614552) (lf 12416614552)) (node (lf 123709622509781) (lf 6789068426640514777096) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211529) (lf 7305658340891777351716) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 17047716003) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840344261) (lf 123157382545460) (lf 125907840344261) (lf 125907840344261)) (node (lf 827459) (lf 891789696731185164) (lf 827459) (lf 827459)) (node (lf 3457327) (lf 8707746009480191049784) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 8560226106682844512324) (lf 1204363)) (node (lf 86441664369572614550798350) (lf 819738698689347608) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1035945575462789314) (lf 1008922876978036790) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8929278100447367282850) (lf 7231952416195958210572) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900803497552822404) (lf 3244397) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538124849165) (lf 85767141834780) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082885) (lf 1044920335097200652) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930598604) (lf 828743699054985236) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46731190509587) (lf 123156242350110) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855638) (lf 7822338308443889827870) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771093) (lf 936849887965347896) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986815065) (lf 828753594659684384) (lf 7986815065) (lf 7986815065))) (node (node (lf 1253401) (lf 139651399090243) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 17046290476) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 6789140484234552836104) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 8707745998485074772004) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 9076861042636729712710) (lf 4630814725)) (node (lf 1368227) (lf 1144013271599579160) (lf 1368227) (lf 1368227)) (node (lf 48933703852101) (lf 139653010751560) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 9076870017950147264524) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797121270128132100) (lf 734172511369134104) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7717953587) (lf 1144024266984456220) (lf 7717953587) (lf 7717953587)) (node (lf 61028331806791) (lf 828743699054944276) (lf 61028331806791) (lf 61028331806791)) (node (lf 1958097) (lf 7305793440084505690132) (lf 1958097) (lf 1958097))) (node (node (lf 86321931657349) (lf 15033720872) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 139653010407454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 1062958374113345606) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072827) (lf 1107986671322202144) (lf 2072827) (lf 2072827))) (node (node (lf 48932092846089) (lf 117660831105102) (lf 48932092846089) (lf 48932092846089)) (node (lf 4228243487) (lf 123157516566574) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 9002839845076273135624) (lf 6241755165) (lf 6241755165)) (node (lf 3490079) (lf 8781623046772594769956) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 4764803079) (lf 4764803079)) (node (lf 30239724216359) (lf 139648177913880) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035271) (lf 139652338729038) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 7674584203072756809742) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961448981879698046982) (lf 963877532842246168) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64324987297813) (lf 139653010391068) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206733) (lf 108862053597216) (lf 15101206733) (lf 15101206733)) (node (lf 139104664576213) (lf 7674584207470803320854) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 30238247673875) (lf 17047248940) (lf 30238247673875) (lf 30238247673875)) (node (lf 3825639449) (lf 918844280247222312) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061472918) (lf 1108015258960576620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162371) (lf 1044953867785797664) (lf 3162371) (lf 3162371))) (node (node (lf 972878684850667656) (lf 123159665205334) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1663171) (lf 17047486510) (lf 1663171) (lf 1663171)) (node (lf 15101321375) (lf 8560262102494514708488) (lf 15101321375) (lf 15101321375)) (node (lf 3375401) (lf 8560181054193896308774) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13356032135) (lf 3473755) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174537) (lf 1134993977985187868) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262138234951729288) (lf 738675560167014408) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108541542600) (lf 7969876223440722624526) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114358739894408) (lf 963856087936163868) (lf 114358739894408) (lf 114358739894408)) (node (lf 134702859460757) (lf 86866653462558) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610181) (lf 891802896575283236) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310421687) (lf 8560226081394077073430) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100615985504407) (lf 963870381587324982) (lf 100615985504407) (lf 100615985504407)) (node (lf 417819) (lf 5234868268) (lf 417819) (lf 417819)) (node (lf 123709622509721) (lf 8559955857719852957704) (lf 123709622509721) (lf 123709622509721)) (node (lf 3358987) (lf 8707610890496253411364) (lf 3358987) (lf 3358987))) (node (node (lf 33537050976269) (lf 7379400274593406222360) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412670172896167502018) (lf 1144030865664933940) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 1107962482066194444) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 8781541992974418231352) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155659) (lf 3408183) (lf 9076734934150581715000) (lf 155659)) (node (lf 85837127663780156267462668) (lf 1144000077459849240) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 139653010587700) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 7674584201973245181964) (lf 1876131) (lf 1876131))) (node (node (lf 9740061028098481635332) (lf 3162467) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727112224777) (lf 819740897712603164) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 972862740790706184) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 7969930266636251168782) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422740499) (lf 138549405122588) (lf 3422740499) (lf 3422740499)) (node (lf 9002839869819446395028) (lf 6715425577628246376478) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 1062939682415673380) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050111280365750) (lf 747687700647411744) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 100615985488019) (lf 139650191089718) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 138550545121324) (lf 1548467) (lf 1548467)) (node (lf 123709622395033) (lf 7674521149379438624776) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260685) (lf 7674674287159932289060) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 9076770969544670511172) (lf 7158066364012550996100)) (node (lf 999903581552459926) (lf 123155503218712) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1646665) (lf 918844280381472840) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 7674728317161321299980) (lf 7047258149) (lf 7047258149))) (node (node (lf 80396297311661228071944203) (lf 3342703) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11068532865973856010252) (lf 7379508363183486566428) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912724033677) (lf 738668412469018638) (lf 114912724033677) (lf 114912724033677)) (node (lf 1648378493627318318) (lf 7231862348601457147924) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 29139004465157) (lf 139648916766750) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015777091751) (lf 963857187447881758) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 1107986671658254392) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 958521) (lf 1071947978161569824) (lf 958521) (lf 958521))) (node (node (lf 31338296188951) (lf 123158993854540) (lf 31338296188951) (lf 31338296188951)) (node (lf 4094074909) (lf 123159664312364) (lf 4094074909) (lf 4094074909)) (node (lf 1827027) (lf 6789149491433807593480) (lf 1827027) (lf 1827027)) (node (lf 3408153) (lf 8707755005684329529380) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 9076861052532334362712) (lf 10000375941)) (node (lf 24741763391493) (lf 7822320290746845429784) (lf 24741763391493) (lf 24741763391493)) (node (lf 57729259970569) (lf 1008923977966075980) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 747675606019473422) (lf 15369543845) (lf 15369543845))) (node (node (lf 10537246853) (lf 89620398538776) (lf 10537246853) (lf 10537246853)) (node (lf 16308953267) (lf 963856087936253980) (lf 16308953267) (lf 16308953267)) (node (lf 100948774286038799349235726) (lf 828747553654112278) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1990771) (lf 9076861015148939018260) (lf 1990771) (lf 1990771))) (node (node (lf 117110136316053) (lf 17046986792) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 5234868264) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 1071971070926241872) (lf 119311441748167) (lf 119311441748167)) (node (lf 1139548161054703836) (lf 1107993268392067104) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 119307280507029) (lf 16912072771) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228325409) (lf 954875276826345518) (lf 4228325409) (lf 4228325409)) (node (lf 14832804045) (lf 8560172030501967134728) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 9076843009546522525732) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3359063) (lf 4764917767) (lf 4764917767)) (node (lf 88859811084653856798556166) (lf 1135024764042788888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035269) (lf 138553499222100) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 9002749776382260445198) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671480967) (lf 138548666195992) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593222676) (lf 900806791724859422) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712329) (lf 130852286480416) (lf 1712329) (lf 1712329)) (node (lf 1135041812513980628) (lf 9002749780780306956310) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 47830836371475) (lf 15032934446) (lf 47830836371475) (lf 47830836371475)) (node (lf 466985) (lf 138551887462440) (lf 466985) (lf 466985)) (node (lf 48934106603545) (lf 6789032397843495747592) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326211) (lf 1108013059601661984) (lf 3326211) (lf 3326211))) (node (node (lf 221203) (lf 16913268899) (lf 221203) (lf 221203)) (node (lf 46734412128261) (lf 900818886755680308) (lf 46734412128261) (lf 46734412128261)) (node (lf 1013431976714764496) (lf 9076861008551869251592) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440941) (lf 9002947947960004640806) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 9076861034940148318264) (lf 1204357)) (node (lf 990895282651873428) (lf 711652309242986520) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98531217821735768226848834) (lf 1135017069474545718) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892515) (lf 8781388846397831544844) (lf 1892515) (lf 1892515))) (node (node (lf 9740205152083657170950) (lf 3178857) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 10920940896786378440712) (lf 123155771621404) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 59928820162629) (lf 85221546655756) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 8707908115977032499214) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 89620801191966) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 1144013272002232350) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974708232082422267924) (lf 936839992360697894) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974965) (lf 936838887815544864) (lf 974965) (lf 974965))) (node (node (lf 118209782210711) (lf 109956397858851) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 139650190983212) (lf 1564843) (lf 1564843)) (node (lf 977398781112287384) (lf 828737101985218568) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3244303) (lf 8781478931584518651940) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 7969930297422576746566) (lf 2483101701)) (node (lf 2214846493) (lf 83568118579224) (lf 2214846493) (lf 2214846493)) (node (lf 40136939708425) (lf 963880277192065096) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 8560226075896518934540) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 1008906382558543900) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8117504253868195217548) (lf 882783600545136654) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718439) (lf 8560027921910960783380) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980732527781374738436) (lf 13086588968) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802102669479) (lf 1008922875367424030) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 972885282054144068) (lf 1761367) (lf 1761367)) (node (lf 860249) (lf 891813885987192864) (lf 860249) (lf 860249))) (node (node (lf 18143619751945) (lf 138552155930691) (lf 18143619751945) (lf 18143619751945)) (node (lf 16980091037) (lf 17047486508) (lf 16980091037) (lf 16980091037)) (node (lf 1728715) (lf 8707610875103090622472) (lf 1728715) (lf 1728715)) (node (lf 3440925) (lf 7969930278730879074340) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 9076897092324469669996) (lf 13221666949)) (node (lf 88255274414891845003001860) (lf 1144024266716020760) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745161) (lf 139653010784332) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 1062927584633028622) (lf 7047274535) (lf 7047274535))) (node (node (lf 918820095354028164) (lf 819744752580083736) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339638579221) (lf 1008922875233206300) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523156041) (lf 90170355646496) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880275) (lf 891795194289324054) (lf 16577880275) (lf 16577880275))) (node (node (lf 6641530511650192507012) (lf 10939383852) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825655849) (lf 954862082686615592) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415255) (lf 1062968269717995608) (lf 135804250415255) (lf 135804250415255)) (node (lf 9335178535360133824700) (lf 1071965570347876384) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 101715094446217) (lf 123159530078275) (lf 101715094446217) (lf 101715094446217)) (node (lf 1597507) (lf 963886874261880878) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 8560181037701221892104) (lf 14832738461) (lf 14832738461)) (node (lf 3309861) (lf 9076870031144286797860) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 11208302727) (lf 11208302727)) (node (lf 126456052375714) (lf 139654889406488) (lf 126456052375714) (lf 126456052375714)) (node (lf 128106595131529) (lf 139653010866262) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 7674593210272011567118) (lf 1908841) (lf 1908841))) (node (node (lf 14026924173) (lf 89620666974236) (lf 14026924173) (lf 14026924173)) (node (lf 103916265447589) (lf 138549068627998) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 135248185573408) (lf 14430150867) (lf 14430150867)) (node (lf 1135041811574325428) (lf 7674674279463350894614) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 84023517438318590189256710) (lf 98966985883700) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717040857240) (lf 15033024552) (lf 101717040857240) (lf 101717040857240)) (node (lf 5973385241) (lf 6789041405042750504968) (lf 5973385241) (lf 5973385241)) (node (lf 3547567) (lf 1108019656671526944) (lf 3547567) (lf 3547567))) (node (node (lf 1269907) (lf 17047486627) (lf 1269907) (lf 1269907)) (node (lf 97926681115941660810297348) (lf 1008918478797242420) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709958062288) (lf 6051207673089068548108) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359023) (lf 7305793459875714990136) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 9002902928456405270596) (lf 1204359)) (node (lf 18144022421519) (lf 1144001176971493400) (lf 18144022421519) (lf 18144022421519)) (node (lf 98531217821735768159698950) (lf 1008918478931460150) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 7305658327697637818380) (lf 1990851) (lf 1990851))) (node (node (lf 10268778629) (lf 3342697) (lf 10268778629) (lf 10268778629)) (node (lf 128654337392778) (lf 123155771654172) (lf 128654337392778) (lf 128654337392778)) (node (lf 100344237589254090412032012) (lf 828739305504964620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484331) (lf 6789077440436839301140) (lf 16980484331) (lf 16980484331))) (node (node (lf 7748434236364146507923) (lf 918823944785068062) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 1008916278297559070) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237829) (lf 1107976776053604390) (lf 121510599237829) (lf 121510599237829)) (node (lf 974953) (lf 1071946878649925664) (lf 974953) (lf 974953))) (node (node (lf 7896026202252887867526) (lf 123158725681224) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466523) (lf 123158993141804) (lf 1466523) (lf 1466523)) (node (lf 761939) (lf 1098953083653980168) (lf 761939) (lf 761939)) (node (lf 3490067) (lf 7674728330355460833316) (lf 3490067) (lf 3490067)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 9076734941847163109446) (lf 4630618117)) (node (lf 303139) (lf 6715425574329711493144) (lf 303139) (lf 303139)) (node (lf 57730333745223) (lf 1144030867007111240) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 9076842996352382992396) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932939) (lf 3416479) (lf 42333143932939) (lf 42333143932939)) (node (lf 11142328850567594819598) (lf 900805692616146972) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535523139655) (lf 1062934733740933134) (lf 44535523139655) (lf 44535523139655)) (node (lf 1958125) (lf 8560117993903508357140) (lf 1958125) (lf 1958125))) (node (node (lf 117108257235091) (lf 109964249595944) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642742935) (lf 1135024764445442078) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254295) (lf 936857584546742342) (lf 65426915254295) (lf 65426915254295)) (node (lf 13872483031964266987576) (lf 1062950674377408544) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 48929945329673) (lf 116561319460942) (lf 48929945329673) (lf 48929945329673)) (node (lf 516127) (lf 138550545121326) (lf 516127) (lf 516127)) (node (lf 1810525) (lf 8560117987306438590472) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 9002947946860493013028) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1006706695) (lf 1006706695)) (node (lf 1026919682161262724) (lf 963853888912998424) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595147973) (lf 139652204494926) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 6789140487533087719438) (lf 7986798631) (lf 7986798631))) (node (node (lf 43433863536651) (lf 954852741401444376) (lf 43433863536651) (lf 43433863536651)) (node (lf 31339638464533) (lf 1135024764311224348) (lf 31339638464533) (lf 31339638464533)) (node (lf 184723389923400) (lf 101163324604448) (lf 184723389923400) (lf 184723389923400)) (node (lf 7852679221) (lf 6789140491931134230550) (lf 7852679221) (lf 7852679221))) (node (node (lf 7822230220957683957892) (lf 16912769068) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825655849) (lf 900819985864507432) (lf 3825655849) (lf 3825655849)) (node (lf 8191327264458147414166) (lf 1099008061853302892) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1148555360443547838) (lf 1044949469739221024) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 828746454143238280) (lf 139652204494915) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 680003) (lf 138552827101230) (lf 680003) (lf 680003)) (node (lf 6375989279) (lf 8707800026287440527368) (lf 6375989279) (lf 6375989279)) (node (lf 3260711) (lf 9002839861568947552294) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174565) (lf 711654508266242076) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769540) (lf 698134917183275016) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282128667113555558440) (lf 7231952417295469838350) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14026907785) (lf 89620667285532) (lf 14026907785) (lf 14026907785)) (node (lf 134702591025317) (lf 138549068660766) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 828752499644497956) (lf 1744981) (lf 1744981)) (node (lf 65428660084791) (lf 7969885235038023893014) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 100615582834835) (lf 123158390014004) (lf 100615582834835) (lf 100615582834835)) (node (lf 516147) (lf 17047486504) (lf 516147) (lf 516147)) (node (lf 119311441764553) (lf 7231790284410349322248) (lf 119311441764553) (lf 119311441764553)) (node (lf 3227913) (lf 7674593222366639472676) (lf 3227913) (lf 3227913))) (node (node (lf 51129505521685) (lf 17047715907) (lf 51129505521685) (lf 51129505521685)) (node (lf 125908377215173) (lf 138550545334324) (lf 125908377215173) (lf 125908377215173)) (node (lf 827427) (lf 936825693675978764) (lf 827427) (lf 827427)) (node (lf 3506479) (lf 9076680890955053170744) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 8707800059272789360708) (lf 1335435)) (node (lf 86441664369572064459407374) (lf 900803493189976088) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 963880284776317062) (lf 1008923976489680950) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876069) (lf 7674674273965792755724) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3162479) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 963856087935991836) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 1062934733606715404) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 1098959680723746836) (lf 1957999) (lf 1957999))) (node (node (lf 46732801122323) (lf 123155906060318) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104703966975552176150) (lf 7896125284738862252062) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 121510330671253) (lf 972878684984377400) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986815033) (lf 882796790993436704) (lf 7986815033) (lf 7986815033))) (node (node (lf 18143619768341) (lf 139651400097864) (lf 18143619768341) (lf 18143619768341)) (node (lf 499765) (lf 963886874261880876) (lf 499765) (lf 499765)) (node (lf 1810643) (lf 7674584199774221926408) (lf 1810643) (lf 1810643)) (node (lf 3162391) (lf 9076680879959936892964) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 8560262142076933308496) (lf 9463472261)) (node (lf 1400995) (lf 7379517368183718068248) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 139654889799752) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 6051198666989325418510) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797121271134789636) (lf 702645109250031640) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12282405043) (lf 918820091125661724) (lf 12282405043) (lf 12282405043)) (node (lf 44535523106831) (lf 828743703551475732) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941737) (lf 7674728321559367811092) (lf 1941737) (lf 1941737))) (node (node (lf 99516339658901) (lf 15032934440) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 139654889455646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 1071965573368102982) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089211) (lf 891820483057057824) (lf 2089211) (lf 2089211))) (node (node (lf 84628054252200188107210772) (lf 15033720910) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292319) (lf 139650190983214) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 9076626821371245559816) (lf 15101305045) (lf 15101305045)) (node (lf 3522847) (lf 9076770951952484466724) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543626759) (lf 3424597) (lf 1543626759) (lf 1543626759)) (node (lf 25841275035655) (lf 1008922874964770840) (lf 25841275035655) (lf 25841275035655)) (node (lf 128107668906183) (lf 16913268814) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257863) (lf 7969732108252646506510) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961593097067773902854) (lf 123156242300952) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 93089501971846011145191444) (lf 139654889439260) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206733) (lf 108859906113568) (lf 15101206733) (lf 15101206733)) (node (lf 139104664576181) (lf 7969732112650693017622) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30238650343447) (lf 98966985670702) (lf 30238650343447) (lf 30238650343447)) (node (lf 466997) (lf 109956397858856) (lf 466997) (lf 466997)) (node (lf 9076798001593970114710) (lf 1130538762238869612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 1108004263508508704) (lf 3195139) (lf 3195139))) (node (node (lf 972878684850651272) (lf 138552827732054) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1728707) (lf 17047715886) (lf 1728707) (lf 1728707)) (node (lf 17114587351) (lf 8707908112678497615880) (lf 17114587351) (lf 17114587351)) (node (lf 3424553) (lf 8707755006783841157158) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 1144001177239928860) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443769480) (lf 747682759421771784) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925227) (lf 7674737325460087685134) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 123155771580444) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 963857187447619614) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 891802894427799588) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310323415) (lf 9002947939163911618582) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118208171548823) (lf 123157516673078) (lf 118208171548823) (lf 118208171548823)) (node (lf 1007667) (lf 117653515911212) (lf 1007667) (lf 1007667)) (node (lf 119311441666201) (lf 6051207670890045292552) (lf 119311441666201) (lf 119311441666201)) (node (lf 3391755) (lf 8781397866791225835556) (lf 3391755) (lf 3391755))) (node (node (lf 51129237020685) (lf 7526974227183351070744) (lf 51129237020685) (lf 51129237020685)) (node (lf 7822338331541218279556) (lf 1008923976355463220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 6125057699778824273932) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 9076689898154307928120) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p29693 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46460b68009042a027c06a80e91cb9463e330918d847a09ca8c5c661047a0ce413946f7805200c4016918a8cff3ee432c823907a6340c3ba877b0ef222d440e8883111220fc3ec841504d214bc37b81950bfa19fc3408fb50cb61ac41e185e30ead462e7558f970a360f6431c918988d6100a883c23903560c4c883808ea30b3e8402e8faf0e663e1c8c28f77047a198486482731dba0cbc0d68fb9011e43dc8bb51859f5e3e848c29158a30f197432c823907a61dd43bd8779116a207444186bb111220fc3ec8fb523021a0436385fca30b197402e9157011e1dec3bc881d110620fc3ec91810d96460e3928fb6a3030f4c11c865904d21054186917f8a5e1c2a8accfa11f5e01747dc9177106a22cc3b99158a2fb20f48b18266a2f70f2c78751798d023ed28bbc3d30caa14cc20a5175878645ce2f18226a2e30c341b9516f8016006c3218519080545b68448836a2d71c8c7db51698016005c8b3c51d05f205528b2c7171f71458e44187d8a2c306740ea81cf1f5e3aac29a8101228d457e2d484aca2bb1844358515ba1da223a8acc08f22af06ec787455d8c221b9a27ec3d10c5e13f41f7455b8ab6169c2ae515580fa426a8a9c4ef0ab1454636586430c3945161e88067085a14f48a1914502e1453e321851921e541661ec9058a29b0694787514b862e44c28a4c02f0056381a8a3c3d3082a05bc8a2d12d1075450e32a853d082945064418778a27f072c036809c868719a4038842286830d041c68342a27b017c10b816ea27718dc33e513980be02840045131847244c289bc7d50f1f22ac3c751358a9a108a0c8c00f00160642899c23904fa099c882808ca263193c0328268a25f0f6c20e512d91461e8a185c07708410c1e1858387060d44ae2df85d90bd1219e03e8866a253152c20e5127873e0e845c341998b4616741e08756832b066400b8194a24b44948938f1305063cd2893c28705123c22892cd951b1e0a146c55123847601241285121821a053a377c5bf0b0217a2375c6ef0c061baa062c01d018a418288fc5c309c617b23f4c8a90fd11fb641387eca23b0a4c15a42598c8e096288dc5150b69446636586e884530e2c1c285dd04510cae1958325073509d61df8274a22f04340c95115903a225a126c237006a0a7c126470d821a0552384c6cb0dd917c6384860b0e1904560f681150b6917be2f8859d0bdd206e1c18827103520264588808a2270f6432184050b961484828421183d60842888c5dd0bd113c627886d2a1f7017487d510f8cb244361e98412a2170f64200800d091544261e980690829441e1349105a0ae1dca881c08b0f931f24880c8b50ee943fe82b888ea1eb43c487a808aa1fb43b442950fb87a6104c87cc08b21ef20d487ac8b30ee5217e458885ea1e70f642368045080543c61e982390fa220d413486f5082922be00487c711661d723b4c769115d43be1e883ec881f0f4c20750ed916620d274bc237049929ce539823113f906e60d781a503723a5a875c3d10c4a10fc1f650e98dca1d2a873c10d02a143962f183c30eb1416e1df905aa1c71cfc2ef87030ead43860f283bb02be086a10ec1e5077a036c10e50df8dc21b7430e422783da089a86ec54321b7421c3dd474d8b9a1d320acc73d0e961d34365863d0c39054e0a9800f02b143660038005092202ea86bc23b0086191417b8256a1ab013c1ff50d38eea434600487618ec21d7a867c6890915109603d84248f5322c43d4442587b615543348424a19b18e41fe50cb8c4e0932864c23d219142a61ed90a8a1930cb413950c787821d52862c54b0845430e11e866104e1430633486cb06621c2a85fc2c707350cf615f833ca17b013c0aa50bb821a065a3adc73f0eb542be1ed90aea1730f6411d8051004d12a631f84a907f942de22b90aa997722d43cd489f9166227a65cccbb197216d285ac64700a21002859c8b50f9142c6365870aa15f153422d841ea15b1174855c65f214142a62a6845b0845429e02682ff02a9429601380b383e202ca43ac8a310e9428e1ed841ea1430f6c210509b87b6426a84fc5d71735427600e819aa13719b421050998cd609ca0a5c10d032104ee0a5813b004d051609b8145004d083e2e5820ea12f19a484ac3db0849424e1ed866d0849136e2e084db095d4246416878591561e12425c8b91095423e417879d91461e7244ec8ab113942362e185c51585200e36586e68edf1dbc401508b8e7a1d32844c8b51055219e3368272909b22e4433476b8ed621323f2c8b70fc921be442886ea10f1da4435508590de2214406507d83d641f2841c7ff11621eba840c17f03b941f62e8907c8eab1cfc3aa507f905622d4448507d875e084283dc5ff0e0d41e61228f08a0ef08fc120839aa0eb22cc414507387664172838c8210f5b22dc3d64115822a089a837c8210ffb22dc3fe506d87ba0f7c2da506b8d961baa834c56509d61432833c5650ba641962758542a0c70eac09f90508ee31dc44338542a0c3084410683ab02a92eee1da83b31775417e15a837b0639417615c831ca0b707b40be8226a0b3190c201505791661f42412c76f10491fe63b787f88feb22a43fa47ef91721fba82ac10d004d414e0f682288a4f13bc29347bd903e1ede45c87b68f6722143de476d8eda1eca107c1eb0282083a828c1eb041d0e6634683990b69) (q (ReplayFast.packedGroup 6 0x3c3c72e821722c146f611e866104e644ec19791b4a377455c20a51b980d203d40788e071cba028426291b7855a44348d9c0e1235b1e3c41c51ab8b9608328d3d17b1f0d467e10b8ae6a3371984443c46f110d463e459879ea18b0f6402590c48d53131435451498a3614748a48f96a317153c1988194a30b0be428e86eca3031a0434a517f8d763ed2353c6bb1f6a194c15686810d4d45e60808170a2c7197c1ed845f22694566306860f004d455e8b1883ca18b12ac20045f58a0e3eda048c3db0cba117c86240839f62020c04886bf0be920c605782968beb3ee430f8d031f6618a43158fb71f2e17d430588310caf0f6423585190dda433437383ad0e9917d633e846b1061024632b80911eee09f47c3805b0c3e17d42f9865d0d7e19f47d986290c563edc7cb846b08ae3ebc7d091a7216214bc20a836d06e620d417c819d11663aac3b9802d0111024632b861f047a1984139867d061a455c7dc80911f0e432476e91591f2e18ac35f8fb2a2b311ac22b8faf11123e828abc661047a195c139832f01223e1a8a4c62f1f6d43d687b808ea0eb1c6c7c346578d7e3ecc3158f9707b2195c32f919e8caf17cc7d0805d0cae198432e8f771f72456437b90f48caf01747d9862b1f2e18a47db861f0bea17cc83a8faf22921dec40e883f22ee3ee43658656a293455c04746578bea17cc3bd8779103a220c41f87d9082a460429785350cae3dda83ac05d07b21bdc23585190116100c866877b0096207441f84150a5e16242e084b3093f16a42f640839f62020c24f4889835a19548d240838d7e020a418c7191f5d0bce45a88890bf9020e04182f31f5e468c4528f9700623ebc4188f7700b609f47c38553105622d43ba9157011120c632f823d106209ca452c65f08ae221e31c867c90630cbc36446f3a2020222364d18f1f0d0bce8c580839f4201747d980911f0e466c7bb88310c1617fc32d865d1f6a1a04452819d01061b2417991571f5d1b260ce8fb906e23c3c0d78eab05f24522179cfb30cb63ed4340865d1f7217fc306860b0cb208e41e9830d0de620dc41e88b51106222441587d90bfa09ac1568e5d05e63e5c1f6849501da381a179c6c91f6e340c2358519230a1b9c86682f30e991bce32d865d0cb20f4c20a852f22f23e5c7da910f098a39747dc8681047203b43798e070bfa1254443907507d945e67dc846b0b1e14648a4c70f1f6d22967dc8659047201741e988a51f5e45dc41b8835116a22cc44487730bfa02243648031005a3edc7cb8eab2177148417c86ec914b3ee432c823900ba0f4c37b80890eea1dec45a881d111220fc8d948319f6620c47d791572346466c7bb8659234e08e402e83d322f2022401691491d5642ec20a883d1106229435d8fb50d021a9426291aca2f30f4c3ba877b116a2074444883f22f245fc20a51a7a2ae0c348d28edd0662468a8d2c05d07a614d420a8835107622cc45187730f464692418cfb3234e067441883711e1e06940d78edd1d560be40868fb7032e153c8d748319f66469c8d588310c6e46d67db91af8e1e3ee2418cfb323363ddc8d391ab1f72196411c805d07a61aec7da8681235e20c441488831166222c41a91b38bfa1bcc20a51af9f661aec7da868123363ddc8d391ab1f7219f42358f97061a1bdc32c823900ba0f4c1f683ef092a13dc70391af116a22242fe86c9230a3edc17c91b19d5606bc78751af8cb208e43e9826b055a46b60768e5ca3570cc48a68edca34f1bdc8cd8f770cb208e402e83d301121dd43bd87730eee22d440e88b311562224415875f107e1e7c3e1910f082a14bc8d391790e163ee48a18edd235307341b951798d8e17f435d9178a34f08e418691a71dba0cc47dc86bb1f6a1a0437985fca34f14bc8c880ff0202059c75581d32326163c2358f9707da1254703804702a207cc11a8f0ea33701741e9823d0cc243241398edd061a0cbc7dc91430a7a20d441d88b311461dcc3d1919b1f5e06b48d2c089000a05c28cdc05d0dee4534044409184fa430c7bb408f811e00040485199865e09ca8c3c3d100620fba85dc52f0a6a3b74386c1c52175127e7d886bf093d19fe1ec91868caf1c2c19c8edc893f3ec47d9867f23163ebc8d28f7700b646647c3849f0eea22d441586572156115c7cb83d100620fbc1f684fd09fe154c27b84951f6e3aac7dc8e0705f20c5c0238edd038a1c322a9c3d12335127e32f83db1a063404047808b035a06dc014803122923b747558f9708ae18e42018401084613bc28f849f0aa616d232bc05b04721dd43bc88b5110620ac3ec82690bf2195c7dc90ab08ae3e5c8cdc03107de13f427f919b1f6e0be475551a5a3163ebc32f823d23323e1c139832f23471c647dc51a18f5a1ee28cfc45708414406880882aa33b00c427e519b80620fbc27e84f71f6e18dc3845199a316463e3998faea317197c1ed845f0841461636386c91f6e18dc376467f9f663ec47d0918500ba3ec437b808b0ef2220c3ec867f061a43c47bb90c31f61462611e8270a30f013c8c450f184721964134467f80ba1bdc045877b103a20fc1e9867f1dba450c7dc918f230d19fe3b988b321e23e1c0e6918b0cfe3ddc8cbc6612191462e8c59187a30e3dda3bfc77f014d43c68cb8fb90caa43c48c78f76a32f19742a7870b0d9646563938fb6a32713dc28d83ef1f2d) (ReplayFast.packedGroup 6 0x1d628bec70d236142ee11c91c5055a45f237bcfa1234e474c7bb8edd1b3e453476e86f7234e367c02e8083011a00c401690bb1f2d1bde6cf805d010619341e9877b0ef21bdc40e8883107e1f6420a9131061a05ac21085f11a0643945048ae70b0e2bb2210c0830cc610828e9c23d23a30cbc335826ea39f1cbc0414867847a219a8e6c02d036e02328e5c5350829472603d841ea38f146c0e9858ea37b016c8de823d1eed21ae2cd886b116221ea8e1c54b22c946f602d80591eee3b74433c32d10cd46e605685b4a36b01dc84a51af8e223ee28d2c031011542ee755916b0d96190c85d51998cd646628cac71f1f7144567dc8fb18e2e020a444c77b222a19da32bd1150ef51086858916a81073ec432b865f07b6020c21388890842367a453c1cf114d22267d886570cbe0f6c0418427227622947db8f97088a22247d7518b884e42828b1c07b22c5460e1ed807b0aaa108a450c65f10230f6c210c071084119fe1ed807d0841195e40880551f420f4c7d886571b3e01b4037806b1dba3ddc72e82390cb219fc32d865d1f6a3ee415684c50a7a0c5c8c1467f81063ec432b8d9f0cfe3e844438f9708563ebc0ea91711f42204432b8d9f00de3ddc32c823900d6397402a8fb10d761afc7da8fb3055a1a0413588a10d51195e7d08083085e3e5c21c86571f5d226e45a889aa30709ac8ab8416a29308540c948119f420f4c04184271f6219fc8a48faf087210ac4088d9f1f2e3ddc022888700d2196404e865b0cba06740e481cf1f6a3ee476e8eab0a66040418b81710f46228c41d8417098a45fe0788e5ca293020c2138fb10d761afc7da8fb30cae3e5c2178d9f03aa291c04e80f101ea3aac0148e5d1e1e381c8618063014213140fa84951eee441e05d82ad0f0203843c5c8b30f15195e7d88083084e1afc68186390cfa182c32e8657236941d60e6918a8d4f0074074467f9f0e020c2138fb10cfe19743534a4783a2229e020809c91431f6c40e88a68aa718e42a947d18fa222cc3b9808690e7176c2f6481181063ec421c842b1b3e466c7cb46a7a276465233fd0751f71154e28d867e8a0322e4408838281073ec4041850110e601dc72e80711b3e01f47bb801b148e3ebc4528f9723461afc7d9862b0aa620ac45a88a10d4d291e32f845f22763edc444d129235d21ce03d807100fa367c02a8f771f0e3b742fa865322fd17d613e91068a03020c7d88fa10bea01bc28045f59f62020c8d388891eee3e8452385f500e601541b9830d1cba196411c914904d621cc3ed5149a3863972439c81d107e47148bf45f59b3e3b748a685f48def19641e9877b0ef22074441883f0fb210540b190f08beb222476e8f77234e01542fa8fa10cb20f4c7d78535082a20d445988730ee6367c8d28089062e00b47dc91bd1d5517d67878d9f0dee222403f8edd148e3e847bb865907a6015400580171a0202243ba877b116a2074415879b107e450c20a8fb90a5e17d4755914902a216342e280ed20c1291e0ce8fa111123ddc32c8d9f234e0f4c02a91b9039a06040e28faf1d5600b4044877b103a20fc20a8a47230546e60ce8fa111123ddc32c8d9f234e0f4c02a8edd00fe46e47d78535082a20d4459887303b2468c8decfaf0ae61c9427b8fb70c6e0be438451b9833a1bdc04481d31d563c3c76e819d07a61dd43bd88b5103a20ac3cd883f22863ee42fac65d02021bdc1e980ed1c0e07d409785f50cfa11ac35f8f971f66125431583ec8beb18e431b85f51f2d22266cf91a700aa006403c8075237201e476e91bd1f5e469c7d0888906e546ce26291b323892226186832f11123ee28dec0791dba45348d386f700f23b747d0805507a602243bd881d107e450c7dc832f06e546e67d08edd1b3e39748dc8faf033a46f20b7c02d020205bc04451b9833a198437b81d31d560404044816f0a7a3ee4197826ea32714d48dc5149a292464a8e2c651098a44320b7c77311661e7c3bd881d107e1dd445a875f07a610540b784110bf6035400451c3855a45fa8dcc3d3237146f633086bb1f6a19448d2830d04dd46ee1d68300a37309f432c91bb226f0c4c878427387b644da041c0831b3e3ec4139916187b6197c89bc4630841288e11e88668e2744dc070452d83860272294c5290b3e14b2139cfa10106367c7d891a70e2609ca172c2e51f6d1c4e51187131db928e62ee85ec9447288c23a8faf03523c3a511c19d013a01043f0ceab033e3c3a139cfb10106367c7d091a704e61c4e8cb85019eee19648dc917e84e73ec40418d9f1f42469c280846f1f2e03d47038037013611d47d783d31dba019c29a82730cb2105441b88b510561e6c27e8fb71e1e0a3475582e585f20dd2146c037020213fc0fa812e84e73e847d78edd0a6a019c7d88083068e0f4c7bb823d0cc209cc186832f1f72156c8a18a2310760a3438988a30fc23edc3d188a902e22004083810105ca3aac17c8a38948f14bc2998fb90cba42c2280c5011dba072404e8045008200fc5234501a37a3ddc32c806922c2381c280809d008a0104523cf971d56381c6808f0f238207d47d789fd09fe08342e58a46a3833aac7038d011e1e07d44fe820d0b9617142c9450187a607540e780971f5e3aac7878535020200cc0fa8415106e22d43cd812f09ee140427f8fb71f2e18dc8dfc3d90805458601f80eb013a))) (q (q (ReplayFast.packedGroup 6 0x20ae11f88308fc301d486147a38782438a364c73f21c90ce61ec90b485cb018c0348e5484e3129c2004005800a3e84138806910563dda041c175004d001600282e500da0f6c0418faf08c20ce220fc78b10510ce62a6841e81070b9404187350e3a1ca47c38fb91f6e155486042e5800a0b940378edd0d92019c7d0866d2142020c3d18f87000a3b7436480671f42118419c46c98f460014172806f04e21b24336918a8f4721fc00287a31f5e0b940378edd00ce1f847d0487f800a1e8c7d782e500de09c43f0c66d08c242823d1c00505ca1d7c8d142e59dba3ddc68082e521e91d860389094862f166c1c187a310fd0b96002806504e201c423082e5000a229c3f042e5800a45fc002806504e20b947dc8317047200140ea827108c201c4453809d01ea3aac01480451e1e381c0808f97042e0f440b691390ec21e82680c0831f0e0ce476e8f771f0e020c0328271000a0b948ca46c98d923b74002827100e2118468081d5148e03d47558f0f033e47026cfc66521413406041800504e20b947dc871f1f0d0b9623083db0a960d0a138d17b1f0e0b94138819d1a010b961388edd05ca1f8241ad16d22190b96138819d22f63e1c041872305c920ae002808322f63e1c3af91648fb718fc86247d78bba16423d1c88510311e7e10b80de84e3020c138872f1f5d1d7e037840284e309c4041917b1f0e3ec47dc875f22d51e6e40e87da8ebf00140e880410a3a0be4365916702a641ac8c2802500460ebc2e885ff0c020562209c323073509c6041872f04e10fb60fa80ba84e33e8400280831f5e09c42168f97229e45aa138d1a71f5e09c47bb8eab01063e846cf8edd22d600140ea9171000a453c7cb803b020208e4041864d07a60fb413587d30fb61f5c45a881d11461d7c41f87a30012104c0b680d522fd0fb6002823907da3ed4156917e87db00148a78f9703aa0dd404181010076189432683d3000a0b2c3cf910d106e22d4415875f0f360fb4004812d016e39723cfc0830c4a001435b8fb321320fb441488b30eba1e7c004919101ae20d284cc005092a397607a8e069b3f00147d781d51a03020c1b9833122c9237687f8676906b01ac72e47d1808a11b489f4271a34e020c002806f08063ee41388005234e01bc2018fb9047a3aac0418fa10e223edc8a78f970fa23b7408088dd22891f46002842180de031611e80c486731cd47d74275847a0ce484c4269847a09d41114171a2b619da002c0831b3e09a41448f87000a01748de8fa082df19b48c440059b3e020c13482811eee41d400240c5865a09b2002c0831b3e09a41408f77047a0a247c3800502de3b72002cd9f229a020c7d0864d07a6367c21d80c50a5e105441d88a30f4620d4459877304d20a047bb817100ea39740448005084105c60418fa10c9a0f4c6cf843b018a14bc20a883b11461e8c13482811eee08f43e8800502e22376186826c8fa33e84041864d07a6367c21d80c50a5e107420a4421a27a3c3a062c0831b3e09a41408f77047a0a247c380c502df0cb403c826c818b020c6cf8fa1087619341e9826905023ddc76e80c500ea39740b78faf035a14d420a88351e1e22cc10b8773228e0014044416f81063b740b78eab1b3e09a41448f87018a074c8b48fb705023ddc8e991ae818b3b740418d9f04d20a047bb82891f0e100c7dc80c504e31c747d740c59b3e45346cf808304d20a247c3816f1d56074c7d083d308760a047bb84031f72450c41d88a30f4614f411e866f1a022374524847b0a36013c138826d0bfe0c34202817101fe009c0a885cf018905be7d0842102de1f447dc416f8106367c13482811eee01d472e81a1087614f40b747d18106367c13482811eee08f414491d11f0d10866cf81a1005a020c7d0843b07a609a41408f7705123e1c2018fb92286107641a88b30ee60222201c23d233109a66cf808304d2109c223843b089e3e5c7d08faf07b2100c02a805b00b23ddc76e866d2269100e6cf808304d2111c7cb83d9089e3ebc21d8fa1084e108428d804f080617fc3218fb7083a152c8d744219b3e020c13484471f2e113c7d7843b1f42109c210854d07b24722210cd9f1d5600b40418269089e3ebc21d8fa1084e3b7408081a10fa214bc2a58fb9084205c43d188a30fae44c48aa8f768fa3020c6cf8269089e3ebc21d8fa1088e3e5c21391291f7245f403e8f770fa2452a8bec0831b3e09a421d8fa1084e111c7cb83d9083d44a61ec911b8cd244a242ec8b710b9445683883cc84d309a487ad1cf1f5d42c61e991ca9a0701ec849489780fa424a3bcc51f22351086186831714463dda134c08304d2470c21042698842367c8d391bd010645941348421112e3b7403d91a71b3e0cc48be8d0284d3108444b8edd00f6469c6cf80830eea1de487a88b511063ddc41587d90472193c134830d0e1a3aac016911500f61c3475580830cd2460c85884551f6e3e5c31191b18a0e0fbe1e883ee912f367c44b914d1a05225e21080830ef61de440e8883112e1f6487a8f770c9e452c8988fb9061a19a48588fb70c4619da87ac42120eb08f403e866d04e1340e0478d9e8def08e413444218106108437b854f22c91bde76e8d9f1f421084297914d0ded20c634388308def020c32683d31b3e017487a8414884344548d386f7066210848d39075066217c42f183c31a06) (ReplayFast.packedGroup 6 0x453c894830700123ee48a5821722ae45942198ea91f563ea416d84c3161145967d28fc51d5e12fc16d8b08a2af088c1df826ca1e743cc2ff9188a2973b842198eda801322c40ea912903a206748a583d30866018c7708e0b1ef63abc1898101042e0284019823902da44b40044b0786ae0d84583514d9dc2085c789514b91623e94894914f0e563eaa864ced5042e3c1a839ced7042e3c2255ac49121dd1f5e03184bf1bfe3dcc8a880a101be1e343c79089107217ce87785f3221904168ab9073001e1f5c082800500da065c0c983bf1152414c2ee90c88faf01b408288a920e6011400780051172072c0c98197077e1f5c82941fd9cb610a472c4105a0e60114007806d000a452c8a691570326065c1df9165020a09d419681fd1cb607fe7dc8e6483fb12fc7d28fad0e3e3e12082c215008200fc0228029000a040c6f58e591c7e12448298e450b3a16a40fa820d095e2ad2081c4bf097213047d28cfb19fe38147ca8ea91eea02841e890e504720184414882d0eba1e2c3c281050206436406e81ff03fa0aa41558316a2cb455c0369073001e065c0c983bf000a01148a59164a2cf1d744145165a0a61774618515b883e037a8abc09720e5452e036914aa2a337fc2488f72a29b01b4851507fa0fe44c28a5d0a321c7438c7d2843f1f29451e03080df0f1e1f5437b8f870c9e3e928a2c449087a3e6a839c06d000a41cc851809d227e07247c48e571f0a10c48a1c4bf0bde30c289cc7231ccd44de84483eea26b43d47bb51338c9a4432898c6250ced44ae3328422a2533e2c2198f84a21f39842198e5aa20f3eac3888faca1ff398421f8e58a1eb43f426b50f19cbe11247305073a27e41ca874cf7722ae3e1a839c00520e643a403690a31e2239148608f0d00c612fc61785331e3609d47838f7710721e3c07a8df10142038415686bb1e2d43a603690a3227e22c47888e451e1a3c4c25f8c2f16be14cc13f8f1b04ea3c1a872c49121d5438e21984291f354356246849109263e547d38fc78c7e1002390c7211f8d433e14b861ca19b3c4c2198f0ca1833c442188f0ca0e701b4851913f013a070c860800501ea41cc2f790c89f6f0d1c1838ea91c0a3edc7d550c998624324865c6bb1cc9432672d84c30d763ea2839d0a3000a41cc13a8fb92192432c7328e5b09863ea2865d061185e41ac55b90cb1d5a07d470450cb8a663f1e39a8fc6a19341ac7328c30a0e700142f790c920e630c2864cf751f4a3aa4702827f03ea43165b290611511430600288b1117218e4200848d05cb22c407a86bb21860b947ba8e5b1d5238147d48061014207d401982ad09864302172c2e50862399472f8f791d5a38247de80a103ea00cc88350c181c202ec3c1878ca177030401350b5821a445c0cb90af877e42a62ee9052a13317141d58210a11b46fc3218e66a0e712fc72f87351cc141ae7d187351f4941862e2820c9ccb12fc25e8e64916322c47d184331f753ee633391889f6f07d4751c2db154d22e645c8fa308523e6245cc43d08623e5245bcea303ea37fa389c2ad0e2609aa45aceaf08663aa2459ca13045e280a458c44908623e92455c66d084522a632f84229147016c899488d83d64182134c1ed04d1222e32890ba8d531944354428d83660a32442c06923250e663a1839884e30f64138488383a6459a440c3d922a121f61e9914290f701a489b4879846e432a431c73d21d1080e0f18202849f08dc127420583c60812103c1e3040d08060f1820087d30f441f443eb87a20faa1f8c3d107e1209e1a49072843f079410f421b83ca086a135c23904d5099611c8264882b0f4c20a42678472099a208c3d30821105e1e984168efb209c3be480f904e203a3dfc8270f7d1ed641387b48ec722143b1484f910a218a423c885109d207644288468ecf20743b34793903a1e4a3c4c81d0f111dee40e877a8ecb220c3b2483d910620f2422c8a910891ffe45887fe8fbf22c43ef4813916e204a3cac8b70f291dfe45b877e908722dc421481591722052085c8b90215029e45c80a6900b22e440247c591461f1242bc8ab10ad1f0e45587c28f0722d43c1475d91661d722fec88d0bf921de44585fc8b3722042cd481990f6166a40bc87d0b35205643b859a902721e42cd438390320e0a3ccc81507051e5e40b83828f2b204c1c1410b8f2a042a3bec79902151d8e3cb810a814f1df405340098ec600223aec75d00111d963b280088ecf1d9c0044fb58cb201a425f910c9f6707ac8d54fb18cca44ba7d7c06323893e860e991689f2f15d48954f8780d243c21a1c3db06850c2e1ed830a84b308ec12c44f18e8213c2126c62d04993dde034910e9e1f0f74867474d8e7a1d3210ec5d704393b761ec90d49d5701ec85744a987b212a272ec3d92199381e03c90c89a0301ec85446d38b82423208bc1ef022d0a5e3a086d2847f08fc14b47538e7e1d4a3abc73f0ead1d6639f875884df08f4137448b87ba122a105c1eb041508360f5820c842707ac10942578476095a129c23b04a5095611d825484db08f413643ff87b20ffa202c3d908091a363a1868c8e971cf43a547498e7a1d223a3c73d0e8d108e1ed842285930904164425184760942112c1ed044908ae0f6822a844707b4111474f8e7a1d3a200c3d908010ff61ec83fc84eb01e413a487f8cd2460a418c079232d)) (q (ReplayFast.packedGroup 6 0x1aec7c98fa9055a2bf238ac721000a264c082800903b62adc89489912296433438a84bf0cea3e9238ac79101ea1c523c8c21700be438c05080df0f221f148e388b5033e07d411a4991801200140ed90e3229e264408280f50e2a028458484bf0e463e92584d14b219a085c8b89146956f438c022809d002e264c8a5805f06262adc13f80f51f4a45348668715097e069c05080df0f2244b40b68101116a146c2c581510b8a223255bd14b0626452c86681a7042e28741e38a08945f193c32c8fa493273dd42198f7a93233f142198faa8e2b382c2198e0483b7002400281db0e2a43c472f8b070862396a0edc1db008a263e037809c905f197433e47158012041439087148f271e4c42c4715800a2c24860821700be22c435d80f51f261c5405080df0f1e20e43ea881b08623de47de8659055a105c1358163145d206e7d181a914b245ac507478d8c3e10021e3c3bf04450a361608116825f3c2c2148f0c801303d400440a3858a045a004c19d020a0014004828d03a207545f287210f1a329c6528deb1cb2390c71f8e451cae396c24881f5014639848658ab7184e02fe2e7820c8147019c0fa8101092200dc618864d21ca14e429d8829105a20bc87687850f3a443405d80bf025e04b425b80a3074a140c167859b078e206a3c6c10500120a340e88005033a2f943908ea30f1a38146f884bf042e26444c98b15012e024c387478d800a0414004828d03a206745f287210f1a0f44751805f014200dc248898f097e3aa48b2810101761e043c2875d105a42362fb90ee931f0f4402f8c2f131e26444c9809701261c3c58a821702ce3c343ae8767105220fc2f9478d9d46017c7018ea71e163e5405081010066085c1e984bf01be1e344c790d0a0d7459c8724fb780be380c7cd8f0b1f2a02843268217097e3b668868ecba35a037a751cdef1db63b6476580a1006e124425f806301761e043c290ed105a17ca5f2cbe521fe2c1c0fe4be58e4221d402f8ea3085212fc7018ea71e1602840fa821701be2f943c84ea39f2a38147869165006e1244050821701761e1e3c38be58f8a08d243acedb08523b62146c009020a00140ed828d1bd639647218e5f17ca396c03385351862398400281db10e930c601b864d21ca30a68b6841497cb01c44548be51cc10a361468b07000a00240ed810518523e8c76f8f11097e085c6178b150a7a088c11285e31f7e0efc2f84c29800a0a34583800903b604147518c291e1a085c6188ee18d763e4a618cc3122d62c52751c0051bde3b6c76c84bf092230c461385c1095e3a6e2d485e8906b00dc872864d10690b6e0378fb8851b1c84002800903b60414553805f051a010474d84bf18520b6a74dcf951f4a381486a803721ca3a56416885709b10a3600281050012076c3908aa700be0a347d18f991f76382475683d3097e00dc87280a10202263c8b3428d98523e547d28e051e1a3aa401b90e5211e0a32614c4bf0a6a30ba5f3c5350a6e3eb2553cdef1dc23b6c76c84bf117312443cfc03721ca13442b9c8571059107e189827f16ad0b6e7cc8fbb1c123c443cf8037083e43920edc8b900e222a48a28f99087e3eea004c0450012076c6f5857303a207548a78e3f1c8a395c733830703ea0b6c5538fb3041a173c1ff4573820a076c0048e5f0ae6398443ace5f020a390c5838e5b0a6a001435d8e65185d15ce7218045033a2f9472d80670a6a193420a883b10ea15cc39484f721192f961a1871d1cd1076e004804507b204140028e950c722c1c8df81db03a207548a785831f660c1c5f28ea3097e26445f3809316be1c3c1b08fb71e11076e74a8b071852002474a8005008a2c1c08281db0e4e450c7d18f850e5a3eaa74ac009008a0f6408280050e4241ac0e881d5229e0c1c5f284bf13222f9c0498e950e1e2c5483982171d351c3e11285a70e1d3a5674a8ed705b63b9a7dbc217162d3a8e1838e951dae3b9c7658ea29d373a6c16d8f189d9737bc8b48eca97cb0c1c7028f0d1f0a3aa47d590d51f6e0b6c10685cf17c945ee6f785351c1141ae390906b1853073c2f78c28a2d7177411251659c0a3c340fa8ea8985300140048045185212fc6184c299c0a459486a820d0b9e30a28b4c1f51d291e7e7048edf01421e7a8b2ce051e1a3aa40fa8ab8a0d700143908009008a04140ed872722ca01bc7dc91571f262c54617907320d645a410b8ee70e5a3b7a8b4cf110a6a3b2a8b2c105000a1c840049165097e30bc5af90a50a6a3b8476b827f1da945967d28fa30e6a3e12852cf891f7609fc7bc4f93898612fc7d447278a424162390c07121450b963908f930e3a3e2a004c00500120b945838e5b0862397c0ea914f1cae1c9c7334b0780e222a2172c09305c91c5670284311c110b96004919b05c91c3e1118225071a0e3c2d48117214908ae2f1822a85cb00240228639237e10042e3810505ca07440ea914f0b06221c18386bf0cba12cc1a085a9044a1c545768b071f261c3c7c84715a0e6459410b8f1b0e2a3c628b2c7271dcd0b960228009115218e48df84010b8e12341ec8105000a430417281371612085c2f79165044a16a435f84b2a2cb1afc2598487123a009a584cedf08623b6a004c105000a2c24038806f221e00248664b09800a2c2473090f103aa453c72b872b1ccd2c260828005214622c486681d103aa) (ReplayFast.packedGroup 6 0x1304081821700c2041a082cedb1e1a085c00288b5020703d470240ff9f763c447d18edf042e01c43c680f5116a3822004c0e3000e109c002810501ea002425f806301fe29147bd88351bfd03fe07f8f7908da3dca07fc063097e101c1e9806d01ea109c11c86591f6a20dc41c883f0f1e1e6c42c80ff08da380c0848b0681ff04bc41d90a48013002401fcf7508c23de2004c3e907a20f84082806d084e08e4030875108c23e947028a2f014200dc38a8009007e206c07f827f0206065c7c280410662220c883475180c208e47dd8e091f461e3438a43e98ea211841f447519f4611647cc4105839607247dd87311f11038e0038427000a15845248a2d07c211dc038810501c61e4400280070ac20f8423b807101ea038c21380610f120014003856107c211dc03880f501c6109c38e88b9212e384a071c4c301c6425438e8669162904160038561149228b41f0847700e2109c002810516ae1d443c8c7911ef52d5e26180e3212a109438e8b158cca3f3a3a8c061047203d43978750820b001c2b08a49145a0f8423b81c902092c268a68e0b160f028406f4ab79f6a20e442b84bf09ad2926522872f1ef5291600284bf000e109c87a8fb49487026c0034a3f9e261cd47844a2d8ac2001c4c984771f3601c438e90971f3d264e00384590e5e3e924c8cf770f0b43f426843ed89fe0faa135c03b014212441f641fb9c0a00dc754916509fe02ec84883ea83f30f041cd4109a112018411c82150326065488b80ff061a09ac06990d10212380c01d8dec821307f40198ea6820f02840fe8009105220b408481070f161e1406e90d905560aa40fc81fb062d00261e880610472002245ac0a122b607f241dc06d039203d470480a101be08540c9911701fe20ec756485980da03d470580a101be08540c9911701fe3abc41dc0330ecd20be2e187469037018411c821501b6064c0ca80ff061a1d943ec826a8f3f15847868edb042e206a3c9c63f08091e4607a8f731bfe45443cf478d898642543328fbc8f13382c8a680a10922037c3c984d08ea31d44705471587a202840fe80370e2a20a23c0c4d101761e2442c4751892200dc05083d10ea21c5427b84ff0f023abc05d804103e6439a3a8c3d10142124438a882907d51c563c5875d01be03fc8a447118e663e121f4c46d1f29059e0b390d0878f0f0c0ffc5e320a5041621282e4807f08e4082803f07a23e5201fc0a100c228bc0828f95006e00fa097cfa31ef23824082c061014212fc7da90e910720c343c78195042a037a071c4c3212a19947e1403f83fa20a482b875d0dee03fc18681968013028401b906a800f038c0028009025e001c03781051c8622ac72d809d008a396401f8deb03fe430c73041ff80ce19340fe882921da07fc88640e3800e01bc861800700de22ac0978009020a0014071809d0052011401f8041078e0fa220bcf8b1c0220d47c143e99f4a3e5470281fd09220284416878522ca02ea0fec03721c9038e03788ab013a011401f8aa6800f04140718007160e396c0978009000a432c0fe8e42878f12fc0fec3c7148905ce31783ee81c7001c583812f0012041400280e3097e05cc0fe8ed482e70414004812f000e2c1c0718063000a12fc07a8fb510721e3c0b981fd83fa0f1e617816302c2302c1e38b1483fb001425f8a4482e737bc05080e1055a1aec77240e3800a3b6c7ba8f0d01c6085c0b981a91f46164435d916b1f262c5205fc1630829001e0038e551cc20414721812f0012001405f8e5b1c8a038c13f8e57226a39940fe819f035238fc72f88a71f4244e20feca490a7a14d47348e5f0b22163c2df85ed0ea2293a0edc85709ad069e28d91be817f01c41a18e690e3e395c07a88a7013a37ac71f80451c8a39640cf81f5092227f405f8a42800f0024390812f020a001407a8007097e3b6c7d28f751e1a381410b80e304fe3e140b9819f03523aa47d18041114e3e8486a8fab0c46136442a90890b1e471c27b83e91f2905ce5058a2d044609741df8a3e81c7076c1e38416800f002407a8721025e0414002871100be1c540038f7b219237fc32680a11db1001e0028105001204bc390871116be03d438a8a4500be3ed441b8839107642243c7912d034e07f406f80e30006001c050825d02e637c4705917b033e37b44538fa10b1e471c70884f71f6e188c1f741fd825e058461741a780be07f406f80a11be2069c700471580be3c3470282170142291406f819f0f163aa4429804121aa1342388c0f50e4204bc08280051db63b546f780631f6a028441c878f10ae03841568ee509a6124c35b8ee289ab134c33b848d0f19105e50f8b6302c22b9a0fed14d20e609fc86441db943e2d8c0b18b56825f0024002812f03b6395403788ab0e2a07f20edc105025e390c0ed800500ca1c445838e5b03fa196431c87c5091a20bc4438e690cb614f4732841721fa1352388d10f1cc243fc1a1914f1cd21c44733412f825e1e4443ac06f21851e46097806f1156002400290e30e2b011404e46ab870a0d12097c0090e2a1c840ed8105000a16442c7916b0b7e1e4425f86ab000a03d435f85ed0b52176c25987c5025e085c59647c5808a18e420046ab897e21d476a80450c72221c32c84010cb6123477284d5055a214c44f86aa8f2300240ed87150b2204148b58721000a3b6c7ba8f0d042e)))) (q (q (ReplayFast.packedGroup 6 0x41140d88fed006601bc0d9902d087e430c82541b38366411c019842703623fb4037804523360274825843321e640f42bc88aa836700cc2138710806706c47f682db209a03c47498033207a3ebc262883910ae03ec26b904480bf191c12a40338e2603ec02f8ec71ed607d40788e93208a06c47f682db209a130c01980a1016a01bc3c0848d092240b4022845907fe22ac7d98f97157106c602f8ec701e23a4c20f81b1208e03ec07a90451ed638ec0d981f5156e40f438a84171e0a09ac10b87868e2b03c4749841f01f641147b580f51c7606c4823805f1d8e06cc0fa8ab7207a105c862871503920d9c807471593fa4184525426b80be3b1c07a8e3b006603c474980a11ed607d407d9045083e09ac05d902d091a011419c87c507fe3f2c8258fb304f62a220d8c41f01e23a4c0d8846d08c211cc23a902d207a41148258fb5106e42240fe871381ea38ea386c24f1f9506c620f805f1d8e03ec07a90451ed638ec0d8900f03aa1c348258713033e3c1489f87d1008640b41948fcb092209ec5ae47139d8e3dac71d81f5143e27f413d820b1f960eac2f9c04304a106c67b5805f1d8e06c407d904501ea107c0788e930e1a412c13f8937143e24cc049809703961c3c8cf8f04883f107c21385f3208e1c4622484312096228481e45f38be6412c386cf6b0e1a0f2c807470d81e23a4c07a8e3b014201840ea86bb06e6413418684c30ca61c4a2f9c427086610fc81e902d00e201148a7809d209e0754395900e80bf010402f904703a217cc81e807108c202722f9c05f208e01040788e9300c603ec07a90451ed638ec25f870d0e223fb416d85f31f5e4132388c05f208e03ec822870d01e23a4c25f80f51c763dac03180410be63ed2386c4330852412c343c553205917ce0508837107242243c780df042e3c1489f87d108ea40b40fe904a89a342cc1a6824e83f71c8c827405f81e23a4c020805f1e0a070c268903d01f6411421884bf0be63fb416d81fb209917ce25f843122691346036856101f603d471d809d082f41140788e93084e1164231902d209607f42488417105a3fb442b82db09a2130c826405f9ed6017c20fc0fb2089017e20f904b01e23a4c10b80f51c76028402f903d0a7b01c48b0405f80be10c425f85351d96104220fc0f11d26085c02f8561089203d471d80a1083e40f425f864d1db1107e2668071083e05be0b78fec883f01c420f8459082d107e12d815b114e107c80744d58f3a1f32260c72f208d12e6398900e883f0d0420f44b58e56413a258c13f0756173c8284417a08e105c816904501ea38ec19484910bde2db220bc27b04fe3f2c80790d7081f1ca482743ed884e1154898902c87d3193c1408266865312c42d084b4835300ec1f640e38c9a10cc886883921da215c44784d4807f41fc0fe400980ce42c2003c03f001200140718e5b14860ca472180071cbe14d416d8e6514ae06a47224007800e002401f84751cc20fa472b875f0e2e39a21f4c03f000e11d43988e60865300fc00380050012038c72d83291cbe11d473082751cd201bc38f80c51cad0ca621382751cd214cc32a82db1cca43d420742e58f6a0812055c6870155042601b849102110b1e3f487968213134c42a8853211243b42f94107857e0c02081c2c709e100fe0048007000a040c084875f020e3c6c01f84750e323c4201fc4bf00c6109c3af8f1b0caa443441b90891e2600fc788846d1e1607f407a8df0820f002403790c30212041c003846d00121d7c0028103097e01bc2138fb901ea0b947cf8fcf1c263ebc248878485cb12fc20380c522ae0ca45534107801204243af82e5020e3eea194c2170a7a2c9a172c00900de04247dc80050ebe040c25f8007084e0b940fd8fce85cb040c0318005097e0f4c00384270e3a45dc2998839107e26e43c7809b01ea21645844109801221d4003800900de040c172846d000a018c25f83d3084e3ee41948f9b1f863ebc41b8839107e42243c78108865301bc1348063097e03d4326910d106e422420b871f1f3e07f470942e585ca3e247dd871f04d23efa172c2e504d319ac8c441fba1ea3eba084c427013603d45848e0b10b200dc248908c820b148420241038012001c0818105021207ec3af87171f5907ee3988f84825f1a2c055c0ab047d0426004800708c21cc47c4875f020f1c5c7df41038012040c0718fa514861c443308f0d00de20c43af8edb04d2085c0d48be7142104160828fa508ea3e8a082c46108c63eea01fc03f1e25040e003866f0ac2038c4c9847681c700240379092807f28fc38e875f1e3500260048007084e001401f8e5f08ea11b47308e5901ea37ac0fe84911d2900fe0048e55000e001401f8e5b084e03d46f5872f1cc211bc72c84912196264201fc00708c601c4730871d212e39a2004c005000e0024231803f1eea12fc2378f73084e3c1c521809501ea45446ff80a1006e1e043eb88b7042a445c864403f800e109c0028ab7000e0024237846308ea109c0028fa31f2a1ccc7c28a43012a03d470280a1092207ec01f8ee10f3d00fe0028f951c0a124488b90b50e1a0ca4829859d0b52178c2578c4e8013001c00280e3001200fc25f8063148a3dec7bc90c908da3dcc45a80f51bfd03fe24790ea807f00240718007000a0fa401f806101fe11847d28cfb19fe3c3476d81050972) (q (ReplayFast.packedGroup 6 0x103e2a485470b69038e001904b02de00cc6f380e3084e113421d844f088e411481e9047205a012c253840f06720ffc30f85ff0c863f2c27b851b1a02413c0178ec71e0a0b740d0810101df135412740e38066379c0718057126d038e0718003209612d47e5862701de4134325816f0066379c444808c81c7000c82584b51f96189c826864b02de038c444889281c7038c81e80331bce016402d8f051fda3dac0dd90470a9a340a449c0ef02de00cc0458de6896b03bc0b780331bce03b47498057011603b425a8e92907300cc45c8de6896b00cc6f380570092000c825904d0ee6415c25a8fed03b70ab41f440efa09a000c82580e3207a00cc6f38031205a00bc7e58647081e41140168ec70052192c0b780ef209e188c0ed8677098622547499141015201dc0478f6b2172069445a440f88a627f20edc003209600a40198de7005e3f2c018902d005a3b1c077904f0c464134325816f0cee076c44940ef8c8e0bfc12b40e3a09a000c825864b02de00cc6f3840700ba03bc88690fb107200a40178031005a215c7e5902d1d8e103c323904502e2134c0718623091a11fc827851d080903be26284bd1d2603bc82244b58006412c6af8d5b04aa0ba432284b5201d28b639490468a43146c76e440f8006412c0198de7005e00c40168fcb205a3b1c32384a713fa10142328521081d05c632584bd02e1288631c846713f92846027872693fb012c13846878066379c22584410d0e411a45ac10d1e09220e31d881b85ea095a3cfc07d216d1e2616c87888e3f18cc877445d8cbe22d20efc65300561e7a001c0031c7605bc82680331bce1b0c822871f208e112c4fe80030d8605bc0ef88a508b91c7e441871e8f1318c4127471f82de000c0ef86c308ba411431c8e3b0066379c0158789116e40f222ed0451c7600cc6f3902d0652110438f41df83be3f2c22e84270066379c0018e3b0056206c0b7904d01161dd4844879d142240b23cec63315691176822888308ba40f482686510066379c0018e3b005605bc87d84c50f39284622b89fda07a26e6328878180561e020efc63b04aa002c0ef90c31fd9077e31d8255009a3b1c028902d04a600cc6f380031c7600ac40d816f03be403c44182f7209e18bc28383ef107720cc3bd808a83bf41343298ec7205a000c71d881b02de00cc6f38347036a26e43b990570626099c78282ad1d2620ec079904506521e44248903d1442458c0ef483b8066379c220842f1076411481e90470cbe34024dcc0331bce00ac043481b8066379c02d80571fda1f8474944d589aa04c2001c0f900051e3632982668e67411c070c1bb1ed5000e822878d201e000c7f680e110361ccc823481b8066379c3f08e9300ae19840b7904d0faa40b4018808b0ee643b47d7881b20791f5631c878f88d619f2070c0331bce110421a902d114a40f2001d00f02de41340198de700b6194c0768e9309860ab413387d50fb21e3c8a080e1000624cc0438441089606d481690470aa63b1a4c9c5c321151e368228883132627f43c689b91fd927f60198de7005200bc12a8fca9327220c0b7904d0066379c2ff863b1f9600bc3c4903d13fa264c7f649fd80fa46224dcc16f209a00cc6f38993926624de0768e929267194c02d879f855a022c88282668f1305bc82680331bce1e163288781897a43ea0b7d04d0066379c3c2802902de412c441879f1c76012c0248047205a3f2c7638279050618cc7f6900f0cc21f844188e931e0a015c3c480890f021dd481e908907de105c2839047209e117c89d479f82de412c014800b0066379c8618fed04f23f2c028804d205a3b1c3cf903d0d8641143c888b9835e3daa45ac45d06151e7e45a80331bce016c3cf8088916f197c22f867c916b00cc6f381a1036e3c148b190468f3f1dd484490ad2156411422f84910352411a0b7c00b0066379c1408289050e3fb48078fcb00a20134024902d1d8e38ec223816f207a1e7c0628f048f3f00cc6f381a10f3d1f368d8904e8f0b41340198de70f0a38ec3e6888320960a0421d8fed20ea40f2441c0331bce220c361903d086a411241dc0331bce112c41d48838066379c45286c3205a110482248598066379c21a883b8d8641123e6c0331bce1f3441d904b09fe3f2c13c82831fda403c41887871e09215603c90c2907700cc6f387cd05020a241438fed201e3f2c41a80791e0a068476382f504a120d68c485ff04a91f360198de70f9a40f441a904b050241d47f648358066379c27f8fcb04f23fb440dc07d21851f5e22b840082df00cc6f3828102dd1f360198de70f3f1e44822879b0f3b03cc749479b80561e023c8c65100ba00ac25e841d22191e0602b87808f0b00cc6f387851f9609e47f6828720960a0c807802f0f1b20c478287e10cc241348c4807d207a1e2474980331bce015c07c9045086a1e023c4c0331bce1e1e0d28f6a8f0b00cc6f38789201e1e147f682810f0d1e260198de705121e1e27f904a8f0b357c6ad82e98ea2095489185ff0c020ba48c4801504de08fc193839a8f0310747d7475185de094238fc49116b905c60b8910c8e3b00ec16b824e8627019418986f68e33191412b47158b3a1562389c179022d1c4603681c9013913fe31d8254881f103c823441f8b4e17a220bc4ff07dd09ae89e8f6a8367129c82241b18a6a10c420a403381f6) (ReplayFast.packedGroup 6 0x76c7f684c10dee0c34343904b0c4a0dc40d9816f0066379c749805701c240b4018808b0eea42cc13582cb05ea1c32343c1db1fda00cc6f38e9300ae05bc070902d0062022c3b9905709821bdc18681b30eea42cc13589371f960dc4319851f8596093a260c1db1fda193c26042ab86a628720d9d00f07963daa0d3c0e1205a09ac3198a2f1f9505be00180331bce038481684472096110452440e184d6076c7f680331bce3a4c02b8d591aba013c0b78e3b093a038482385530a36412c0d38fcb005e0aa40458427089a06cc76e42a98c4e00bc32780570eea1dcc859905710f2093c1f486f705720e9415482ab0a2b14043f182a4834f076c7f6826b009e127407090470a3605bc71d8e930c8e19fc0d391bf091a129c81e84270fad127613581db1fda00cc6f3827904fa0a047e5900f1106412a070c16f1c7609ac24e904b1442411434380e0893b00cc6f3844f01c312740198de701c2023a24ec5150ee643b40b78e3b04d6013c0ed8fed1d26288482286871f6a40f422b87270e4a413a0b7c26b009e1274825851f0e4e413c516849d209609ac027851f0e4e413c31181db1fda00cc6f382811d26028401580570006146c8df83ff0c8e12347e587890eea022c226816e8f1300cc6f3802b0f0642cc05d8789049e07cc80782cb03a6054a28fc1db1fda00cc6f3849d20960a0474984270a2e1dcc876851f208e119422a90451f6a40f228fc49d0a2b1cbc825449d9d2600cc6f3802b04d6013c0ed8fed0aa6411c28a903d0cb210e424e8467208a12fc87d827909fe3f2a24ec26b0c72000c05a804f237e100428f8a890c7209ac0278401091a154c82380331bce145481e84391d26076c7f6849d0faf411425f89908a2b18e413585530006196c0278457237e14543eb85a9215644bc03d85588faf09ac31c804f08ae46fc28f87d7000602d4544c6b90965295e0168445082d28fe024825484d709ac260ca45209509ae25c8ec7148a412c2608a452096076c7f6864f0066379c140802d1d26015c135808b22822254898902d0cee187c31386231f9628fc82748938c8e224a135c0331bce00b402b8003084e113421d9045207a1994680912f1e0a14bc08081a1010e1dcc8c7826a94931ae48224a458d76000a521c7c9049d24de02688828d9b1b3416448b5a11200cc6f3802b04a61f3630f86470c8a1f34816478190d214fa345c04b07fd069e22a81a68cff191c02884048bf7193421d802f0c4e12d22a4c23f0735076e00186670066379c6af8d5b03b64624137801500161aec8258289050e403c7e58323864e0c8c3a8840f8736059e345823e81bf443420880df0bf6059a0edc00303b60ba635d904a83b7000c3338e930066379c0ed82e9084e10ec33f903c85d300cc6f380570a2e38ec1748fcb005e022a174c0030cce00cc6f38d5f1ab601248c4825505d201e4323900f1e0a40b40d583ed806202320edc0030cce00cc6f38e9300ae1dcc876918900fa40f421d864d221a12fc0b7c6bd2089038e30886010dd9000e1f681db1e0a103c0718e3b209a000c825864b02de00cc6f388952282145c74980730a9200cc6f3816f01c638ec207889522821cca1f6d04d02de103c001904b07da3f2c313864b0ced1cce015808a8a2f00ac02b808a87db1ccc82385172282225420780e31c764134001904b0c9605bc0198de7226219dc45a902d0c3e188c8228051209e1e0428c903d07da46fa399c9370a2f076c782840f01c638ec82680032096192c0b780331bce145c02a854980b601747f6808f207a1524822803f205a1ccc2a684551155152633680331bce34043994517881e00cc6f380e31c7600ac0b7808a83b7103c0198de701c638ec015816f00b2152428b8fcb0066379c02c840f01c638ec82680032096192c0b787752282422444a81db208a1e042a381fd207a187c311902d209e0144521900f0e6a411c1f68519237d290e28b8fcb0006412c3ba908901c638ec0ed904503fa40b402880331bce41340b7840f00b2151c311904f0c3e22e20edc5171f96076c49b9046947f014445c4937947e24dc8164a3f8eea422420780331bce038c71d802b0006412c312841709fa3b1c8278a2f809a0bfc38c49378006412c32380510e6a1ca4807904f11730bdc12b48b5881e4134001904b0c9605bc33b91310c3e188c816904f08ca1464449c051237d076e3b990ed20ae00cc6f38059081e038c71d816f209a03cc7498faf03be40f47f681db08b6426a2a4c7870119151e015864b0969145e001904b0c4e00cc6f38059081e038c71d802b209a192c0b784b59112022a207c0032096145c782840f1f96189c25a440f8066379c28b8f0500b2038c71d84270006412c2269045087640f42279047088e40b4015816f1abe356c323833900a2127425191bf081e146c76381a1010e428c3b9905703b5145e001904b0066379c2269045087640f42278eab208d12d60718e3b0066379c015816f00b212d43c3808689ab1274251840e896b00cc6f380032096111c816844f208e10ec81e844d208a109c0718e3b005605bc6af8d5b0eea1dcc8599057049e076c25a84d5081e127485085ff0c12442a26ac4a30a2e0ff476e86431d8e0b7482741db8006412c82680331bce01f403b81da896b00cc6f38003209610ec81e84272145076e7f681db1d25))) (q (q (ReplayFast.packedGroup 6 0x7bc0f882550476181401348638b920eb44314e9585ee094a102c0b90409148e31f863d0a45208e40488228e871d0c749c6890b693a3683e80471ab139a60c4818d004d15de27785770a4939661ec83dd0959390e34c86970c3938fe36f86e30c39063e1df85e1031e089a71dc60b0bfe1bb2619d07d0ba20ebc8288047080a444c34c874e97d30efc0be8222963317840bf8224898f131c584c76b10d929362f0817f044d21661df818b04451f3680e8dd5085e40c2153c2a7163208c45268b19054e1f3442c85c51ab238242748b0896cb13ac2b3850c90b308c452542a7963230cc42c8e3b1c7e0a9c83e8def0dd50a9e5c88e3f17d21b541d080b5187617441d78d5902322d941228c2f054e20026acc5d11ab138fe1d5813f20a2174461d4e3b90b2384461d4e1387422d7a708c5d11c130ebc3a54df19b463f041408f7c96bb17445ae4d858ba236126f7c1411f65302e1d58c0a98672c641178c329bcf1a6c2564d8189d62052681c5c50bd930ce58c8de70b8a13a467f8deb03ca0f2c6f68b9517d630e41d085d51a060ebc6ac8d81041e04646168c370b721b6c27585650a1a216c432876f05c60dfc40a8483186537b627485c510e5379e6f38aba9bd717148314de7957a36a62748d5c9b0b04fc6ac4d81957a357e065907c9abb170c4394d59875e4142681c5c509d221cc61f4d018196083267fc5d90afa17a2153c7e9054e422a67dc66b04dd0a9e34782a6994f01d41364ca5852609741584c3189be17ba617c3a5048a0d841734c0b827e082a2fac64104a9132615a85f50991282e06d8a0a97cf2f9c15a485180f209b23ccc64104a51e5e1dd81e50f321e5c40487f510a12f9e3d987f697cb13742e0887296db1fbc15a4b638c8a19043a74b5f85260a925aec3af21152c9e1d7820e96332c5c59385c316312d5e27585650a852c9e27485ed0bb62c6a58ac5d90bd92c262f685ef0bb214742c74b078bb62b9e27485ec956f1bd418e4ab58eca21da553c4df0b8217a2544c5a9096529ce2578a498c7e46fa522c2e3145b1dbc4324a1d8232056c0ec4a0b877617540b586f5043e0c744fec8090f75199e333826e89e713cc08b499190ca1dbc17348b58f6a2192441c4e90bdd21661178ab890a30c6410b82ae9073097418d4811823241423fcc14706091f5e3fa880a8f9b29cc119822f14151f262ee905a8f4f19a489747898242080a3c3c14d20a1158e1f18563204d1c9e0b1831c8e3b0e942dc80b90e1b04a410346a78b0616fc2f546878cc209ba2fac7f910a114ee33488108a733a347ae82171e0114163d687a689fb148c0278fc689f7013412844c182b61bc419f44bb8c76094a25cc5c5042112de03d90a280cb12dc032806900ce3602032c4b71b5201946c244b780b2016c02e8eea893b016c21c8659011a43dc20a43e98c760ba60218254853b06d438e82958f92023a135c07320a9071632c826682df22b439b41318a3a429a070c0730d4e066a019c627005e1dd43b990b320ae21e412783e9074a0a4c327805b07d209ac37b400382de038406880030d3e00cc6f38d591aba069c7f6805b02623f2c01781c501161dd43b990b320ae03b471d8a452096193c313887907d21bdc127829d053209ae15c83b903b507ee1e185e30ead076e3ca87f10569071607080030066379c21381b3207a10ec42c904a836701dc6cf4131800600cc6f381310366109c6cf903d087610d4524904a8367000c0d982e882e7141c0b941b38066379c00180e1034e3fb402d816f036612e40e28ec7009a28bc17a904f04ae188c323902d006202343ba87292112411c1f781d30db6286a0e2c4b90366000c07081a71fda00cc6f3805b02de00b40468775038a0bdc0fd41c58066379c01690890f9a095c02488b51c7506ce0d988391d8d06ce51781fa826300cc6f380e100e63c143c380e100e601dc81e80331bce2914825843b0366000c0d38fed0cb23c1402d816f038a411413582f51d8e00b4046877320ae099c0808f87077200cc6f3843b02de016c17a8ec7005a02343b990ed1eee12ec3ba8cbb05ee413c165813109f6076a135c1c50066379c0708077207a2914825843b0016000c0d38fed00b605bc12b861f0c8e1914816847b209e00c45a5808d0eea1b6c89b41db8066379c21d865907a6016c11c816f01c20344001869f1ab2357416582f505ee3b1c827802d011a1dd43b98cbb21a2415c876813104ce3ddc2828295096e0ad43fc859a838b00cc6f380e100ee40f4522904b0876000c0d38fed0cb20f4c0398f0500b605bc068869f1ab2357426681c50fb23e1c04787750ee643b47bb8009082a411c29d853902d205ac0ed902d08ca039c57341dba112016c11c80310c4a43441f790ef090a16e4264876b102d07160b780331bce450441e808d001200c40159047205a38ec323846513f906ce00180e1034e3fb432c8f050066379c02d85f5201d05be0708003034e05bc7f641a780ea3ee20b7c0030066379c14082e881c300cc6f381db1fda09ac0708279093a01347e540e18066379c070902d006209ac0ed8fed1d26015c0018d591aba05bc0458775211242cc0d984c1033a074c0e290471ed63c1427e8217209e069c8778a2f1f963a5c17487770f860aa405c8234898306cc0b780331bce3a4c02b80e1205a00c4045877320ae) (ReplayFast.packedGroup 6 0x15c2ac808b0a8e1dd43bb908921661f0c06783ef049e011c1d28cc505a20494094811f21a202946728515043208d22acc1b11a0e09e414382831a2635442ac8d228a8f18cc01e8415a2063a5a1ccc09101da327a0d8c091193e13340d842658de605ca0d8c0490b6607ac2d281f1019e017c2564165851206ac047409184ca32dc0488165065a344a048c0910cca322c26685b30b4a02d4259842708820ce469941658cca322c02d825b0122099465b81b104fa187c6918937198a0e6403b80731a7a33340d0879102c90e660488937198a18ec3328c8b005607bc0f890b91a6633940d780890eea42240b98e951aad06c6048823b0cca322c1328cb7099a16cc2d280b5096607bc0f581f1036242e4699849112722a2c013804d0f1633920d8c02b00b6022c3b990ed20ae1dd411c85b30b4a02d425981eb03da01dc0398d3d199a0f4c32c8f87082a05ac0b48ae914e202dc86840918cca322c015826518ea078468380911aa2113414386270362344c02d85470066022a0d8c265065a32da048c265196e02443f08d128123341c4198d330122199464582790361024631c83d90cca322c26685b30b4a02d425985ad072e16c4213843508961d742008e5d1a7a353c1cc800b0022197c0488519219d06c63328c8b00b600ac1328cb703da022c3b9905721da3b1c0f6845708d634f46a786591f0e06c420a830d199a14bc07048338cca322c0158265196e11043ce88330fc21dec689805b134709e4045466584ca03c465b44638ca610fc13d803e84cb07bc0f8826519162afc68989a3098612fc6aa8d3d07b6199403890a108c6354404c80270476341c63b827b1e1a33924d1c265191613342d985a5016a12cc4d180711a7a309c69980711a7a07b404a8ce5054e1f142198d50984f12442148095184d268e1328c8b099a16cc2d280b5096607bc0f581f118f634cc24889a1134531ee0f58f0b11ee268405c894e957f099464584cd0b66169405a84b303de07ac0f8823d00de3c2c69982db0922355426189a393462afc0138ce500821e2e0fa8cc481bf015c7dc907500f234f466683d3097e06ac04487750ee643b43c580de8ab320c433085ad0b6201f420190a1212a117c2ac475d889a17e635d8d5084cb020406880b5099a03f20b2c6bb1aa9037611c878b20ae099c13280dd0bf205943ae4c798b0e15f48974c77812e026c5e6ced9214128060f581ed141e29dc1188a00941f08cc1178a0e950707b46728d3d199a085c25f8b288c3f344c1408d508b2307b463d8c8919060a9a2b9c57321dd0cb60f881ed0b2108b60f881ed045a0cb42c8c07501d10cb62d285ad0d8208b42f686bf0d6e03c42c8832d191e339c6718cd119c2113402d82810a8e34e430f8623199e3a54674432d979a0cb45414bcd8b6607ac2d28bcd193a344454182791a0a190412a8051009a12bc6988cc3092207d45604bcd95060a041438cf30c823a543918d148b2316942d685ed03d616c46448c7b18fe31dc2c88a8304f631f43208e9504aa3c1464680511d5631e4283852b03ea2b3a541c1eb03da2a06547822f15d916466448c8503e207b46438449054e11fc03b80e8865b350c1408d0e845b1b0435b85ad0b4a1afc07e832d1a8617b46598d4719c208b4687823d00de41d478591891a6e34b4306842d143108b66708c9b055a2f2c2628d3707b601c450c8a83084e0014850827b1db208b4540432d81fa1adc1c885ad0eb21afc2d285ed065a2f342c88427193232e40388cb119462f2c65a84331a7e0ab46864cb59a220ab46a94cb1996a10cc6584cb9808a3c2c76c90a1137e32b665c8ca3898612fc69f4c999932328c65684c3055a2f2a656ccb5087e32b2651cd53087e34d264ccd11087e342a2c8c59107b601c450c4bcd9946339c66884c3055a2f3250cc1ef03e207b4153809901362864013459183da164464c82a7012a026c50c8f0a9933328c6478cdd19ce334405084bd0ca2018c8db4a1983d61d7a2c8c1ef03d607c40f68c99054e025404c809b0b22009c3afc9010466237a2c8ca190466238a196c5a50b5a17b42d881ed047a01bc3af9075231209b47858ed9065a026404b855f0b2234a41538c99991e328c66e8ce71d46336425e8c989a73113431382870a8d32e62d985ad0b4a16c46598cb9097a32c24dcc4351371221621c88849a5f06b429a849c9a5334a46a6842d088634e2694cd291a6210dc6974d4d9a9a34ea751cead19b135362158d4c968b10cc21f8d289507010c7514a1983d62412116c5b303d616940f68045012e12bc5718a83168a286405c822d191d3c360f581ed121e231c11688ee9e1707bc0f883d9008a009a660c4291a6132660318108950307ac0208cc103ea2a02648c1ef03e2324485c8c9887d74224868811d07d53c160f781eb009a0bd40e9814e9dd711947754c99805600c464c4c91805e00ac6484c839906111c2268d2c9907321421f8c829e0311942528eeb8a320ff22fdc05d0bf53b9602e84149dc718fc771487d883a21f2771c4a508013b7e02e82831dbd3b8613e8edf837a023276dc22f12393b660f781f122b13b56304869c852b0a541264ecb83da3b1e1538ce49d5f116c6cf4ead99ba10b46714eab9d5601440228c7c9d57320c0218cf88caf195c0454ea98a5e0c3402c81a122f13a9e2a5833e9d47)) (q (ReplayFast.packedGroup 6 0x280634f875b8bc60f0c3ad48dd8dfa187245cc7bf0b3522ae0ad8ab68f0f0eac3c348a182d6222e2ea821a90670eac828410988520422190c42d06411e7602d8ee08f2310e476f478980c646ca0b8c43302e100fe21f803e83bf01840ef42dd8c620b720f0c05d03c11dfe1d387888efb10d43c845fb850e17ea3b1c0350f39105e01d841683cf079c3be41e983ce1d8a085c1e70215029e0f480a68e3f07a43bf4205875208120e2c03d0e3d01a603481c4902f191474a47c5888a46720b9c03b02e51e1e2e587868bf30f6c88d45b38c8217e2176c2ed0b650416321810480bf014402f446f88de1f123e1c07d115509660288258840b16f4102478f8b7a445410245eb8bba160c2f5478b875a051c37283048ebb176c1e087568de7032c6f746cda1ba086a332c3ab041d19562ea81610435166e24185b90b3519460be83bf0675187e2e7821084570f0c11545f98092095a190c0310c4a1934190808d0eea1dcc84490ed07de159477243218c9a00c4312856f0ad630a41f7431f86420ddc18f437d86fe0df440b44c78ba613ac26385408b67043c3664105809e04122d6c46f1141169601e863307dd0b7616e824e8a8f18fc780439991ba099a1cbc06911150cb601e86331d2d0b462338ee2853b16b41c8875884e318cc14e4219897e43ea0f8c62521dd02962298ee2813301242fa4091812202640f886bf04320cb4052421984e2322463f827f1901029636080a50bea012404c80fc814b07c404c80a51902086435f8c88814b07c405286bf0a8d029604c86bf014907c6360809903d607c41cc800b0bea1afc11682d1072e033c255807d08f50e661cc85f5009208b21ccc6bf0731164607480fc87331b0404c82d1231241d476c809905a20cb407e8397009611ea1cbc0990fb60e5a168c39905a232221cbc5910b4a07b41538397050e111c67c439783da0a9c1cc8d3122aa10bc69d828719f909c613883968b4b333c1438ce28a8f34841438cf4814b0a2405243998732344413c8d0487330a041438cf2872f34841408d0885a331fc13d8c7c84e30a2413e8d1084330a141448c7c814b32241418d04813307b416881af043202641538399047a01bc78586bf014a19b413840a5835e02941cc806f01320b440f682a70d7e151c11e8f0b043246341cb827181f609c41428b45000909c61388d42872f01bc1c883970ca2424a2a3c23d00de3c2c84d8d28873308640d780a50731026610c81af014a02641ccc3990d7e151a04cc09900de109c10c81af05a216cc2d685a501f619522d9c2db065a01bc21385f908e611d42c3857b1402001c65682851a85086616880a503da16cc16d8d250d7e187c15380991a3603ec68e84bd0136280204cc3db0132086230fcd2100de08f47858d1907220e5c30f84431446424c68f86518a9a3a9a2d9c0a50b6603c465445b3814a06bc1cc8d210ca201b468485b303d6169407d80f51a3a325435d8d25055a130c4b08b7d153a3c2c05c84af1789194605281af073234841688cc7042e03ec35d86508cab17a42fc46519a3a34240f68d25055a130c57e461f9a42346c2168d188bf307ac50c85590b6308bc482455983da2482168c6bf05a1151e68282771a210e661cc828504fe33ca1ccccf504f63422168c0a519aa338c14281af199d09c66608d3a835f010c2fa40a581ea08b2048c0a50122139c6a240dda2024732069c645117102960488d4501a63b2c0528cb700ee01ac06e40ef8c620b7407740a59d96034c0488d45014a3334036807b01bb322c69e843b0d863542052c0a51a66034c00580911a8a03740d78c8b005e00ac6838c9f0c8e09c206ec0911a8a037407d8c8a81bb0b440488d4501ba1b0c30f40dd85a2344c06980550122351407c8ce5193e069405080870ee6037415686bd1aa90b4676580a51a66034c03e806f1a7a322c21d84391aa2353c31c86610f1d02960f68ec7035e322c22380a51aa106be04880fb1a89034e0698c9f014a35440488d4503de07c40f680fb01e6322c6728cb719220a9c05080570876111c2278d3d1a66353c85c8d070c4e0a1c5e6804f198a06bc0fa80870eea1e0c85980bb049e123416e8d570553190c77541e1885e443206fc5190dd9034e04880f91a89029604886c31a8902460488c9f01ea034c64580a501be11342258d511a9e06c632f87d481bf02941ec8091193e012c06982191a26322c2ac8399196e015c0d88d07005e31d40f0808b12660aa42fc8d5481a70e6465b8c8b00ae06c4683802f014a34f425f843501a6348c06f90fb221a09e4143883f1a2635443bd86611c0e18e43c78089199a06b46a740df8cb2195468991d31ab5034e6458d3d086a0e6465b84bf0362341c01781ed050643ec32886591aaa344c5758b4701a6037a10cc1ef03e208f403e8026814b024464f80f50362341c64580a5050e354416882191a4502961cc8cb71a66029469e8429097e06c4683803d099a16942d984ad0122327c0f581f121f6194432c80cf1aaa344c0058fb885a334cc0528d3d085206c46838633099a16942d984ad0122327c0f581f105060a746628047019d08661cc8cb7014a34f425f85ad099a06c468385a50bda2dbc54182791062344a052c1b11a0e34cc319803d07a213342d285b3095a0e6465b82370122327c63a81e103d607c407a8c8b0882) (ReplayFast.packedGroup 6 0x19523fcc2bf06d61fe27bdc4090a7d3de6122800499ab197c897480999aa2022672c3af19c9342e2ea8d0a864301741904791805e1e42786c2311e1936b61dd8dac8bd716fc2f542dd80720b727b9c02f000900ce140803287d70f441f54ab78a9a2ada5dfc3b507662efa7b5cecb1d2a3c866e2843f1bb93c4600a800b019d0b0609a82c09e1b0edc32a4ab780f6108a255c4ab156d36ce6d8842d1b653c2e7f9842f1ff53c167658ed59b8a3b546ee4f01871a0e141814eeb892a37da771c5d10e9d3b862c2847e9dbf111c80d4ed999164142765cecb204a10bc81c4ed5885a3732765c43b088e404a160c4f505813b1e19c83fd1dba190c183455d8c7a157434e4c7798ee182c3734eb78c6e18ec1814ead9d5a0ffa3c7c3a90f1d3ac61d68e3f0e9d3ab61d581490096082a256c5cd09591c4e6c88f571e9217ec00240c98192009a160c2c10e253aae2ff8ed49d4f0e541c48c349d4b0e342784ce799ce3c22751cf251ec209ec78a4e978a461a7243fc75b078621fc1134c9b9936400a63ec04718f93a56817903f0876374a726c63f07f92ade31f8ab69b430e341c2830895cb0d9c1a98ae483f31cfc15f81f899fb368473d8e4d04f60a1c67e4e7b9b420a2413f8cfc9c9b36741408f709b4336847268277050633f2726cfd304f236da6d0cf8b1ef609f46d04e47858204d408b4cd98c1617fc3734c8d84760904646461f8196187a646c6190c0e336218dc3b3063520e61dc88388c8b19146464a9d802a2a72720c6170c1a1c2a703d1a1114136b62ea816b043d369e30b86050dd9366e71081f51d6d36363f282a29b17448c1944d358b92437c3a54c7f8db634d2161cc7f0585350e6a18c049a3f044c1cd4c7f9a3e31fa207c01d058a103a19ac3c303d61cfc1d7907719c9044e19a81129a77177c3ac4761a0da1d842da4cd599aa0a2469d48099cae39ec1438cd485933ac475b827b1d49044e08982c88acf2fec51d856717fd0b2636882c885af0ae41d381e305260ee415a81db0fe21fcc2cc87ad0fca202410382a105ae0c724fec3bb13f91c361d385bb0e190dee0f181e514f503362e7813d01990b1e0f1837b058e081a69fc1211a7d356e15c8d349aaf0e7c17140cd819a08326aacbb506922ef26a9c4eb07c614226a8c293074a1e526a7c60b22b935366ac8e8d02a90b4e3f2879505a60a8a6a3c35f06d228ea6a2c6430dd934d61d38d351a6d350e36d8c66990315ac64041919d9a064474e42cf86be0b3a0c8c191224134fe0928ace9a7b41c469b4d35825234d2689c69b0e8d228e1d98c2285370a6c28046d98872196445146d78dae1b642fe4d0782521b6c17142cf86a62f8a163c2d7059e0b1c150437b874a0dea3b3cd130f5d0dee3d587b10a021fa41bd82cd0541194608d81270ecd0ade5f4817d1a0e1942159c2b706f20aca69dc2831cc1208e41183cc9a6f0e9c2dd8129040522861dd88a093fb05ac2ea831d13fa086a69ad08305c534ce024871899cf339c79a4d318dea31ba696c3ad0e9934a62b78ef09a4b10246fa4c359a3a010c1804a4b949615c42b78c349497297c2b68a4a9a4713147fc4d218c7618dc1834d1f82c6057c59a46118c2218243854d1d8602191412a418b8316061c0134afd8e822bf268dc04700920c1a0b3cd951b1a09ec6c540af815e059a632c56f18c933962e881eb16ba339434186c89a331b2c83d86e68e4f1bd43934d158f76344e3d481be9357269c4d58026947f191451f83008c8b0c0432283049a2304646ac4d0f843a3182686c48f0389342e37a84eb0aca05ac2a14d09a1a60232683c66b067d0ef61de8b3c9a0b18f431b86c499fb369c6cd82851b5933866708269067d33466688d8f1e3a0a0479a4cf986d2238a366c6f509d614162ea86cc838314140e04ce98b7633a267acd5905f23842679c5bb074633a6091820299cf09ec78e4ce58e7a07ec36485e30cc632a2671c42d1b95338615f833a99bb089c039905299b31b9c1814cd59ad635bc1428d708cd719ac03a918899a3334413f827d1b29334679182891b192d9645a8b64999f20143d54ccd850a3c1a663c6bb0d91331603a80791c81330e34f8758998301b40cb4cb98ace419265bc15b044d226644f8898996b06341124ca399463082659c5e30d9207ec11390530d3e1bc40ad80d120bd32c61d183a1152d32b634782a4995341b40ac474d8d361d32651cb7504ba2f6a64fc1cd044d32760c184190ab5309e1208c26993712547f8417b8b3a2a22041c17b01052db61498b6c83ff0f0c06881fe992b20143f7825d069e325264cce130fd21ec264ac83906f60aba648c0792311323e2f1905a991b1b9c1824c8b827205240134c898dce0c1a643c5d721c132161b4835314812a0e1b3835316b1171e2e38a8299070d9c1b48a249903058c0df4c7f94ca05ac5094c7d826a009a63dc227022a065a161ca41183e0584588429785860a5a63bc303060a31d60268254985325444aa861c984f0b040134be7843a0ef45f34b6d96da1eaa46ec70111b92f367ab800504f63c825e2ce471c8a09ec7264b7d876e0ecc5884b47809213fa5a2c3b507662ef257ec2c30735180e30185ff0e152bae44e87ca957f1ef41e64ab78096101254ec01d032d1d86367861c88ef12043b08476951701bc1364a8387e612b250cc0af047d))))) (q (q (q (ReplayFast.packedGroup 6 0x185c614890500260094010801b135639d406780b9016e0e8c2de82030f5a20843d7885f0f621fa44f583d91be60f8c4cb857f13ba250483483670daa0f343a48379195912be69b8485916a1432172c2e51e1636da238c29307bf036c5f343cf87ba0f642e784e1019612ba07bc5df13860f7c4ee40b7816e03dc2e889ea816f241405b88e302420f3c4bb43df8bae079427588b91e1903de08c80b711c60f7c4e8812501ed0f7e08c83df07b2172c29586050c2e1e1c6ac86e884270ebc10943cf816e046477c812b13d505be1d689ea81ef20cc4bb40b782320f6c1ec8e750ac202dc77e86a90a0625dc07b8347039a07541b58fd3128207dc1e789970afe16144ee89d1138613ac2e9848508e2406429f8507109a05ba242c3db07b219bc26b4471816e046473a8efd0d5203dc0ea850312ee07347e9894106d607dc1e789970c1a006c8c68981120a07d4242847113861aec2828e3d097a38ca282c9c30d7603b47a28e6e890b0f6c1ec847b01f238da1e7c60d0c0a0f6c1ec84270cea19f46f1902b085e40ea0fbc60d0c2e1c2c383811d8786293207bc0f706ce250207bc0b702323bf448281f50c1a18141ed83d9023a075c04d8997128219f433a8ffb1fe6388421480f72001047605b81191cea3bf448281f703c61aa42b0819d117618341ed83cf0c2e0f640ad81cb02fa05fc4c0870b13ba1bd46938fff1b7e3fdc217805d006202244cb87750b0a27444e1811d09d6174c8688543090a21aa281c0b702323bf43548905025227440f683dd07be27ac39e85c91fca16d226bc4e708f5100e2e78d0085cb36cc21d84471fdd04ae1ec83df0dca172429540b79cea158408c812b0806075c0ad878b132e15fc2c289dd13a213ac05b8353130205f449083b70e36141205bce750256046420181d70f16265c2bf89dd0b0a2744275819d117618141ed83cf0c2e0f646698f2d19ae3cbc6c7803b0a0e140c02e80891e761dd43b987770dce422487688571ab224141d1811d21a2135c79a913303e2174c2cd80b705c9135e4cb84711e620f6c79783d91e5a135c2b984bd1e6e1acc79c478b88060f6c1ec84271f9e0d7c1a9897713020afc0c285890f1627aa201c60d0c0a026c4cb89410cfa19d41b38f34825739d40ea860d0c0a0f6c1ec8941025636544cb412b8c1a04ac4bb801b06d646344c089411cea0754009861707b215fc2c289dd0e16274437a8f2b1b323d1c13c85071e36034c7b7412b9cea07540e6819d0c0a0f6c00d80130c2e0b2c7f684270b0a274437686db0256365c7a88ed11282095c43e8f191ede09e42018f289fdb0754306860507b60f644cb89411b2b19f433a8f431e9a10bc6ca4fd39fa63f962f189f29fa71bc41ed83df044e416c2af83c31a6226027e7cd8f1e5a10bc7974f5d85720d3437a89fc9e8b09744b44efd9ab227aa73ac4131cea265a77dc73d03d6174483648c5918208cc4624ef993a2048c4714ecf8d7a1b2273ac3db07b2139c7674de787ba0f646f344e389c617ba460c231045e23026e2c5c30e7a0f741ef8dc49cdf39d426284bd1cdd39d67f284bf1ce93bde0f585c5151937160f68ef8885717642ab441388263bdc1ed8dc51df610ac221843d20613bee1ed83d91df6405422490109df710dc218901c9df317742da441381f6104a77bc41307b60f646e28ef7202640e407d843f205d3bde07d8ef7203610b481f4ef7886610a48124dc5884e1834302867c882737141ed83d908261b0c765cecb0872113c22290149b8b109c30686051b8a19f41ed83d91dee3b5621584371b8d371620986c31da9104e2098dc49dab0f6c1ec8ed49def37042218dce9b8b0f6c1ec8ef71b8a37342148dd29def0f6c1ec8ef7086a11048094ef787b60f6480d842f205d39662e08e588827104c1ed83d91ded338e2238ce29def3bd46e084311b853bd621e842b1b95104e22284129d9f026c23c4e898f5e217c2854b4f89263d12546c73f0bb641b2209c3db07b2112c21c901087e3141c1f84327864e104a542c12502422a3250dcb4f150a048c50d4e8780de229a741c057089a022a05fd05721da02fc37b441580ba00bc20a4e818c4e19da3c4c0a10f1139fe0e48cc090fb016443e47f98dca1fe229bc22f0466282201bc62b006d14d673f8fcf1eba3d542198f4a8a6714cc76785371ea514ce29a85331da522be08088ae9cff39fc7438e8108923be410b8e829d033bdc10b8e809d0f10c421985389cff3bd410b8e891d0e10dc73f4ef59dfa3bd421b8efa9f9f3f3c7ab84371e913f3e22484311e9917a62df85e89f9726fc48e80db12c91aa62d889208b571a0435443ef807a0fba2d1c5ab0b4617b27e2c07d1f71018e03184bf02113ede03184bf226500de01b8fb69037013440d489b91361a4a7dfd0f708213ef63128447230d05760ae90d09f7704340e381969f6f125487743ed888e0fb2459c8b31f5b08c41198a7a9f57153425b4573891e18ac2b984d8800310a4247862b221a000487746958d020a7c34a43998c9e0e627d4c167050e0a047834fa382461d9c6744fa182be43841a58d149f3f00c431583ee9a670bdc699452d80da01042964f9b81960ca2269c4bf09a5268e01789a29f331964884416d842e05b27cac3c3044d34f669e83cc9f2709dc6d54f8980de4622293c5bf0aea149a7c1c77f2342) (q (ReplayFast.packedGroup 6 0x3bbc0da8e988347068c6bd81ab1d65068e0d181a11b6925de7658f6b1dea25a676a8dc092bb05ac1a686f507764172366c5650d990c1615f836b060925562ee88ec925724ac3d5494d81ca004a4a2c6ff0df618324a0c5df0ea524e611883b71a2a086a242c485040524be1d6874a92571edc10e49218bb6170c3ab86830eb112be2dd8129095d24660548047002524368298905870a0842341c66321161a0c0ac48f98342136a1f7c63309b644041f748f180ee428a476c5c109be17b2471c1770302030a46ec04905f61c620fcc70b03f21c123a7c6430e9d02b634280ad091509ae863836c8027004c13548d580263b62462c0131d6123060098c269177004c69a48b9802631f2435c0131915062e009818a8107004c041470f8026237237bc0131cd1051600981448db3004c721461d802638fa09dc0130275185e009870e8c27004c86f415980260562306c0130c39009e009802689a3110468643638c9e016c141802f06c61bdc26883590119134631384d10ee90d8e02d8627050600bc3e987d92166450412783630119181602d8033079d147621990f51f6d037606e8a568a0f143444145058a3642f219fc04507fd09a6134833f04d9136e0178059011911d60de86d887b31d8c8808732879f016c4d14399855a01841cc41159aa22082088c111022a0e148284379952e08bc57a40c9a1c60012061c013018603220dcc013018e42ea0cfc19f1d9a363c0d08e9c833f06e46ba819f1b05091e5428a1a82df282411789fa816f12ac6a2874e80432c841178ac0803708dc319803d1569004e05b824713f2006c441858309b60f3c00983d900420de44ec899f08ea24340b780cf12ba26d41f180b91be50f3e05b888308ea02dc123890d13f208bc6e2892a848f220c00d857d048e0f3a26dc3dd003511d600d8deb1dee17142c189f91b4e38221eec58711050f3e2ed886a86f3091c14e8504804b176c3a9401b816e0f3c2748883004a006c009802106f217642ed85dd0b1e27e40b7850d019e16421bcc4e9002600842f683790b82171406780fc879f009400d801301390de6123801b004217b42e189f90d9203a2012c2470c2618141ee83d9004a02dc44184e50b0215ec23a86c5079e03d4078850706f2136c6ae869c86f3220c2b0860d0c2e1c144fc8dc5117214741bc88f891733d5c38b8f5a879f0f3c12386130c0a1b1407a907d0d390f6e431858c804b02dc27288bb07b60f6423d88b9004a104e35f8b5c804b183430b88830af635743828025003637140c983db07b211ec2c0801302a2141c460841321860d02460c24707b63d4c7b68d991eb63cf475084bd036a235245dc247110615ec45d89f910d71d643a983c11c81141e43585069177176c4fc48b986ea0dcc27383d907b611ec12380b710fa27e42ed83c10eb121f62e183ad0d7e422a435c2470d9237144fc485f9e563db41568e528f630ea4674478b9bf63c5c14f8f688a3b091c28e84bd097e39423bbc433089a370228ec24707b63d2472484c31e9d091e05b82471dee1472383c5dd077e089a123c0b7048e137435b8e588dcb21ac65c4247848e1476309860d0d61091e37280b70c0a006c00983d900421adc35d8fb90a3a09540678707128a091c249848f1c52385413d8e02848f004c302825500363ee435d80b709d2220c1ed83d9129a091c871898d0af611ec2b9c0f1000d091e1ed83d9048e0a7c3bb827b1c2a15cc70b477787b60f647148e2d0ae710a42b9470780260084067860504aa02dc28e83d9128a26c4383877704f63e742488e0c8eef40a42488e348e0f3f6c2488e1a8dcb02dc27486050036004c0108d5d0d6e1aec7dc8255019e00143728fe3208238c413d893911e202e449746e58026181412a800507b22514372829f129a12547ec827b20391b9670c827b1c5d1aa655f8f0c8c3740047f8842d1ff116c634d84ac8ab312442478df886f326f44db88d512320da40b083788a3b170c282838b21151436708851d1ab1141e46088c511d914162e18a8c8a073d047758f588827262437a89e486f30e8c7d1420f8876370a0e0cce9024607020fbc1251f4103de09081be816f03dc05b89ea81ef03dc4f985e313d63bec482823311c6416c0fb81fa816f02dc4bb80f70d5224846c2823111c502de4f582cb0026181405b825712aa0d7c83e8941048a083c209899709ce03d41bc420f9ab20ebc1658025041e353428e8e10841f0b2c10781d313a2369c36d8f90816f03dc482823311c616c42ac86a91fca02da26bc5bb02571b6c83440b78e7a0b2c05b80250026416c836898103ee17244e88da702ae1b6c76486f51fa605fc4ee40f781ee241426b80b70746004c0128021003627ac0b789ab0b7a080c3d68821079a04ac67c44d7876a25a207bc12b11c627ac05b8e110daa255407b8977074a0d744a08969048a0ed4173906f07990de61ed83d9082611e44cb40f793d604ac471886313a215bc00980250042006c1e789ab1df6186c4f98ce50bbe24844ee858d0326058466580f6825727ac09585d1075e418c1078da71c2104ae4f5812b02df13842e68de6825702dc0128013025625dc0b789d11b4e055c36d8e9e82df241400980250042006c4d58e7507b615e42c289dd132e255406789c301723492095c9eb02de0de44e8814702550de6309860d0c0a) (ReplayFast.packedGroup 6 0x37f43c48f6f0c8614648df845508ca3d4c7ad89b9043200cc39944018472014478d802d1ece09ec05280d31b3210043918f6e880300b47b3827b1d4200e431486430a3210148df84a708aa3d6c7a982678c0a086472940d39d4200e4314804508da453c07881d50fa2027407a89351ede394c76980551bfa0b7405088ae814b014478d8629005a3d9c0528d99008a034a052c427005a3d9c13d825b0c52016c21d844d1ea63d6c052800b00963abc6fe824d0f8e415c13380f310bd09363148ea105ba09347b7854700050296052800308020a7c229c0f91bf910060528003005a3d9c13d8ea10072096c43c87c70f96415c44e82670d7a3db442f899f08a612342ff840081a7109c0ea809d01f601c47ad84331ea5014602880d31ede1e2601687231ecd196e327864b1e563f147b646299ebe00b42d5c72f1ecd14de0788f5b12f2394a237d1551e55114e229830a88d71cc479e41b1a2aa3d4a016c5371ca600b40d88d990b5a11bc8cd86bb229e3d4c246885f1eda3dbc4da86810c5216ac44c8692836314dc01686c31eb611ac72981b11ea612fc21a87d50cb6198442f8bc0843310d410c402d8a6e3d7c0168d99083b03ec72985ad1ea61aec7b68f5b086203d46fe878910ea217a016cf5f0a6e3a8401681b7083a1b0c7298f5b0896226c3cdc05701121dcc8768fb521863caa20ecea11ebe06dc01685371ca6015c4e98ed300f601e47a98f2b08721ae47ad841d1f691ae651086b91bfa1e6c7b649d39d423d7c0db802d0a6e02040ad81d901023d7c44f8f1b137a3cac03f827908ae287c361844b1eb526f6729805700fa1b0c7a985331eb610e425f8fbf0111227e0408b470d8603f229bc5371e36014427f45379d4214dc3f08f2a8a6f03c46cc8279113e3d4c22b81b308ba3db47ad80ed1bfa14dc4dac6bf0005227e01c86390f0b03cc7ad463981e2366413c843501da0f3c3c28dfd0eea3db485986b3049a000a077c0f11b3209e40178639001601cc03b8ed31ea634bc7af846b0aa645bc8df8ea11ede13dc0d0810101dd226e85b8f528e330b747b746058c0a03b46fe460581a233ac67780f11b32016c2268d390c090bee1448d988003123c340864b0c4a12f417d8001113620da352ca2f1edd0bee25e86811052227c35242eb9e7a0a1478d80430e563dbc517871905f60bac61a48578e5e3d7a269c48f1a1a20b43f0885709a6394a4d6c3af1dc5241631b86350e8d088e11282230b3a24120cbc00f0016065a34ac043131d14de249862d049a2bac34a416f82de08c429b8a708d9b0ee464a43bb87761b3226bc12909ad0fc601d83f0933f18848c04999887e338a4c1c23319e51fe61d687f892f310cc7db44a18c6e4462056c4a1015925ae1dc8cb285a70e9416942c787520b1a4b2ccdd18f5103e39e8ca88067016c01943eb80760faa0f7c1ef081d23561d588d48e4f0d64393495786b23202138c28304e121fe2f1887e929b1e1c75648fb868e39ea472c5df128a1d5a467d173129a0f1a461c14f12c922ae46188aa918f23bc11988c6917b23bc117890e915723ac11888bc8dd31a3c5ae454b86920ae46ab4241848208ec8dd45278b86181c30c869b09ba26d419480df0e8d0c262ed8758838308f411d8f271e2e09ec7b141bf874616f4101414f837e23ec0e08527119e0dbc0a741c18482181c0df88830c3215d437388fb004600440a8823b06120e1437483470af646fc2b085d9120e0e8c4fa89d30eae152c2a784e913f223944cc8123137a0702374c6070022008c30c823b02a23222293c7a313e9053e303801100461864374814f0a4e267c45548fb837e232e2be888291171edc445451d897e1472461c233045e230a455c8cb1d7506fe4fa89070c1e18640df8233045e239449187c90e1607ea0dfc1bf07bf2f944fa41bf8c0e18641ef86e912f2241c4d685bd037e1dfc4b588e4837f241c4fa89df07be25e430386190dd227ac4918957070a0d7c2ed87ab0f5e20143d488ab11ca23ec0908cb7037d22ae4bc835f0f92260c8b983b3057222aa4f5c9ad0b7a0d7c1d183b71f06239488a896b935a16f41d186070022080c69b811913a6160c2f7852909ca10024abc9ad06be235c49183b70f1e255a1efc9f512ae241c4fd88e512d60ed41498a0912d6176c1a3835313d6260c1c287c90eb22714491869f07bd28263c78be5135927ee4ab89df120e0e8c1b4896b076a0f343c7881f135a1edc7868955124527e6119822f118627ce2ee822693d7090411d8301028e32324f2c8c9046623ca46bc1ed11ad1b360b586cc93a3173468949c382be25c24d8c56b138525c62b78fa291f723942b589de91af1cfc1e19076919723ec46588d691f7274447d897092db2d141e642138ba2084a467c9b112da0d7446749dd89ca1bba4eccedb1201232e4658129117923ee09088fa82cf3ea40b38f2304f23c4a2f3c4e90bcd2746091812511e9270e2ea8161127126de4db89bd937a3b0c2208ebc937b10bc21a8ebe936f35e46bb84291af526d62e18aa709ba1a6c54449b186920d4446547058c1e08f430c824106760d041e0870493570ab44b049a39c8a0a7c727499f92f21b6c4e9468d8d2e267c3ac859d0b52422c1c4868c933f0e141c7908b0b421a324cbc70f218d263637f894093130d246ad49818cbe46d20d1c1a31b0e))) (q (q (ReplayFast.packedGroup 6 0x4692019c0091e8e00b6220805080571b0c0168ea100123d1c43a8d991eb611040158f3d04e23c6c019803b0fc22d1c7298dfd00ae028424880890eea42243c190ef017617dc1f5402b90ea36644188ed300b200247a38441006600b4750803b01121dd484481731ede00d46fe8d3300563c6a01ac0091e8e1d8c40b8f1a806721d46cc802d1d4206d40d08f3d10623b4a017c2db1ed900b601688751b3100b63618f5b00123d1c018844110aa3b4c02c802d1e3624dc5178f3d1ede06ac31780890eea4224877848f0922000c04c8dfc805b00247a386c31eb6110483a8f530d7e134c001402b89a226d2004c02d00563d9c2a98f5f00123664078841c805700246cc803308d23d6c0158f53005e1474729402f801203c46cc402b801236642d6845900663d9a004c0091ece00d4769802b1ea601ec85b402b805a00247b3802f1e3624dc79e8ced009e00d476988551e5609f402d8239021a154c7af81bd047604646758cf119de0f4c21c806b1ca601cc48c80131bfa027c058802b011e342423a849d0eea1dcc29785310f06415c7c3830d06220c3c0cd81e904421de433f848d017602f41d48293070501ae0178f1b00123d9c01680351da621547958659126e3cf413e8b470d8637f47ad802b043100d601680091ece154c7af802f1e3624dc79e80351ea6221479590c300ea227a01ac02d00123d9c2a9802f1e3624dc7af8f3d08ae28443968f6e805f00247b380351ea6115c3cf8f2b005e03bc855402f9ca600247b3802f00a31b0c7ad402f805a00247b380351ea61e7c7958279005e154c7af844b12661aec7b64035805e00b40048f670aa63d7c21c803504f20a0c7958f3d0fc220c472986c31da63d6c0d689bd0f3500d601680091ece154c7af843900ba101c01780511e5600d47698533035a02343b990ed08221f8472984bf0d723d6a01ac0511e5600b40048f670aa63d7c21c802f106201e479e81bd006a3dbc50884671eb61f843cd8e5280a300b40048f670aa63d7c21c804f00a23d6c51082d11bfa000c316829f0829014601780091ece196410c86391ca500d6318802f0f220b641418a42801300b40198009020a3dbc01a8465014900d60048035006619bc040802d1eb611fc03e851b0cfe3c6a004c0511e5600d47a98033084e00b41fa806b1eb601f478d8009103601d403c8f3d1ca63b4c4bc90f702c901f60288f2b006a3d4c3268287005e08647298075001101ae0198427005a119425384a51ebe37f4001806b1e360a1c14a819d035a02fc769406b8946129c019846507ea0fcc0288f2b010200b402780091036005c03c81dd111a0542028c03300d60fd403e802d00a2206c78d405180a2450444a82810c9e00cc2138e8080d70a04019802d020a3dbc3948f5f0a361154232867f1ea63d6c0358f1a80a300cc2138051079e3c6a05fc10d009e0fcc25384a3111a439a028c07d00a200b203ec033084e00b479e83631e361cac3524009805a013c0048287106a3c6a004c0091f723db2004c0351ea619340198427005a013c03e8f5f0e6a3cf441a8f1b018a3b4c0d6800921ee136a03ec05d006600b428d84651eb605c44dc86211bfa12ac00140358066115442b4033805a28447b7872b005a28447b780331e36224c28d80a480673cf401a8d9900fa3cac019843b036100ce03e8f2b047a00cc0168a111ede013c05f80d30a363b748df8a4916c217fc30085930b821b6c5b388c51695034e0168a11014a3dba03ec02d14223dbc03e80bf83a6029203ec02d14223dbc03e80a58e523d7a03ec07d006a3664016804f19da33c428d8edd237e17fc052843b089a3d4c7ad84d50845029601a8d9900b6193c0178033005a28447b78623096901f601a8d99006600b4027801700fa3d4c03d8ed3014a3d7c28d85051dba0544178861e814b113c0d68a1e80fb005c02d864f005e00cc0168a111ede188c21d8a1f00d63d6c03e8e5300e63b4c0d680bf1ebe1f1c28f850480fb0e5c7b680f9082a37f414f86b5000501ae327802f04cd00d611b8033005a013c7438711114e073c7958ed300aa01ac0388e531ea60f4c07d80f51eb637f42198979097e028401a8a1f106e05748744033805a00cc79e80511e360a1c13d8d991d0e3caa028c647103500ce016804f05120a1413f8d991e363cac34a86471126051c12b402d80663cf401687311ecd00ce0168f6700660116326865b1ea500ce019805f1e3500ce31480331e5601146cc802d1ece189c14380a51bfa01f47dc8f6d00a2034c22a84651ea63d6c02e817080a300b47b38629008a36641438ea100a211343d08f5b2166129c16e82a91edd034e0198f2b0c5201146cc807d1f723db40168f67050e02946fe87db00061a043138ea1007208dc49a8e81112242cc17982dd049e1b1c7b782cb0c86037a03ec02d1ece0a1c75080390c5201d403e80791ca63d4c769843b043223e47ad877508ca42cc8b78718808b011423681d5131d02960198f2b0c523a843c48f6f229e3664052840111f2145c7698cc5018902960168f671d42014422687a11eb642cc1264051884e10ec7a9886714461f0c7548ed2806700cc0258dfd0472014478d802d1ece09ec05280d31b32016c3998401805a3d9c3138888806708e40288f1b005a3d9c13d80a501a6366402d8ea1007218a46758cef0802) (ReplayFast.packedGroup 6 0x17bc2be857b0139015e1d5861e80a3130c4d54045a0863f8c1568e8a807f0cc41b6403b91de23d412288f2806f08c487040358ab237ca017c0b919320812016c5030ab22d3a015c3b5076e244a009c23d04763c547928e4f04f60ab47b086bb1ed100263338cfb0ea5000e19b8333073500060048f4700263d9c000843f088e3d6c07d8d988003004c7b3846b002600b40048003005611ec7a38d990062000402286570026002401a8f47000244c47b3402b80123d1c0018d99006200040158f5300ba022c0098f6700563d4c32680091e8e00048a08050805700b422d8f5f002616aa001c00100123d1c0098f6700063d6c01580131ece193c325802f1e5500ae01f802a800700b400980571ecd00060008003007600dc6cc405788e6215a01dc0571e56004c7b38ced19e20a241438f3d00763c6a01bc0010006015c795802d006e3db40098f6700123d1c02c8f1b050a3cf442b846108e63d4c7ad80f5097a37f43b1882921da44cc21080671da50166000806a80af004c02b8f66806f004c7b380371e56015e140827b1b3206bc78d403780263d9c6768cf100b200ec16d8f1b050e3662000c02d00123d1c0098f670c4a0004795828104f609fc6cc8f1b1e7a215c86b846108e603c47b78f531eb6394c247897900c620dc6fe908922460fc417a8ea0800300b40048f4700263d9c01b8f1b050e366442b82db08c211cc7b68f5300023d6a01bc0091e8e004c7b3862500ae3ee47b68681106a01246fe8037092a20b444e869280b3004c7b38f3d05d60bea02bc0131ece33b46788015001601bc6cc82891e7a1d4412a85ff0c0209bc11f8326807719042fa8253001a002c17791890c1208fc193826c805b01f402b8f5300263d9c0048f47005a3664018803b211207c47de84f7216618947ad849101fe37f4001805b0e5e1cc43918f5f1e7a3dbc0388f1b049e0b2c71d8ab71da6016425a864f08dd01c617b85b280b7004c02d8f6680af004c7b380091e8e00b46cc803b21123ef427b864d00ae3cac14083211ebe44c4326805d111e225487691411dca0fb4297819d0b1d015e0168d9900ba004c7b380091e8e00c401d908903e2189402b8f6d00fa3d6c0b8849101fe01c203ec6c100123d1c01d908900f9015e0168d9900ba004c7b380091e8e00c401d908903e2069c7298057226620fc3bd808d0d7a3d6a046c0091e8e00c40098f67092203fc74180719bfa000c02dc28701323c6a02bc0091e8e12fc35b807d1eb500ee0168d9900263d9c0048f4719da33c441b803b05120a0414386711e7a3cac78d91551ea6078402b8f6d1f72005400583230ccd015e7d784bd0f0a394a022c05b00b23cac4338ed2807722440048f4700263d9c8988035802601147b3402d806a00b47a9403588de004c7b380351e36010c02b827f1e7a435c7b7803b1ea601c404e81d5014900ee0048f47006a3c6c0098f67035e000c07a8dfd006e20a4876803a80af00d478d805700d706bc001405780123d1c0098f670c9e189433b8891211200dc015403580263d9c327827b006a224402b403580263d9c0048f47007a422401a80131ece09ec0048f470c4a1adc3608f6d1eb6118c1cc8dfd01d6394a01ac00301fe00d202bc00922623d1a028c895226100ee07d8536805b00b401ac0fb1eb500b60048f4700263d9c07a80f11bfa394c0fe916d12f100ae07a8dfc8027004c6cc802b00123d1c0168f1b01f61aec07a80f10d7e3d6c194885f1bfa000c248829f16f500b600983e91b31004e0048f47005a1aec0094033833a0dd2009c03500263cf40158f2b00b600247a38031006609e478d893709763a8417b81b704ca3dba019c03500263cf40158f2b00b600247a380331e3624dc75080dd0c5e3dbc17b84ba806700ac7958f6d00663d6c07c8dfd03be03cc729403380563cac02d80091e8e00c41ec8933006500d60158f2b00b600247a38031006a3c6c13c86c31eb60f646fe86bb007500d67af863b116e3d4c0158f2b00b600247a38b470d8637f47ad86bb1eda12f408440339bfa03b4729401380563cac02d80091e8e00c46758cef04fa00d478d803300261f4c3ec9089228220f43ce808d1ebe06740da81ab1d423b4c086916302623d4c7b78f991eee18bc2e990ef230e120c2dc84f90dc9004e0158f2b04fa016c0048f47006220ec01a8f1b00123d1c0098f5300a23b4c8b1807b1ebe42b43e28f5b1ede12ec17f8ea103522d1c2488dfc80a300d478d802b1e5609f40048f470626194c7b686b3000600dc5a38dfc802700ac795827d00b600247a3803121f200ac795827d1f0e0c3c034887b006a3c6c7cc8f77136a174c02d80091e8e00c411c8ceb19de18ac7cf90ef09d616e4241801310321dd4843879d0a85004e24185d31da608ec0048f4707a233ac67784eb07ca16e440c90870a86105c750806b009a434404f80d70026394a01ac02b1e5609f402d80091e8e00c46758cef0c6600cc01a87750ee64224859905721da07142d2832d049e16e416682d500a23d6c02b845d1ea601a47c38f991eee0a4c188808189d6174c241831680af00247a390570056015c35a807d800600dc229406b89da079c2cd40579e563db442f878c80a300247a3802b1e56016c01883d909a237f400186b3007703b47b689331ca500d60158f2b00b600247a3803304fa)) (q (ReplayFast.packedGroup 6 0x20e0088082811f0044387408d8022103a045c0110ded01f6008814480e3004436c406b80221872033c0110275018e008861680bb0044440405b8022184a02cc01102b10146008860c804f00440134045878209ba01dc5dd1a0500ae37a800080472c1c441801f8b7e163a00cc5dd0027170c5734011802224f400c801301ea03c4008801f045245ac25c88c70396220a00fc019002603d400888bd20fa250a00cc01301e203ec0088931127624b430780190076007c48780db08e2392c25e8059212a392200fc01301e200441e389468027004449e80130d821a3c0088931125a24ec00c801f005603a448780fd016a384c3f187b7043a22f42e28873128d004e30a860f00461ac435e803b1aba004c439403b802224f2011c011127a13a4362809f00e1004e2e2814e8023006400f805d0026004407880e90046023435d86c912b1008e00c801f002203a400986150c1e181c30c802b185100460098949129e017400884e7004603d404d807d119227941188951122208a425c40238022139c009894f00ba08f401180c9011a01ac73986bb09863faa011c0131292253c35b895900461b2406d89108047004c4a7801109ce1adc01180450d7e08f401d82871ce1011611e823b000a39542618f7e80471adc35f801109ce004c4a4823b008a018c1568005018a3f0a008c0190022004c4a4894f0046244406d823d00ba183c8508051008a027407d825d1296254402c85ef227e075438240519ce639b436086b71cdd011601d823b01920a0413c86bf1cc100ee02e823d047635cc6b58d6d0d821afc35b80628047004c1e389588027004c011802b0d6e0292015c6c10c2a181c4aa85dd0bda170c34e40238026017401183c701e2331c04640238076008c02e86150c1e08f4358802b1fd500ee02e80fb0d860232015c02300ba181c11e8fe31392130c25e8e731fbe03c404688b70bde27ba011c01300ba1854307823d003208ec01180d1019203ec1e386b100560014022904304f62584262904104e640ca015c05d0046034406486150c1e004c1e386b101ea023c028827b1c7241244fa8b5d013e02ec48080b9134d008e009805d0476008c01580f11cc60f1c13d8e8f013e27ba015c05d011a1aec04f80a480470174011808d0d761b244fa402381e20f1c4fa401380ba183c00c823b003e03a40098023007603ec07a808b00563a2c7278e63048a09ec0698e8f0d763a4402d84bd212a3a12015c08b007603d407d8023002600ac02e823b00ce02f47ac86bb00a21e2a033c0fb045e3f2c0338906811700ec07a8023002600ac00c801f01d2017411e823b1efa3c94739824501a6036c461808b12bd034e4df896f0116053a01dc02300ba0234361803a8193017404686bb0d8601ac04782791ae601446f2408f847a08ec7be8e6300a23f22046c23d047602fa01dc0130076279a035c23d04763f8c00282791bad00ee00c801f01d203f40358011003e0f7c06740238026006400f80e90c2a181c360869d0046023407e80cb0075023635f823b047a008c0b3406384f60372011c0130d6e1afc3608019003e03a4011808f1389008e07a86070c2a004c34e80110032008c04685cf0806187c1d580631862074452385811119018e0158019003e03a411d80631f9625cc0e7835b048a395a046c6070c2a1a7401dc3df13b1004e0158019003e03a430a860f0c0e004411d808d0026276445584e9110635742c1858718f21ac433e91bf054e1b14064869b019e03f40e881d5048208bc01d4013811a006400f80e900ba004c05e86c10d6e1a6c04780d281bb09e46f08dd500a235c2069c96111ee00bc4d040c584760a046b580511b4902f602e80bc817f37c405f8fe904f2377a05fc28704f636ba05ec23d04763a8a009c019003e03a402e86bf0d861aec0098e4f1eb23da4261896081771aec36186bf0e9a05ec1c283ad0eb2149c4f7408d8176104c11e823b011a41f205dc3af1c22183c303823d0022006430c823b20fa357c6ac80f501f2104c8898cfd230a120485080a192ee0a9a015c02b1246104c050408b98160eac25c808a814300ac1d0891300ba08f411d8e1120fa356436a80b501ea04645af88fb19fa1f9c17c87ff122a0914173408d81ea059a03ec0130d7e1adc047402b80fa0d9c015407d93b213a40a78d5d124d00ae475891305260e84015805d005e0f3448b88210fca0a8c12289151a5a248a02ec05d00fa1a3c30a860f047a08ec5ae808d0d621af435d8d5d19fa059c3af89d911ae178c1d6905b06d9023603e868f16ba017411e823b01421b140b380f309d202344ec40a18d1e01f404f86c316ba01740088019003e02841d6874d019e03f407480a58d9227ba050c60f0c0e19f4347807d013e1b0c5ae805d0022006430c801f01421bb42e4908b070a27bc364875901d216a407e85c7019d0286347807d013e1d1c3a4859d070a1d644f7409f8c1e181c30c88830b8619f484587470b020eb4376405d80fa1a3c30a860f0c0e186407d805d1106170c6ae908b0e8e1ac41d686ed0d8a160489d408f847a08ec0e08bcd09862f1202ec07d01ea41f4078868f00ba02361e389ee80bb276402e408b80c6247203ec9e700e3053c035c4e900cf171443989f480c708c446f405d81ea03c411d8fcb12a2268c6f4405b81f6279c02cc0110032) (ReplayFast.packedGroup 6 0x1d241e883d30c7e18d480b90130e5240520a5c0370e0625fc37f89e9016e0f441ea814b139e16ec0ac86ad026625d41d6806b01be254c3a485cd07521a3c4d480b9093621243f68b5f12cd04ce05b85bb074e0ae436d834d025229140994159806e052c4e7814d006e177c4f4870312fe1bec37f80b70eb20e14038868d0e9203a436a86e3131225d20a6c0b7006e08bc8ba891e82971bec37f803713d21724038874700b6051e356868c826702dc1e883d70252144205bc03713e2051c0a589cf0aca276c2ef856d132a15bc47089030ac227a483e8d591b0a04cc04d81bd0306106405b85570d9e156a0a5c03713d200dc48181470296276c2b5818c829700dc4f4803712062c9c01b89f10f4600dc481814b1ab227a20a5c03711c2056448f823112fe0d640af81470ae226544f885df120607ac2e5873f09de16d42b083d107a605341b7814b00ce1064797414b8bbe0054244814b22a63bb41fb80e882b300dc0a388e10ae226544f885df120607ac2e5873f09de16d40fe8159001a02c40da41fd806e27c42ef8f94831b2c9c47040b7806e273c4ba86db028e15b44ca8903075e17442b083d107a602dc23e9017031a1bb20f3c05f19f906f6069907c831b18dc31a89ac82b3172c0c6808b00ce056207fc3c301fd06e609f82c11816034c0c1809303b106d62f084ef0b9607ac1129053121a022c1c991b882cb17840e28225037224320a3c1bd028e00dc4f489db13e2059401b85d103fa08c483e8d5911c204640658b2720c6254c4e781e712ea06d436d88650ede30bc49f41fd806e0ebc1e883d70e9a07c40f389531c221e8c4e783a10daa25fc284835310ca20944b641f196ba384434b805b03d31abc4c641b98182022a0c4c4f5031204e41464147828e06f20dac03707a20f5c08c81410a16273a0a3c14703722c9c0da41df82ee060406941b983be06e20f3c037139e16e44d441e1838a088a0efc1df028e17540f2803707a20f5c1e983d513d2273c4d4907d1ab230cc2dc80810232142c42d884d102a150466d8d2b042e01dc65741df806e032c83e89e8838b039c072802683570f5c1e981aa828f051c01b88e08383039c42c41b7872a02ca0a3c03713e206dc0a3891e837b00dc48141b982ca06d20dbc6c90d3e07ec378803707ae0f4c1ea89c10ba614fc436876b03fe132a0dac03713d106a612e831e82cb00dc4f88335123d00d61eb83d3006905162ec8012806f00dc0dc81b7121608bc494801913ed00de0b281450b8206dc0da803707a6278c26e856903523d548888f4b125244bc25b90a30e4201dc32f8d93089a14e20d4c145036e13744f185c1006e06f42d485dd125204c4474858313ee1a6c0d4817a837b23b40a241658bb205142e081650bcd06e60a281b71abe27da0a2c1b7028a26ca0dbcbe5028a36a44d741b3878e06cc43f41b5828a00dc4c58be5133906c658484ca835b421c29f41ab82d6228486d8540835312b43a3804b809641620a2c1451105062e89787a7031505161e883d707aa15840b281a913c606ac48581ad13ae16e40d88929028e23a46f5897b0db627dc2848b5d20fa218434780b5028906c60d481ad0356242c0b2848d0bba278c01b83d10b1e27dc6f5905b1ab230cc4bd89870be2074c1af86f51fed06b60d481ab1216141c4fb41ab82ca06a44f1856109d206ac2df858311d2051c51c8928835706a401b899d09d212341e889f70032256c49489cb017208bc2678f410d1637da0d4c5db002637b448481ab0b06176c0b2848d006e0f441e981ad22ea416c0fd81a9039a180c1fe8f3f07963fba0d6c1ab0b06059401b83d309d22754492899b13c208bc1dd89850eba1c0463c89c7099e3d220d5c03702ca163c2df8b06835317e40fd4035806a1e020d0c22f0775062e357802482e745d44b28a9d1e1d05c642e884082cb15d42be85d90ac2004c0b28ded13ed05960098164806f00dc27285db0dde35746f688830ac2161c0b2c90913aa053c473403793ee00dc494815d8b86139451c415987f215da0a8c6db095d053e1e883d70b76048c7448982828b211424d413b8a7e213442d41318baa3c342b587bb210e04ea01bc4e30ac215ec2c08587026216042bd8561006e21740a281478baa04ec43887bf1e1905164e689e1028a16e42dd89a51abe23f201bc5810af615843dc8869029e165409d89cd0b76278447e83af006e25f40a389e2829f16042bd814f0bae17544dd414f90d21ee42b0813b139a27840a288650f6a278c4c1803711fa25f41d78147878203720a2c56107a20f5c28581190246356447e413b87ae0f4c0b0854082630f5c1e988db11b2175409888690a7e342c37888d10eba23a2098c8e7026216e42dd88d31abe22fa098c3d711ce170c42e83d10a121b5436d892f1199027e28785970a2500d61ea83d7102500b60168034810304cc06940698bba027c11340318cb218cc01883ef09b61dd43b990892166415c87681c5065a093c7c380691dca07842dc83a505260ae418a8080822307ac08885b4821b065c3884109a18e1d6c4a08194820b073419883708023004447240ff8022233a077c011132d03ae00888e281d300444a240df80221a0a06ec0111241034e00881b88187004406140c980222352062c0110ec102f600888ba8177004445c40a5802221aa04fc0110315)))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c0688b6d0409025616a809514a636a452a409585e2060c53785c3012a28f451a83ad21161a3c503802f145502562e184e90a0e2d7408780131ab241f42f78c330d2e084c2ec81390b1e034c33c8095083611ea0c1c2f114de0b2c087835f030628d2087c4e90a0e0ebc7088013097235642f78c331c761764087858f212a03d4209847a85e337b46d48a291466285450282050f561edc06f8a5a822b0ed41a482b9022a086a163c5bd01720b1c3c742d594a2289c5358a3105e20ed416a8c850f1e280c19a8a6c85ab0ed400e8a030f1e0d7c53682d514750bc65098a2714d628c41d08a6d05e232144b6881f0f6e087452c42f1817a280c52c82ef92560812175d01d207e11146ea42dd9e0a3b2c4b440bd96ba1a642e88147075e07ac39f83c105b202f20b9c5e307861cfc0b9427386a2208c139415582aa07ea0f7c34b03de1dfa0c3c5970ee104468ba81c1078e061c069811103890b660a38213059b17fc16642d5828e1b240fd86af05a31bf4047807102c90b3635780ee8297102c206814a85530d741cf83cc853b1fbc88e42978f7a086e1d083b5079907e63db821d18b503de1ae80f683df04843b341558e161b2435681fb078607b439f86d1073608fc50c81f880cf058c033412f832a086a05ec0ef0d5e07bc05e8071006a04bc0aa823e8437086c1b78ecc80cf0a4c15c83a5048a019c6c68806845703b483e41f9953a08aa071c3e10a55019e1dc80668193198c034406786aa07e200ec73d20fa03046ac83af0ba207ac1df81c101a6019c064801d0d2e038a14ac35d06a22f82146c5c90a46023213bc3b9194909ce1aa81a8836b0da40da410d83920432138c3c312d5091e0ce824684df0ed41db8b0484af051c1d6821300d6167c3a4869900e203a414b4213875a01ac3a541e1847a182c05e418987ce0f940a54183876a281c52a878f145505961d686e30e9101362f08189009a031c06081c50293022c112404d8bc2062408881e10116071402641118756052410540ad8bc21cf45ae85d120fa3a34056811102c90136829838f03062432024c257009a012410942678b3a457a132c00504ca36d413c8fd084cb0a0c7c9425599ce095413f8ccc84ab3c4c13b8f22849b0014120c241050a09dc7f04241a00209ec7e8423d828e03a402886af128108ee22784431b8508e60748940846f0c2c2af42238a9e45d2110cf651e323d442fd8d9681c7038c4d640b18d1202c4245421b86a60da41af8a368433167c38a420f8f9a26641079010830716840594155801a05541094179830605e20ffc57f193907f61ab883883f3097418c417982f2009a087c0170016055200ec01d021e15220decc6514c906d636d81251aad06c615c834d18fd06ae2c185e8829f0f8c24b414b8296053a01ac741217d006e01a801a831b00d436b4159806a19420a7c03510ed053601a85fc829700d43b24133806a4342098c3b7076a2bfa016c02d0a0502de1b2835d16a102a660f85f11a620002034cafd03f1011e2e284b920a2011c1df8069015242a201bc669006d02362ef84ef0b921cf43a3908b0dc20e141c580111d261d6203bc5c900b61d1a01bd095084a01dc1154035806e27c405b80370266273c2dd808d13b627a41e883d70746052c01a891f076e159409883bb11c225fc1e0814d12ea0eb415f836b029e1eac42d82030a12046436a8304829f17541eb83d30f6e213410d84c10a7d053605b83d702a100d601b8133139e02dc04689db0aca053c470814b074616ec4f481e307a20f5c1e989c10ba606343d5885b1a6e080c284897502321b541d6830512fe1bd48ba8001006a109466f414b806e02344ed80b7029a08bc0ad891f0bc60f0c82980d11382174c1eb83d307aa07ec36486f10d3e06c42a24133826600dc4f485c90daa052c48f81ab12fe178c0ac80b7006e08cc82d88e0835700dc4f4808d13b60f5c1e986f5035605340ad89c10ba61514438880f10c6209c4ba41ab806e27a42e481330daa056601b89e9016e1d1c4a9868f0d3626a40178966829700dc099808d13b602dc2ea822f029625fc39281aa829700dc4e08037011a276c4f4813111c2052c0de4133806e27a42e4808d13b602dc0a5815912fe1bd44318975057204cc48f81fb0d921844331805b0d6e1d1a0acc03713d2052c4e0815912ea06d447081bd806e02344ed85d307a60f540de87b7109607f448f817d0d9208ac34f80d1099507f601b80b7045e08744b341bd903e02dc1d18037191e247c11783b7079906d605b83a3006e02344ed8233026215ac090891f031a1fec40f82e306ee0f320c6c5d307ae0f4c1ea884b109a15040ad822b0a7e03443788a010995056601b886313d1052e01b835f06a60da44ba897f0ff22382099c22f13f9037e117821c811b02342ef80370eae25041c2896702661ab406f4133806e07ec48f89e90e9617344d48749016e08bc01b868f005e254a06fc03701be273c05b808d03f6247c11787a312fe25044f486d5131225d4357806a81bf00dc04685df0eae0e441c2894113d213bc2e487430d5e02f2046c5df006e27a438186ff12fe052c2a8854f02b225d409989cf0b92023406f838b0e86016c07485230e8d023639f8759053a0e1404685b50d0a422a0acc03713d20eb40a585550a9e1bfc0ac8037028e27a20acc0e900d6) (ReplayFast.packedGroup 6 0x2d140c1801b00b601c405c85bd168a051c39e80d700d607b42f1811d078e45d41e181fb0d92034450c80b102b61bc4301869f0d5e447402880c50fe61b44843839b075a2fd45ff906717f501ae14983a1028e2c2c1d6886303d22cbc59a86f509d61594071869f0d5e2ca403587490d1e0a9406c829d0fc5038e4318b2f03d22cd42b284eb0dea0a4c1d080e30d1e0a943f181030d9a2bb2081c0d91651038e4318b2f03d20eb40a3816521161d242ce806b0ea6197433486c501f6139c58b858907fa0f8c16e40d98ba6120c15287e30fd6213440e853f097e126206bc14717c62c441d681e9019101c611782ef049607a4081405b828e2abc55483ad10c607a40648acf15aa29ec0d48a8e80370b2c10f824b07960b2c125822f0172051c138805b00360bfc5978011851a08f400880e90dba3a9202dc5e3078e45d41e181fb01a2056c37882d680370a4c165824b045e02e41d08147166a0bfc59780d7070e0e1400d8b290d5e120c03b805b00e213c436780d881af172437a82b905260e84845868f054a1f8c40280e280370a4c165824b045e02e417f8b2f0b921bd415c85bd03c60e840a387590eaa2ca42d3848301ae0364324865d0036063440680e383fa2bb200dc2930742422c34782a50fc61fbc05382af04c2006a06cc5c9017216f402c80770d1e0a943f5876d103a081c08c80e281af120c05c82ff165e172437a891b057216f40f182cb05260e8406c80d702b21924334865d0036063440687eb0706209c18d8e1305421ce439d8169055a1a44124814b1a8106362de876d103a081c08c80e30d8a133427380f901f6125c58b836d1ace111c71040e38b921a3c3a280e30935006e15c83a10e96422c36a868f054a14543f187e70fd61ce439d88050ffe207441382e1093605a400d41598572078c14983a100ee016c34782a50a2a1f8c3f5873b100a1db418d820704c60ab40ac818d1ac109c658881ed0bc604741e381fb0d92307c05886630622031460e421f955e078453d83c722ea07ec36480d102b61bc434f88270fae44720f0c271155e0d240a3831915aa0c7c1c2821f159e0a340f0421f85262abc1a4831915aa051c138831f070a2b2406d85d70906085415c82cb0db60c8434f84c9223a133c3f887f7054e1ff43d9809b0afe355c50e821e8643177c0a38753131a1bec07480710e92017468284e7157203cc1f1836d1ced0c7e10a82931a76004434f8ac90906175c06d84c9223a133426787f7054e211c04d857f0cf6132c203847e86330ae45058ac884e32abc1a48239043609c453d431794f62abc56783bb15a9092e167878e84732abc1a4821b103e1edc10e8ac883072d140a385d1066a36141d78b5d20a2384483e868f0d32046436a80b5059e384c3f187e70f6e1fbc3ff818316162f8c5fa80db1b5a447411c8bfe83070e842a582e7048a2d6201cc14707821e8c0cc82cd011e00d4658811f00722f545da8bd103062a8208fca97170a2e9c5d08151191e0de201cc147059a023c0cc87a3191e0dec16c83cb007229ec5858b3503062cba01cc293076a051c166808f03321e8c11788ff15522b545648acf0baa120c06d85b909d6159436d83170d3e132488e87f10fee1fd43fe885d1026211c1be8d5705c2142439c873b099600e408f824b09221c7c0a543178f462b540a382cd011e2b3c2b283c1218e1d64077859d0d3224143a386c500ba139c0798ab90b120f8c73e408f828e01dc02d8699011e01c216cc3b505b229ec16a8b0a85b30b6455482ef17e90b661da82d505a32b241af8297852e087215ec827199e1c72062c1470e7a172430180c4819307b41e383c303f61b2450c80c884af2e9c5c881ff81d207fa0f4c1e904ad06660a382d903321c04168403583d641f45938d85075e2d7470880ab006a1a64376414d82b205340c682bd05c10c561a4878e83531bd41ab816b1a1642140d44313874e341a188c70d116a135a159c2b30fae06a2187c093004d0c161178ada85ff0bec841870c85f704a417c42ef845e0bba16bccc305ad04d609a8143004d0be636d854a851b15e4277828c82072e6c62c8c1b1c0e0812047c08f02050546275856502a10bd61b38b528307135c45a871c812b1f6c28c874680d301a404a818305ea006452942f5941a08bc4ff8ded14a90bce40987f507020ad2111c1fb0446220a0c1c069012a0bcc00c8a3305e600642ee84e90bde17b42df8a6f0ac207ec1e391750d92296c378854f01a2056c34f83b51452299c0c18a6085e70be417984e91aba0bd217cc2f91bda28d217ccded145629bc6f680130a0e41f46ac8b5d1c22176453180b502321a3c36a8a690b72384c834884f0fd50bd617a8a1684e3207c3f7880504e10bde2e98d8085eb08bc50342f3942a08bc502414f8b72120c267814e81bb0eb406e406994d602541e48a5105e607b45138a6d028e0cd41e386c903f60f0c5188a0301a2286434f86af017244743f887ad0fca384c347807714be1c7451d83ad04ae01a2179c0950792289c459907d016a2d7434b86990d1e284c53680bd14b229045188e1301b61f8c3db87ef1b5a447453282398d3e08e2178c3b5069e0f32069c3ab106604e4069821085ab0d7c3c741838ba613ac88e8543021f21bc3fb409585aa025400c8a291466294c1da8a6f003237b436483c7140a)) (q (ReplayFast.packedGroup 6 0x46c6038aa904660e840468bb50d1e1a6c017815880b308cc1a887b10f5a208410d8bb48093012401580bd00ce0224642836f020601641198add0b921b2402a80e90d3605ca02cc0690d360162081c2b907660e940a98103046634fc5678cbd197e06d43fd850105262a82081c2b907660e940348a0314be1a6c0f1831305fe04a475c87fb197e0a6a044ca4104662aba033c049005602f4033836f0112049c08140c38d361384061412785720d7407183b31542086c40f88050e4e2b5456e80e9828e07ec046869901d1040e1ae8aaf168a1e3c60b869b00aa308a044c06706ba054c69f8cbd197e022408a80ad954206c45e84089955e307463f8169030d019e5018a4100d21a6c0d88a5f00b329b402ac14703f61b243318076809302f401588b306f632141b78cd702062df408d80550242012474e869b02a6023409340498092022408a8bc880932ef460b8293058d00ae01580bd00920cd45d7404997162e145138af503ca08c47ae8baf009207c484f8ba10ade07da015c0bd00560cd4603833516ba02b43478066807308c4585402b805641f46ac80bd075e07ac39e8e1105da00e41e2839b01562d7201cd07d01f203d470883af0c3e01a405e836f190a051c5ae84130d6e01640f8850d0586065477881bb1b0500ae05e8039066a41f4746802b045603042f081488213207c3db821d17e900e601c818d1c2202f41b78c85075e051c3a68b5d08261b0435b805903e2046a02cc3af0ba238ec6198059021225042c682c308ee292c778411b858604ba06bce3b1c21023e0a382cd011d02f606b8c8306ea02f465888b3031e060c08d8a26830708cc5548add15aa051c2b582cd011e054c69f858d1d69046e51d8a6d140628945328147048a0b340c1808f14bd02f606b83af017a007408d40d783de0dd464181bd175e2ddc5368c0701ae2b720dec1470f460b3404781530b1a3a747998567037a159469f8a5e83df00e405e818d86ea320c5bb8baf20f2301a08dc61f00d208c459e40c38186046a0c4c81f0f6e343a0c3cb5305722d620c1c1290db6264426b40a989ae04cc42d83770539019e5368bdd184631bc0338b76805702a42f8802b184505ae090856b12ae1bd42e981ef030e1e92083c5bb057e041c18181190daa12120b4c6db025234dc8418c2e82cb1ec41028c4081c70ecc1d083cd1042078c071414f9582078c0a740e382420ae407140d78242091406b8e9c80930dbc642804917fd05665a2837b1f5a053e5608bc917de0a5460b821b057204840718820829b2a841688a7a829710247d2413389ae28b4189412797ba0454611411b865212cc1fd8487004d042e5fa8d3718a9040e5208a31022a28ea071c7fd0f5a080c10082df05c6166414f829905a5036606d8ac881af13ec78440d586be0bd2053c3691361022611983148103195460f8c8718b101565508aaf19ae0452024cbd5183e2e9c0ca82c31992045201cc3af0ba22d8c024401b80d2006c5ee806900aa00e4035c01b180e2ebc6c28add017216f40f183ad05260e8461183b506a61e3c1178b3d16ee09744318c6900d60204160817f1632034407380e5038a31841578135012e1fc40ec88430afe053c61e40818526308c6378d310be2159427580810fc6216c45682a505421a3c3a486d50a121cdc1f1848f050e30f4273809b1bb50206630848305ed01c612e87950fe2201c157883901a22c64698406b80d62c6465380ed192501ae69885f11942345c788826c807301a400d8baf00aa01a400d806b18460d2415c83b5052602e40f1839f00e214043f18039054101c61658b7706da091464b912319ed01ae1cf8add1846174459383af20a241f46348119016a0be414988010fd21ba4152405580d2006c02a806b175e301c15f836b00e22cf41df82b680e30bbc630406b975e0ed416a822f167a31842418be901a227b405c8293074616f41da835f16ee091415087e30fce1fac3f780a70fbe1ffc3b6881d056a0abc10386a10d46097c093811b029a04cc34886730eea126414884cf01110156034801b00aa01a456e8d85180d01565d7805515b9016e00284931f1901561cf85d1075e414483e8119016a0d7c5ae8e110d1e1b5470987e70ffe0b9c01cc24516ed006e0a3803900362ef45c083a100aa2a8402d8bb5075a218c0f48bd117aa06840648b0080b70e8402a8aa1177a016c58081ed0bc604741e3917503f61b24058815b0de21abc15e80c517a1016e05c822f040a1eac3db88a117aa004417f8bd080ab2ef44b18b45028e174419a8b271b0a0ebc5ae90511c2241f45808bd11aaa2ed4347869902322f2c36a80b5010216e415c848305c601543fd8801108a053c24d8bc300b607fc5ea405b900a1edc24185b903ca05ac6d684eb05ee0c7406a810b0e721cec37c8188803700e45a2814700362e2c02d8a9700d62bd40f685e3023a0f1c8ba81fb0d922e6c5d380d10162056c378869f0d5e120c2e980c5174213ac0388b85075a0322038c5bd03c6209c40382f3101501ae117806b170a218c0f48ba107762e9a035c22f00d62e9c0088ba11a6e1eac3db80df173500460a3801080d708bc7ae405b828e174419a8b271b0a0ebc5ae90511c2241f457a8ba1170a1a6408c8b9b0daa02d4040839f05720d2406d82e30ff620043db88451b5a053c12b401b8072) (ReplayFast.packedGroup 6 0x1463758d4316ea351c7c8900d050e09ec6de8f891fad0086028805500221e6435f86c10d6e3aac5ba8059008a33f4126809b012e3f1c6f78255054e0de401084cf00ce25042bc80710a51019e035824517e901663ac87550b4e167402c809b012e3f1c038852a80a3004475586eb00ce0f04022805080cf00445ba86eb00aa1adc3cc86bf0d823aac3ac8d3b0eaa167402c809b012601ac10691890482014412a811f054e008412284cf17e901663cc805880ab1adc35f86c100aa00443cc86bf1d562dd4033838f008a33f404980f103a201f405984890b5e168474b40678f321afc36086b70eb21d542d3859d00ce01c631e911880cf016404d81d109f901563cc80111d5601542ae87550eb216740088b7500b2025c04981c32312014419d8387058a08440ab405981fa19ac67e40559d560f04022855d00a30b3c6a18ca31fad01266538a8b01f900d6134833a805f03b41e3401d96320b040e2401b8106167c2ce8227044a0e3407381c50176045a008c011075a1d3400d802f00222ebc0ce819903d200744318b8b174e2bd45d08231077500be00d802e803b0664028401b806a0674008801b003a012402888a315ba08cc02a4051875a1b240f486af02a901260f9833500910076008801d03322b746278233040a0da43d6882104362f7201ac01b002201a401a83ad028e04740644049833a00446278add06d2174400e804d0f0e35640698c230be231bc6988c690b1a30cc09c856b02c6158c8048f03187a39fc03d84e708f100ae61a81d680370044015819d1b0a006c59080510092006c5608011006a218c0f48c410342311a028c011033a066401a402b802201a40288c85005622cc5be83a110c6016453d8b3d165e07a4161897080b301646118add138631a202cc1e9062e02048d0816480570144034802b00b208c4580405980222c045ee8bbd03d2218c5ea83bb17a100ae642801110c6384437186df005608f41ed82c3032a01641188cf51a522cba02ccb7d0436207c3db884d01022c445948b2f166a174c37a8cb880a30144008819917b90146028806880ab313c56e83690f1d0146008819900572cf41b4823100b10046008802b033a00bc0288baf0d36323c02a811d03f62744301870880a30044015819d005e357c54b84e1170a0de45d789d100ee1b545d0898902a22e2c3d18ba6805f006c5cb4011802200bc02884e100ee301a028c02b033a006c5f740118056019c02882cf005e2c9c008869b09c201541b680a911460e945ee8c2315ba2ddc14982b903c6091467b80708023067401a81ed0022178c0fd86c9078e1abc05880c480cf00bc0158051015a138403380778d36051c3a68077070a1abc3aa865d0d89019e015802f164e2b740338bdc815b2c9c0ce804900362c840108f5d006a00446234051805e00ac0ce808f00a205f40e08089006a172406140a984b2362a046cb49017a2f2a028c051005e023c5ee4051805e023c033805081130b1409b84f280d717cc2b94067967a0d7c11780598312086a028c02f011e00ac5938adc805f00bc02c805115522fec5da82cf180e2f8c1d9802b00ce2c2c08e81fb0d920f1c8ba8bff17ea1bc434f80d102b6174c88e810f16ad019e117810904350146015806700b20b3c017805117ba00ac0178059059e019c0288add03c60a4c45183a5033a308c634803505720bfc17d869b09c202d43fd83290a020db45bb8259048a33da028c19d028e04740fd86c9078e180c34f86af01a2014436589d1003631045608bc90152311a033c06700b200bc56e8b3d045e308c0d88c6880cf019c02c802f15422c0411780ad1779019e01780590056051c167808900ce2c4459782ff036202d405c80210d3613844e8874d1c760e140354067845e019a044cb7d0526051c1bd83a5059e2abc53d823905720c640f08ad50042036434d84e113a21d3471d83851a7601ac34f81db01da0db46554059805e00ac02c8089191e301a044cc0715522c2c1178147176a0b645fa8bef08e213844e8869f011101660158059011a323c5ee408d80b200bc0468bdc817b130c7bc408d8f462a845e88b0117aa0186117815080b300ac0ce805900c22fa482d80350d361384076817a80c3016401783bd074a2b7459e8c69045e0d7c69e4059805e00ac0ce814707821e8c1668c8f00b2123434d84e113a21d3436a838700d602d446e80eb01121a7c06a83b505260e94186819d00ce2a04122800505421f8c3f387ef0ffe1da488e82b105c20b9c068806104b60aec08c8007068a076437885610b12109c26c8853231e1cdc140816d1afd022668280ee80d705ec194805d0ead019e10d814d103e20843db87ad021634dc06f8b2e80b3006c0108ac118820544623402f8056357c017805917de01ac5da4059805606746af802f00920ae41d282cf20fa02d46ac81191c222d7436a868f05c620043f4801b1c262f22024c01b182d00be015819d1abe00bc01ac01b189d00be1e08034805702f4015802f0092289c54b823317162e1402c8baf01d22e6c5d3816302d501661b78a27170a2a5c090823306ba2e2c57a815f032101260178a27170a00ac54b8233017a2e2c0d88ba0805f00ac05e804914762aa45f1805917f6019c554823317c60ecc1d08c0700aa2ed4347869b005e053a033ca3b17c62aa402c8bfb0466))) (q (q (ReplayFast.packedGroup 6 0x2744133804b02f5019e5c48bab15f22e940308a9a807300e403380d905d6110481240d9889a3b7a06acb710db62d52018c2790061034e092812115a5031653c8a9f158e0a5c54a4091876e0242054c3b7015102960528ad88187448c27d820c817f38ec89d40bd843607e440f40bb82520f8c744871c806f00dc0fd40b582ee028a013c3b7004d02c611980f6812b172404a40678ac2019a057c609059900c62178030815b00340eb40ab8db6354a054c3b5160502260bb8088814b1bd455940a185720d34099409f801a3c4484e80ce81230ecc589408d8126230461a40838ba22d7434b821281030dac037407f9d6e19f203ec519065101ee21a903880f302941054075812e0c3a037c2bf075604fc60581df005501ae1d8805480b72eac37a8b8e8037418c60580c70182006a00ec01d028600740bf809703b100861db802080ab07b439f83c30d9207ec1e3805b22e9009e11883cc804308c4354400780d6001c0088c04800f00445ba8361000e1384013868f015200445d68245004245d401f81fb198e09d42128cfd020a11fc02a8c3a804300445ed83b5175a091489380270d1e2cec03787a318da01d453580210d5101d60088b3b17b60f0462f80db000e13845d682450f4631b41da80a900ea1a7c238911d045e1fc456d885d0de63e6c2018c671a860f8408c8565013d01d627080050d8a1d640bd826701da22947328e5a80df079400384e10d1e02a40088bdb175a0a4c8938ca318420ae41b68cf70f2e0452013c361000e009c0088b3b175a2f6c893824505260a8c3f387e50ffe208410d8231045e29ac56d84030de604646a182e6804f13848ba803f03f60144663802723a602a405f403980ce00e2003c00700d700446394045870e1aaa006c00f0016066a003c007007e0032013c045004e32442ff825280b702bc68f403f81e20f1a006c007198e07ec767802f22ea00fc0088b75022609d42f183c303da1cfc00881e719fa094c12884fb0c02003411f839b07623ecc212847b187625dc172854f059e416c2c540518d6e1b2201fc00722ea00fc0fd404580b6011413f82891b5d01167f4827d1bbd009e013804505060a146ef40459b720a1c80540279f1a3f041448da2800f001c07a80f901da0044891802716ea30141b080450d7601448618079175a09147848e5700ea3b5a028c361175a091472b8f8f1ee20ab45ed404599fa202483a808100a1009e003912301f203b40088b7506ea0db403d8c4d004e1aec135832f094230145d6824500fa00146a1806b16762f6c62f82a70e4a036c2c28e5e804f00440038b75180a01ec1b68375224603d407c80ed004e1b1435787a300222eb4626806f054e01140198d430dd6077c1228ee71cce01d610b8b3a808b3b842c290951e2206040a081d8804f0db41e08375002230145ba912301ea03e4076873f0d1e02ac35b8eab00ea02441958759008a0c9419883b10412169c06380c103b2045c5d6802700fe17e42c28d430dd601f203dc36d002230145ba8007224603e407680830d7609ac1978bad048a3c1c722807b1e2d020e1ba801116ea001c89180f501f2059c83a871301063b84626806b1875020e0088d430dd6088203ac6b704d5019e033823b05d5019e21e84490896371a02dd00b1b720a047ea40599baa3a5421b8dca80733c846e9402184622cea003c0210022001c02c86c3097600e202cc0070022016427380f301f6016c12c825304a217fc00590a123122dd46028cd106c20b94153405b96ea301467e912510120d8483a82a700ce09146ce8f8b08763e1202cc075000e0084008803996ea2eb462680391809014602c800480730d84122805b1c01001e010801106da0f0401c86c309761aec3d18759218e167438084a106ea2dd4602805101e2073c0ea8887000e08342948245023d014600880fd130206746268bad048a001402884931c1e381425e8c5e80a338347e48fa70efa368a01cc36d0782004401c84e70d7a03ec3d18759218e1e9c2d3859d06620cbc1ba8b7500a2096440b84fb0a5616240ec405182ce0a9c5d6805118da317c33a814a807300e403ac2510be601c6006800b0b2100e61b6802100220dd45ba80710136024c07881d503921b1434f82db1b3e1e8c0038039054e14d457a8245161501c60088b75004203f436281a7175a31340288070807300e403a8bc501030914033407d848a3f347c08e6700f70ab40464075970a2fd45da8471161501c60028df1092637fc70582811ac901be122800500d7133c62f403996822bb45a4847116dd00ce1828b3a804300440108eab0d6e01140198038808b01148e98754807300e403440559162001201cc01100421b0435b87990e7e2dd41b6826b07821e8c3ac85a70b3a00e404d809701e2073c0ea80071f8e0834292811f00a30914602403980220db411686c1007237bc07e83b110560caa01cc01106da2dd411686bf0d821e64755816701fa20ac19583b1041a074c09e8793090244bc050402180223aac010806900221adc35f879900a21b045ba8d47007201548c48c9120ea01d403781a310120164033824517ea2ed406d8b0a80cf2bd45c080db173501667c5851d1f0901567d988b304a900e60088b750f32046401c918900ea01bc07e403999fa09547d680390b9608441c28d3b00d6091457a80a7174d) (ReplayFast.packedGroup 6 0x10cc00f410b885e007a083c42d003d03be214801e81d3113400f40e38cea007a030c23300c1036e11980da8027004c00840df8a0e004206ec88300210326074801080ab032402a40db86a2038a069cc6317be2ec414b8b3e808317148308041111902360e881d50119027631d8c7480db3bcc00f84411b11005e0368cc1215e064a007c00f002e0272063c66d0cc2011a01cc0390902007a060c01f0b1e00e2058c493193501ee00f807b115226da053c409003d0226375824701aa3aea042c0d3181101e61b38369055501ce042801e80b311fc02c801e8097045470e848f1c3d011e23d810b003d00be1f1801f8096007c0178145008d00be00f804b1aba13a4025401f805e012c61f801f172637b403c8be518561e3c1b38b6680c30da4030401f80960ed41db8bbb15f613a40c787c9003d00be0178089009601341198ded00f101365f28068805f0a9c04483c3009604746f68079003203741538089005e0f1c072811d03e6006409a917502ea071402587c90bba01cc1a983c312aa1a9c3ac87570c06198c44188030cfa327c68d8d9b0e462e4c61580b91c49012e0088c3a808f30fc61c804b149e011c03c804d0182029c58d8c3d016206fc4aa8c2c8163031c5f580c1187a029c58d856b0f5e1ea4058895702b61c1c03940c7818230f42e183a3075a218c3a58c370daa16ec5b28ce88183048409180c0814f029c0778c3f0242030661b886317d501360258a4f008e08cc03c404b987e30f461c804700f2022402687c916360edc1d18019057e0dac1d687f9186e15942758107075a30f42e1801309d2012c3a58b95185a28bc102802b0f56056c4454089811230f2023cc3d008e022615385dd002630fa023c04d16d230f42e28c39187e0ebc0238b1b0182293c83180891abe35645ca8beb186e30b408c86db0b7204ac5168c2e8183344405340ab86ea41e203dc12700f63afc2268ec080f7111c2208ec480f32af455d8da9157101ce6078c0d0b862c1c608404d8be2000461c86f5182100be8ba8073078d006e008802f14d6001c5ed804d0cca319c60580c70182418c2ce84b1189a006c59d8c2116ea328c63981a9001231b40dc81790afe30ec4a683e31e3e3ba410b80ed1cd5013656d804d167600cc5ed8c2116ea0e8c178881f0f6e037c62f404d97b6308463983c722ea1b240fd80d102b61a7c3788a8316ea328c159402f802201ec59d819d009a00bc06d8adb18e60e8c6108c6d02c60ecc0fd86f101562f6a017c007075631cc2f183c3078e00bc66e80e500f1013603d8b3b009a04da09cc5e101ce32d209bc07b16762b6c1d1819d01b631cc5ed8c21076607ec8ba86f102b602ae1398b7480f700441188c2106a22f6c03d881f04362eb203dc23100221edc055405980b204dc03d81391b99051e2e1801082870ff4726874e828308cc030413f963e3e5c58e410f876a043a09ed00b2002124c710413b82763f7413c8fa482770a1c1408f74827304dc2198ddc826f016403d84490862373a03dc44d089601ea02cc0591d2a113c21c9030826708c41198a74825f08c453b41298b3e107a085c10b041e26643bb41279aee35ec21f8d7c823f17c4000811b96e61bd45ad4117805a0454153861b0926123c70e41159fea400c2488e2280d701ac19c411386e60c02087c3b715c5042e107810b088210a46e7410b9b8e10d480a41098bf23ec40124105838a45aa081c5a1093d03e62e088ed02f616a453940f78b423a6a001c00310a103ce2ff8c7681df048c05340eb9bd6015c03440e98b8624ba06dcadb046629aa031c093012e072c0e880f501e2018a06ccacd08122af205ec5dd13b900762be801c8047088c01140bb952e2a646d48a9a809b013400340ab843a317a044cdef028202242c180c103be01d40ec40a188fe11ec035c5810cfd007e2ed85ef003e17b2033c231046629f2030c3a3222a260a00cc06700320044636401980ce018403580a100aa00641d840a18bb6004c56b8c0106be2cdc5eb822f017901ae033806b003231c2035c06700c2300c56c8b3906be08bc62e829717b1019e00380670bba01ac02a8013076101ae03380a10156006403540ab80322b7a050c06700323022033c06100ce028405585db09d2220c5838be5002606ac1ee85610b6e02a406c822f054e2c8c59884eb017503661af81510f1e310a055c0670bb613a44418b07002606ac1ee85610b6e1b4c53e8ad1157602ac2ea84eb10b62014426895d15621d743788f7b15950286030806701420d7c27480d9167e004c44183dd0b06012c06d40d986be08bc0a888830b06315c14b80d8814329fc27485d515be004c44183dd159a15842c18abd15a61024275804b158a16e405080ab0e2e04ea050c4090b720f8c26780ab02e21142033c0670bb602840098b0d17ca2edc5f882ef17ed02860098aaa80cf2ab4587888307ba2fe42b0858317d62ff420484eb177208bc2ea829701be1c6c0d687ba80c3019c5d4800701d2019c075806100d717743e484e9035601ac61280a118d501862748bb10bb606ac5d1806115ed03ae56f84e90bb6220c58381ab0b0e1b4c56586eb15a22aec0c586db0812133c81a40e980ce2e1a06dc1e316662cb459284d70b7604cc241885b06fe0bda06ccaa517a6018458240678022170c00c8883160e160c033404b8d36)) (q (ReplayFast.packedGroup 6 0xffc76e80ac802b001c27490a311e23ec48978015001603f436280cf1d5603ac06b400d800e01a400b8587000633540038069002e161c2c186bf0d0e1aec2748003001a075c04e802904ca00b405f882f000e13a40118ded003100b601980c91e020c2409b4029800e01a400681d7013a1aec00b85870b06397435f868709d200a40168031006744ec17e899319b100c60648f0106122de2016c0bf003a20bc06a4029800a00c4019802d059600a42e180bf0e8d00ce3168633203d00c60028f73007a370a016c065049e1f1c3e790572282021c6c38dab1b9621ec6da40298dd603546a58eff1bb240d46a48fe700624082006c00700d2005c2c385831cba1a1c27480030002003407084ff01fa027c0758ded08261bac2f8802301aa046c00e8148804704dc132401d803a405c0908dc8803b04ac05740179106001a001c0691196001a000c00701fe00040c7800300d2007458c836d01e20202001c003000e177400980010272063c13684e91f2e00fc5df80ff033a0dcc03c823302823c7400b878f1745005e5e38c1304ba2daa000c017006e001c07f85dd0002004c628400180462f7c01180ff000e00043e48069002e02f400183b501620ed4011800301fe001c00087c900d208cc3c7836516f1008e003815d002d000600b8037177e000c00380bd01fe0f742f8806900f208cc0a08001188a1e3c02d4017800e13a400385dd0046414c1df838d045245ac00181f3005203d4086852d002e30d400c4029800e17740119053077e45ac07f800303e603f401485eb00a100a600181f301fe001c01180fd1e2200a42ee9053077e0e34114916b0d1600e406091a91f7628fc00c4029800e17740119053077e0e34114916b0026000c0f985ed0bde16fc8d48fbb0b1e00cc00c4023800e177400980ff000607cc07880ed01ce039447880230bd6416c0888019026a00a472e86bf00f6314401681f518c6007c6b48e2b0216389a014c5dd008e01647638119193d008e47880ed01e203fc0018069004608cc014402381fe01a401180f10006001c2ee801318a208cc05c8b9d1686007c0398d90802f45ac07e800f002d00a66fa8df70242358a001c0070bba23b400385dd005203b4829838d045245ac27485ef0076000c03481cd038e28fc0a24003800e177401480ed20a60efc8b584e90bda16fc027868b000600ec0ce80430092012c028ca9d032e033a025c00709d217742f78013009e00fc2a691a9008e1aec0a78c630986348a024c00709d200ec2ee802901da414c1df804322d6056c2f685bf009e1a2c00185ef0ac200fc024854d235239e473b810b1add00a6001800709d217bc2b085dd0bda16fc01d804f007e03f40688029031e0efc113815b00932b345698ac515b2120c00f80d9098d010e1b28351150d00a6003800309d203f407385dd0bda16fc2cf85ef0076013c01f80430afa2a4c05285f111e200a41b38048805308540ce8007000208d43e08cbb0afa13a42ee91a906da327c0e980a30596046403d8105029200a4096810100d901268038dbf02423ffa021c00709d217742f6837300f2010c02f80490f32012c36940498086017c03c837300d200fc003800309d203f42ee85ed0b7e17bc009804f00a227cc0cf838d070a0274079830b008d010e03c8373000e13a42ee85ed0b7e17bc027858f009200fc00180fd01ca167c01d8013008601444f9838d070a3c040798d19046d01462df83731d8e01e47d580470d7e012c628404380d2054c044819f19fa022c72e80528007001c27485ef0bba17b42df85a30076004c027803f03da03c407a833f00c645ac114905300d244fc296838d071e0efc021800302260dcc03c80890da6012c35f80850591013e00384e50076001c2ee911f15be00fe08a80379d9e001c6ae9175007e2f946f68cc7044607ec44180510d8a00dc05080470cc61ab4027805d00aa0ec418383312351045601f8ecf000e17740d980230356047482d8be50223331c0fd8111008d008e0118006816301845d1404b822a02c4025414f9b7640140908ffc81ff2554003404f809e03fa0a3c3a3074202ea035c385067900d600384e9006a17bc0034035800e17042df81470f4600d4628802f18d500d601a80070f4617942df85c1028e053c0358e5d07fe12a419f800b0d8a3ee40b38b78829f04dc7a0411980d60ff429086431b4100d6003818f0b8204640348035028e019a0a6c231002104de628801f18c504be507812e8233001c2be818506d604dc0ee4107820e04647a180ef1e99046609381191e7d00d62e2800680570dac15f802b070a00d2083cf491e82041c7ab404d809a053450b806912aa29b20a6ca2b14de28d40348d5f140e08bc6968a3d06be0a5c52e414b88c2117c67e408982a602220a4d023206e042c6ed41118c060ff2057cdd101de3762040c57d210100ce322860b00fd006e78880fc80232ccc59784e91aba2cc2003c01118e62dd40038bdb00362eb41b3808118be00cc14b8b3a810302bc3d1803f1d9e331c8ba81fb006e324419881e7008d01be1178296800f001c0408347190601bc5414081800e006c0088c73010204443d18b3b175a31b453583a1004105162be8018826f167c10c853b0855028e72380a306d9007e267801e8257110400f4127887e007a091c43b003d048621a801e8233) (ReplayFast.packedGroup 6 0x100060024005800f0036004c0628007001a16fc58380050016002463840058026000400180090016003c00d813100221e3c00384e9001a13dc4318005027e2fb406d8c15011e0092002c003033a00344318375000e004c27480010012002c007801b01ba1a6c4e88581000a146407a80148023004c005800900022bcc00781470006006c013881f0f6e0062007c00f001600240018001002208c459b40118026001c00780011bda034a007c0df001b002c0048001001a001c00785c5002e000c0ce858f09ca17b42ed8b38801b001c00785c50016002400180010462004402b88331bda004c5b9800d01a500461db80030462002c00480b700221edc40f83cd05520e845c14011800608c40058009002200665bf821d173100460058009000602dc118801117660a5c5f940118006002c00480b7000e003c2e280c31bda08c40ce80ab16e5003e000800b001204c4001800f14f20184008400f8002002c00481310006006c0098019001e0a5c56380010016002409881470006006c1e688210f5a260c629401b846208cc53c4019979e050454f400f973e050405d400b802e001c27480070016170458a400b8026001c001819d00160dcc2bd80188017001c2ba857b0006003c72e833f1d8e14841ff83fd1c9a1a2c00585ff0c86006c09e801f1b6a068c091801c803f03a46b384931b71006e001918903ce2dac5a681250db63aea007c0070af6003c00d8f311e5a049c0778f350a7a3cba00dc00f000e15ec00acd8f00363cc2007c0070aea15ec2ec8003000200547f88021001e00bc0a6400f8006000400740158006000400a801f001f003c099401f80060674000801f001e04ba00ac003004600a4001819d00020054003402980e636c4093848f1b6e1afc6dc4023800600040038d03026500866da8ff1034a042c777801d8a9a3fe200dc12b1e59003e001819d000e03d4007804080330dd401a8b14802b340c0b7401386d2000a004c007000200240098ded15e214bc00980010012001c6f68b3f0826357c06f8c3309d241f407a8047112e2d7404c8003033a03742c78d59001a0dd40a54013801200040098b3f0002000c53f823315f22bc413783650f1e2c940a08011000e13a400a81030bde160404a85b0802b001c001800114fe08cc57c826f09d20d940a0878f00222c9434d80048027000c00080070bb600540098066802b000c00a8365000e0024000802301522bdc53e878f17ca2c8a00ac009000e13a4001819d0002043c5778a7115c205bc1b480610f1e004403b8ae88013000c00480030baa001c27485c50bde15841b48161004224e41ce8810801b001c84c80f509d238442098c3319ea020c51780c719f900261b4814700410016003882f00fa0022001c0070006170426f8873001a001c00185c109be33fc0028019000234b45bc8c6317be2cfc5d88adf06ce01ba002c007000a00342c185870006137c06680cb01f100360268006801330c40034005800e30c4001c0071106001c274806900060054002800700120514003400580d2000c00a800d0036001c2c185870052011c05f86bf105e00ac6f6801d01aa04dc02384bb000a30241228bb0803b007481a8dd902164082015c00700d200540a24029800e160c2c3800107fe1a2c038400d800e00342e285870afa1f0c01481d320a21e9c0224029800e161c2be87c30f4e0d02006c0070b0e15f4006801b800e15f407a81d120c2006200ac00300d20054049801b03960744015401b812603ec07a80f1000e04a407b801b00ea04d405a401b86d60afc059838f071230d40e18ce0802b005c034800306d6001c07585870b0615f476384e9003600542c1858706d60afc43e80290cba01ac079402986d60afc03f867d070a34840e3833a80371f0c063804723121f8400d4009838e077c830400380d2000c00b8009000e170c0ea857d0b06161c1b6887d075a050c2748014804b2eac56c80251895008e6d480068013008c0348003002e074c003857d0b06161c1a3801900620004048802900122b5c59b822f005900a6000801115a22e8c012c22f0f1d00262b08001000e13ac01785b9004a2bbc5898b3f01c61bd42ed8b030012097401980290ba62caa019c5db09d615843ee885b051e0a2c28482430daa36843ac810916561aec053813a8053000457b87ef109a1b3413b853f098a2caa012c001012200a40128a90805308bc0d08028806301a400380170b0615f4011800115862c8c6218c4903423062016cc490f1e2ea2014cb8d0f1e3062012cab103522a8a011c007000603ac1b6400da14623c400d400380d2000c00680f101ea008c009907d01ba16a400c81d1012e0eb468e81b70119008e07d80070bde026c07a800703a2160c830802307d20064690830719b219f2011c00701e203ec07a81d120c2008c43980190b42167c0e881cb1c8e01d475380b28047001c00080fb0136024c54580f503a241842c1833f004600a401281af005a08bc56f402d95ca045c5924025800e03ec07a81d120c2160c016802500320c1c2ae86c4804b1ac46a786010dce0092016ccd9004900a600380f503a241842c180930136108c2ff8cd905d2009618380188047041c1a18423225600942ff811f05d20952006c00100d2001c00180170b0e160c01184e9001a005600a80468047))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29693 : (runProg 6 (evenMask 217) (s29693,get4 s29693 0) p29693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6691 := (m.poolC false [54, 57] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h32 h60 h64 h72 h80 h88 h103 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u32 Z3271 32) 60) 64)
  have u62 := (R u64 (R u60 (R u32 Z3277 32) 60) 64)
  have u48 := (R u64 (R u60 (R u32 Z3283 32) 60) 64)
  have good : Claims4 f s29693 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,Z7706,(R u1 Z3 1)⟩,⟨Z692,(R Z4913 u103 103),Z692,Z692⟩,⟨Z1761,(R Z5641 u62 62),Z1761,Z1761⟩,⟨(R u113 Z2507 113),Z6948,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z141,Z3741,Z141,Z141⟩,⟨Z999,(R (R Z5073 u84 84) u86 86),Z999,Z999⟩,⟨Z1870,Z5986,Z1870,Z1870⟩,⟨(R u49 Z2682 49),Z7138,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4170 u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,(R (R Z5230 u48 48) u87 87),Z1354,Z1354⟩,⟨Z2152,Z6370,Z2152,Z2152⟩,⟨Z3043,Z7377,Z3043,Z3043⟩⟩,⟨⟨Z546,(R Z4496 u48 48),Z546,Z546⟩,⟨(R u29 Z1481 29),(R (R (R Z5426 u48 48) u86 86) u87 87),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2279,Z6766,Z2279,Z2279⟩,⟨Z3372,Z7498,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,Z7745,(R u65 Z30 65)⟩,⟨Z768,(R Z4943 u84 84),Z768,Z768⟩,⟨(R Z1814 u103 103),(R (R Z5700 u48 48) u62 62),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2523 49),Z6986,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3820,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1116 u24 24),(R (R Z5110 u48 48) u87 87),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1960,Z6095,Z1960,Z1960⟩,⟨Z2803,(R Z7200 u80 80),Z2803,Z2803⟩⟩,⟨⟨Z471,(R Z4236 u48 48),Z471,Z471⟩,⟨Z1385,(R Z5280 u48 48),Z1385,Z1385⟩,⟨Z2182,Z6510,Z2182,Z2182⟩,⟨(R u60 Z3062 60),(R Z7415 u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z567,(R Z4590 u103 103),Z567,Z567⟩,⟨(R u32 (R u29 Z1502 29) 32),(R (R Z5489 u48 48) u86 86),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u109 Z2315 109),Z6800,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3424,Z7531,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3653,Z7803,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4997 u48 48),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1831,(R Z5797 u48 48),Z1831,Z1831⟩,⟨(R u113 Z2555 113),(R Z7053 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4052,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1286 93),(R Z5160 u48 48),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1986,Z6202,Z1986,Z1986⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7251,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z498,(R (R Z4296 u48 48) u84 84),Z498,Z498⟩,⟨Z1410,(R (R (R Z5322 u48 48) u84 84) u86 86),Z1410,Z1410⟩,⟨Z2211,Z6587,Z2211,Z2211⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7445 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z591,(R (R Z4631 u48 48) u103 103),Z591,Z591⟩,⟨(R u93 Z1592 93),(R (R Z5543 u87 87) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2357 109),Z6839,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3470,Z7552,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3712,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z953,(R Z5040 u62 62),Z953,Z953⟩,⟨Z1853,(R (R (R Z5831 u48 48) u63 63) u103 103),Z1853,Z1853⟩,⟨(R u113 Z2605 113),Z7089,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4103 u48 48),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1329,(R (R Z5193 u84 84) u86 86),Z1329,Z1329⟩,⟨(R u120 (R u72 Z2072 72) 120),(R Z6318 u80 80),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨Z2989,Z7314,Z2989,Z2989⟩⟩,⟨⟨Z519,(R (R Z4390 u87 87) u103 103),Z519,Z519⟩,⟨(R u60 Z1428 60),(R Z5375 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2242,Z6691,Z2242,Z2242⟩,⟨Z3320,(R Z7474 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z618,(R Z4687 u62 62),Z618,Z618⟩,⟨Z1712,Z5589,Z1712,Z1712⟩,⟨(R u109 Z2421 109),Z6870,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3512,Z7606,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7716,(R u1 Z18 1)⟩,⟨Z714,(R Z4921 u84 84),Z714,Z714⟩,⟨Z1770,(R (R Z5652 u62 62) u63 63),Z1770,Z1770⟩,⟨(R u113 Z2511 113),Z6952,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3767,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1009,(R Z5078 u84 84),Z1009,Z1009⟩,⟨(R u109 Z1917 109),Z6006,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),Z7146,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4183 u62 62),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1358,(R Z5239 u103 103),Z1358,Z1358⟩,⟨Z2157,Z6406,Z2157,Z2157⟩,⟨(R Z3048 u124 124),(R Z7400 u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z551,(R Z4512 u63 63),Z551,Z551⟩,⟨(R u93 Z1486 93),(R (R Z5442 u63 63) u86 86),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2289 u124 124),Z6777,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3380,Z7515,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z7754,Z35⟩,⟨(R Z774 u80 80),(R (R Z4964 u62 62) u86 86),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1819,(R Z5756 u48 48),Z1819,Z1819⟩,⟨(R u49 Z2527 49),Z6995,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1160,(R Z5122 u48 48),Z1160,Z1160⟩,⟨Z1967,Z6126,Z1967,Z1967⟩,⟨(R Z2810 u56 56),Z7206,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z478,(R Z4251 u63 63),Z478,Z478⟩,⟨Z1392,(R (R Z5287 u48 48) u103 103),Z1392,Z1392⟩,⟨Z2186,Z6534,Z2186,Z2186⟩,⟨(R u60 Z3066 60),(R Z7420 u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z572,(R Z4603 u48 48),Z572,Z572⟩,⟨(R u29 Z1508 29),(R (R Z5497 u62 62) u86 86),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2319 109),Z6809,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3434,Z7535,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3679,Z7833,(R u65 Z67 65)⟩,⟨Z900,Z5015,Z900,Z900⟩,⟨Z1835,(R Z5805 u62 62),Z1835,Z1835⟩,⟨Z2575,(R Z7073 u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z286 72),(R Z4062 u86 86),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1304,(R (R Z5167 u48 48) u103 103),Z1304,Z1304⟩,⟨Z2001,Z6251,Z2001,Z2001⟩,⟨(R u49 Z2895 49),Z7290,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z502,(R (R Z4314 u86 86) u87 87),Z502,Z502⟩,⟨(R u32 Z1414 32),(R (R (R Z5335 u48 48) u84 84) u87 87),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2220,Z6617,Z2220,Z2220⟩,⟨(R Z3206 u128 128),(R Z7453 u80 80),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z599,(R (R Z4646 u63 63) u103 103),Z599,Z599⟩,⟨(R u64 (R u32 Z1616 32) 64),(R (R Z5554 u48 48) u87 87),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u109 Z2361 109),Z6845,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3489,Z7557,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z960,(R Z5046 u63 63),Z960,Z960⟩,⟨Z1857,(R (R Z5846 u48 48) u63 63),Z1857,Z1857⟩,⟨(R u113 Z2615 113),Z7093,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z4119 u63 63),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1335,(R Z5199 u84 84),Z1335,Z1335⟩,⟨(R u120 (R u72 Z2076 72) 120),(R Z6338 u80 80),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R Z2994 u124 124),Z7322,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z528,(R (R Z4404 u48 48) u87 87),Z528,Z528⟩,⟨(R u60 (R u32 Z1432 32) 60),(R (R Z5381 u63 63) u84 84),(R u60 (R u32 Z1432 32) 60),(R u60 (R u32 Z1432 32) 60)⟩,⟨(R u60 Z2250 60),Z6723,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3333,(R Z7479 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4703 u48 48) u62 62),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1733,(R Z5612 u48 48),Z1733,Z1733⟩,⟨(R Z2483 u80 80),(R Z6886 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3531,Z7618,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z7733,(R u65 Z22 65)⟩,⟨(R Z721 u80 80),Z4931,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1787,(R Z5671 u63 63),Z1787,Z1787⟩,⟨(R u113 Z2515 113),Z6956,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3794,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1015 u24 24),(R (R Z5086 u62 62) u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1937,Z6046,Z1937,Z1937⟩,⟨Z2753,Z7163,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z441 65),(R Z4194 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1365,(R Z5253 u48 48),Z1365,Z1365⟩,⟨Z2161,Z6426,Z2161,Z2161⟩,⟨(R u60 Z3054 60),(R Z7404 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z559,(R Z4558 u103 103),Z559,Z559⟩,⟨(R u93 Z1491 93),(R (R Z5468 u48 48) u86 86),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2293 u124 124),(R Z6785 u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3386,Z7519,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,Z7770,(R u1 Z39 1)⟩,⟨(R u32 Z783 32),(R (R Z4974 u48 48) u87 87),(R u32 Z783 32),(R u32 Z783 32)⟩,⟨Z1823,(R (R Z5763 u48 48) u103 103),Z1823,Z1823⟩,⟨(R u49 Z2531 49),Z7011,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1170 u24 24),(R Z5136 u62 62),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1973,Z6134,Z1973,Z1973⟩,⟨(R (R Z2839 u87 87) u103 103),Z7216,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨Z483,(R (R Z4258 u84 84) u87 87),Z483,Z483⟩,⟨Z1396,(R Z5296 u62 62),Z1396,Z1396⟩,⟨Z2191,Z6546,Z2191,Z2191⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z7436 u80 80),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z577,(R Z4616 u62 62),Z577,Z577⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R (R Z5508 u62 62) u63 63) u86 86),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u109 Z2324 109),Z6829,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3455,Z7540,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3688,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z930 u84 84) u86 86),(R Z5024 u48 48),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1839,(R (R Z5816 u62 62) u63 63),Z1839,Z1839⟩,⟨(R u49 Z2587 49),(R Z7078 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,Z4075,Z300,Z300⟩,⟨Z1315,(R Z5176 u62 62),Z1315,Z1315⟩,⟨(R (R Z2052 u8 8) u48 48),(R Z6298 u80 80),(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨(R u113 Z2934 113),(R Z7304 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z507,(R (R Z4350 u48 48) u86 86),Z507,Z507⟩,⟨(R u32 Z1419 32),(R Z5346 u84 84),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2231,Z6654,Z2231,Z2231⟩,⟨Z3254,(R Z7458 u80 80),Z3254,Z3254⟩⟩,⟨⟨Z606,(R Z4656 u48 48),Z606,Z606⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5567 u48 48) u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2365 109),Z6853,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3498,Z7580,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3724,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z5057 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1861,(R (R Z5862 u62 62) u63 63),Z1861,Z1861⟩,⟨(R u60 Z2637 60),Z7101,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4128 u84 84),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1345,(R (R Z5207 u63 63) u84 84),Z1345,Z1345⟩,⟨(R u109 Z2115 109),(R Z6344 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2999,Z7346,Z2999,Z2999⟩⟩,⟨⟨Z536,Z4442,Z536,Z536⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5401 u62 62) u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 Z2262 60),Z6742,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3341,Z7490,Z3341,Z3341⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4707 u48 48) u63 63),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1737,(R Z5623 u62 62),Z1737,Z1737⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6932 u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3538,Z7689,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,Z7739,(R u65 Z26 65)⟩,⟨Z732,(R (R Z4938 u84 84) u87 87),Z732,Z732⟩,⟨Z1800,(R Z5678 u62 62),Z1800,Z1800⟩,⟨(R u113 Z2519 113),Z6963,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3810,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1101,(R (R Z5100 u62 62) u86 86),Z1101,Z1101⟩,⟨Z1948,Z6062,Z1948,Z1948⟩,⟨(R u120 Z2771 120),Z7180,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z459,(R Z4224 u103 103),Z459,Z459⟩,⟨Z1381,(R Z5275 u62 62),Z1381,Z1381⟩,⟨Z2176,Z6494,Z2176,Z2176⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7408 u80 80),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z563,(R Z4582 u62 62),Z563,Z563⟩,⟨(R u93 Z1496 93),(R (R Z5482 u86 86) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2300 45),(R Z6791 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3410,Z7524,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,Z7776,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4985,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1827,(R Z5778 u63 63),Z1827,Z1827⟩,⟨(R u113 Z2551 113),Z7027,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z267,Z3881,Z267,Z267⟩,⟨(R u29 Z1255 29),(R Z5152 u48 48),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1981,Z6154,Z1981,Z1981⟩,⟨(R u120 Z2872 120),Z7243,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z491,(R Z4280 u84 84),Z491,Z491⟩,⟨Z1406,(R Z5302 u63 63),Z1406,Z1406⟩,⟨Z2204,Z6574,Z2204,Z2204⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7440 u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z582,(R Z4625 u103 103),Z582,Z582⟩,⟨(R u29 Z1564 29),(R (R Z5520 u63 63) u87 87),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2334 45),Z6834,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3462,Z7544,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3696,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z934 u86 86),(R (R Z5031 u48 48) u103 103),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1848,(R (R Z5823 u48 48) u103 103),Z1848,Z1848⟩,⟨(R u49 Z2591 49),Z7085,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z319,Z4095,Z319,Z319⟩,⟨Z1322,(R Z5182 u63 63),Z1322,Z1322⟩,⟨(R (R (R Z2056 u8 8) u48 48) u56 56),(R Z6310 u80 80),(R (R (R Z2056 u8 8) u48 48) u56 56),(R (R (R Z2056 u8 8) u48 48) u56 56)⟩,⟨(R u60 Z2961 60),Z7310,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z511,(R (R Z4366 u63 63) u86 86),Z511,Z511⟩,⟨(R u60 Z1423 60),(R (R Z5358 u48 48) u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2238,Z6681,Z2238,Z2238⟩,⟨(R Z3261 u128 128),(R Z7463 u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4672 u63 63),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5576 u63 63) u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2409 109),Z6860,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3505,Z7589,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z992,Z5067,Z992,Z992⟩,⟨Z1866,Z5962,Z1866,Z1866⟩,⟨(R u120 Z2660 120),Z7119,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4160 u103 103),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1349,(R (R Z5221 u63 63) u86 86),Z1349,Z1349⟩,⟨Z2144,Z6362,Z2144,Z2144⟩,⟨Z3019,Z7364,Z3019,Z3019⟩⟩,⟨⟨Z542,(R Z4462 u62 62),Z542,Z542⟩,⟨(R u29 Z1474 29),(R (R (R Z5417 u62 62) u63 63) u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2272,Z6755,Z2272,Z2272⟩,⟨Z3357,Z7494,Z3357,Z3357⟩⟩,⟨⟨Z685,(R (R Z4732 u62 62) u63 63),Z685,Z685⟩,⟨Z1753,(R (R Z5631 u63 63) u103 103),Z1753,Z1753⟩,⟨(R u49 Z2497 49),(R Z6941 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3543,Z7697,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,Z7707,(R u1 Z4 1)⟩,⟨Z694,(R Z4916 u48 48),Z694,Z694⟩,⟨Z1762,(R Z5642 u63 63),Z1762,Z1762⟩,⟨(R u113 Z2508 113),Z6949,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z155,Z3756,Z155,Z155⟩,⟨Z1003,(R (R Z5074 u84 84) u87 87),Z1003,Z1003⟩,⟨(R u45 Z1873 45),Z5990,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2708 113),Z7139,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4171 u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1355,(R (R Z5233 u62 62) u87 87),Z1355,Z1355⟩,⟨Z2154,Z6372,Z2154,Z2154⟩,⟨Z3044,Z7381,Z3044,Z3044⟩⟩,⟨⟨Z547,(R Z4506 u62 62),Z547,Z547⟩,⟨(R u29 Z1483 29),(R Z5437 u86 86),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2281,Z6768,Z2281,Z2281⟩,⟨Z3373,Z7512,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,Z7746,(R u65 Z31 65)⟩,⟨(R Z771 u80 80),(R Z4946 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1815,(R (R Z5701 u48 48) u63 63),Z1815,Z1815⟩,⟨(R u49 Z2524 49),Z6987,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3823,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1117 u24 24),(R (R Z5113 u62 62) u87 87),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1961,(R Z6110 u80 80),Z1961,Z1961⟩,⟨Z2806,Z7202,Z2806,Z2806⟩⟩,⟨⟨Z472,(R Z4246 u62 62),Z472,Z472⟩,⟨Z1388,(R Z5283 u62 62),Z1388,Z1388⟩,⟨Z2183,Z6514,Z2183,Z2183⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7417 u80 80),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z568,(R Z4592 u103 103),Z568,Z568⟩,⟨(R u32 (R u29 Z1503 29) 32),(R (R Z5492 u62 62) u86 86),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u109 Z2316 109),Z6801,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3427,Z7532,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,Z7808,(R u65 Z64 65)⟩,⟨Z883,Z5012,Z883,Z883⟩,⟨Z1832,(R Z5800 u62 62),Z1832,Z1832⟩,⟨(R u113 Z2556 113),Z7054,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4054,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1287 93),(R Z5163 u62 62),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1987,Z6210,Z1987,Z1987⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7257,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z499,(R (R Z4306 u62 62) u84 84),Z499,Z499⟩,⟨Z1411,(R (R (R Z5326 u63 63) u84 84) u86 86),Z1411,Z1411⟩,⟨Z2212,Z6606,Z2212,Z2212⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7447 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z593,(R (R Z4632 u48 48) u103 103),Z593,Z593⟩,⟨(R u93 Z1595 93),(R (R Z5546 u48 48) u87 87),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2358 109),Z6840,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3471,Z7553,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3713,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z954,(R Z5041 u63 63),Z954,Z954⟩,⟨Z1854,(R (R (R Z5837 u62 62) u63 63) u103 103),Z1854,Z1854⟩,⟨(R u113 Z2612 113),Z7090,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4104 u48 48),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1330,(R (R Z5194 u84 84) u87 87),Z1330,Z1330⟩,⟨(R u120 Z2073 120),(R Z6326 u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2990,Z7315,Z2990,Z2990⟩⟩,⟨⟨Z522,(R (R Z4401 u48 48) u87 87),Z522,Z522⟩,⟨(R u60 Z1429 60),(R Z5376 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2244,(R Z6716 u80 80),Z2244,Z2244⟩,⟨Z3323,(R Z7475 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4691 u63 63),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1723,(R Z5593 u48 48),Z1723,Z1723⟩,⟨(R u109 Z2424 109),Z6872,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3527,Z7607,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,Z7718,(R u65 Z19 65)⟩,⟨(R Z718 u80 80),Z4927,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1782,(R Z5664 u103 103),Z1782,Z1782⟩,⟨(R u113 Z2512 113),Z6953,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3773,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1011 u24 24),(R Z5079 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1920 u103 103),Z6010,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2720 113),Z7147,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z429,(R Z4187 u63 63),Z429,Z429⟩,⟨Z1359,(R Z5242 u48 48),Z1359,Z1359⟩,⟨Z2158,Z6410,Z2158,Z2158⟩,⟨(R Z3049 u124 124),(R Z7401 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z555,Z4555,Z555,Z555⟩,⟨(R u93 Z1487 93),(R (R Z5449 u48 48) u86 86),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2290,(R Z6779 u80 80),Z2290,Z2290⟩,⟨Z3382,Z7516,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,Z7757,(R u1 Z36 1)⟩,⟨Z776,(R (R Z4965 u63 63) u86 86),Z776,Z776⟩,⟨Z1820,(R Z5759 u62 62),Z1820,Z1820⟩,⟨(R u49 Z2528 49),Z7001,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1165,(R Z5125 u62 62),Z1165,Z1165⟩,⟨Z1969,Z6127,Z1969,Z1969⟩,⟨(R (R Z2812 u56 56) u63 63),Z7207,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨Z479,(R Z4252 u63 63),Z479,Z479⟩,⟨Z1393,(R (R Z5290 u62 62) u103 103),Z1393,Z1393⟩,⟨Z2187,Z6535,Z2187,Z2187⟩,⟨(R u60 Z3067 60),(R Z7421 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z573,(R Z4604 u48 48),Z573,Z573⟩,⟨(R u93 Z1532 93),(R (R Z5498 u63 63) u86 86),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2320 109),Z6810,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3451,Z7536,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,Z7835,(R u65 Z68 65)⟩,⟨Z901,(R Z5016 u48 48),Z901,Z901⟩,⟨Z1836,(R Z5806 u63 63),Z1836,Z1836⟩,⟨(R u49 Z2576 49),(R Z7074 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z288 72),Z4070,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1307,(R (R Z5170 u62 62) u103 103),Z1307,Z1307⟩,⟨Z2003,Z6267,Z2003,Z2003⟩,⟨(R u113 Z2921 113),(R Z7293 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z503,(R Z4322 u86 86),Z503,Z503⟩,⟨Z1416,(R Z5342 u84 84),Z1416,Z1416⟩,⟨Z2223,Z6619,Z2223,Z2223⟩,⟨(R Z3207 u128 128),(R Z7454 u80 80),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z600,(R (R Z4647 u63 63) u103 103),Z600,Z600⟩,⟨(R u64 (R u32 Z1625 32) 64),(R (R (R Z5561 u48 48) u87 87) u103 103),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u109 Z2362 109),Z6848,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3491,Z7559,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z962,(R (R Z5049 u48 48) u62 62),Z962,Z962⟩,⟨Z1858,(R (R Z5852 u62 62) u63 63),Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z7097,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z380 72),Z4122,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1342,(R (R Z5200 u84 84) u103 103),Z1342,Z1342⟩,⟨(R u45 Z2084 45),(R Z6341 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2995 u124 124),Z7323,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z531,(R (R Z4414 u62 62) u87 87),Z531,Z531⟩,⟨Z1442,(R Z5383 u84 84),Z1442,Z1442⟩,⟨(R u60 Z2252 60),Z6734,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3335,(R Z7481 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4704 u48 48) u62 62),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1734,(R Z5616 u63 63),Z1734,Z1734⟩,⟨(R (R Z2484 u80 80) u128 128),Z6887,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3533,Z7623,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,Z7734,(R u65 Z23 65)⟩,⟨Z722,(R Z4932 u48 48),Z722,Z722⟩,⟨Z1788,Z5673,Z1788,Z1788⟩,⟨(R u113 Z2516 113),Z6957,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3795,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u29 Z1044 29),(R (R Z5087 u63 63) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,Z6051,Z1940,Z1940⟩,⟨(R (R Z2755 u56 56) u62 62),Z7165,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4198 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,(R Z5256 u62 62),Z1368,Z1368⟩,⟨Z2162,Z6430,Z2162,Z2162⟩,⟨(R u60 Z3055 60),(R Z7405 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z560,(R Z4560 u103 103),Z560,Z560⟩,⟨(R u93 Z1492 93),(R (R Z5471 u62 62) u86 86),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2294 u124 124),(R Z6786 u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3390,Z7520,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,Z7771,(R u1 Z40 1)⟩,⟨(R u32 Z789 32),(R (R Z4977 u62 62) u87 87),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨Z1824,(R (R Z5767 u63 63) u103 103),Z1824,Z1824⟩,⟨(R u49 Z2532 49),Z7014,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z244,Z3866,Z244,Z244⟩,⟨(R Z1171 u24 24),(R Z5137 u63 63),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1974,Z6138,Z1974,Z1974⟩,⟨(R u120 Z2867 120),Z7240,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z486,(R Z4274 u84 84),Z486,Z486⟩,⟨Z1400,(R Z5297 u63 63),Z1400,Z1400⟩,⟨Z2197,Z6550,Z2197,Z2197⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7437 u80 80),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z578,(R Z4619 u63 63),Z578,Z578⟩,⟨(R u32 (R u29 Z1554 29) 32),(R Z5515 u87 87),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u109 Z2326 109),Z6830,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,Z7541,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3689,Z87,Z87⟩,⟨(R (R Z931 u84 84) u86 86),(R Z5027 u62 62),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1845,(R Z5817 u103 103),Z1845,Z1845⟩,⟨(R u49 Z2588 49),(R Z7080 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z314,Z4087,Z314,Z314⟩,⟨Z1316,(R Z5177 u63 63),Z1316,Z1316⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6305 u80 80),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2942,(R Z7305 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z508,(R (R Z4351 u48 48) u86 86),Z508,Z508⟩,⟨(R u60 (R u32 Z1420 32) 60),(R (R Z5347 u48 48) u84 84),(R u60 (R u32 Z1420 32) 60),(R u60 (R u32 Z1420 32) 60)⟩,⟨Z2233,Z6658,Z2233,Z2233⟩,⟨(R Z3258 u128 128),(R Z7459 u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z607,(R Z4666 u62 62),Z607,Z607⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5571 u63 63) u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2393 45),Z6856,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3500,Z7582,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3725,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z986 u84 84),Z5063,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1862,(R (R (R Z5868 u48 48) u62 62) u63 63),Z1862,Z1862⟩,⟨(R u60 Z2643 60),Z7102,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4130 u86 86),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1346,(R Z5216 u86 86),Z1346,Z1346⟩,⟨(R u109 Z2116 109),Z6350,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3002 60),Z7360,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z538,(R Z4450 u48 48),Z538,Z538⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R Z5407 u63 63) u84 84),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R Z2264 u48 48),Z6743,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3351,Z7491,Z3351,Z3351⟩⟩,⟨⟨Z671,(R (R Z4708 u48 48) u63 63),Z671,Z671⟩,⟨Z1749,(R Z5626 u103 103),Z1749,Z1749⟩,⟨(R u49 Z2490 49),(R Z6936 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3539,Z7691,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,Z7741,(R u65 Z27 65)⟩,⟨Z747,(R Z4939 u84 84),Z747,Z747⟩,⟨Z1801,(R (R Z5682 u48 48) u103 103),Z1801,Z1801⟩,⟨(R u113 Z2520 113),Z6966,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3811,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1105,(R (R Z5101 u63 63) u86 86),Z1105,Z1105⟩,⟨Z1949,Z6070,Z1949,Z1949⟩,⟨(R u120 Z2774 120),(R Z7188 u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z465,(R Z4233 u48 48),Z465,Z465⟩,⟨Z1382,(R Z5276 u63 63),Z1382,Z1382⟩,⟨Z2177,Z6498,Z2177,Z2177⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7409 u80 80),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z564,(R Z4583 u62 62),Z564,Z564⟩,⟨(R u93 Z1499 93),(R (R (R Z5483 u48 48) u86 86) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2312 45),Z6793,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3413,Z7525,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,Z7785,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4986 u48 48),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1828,(R (R Z5781 u48 48) u62 62),Z1828,Z1828⟩,⟨(R u113 Z2552 113),Z7029,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z269 u8 8),(R Z3954 u48 48),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1260 29),(R Z5155 u62 62),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1982,Z6156,Z1982,Z1982⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7245,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z492,(R (R Z4282 u84 84) u103 103),Z492,Z492⟩,⟨Z1407,(R (R Z5305 u48 48) u62 62),Z1407,Z1407⟩,⟨Z2207,Z6578,Z2207,Z2207⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7441 u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z583,(R Z4627 u103 103),Z583,Z583⟩,⟨(R u29 Z1565 29),(R Z5522 u87 87),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2336 45),Z6835,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3463,Z7546,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,(R (R Z5034 u62 62) u103 103),Z936,Z936⟩,⟨Z1849,(R (R Z5826 u62 62) u103 103),Z1849,Z1849⟩,⟨(R u113 Z2602 113),Z7086,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z320,Z4099,Z320,Z320⟩,⟨Z1323,(R (R Z5185 u48 48) u62 62),Z1323,Z1323⟩,⟨Z2067,(R Z6311 u80 80),Z2067,Z2067⟩,⟨(R u60 Z2962 60),Z7311,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z512,(R (R Z4367 u63 63) u86 86),Z512,Z512⟩,⟨(R u32 Z1424 32),(R (R Z5362 u63 63) u84 84),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2239,Z6682,Z2239,Z2239⟩,⟨Z3263,(R Z7466 u80 80),Z3263,Z3263⟩⟩,⟨⟨(R Z614 u80 80),(R Z4675 u48 48),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5579 u48 48) u62 62) u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2411 109),Z6861,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3506,Z7592,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3737,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z993,(R Z5068 u48 48),Z993,Z993⟩,⟨Z1867,(R Z5970 u80 80),Z1867,Z1867⟩,⟨(R u120 Z2666 120),Z7122,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4162,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1351,(R Z5225 u87 87),Z1351,Z1351⟩,⟨Z2146,Z6365,Z2146,Z2146⟩,⟨Z3037,Z7370,Z3037,Z3037⟩⟩,⟨⟨Z543,(R Z4467 u63 63),Z543,Z543⟩,⟨(R u29 Z1477 29),(R (R Z5422 u86 86) u87 87),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2273,Z6756,Z2273,Z2273⟩,⟨Z3359,Z7495,Z3359,Z3359⟩⟩,⟨⟨Z686,(R Z4905 u84 84),Z686,Z686⟩,⟨Z1756,(R Z5633 u48 48),Z1756,Z1756⟩,⟨(R u49 Z2498 49),(R Z6942 u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3563,Z7699,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,Z7708,(R u1 Z5 1)⟩,⟨Z695,(R Z4919 u62 62),Z695,Z695⟩,⟨Z1763,(R (R Z5645 u48 48) u62 62),Z1763,Z1763⟩,⟨(R u113 Z2509 113),Z6950,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z161,Z3763,Z161,Z161⟩,⟨Z1004,(R Z5075 u84 84),Z1004,Z1004⟩,⟨(R u45 Z1886 45),Z5998,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2713 113),Z7140,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4172 u48 48),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1356,(R (R Z5234 u63 63) u87 87),Z1356,Z1356⟩,⟨Z2155,Z6378,Z2155,Z2155⟩,⟨(R Z3046 u124 124),Z7390,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z548,(R Z4507 u62 62),Z548,Z548⟩,⟨(R u93 Z1484 93),(R (R Z5438 u48 48) u86 86),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2283,Z6770,Z2283,Z2283⟩,⟨Z3375,Z7513,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,Z7748,(R u65 Z32 65)⟩,⟨(R Z772 u80 80),(R (R Z4947 u48 48) u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1817 u103 103),(R (R Z5707 u62 62) u63 63),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2525 49),Z6989,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3824,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1119 u24 24),(R (R Z5114 u63 63) u87 87),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1962,Z6113,Z1962,Z1962⟩,⟨(R (R Z2808 u56 56) u63 63),Z7204,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨Z475,(R Z4247 u62 62),Z475,Z475⟩,⟨Z1390,(R Z5284 u63 63),Z1390,Z1390⟩,⟨Z2184,Z6518,Z2184,Z2184⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7418 u80 80),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z570,Z4599,Z570,Z570⟩,⟨(R u29 Z1505 29),(R (R Z5493 u63 63) u86 86),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2317 109),Z6802,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3432,Z7533,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,Z7810,(R u65 Z65 65)⟩,⟨Z894,(R Z5013 u103 103),Z894,Z894⟩,⟨Z1833,(R Z5801 u63 63),Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R Z7068 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z282,Z4056,Z282,Z282⟩,⟨(R u93 Z1292 93),(R Z5164 u63 63),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1996,Z6214,Z1996,Z1996⟩,⟨(R (R u120 Z2887 120) u128 128),Z7266,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z500,(R (R Z4308 u62 62) u84 84),Z500,Z500⟩,⟨Z1412,(R (R Z5331 u84 84) u87 87),Z1412,Z1412⟩,⟨Z2215,Z6610,Z2215,Z2215⟩,⟨Z3202,(R Z7448 u80 80),Z3202,Z3202⟩⟩,⟨⟨Z594,(R (R Z4642 u62 62) u103 103),Z594,Z594⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5551 u87 87) u103 103),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u109 Z2359 109),Z6841,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3472,Z7554,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3715,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z957,(R Z5042 u48 48),Z957,Z957⟩,⟨Z1855,(R Z5838 u48 48),Z1855,Z1855⟩,⟨(R u113 Z2613 113),Z7091,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4114 u62 62),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1331,(R Z5196 u84 84),Z1331,Z1331⟩,⟨(R u72 Z2074 72),(R Z6330 u80 80),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2991,Z7316,Z2991,Z2991⟩⟩,⟨⟨Z524,(R (R Z4402 u48 48) u87 87),Z524,Z524⟩,⟨(R u32 Z1430 32),(R (R Z5377 u48 48) u84 84),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u60 Z2245 60),Z6717,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3325,(R Z7476 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4692 u63 63),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1729,Z5608,Z1729,Z1729⟩,⟨Z2472,Z6874,Z2472,Z2472⟩,⟨Z3528,Z7608,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,Z7720,(R u65 Z20 65)⟩,⟨(R Z719 u80 80),Z4928,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1783,(R Z5667 u48 48),Z1783,Z1783⟩,⟨(R u113 Z2513 113),Z6954,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z165,Z3774,Z165,Z165⟩,⟨Z1013,(R Z5081 u84 84),Z1013,Z1013⟩,⟨Z1924,Z6018,Z1924,Z1924⟩,⟨Z2731,Z7152,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),(R Z4188 u63 63),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R Z5245 u62 62),Z1360,Z1360⟩,⟨Z2159,Z6414,Z2159,Z2159⟩,⟨(R Z3050 u124 124),(R Z7402 u80 80),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z556,Z4556,Z556,Z556⟩,⟨(R u93 Z1489 93),(R (R Z5452 u62 62) u86 86),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2291 u124 124),(R Z6780 u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3384,Z7517,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,Z7761,(R u1 Z37 1)⟩,⟨Z778,(R Z4969 u87 87),Z778,Z778⟩,⟨Z1821,(R Z5760 u63 63),Z1821,Z1821⟩,⟨(R u49 Z2529 49),Z7003,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R Z5126 u63 63),Z1167,Z1167⟩,⟨Z1971,Z6130,Z1971,Z1971⟩,⟨(R u120 Z2815 120),Z7208,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z480,(R (R Z4254 u84 84) u86 86),Z480,Z480⟩,⟨Z1394,(R (R Z5291 u63 63) u103 103),Z1394,Z1394⟩,⟨Z2188,Z6538,Z2188,Z2188⟩,⟨(R u60 Z3068 60),(R Z7434 u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z574,(R Z4614 u62 62),Z574,Z574⟩,⟨(R u93 Z1533 93),(R (R (R Z5501 u48 48) u62 62) u86 86),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2321 109),Z6812,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3452,Z7537,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,Z7844,(R u65 Z69 65)⟩,⟨Z906,(R Z5019 u62 62),Z906,Z906⟩,⟨Z1837,(R (R Z5809 u48 48) u62 62),Z1837,Z1837⟩,⟨(R u49 Z2578 49),(R Z7076 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z291,Z4071,Z291,Z291⟩,⟨Z1309,(R (R Z5171 u63 63) u103 103),Z1309,Z1309⟩,⟨Z2030,Z6274,Z2030,Z2030⟩,⟨(R u113 Z2928 113),(R Z7296 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z504,(R Z4336 u86 86),Z504,Z504⟩,⟨(R u60 Z1417 60),(R Z5343 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2224,Z6630,Z2224,Z2224⟩,⟨(R Z3208 u128 128),(R Z7455 u80 80),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z601,Z4651,Z601,Z601⟩,⟨(R u32 (R Z1627 u24 24) 32),(R (R (R Z5565 u63 63) u87 87) u103 103),(R u32 (R Z1627 u24 24) 32),(R u32 (R Z1627 u24 24) 32)⟩,⟨(R u109 Z2363 109),Z6849,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3493,Z7561,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3721,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R Z5050 u48 48) u63 63),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1859,(R (R Z5855 u48 48) u62 62),Z1859,Z1859⟩,⟨(R u113 Z2617 113),Z7098,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4124,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1343,(R (R Z5203 u48 48) u84 84),Z1343,Z1343⟩,⟨(R u45 Z2090 45),(R Z6342 u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2996 u124 124),Z7343,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z533,Z4422,Z533,Z533⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R Z5385 u48 48) u84 84),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u60 Z2256 60),Z6735,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3337,(R Z7484 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4705 u48 48) u63 63),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1735,Z5619,Z1735,Z1735⟩,⟨(R (R Z2485 u80 80) u128 128),Z6903,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3534,Z7625,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,Z7735,(R u65 Z24 65)⟩,⟨Z724,(R Z4935 u62 62),Z724,Z724⟩,⟨Z1789,Z5674,Z1789,Z1789⟩,⟨(R u113 Z2517 113),Z6961,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3799,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u29 Z1056 29),(R Z5096 u86 86),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1943,Z6058,Z1943,Z1943⟩,⟨(R Z2757 u56 56),Z7174,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4202,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1377,(R Z5269 u103 103),Z1377,Z1377⟩,⟨Z2171,Z6438,Z2171,Z2171⟩,⟨(R u60 Z3056 60),(R Z7406 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z561,(R Z4571 u48 48),Z561,Z561⟩,⟨(R u93 Z1493 93),(R (R Z5472 u63 63) u86 86),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),(R Z6787 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3401,Z7522,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,Z7773,(R u1 Z41 1)⟩,⟨(R (R Z799 u8 8) u48 48),(R (R Z4978 u63 63) u87 87),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨Z1825,(R Z5769 u48 48),Z1825,Z1825⟩,⟨(R u113 Z2549 113),Z7022,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R Z1172 u24 24),Z5148,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1976,Z6146,Z1976,Z1976⟩,⟨(R u120 Z2869 120),Z7241,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z488,(R Z4275 u84 84),Z488,Z488⟩,⟨Z1402,(R Z5298 u48 48),Z1402,Z1402⟩,⟨Z2198,Z6554,Z2198,Z2198⟩,⟨(R u60 Z3072 60),(R Z7438 u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z579,(R Z4620 u63 63),Z579,Z579⟩,⟨(R u32 (R u29 Z1555 29) 32),(R (R Z5516 u48 48) u87 87),(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u109 Z2328 109),Z6831,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,Z7542,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3690,Z88,Z88⟩,⟨(R (R Z932 u84 84) u86 86),(R Z5028 u63 63),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1846,(R (R Z5818 u48 48) u103 103),Z1846,Z1846⟩,⟨(R u49 Z2589 49),Z7082,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z315,(R Z4092 u103 103),Z315,Z315⟩,⟨Z1318,(R Z5178 u48 48),Z1318,Z1318⟩,⟨(R (R (R Z2054 u8 8) u48 48) u56 56),(R Z6306 u80 80),(R (R (R Z2054 u8 8) u48 48) u56 56),(R (R (R Z2054 u8 8) u48 48) u56 56)⟩,⟨Z2946,Z7307,Z2946,Z2946⟩⟩,⟨⟨Z509,(R (R Z4352 u48 48) u86 86),Z509,Z509⟩,⟨Z1421,(R (R Z5350 u62 62) u84 84),Z1421,Z1421⟩,⟨Z2235,Z6674,Z2235,Z2235⟩,⟨(R Z3259 u128 128),(R Z7461 u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z611,(R Z4667 u62 62),Z611,Z611⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5572 u48 48) u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2395 45),Z6857,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3501,Z7583,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3729,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z988 u87 87),Z5064,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1864,Z5935,Z1864,Z1864⟩,⟨(R u60 Z2648 60),Z7103,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4138,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1347,(R (R Z5217 u48 48) u86 86),Z1347,Z1347⟩,⟨(R u109 Z2122 109),Z6358,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3009 60),Z7362,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z539,(R Z4451 u48 48),Z539,Z539⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z5410 u48 48) u62 62) u84 84),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨Z2269,Z6753,Z2269,Z2269⟩,⟨Z3352,Z7492,Z3352,Z3352⟩⟩,⟨⟨Z682,(R (R Z4730 u62 62) u63 63),Z682,Z682⟩,⟨Z1750,(R (R Z5627 u48 48) u103 103),Z1750,Z1750⟩,⟨(R u49 Z2493 49),(R Z6937 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3540,Z7692,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,Z7742,(R u65 Z28 65)⟩,⟨Z748,(R Z4940 u84 84),Z748,Z748⟩,⟨(R Z1812 u103 103),(R Z5688 u48 48),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2521 113),Z6982,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3813,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1112,(R (R Z5107 u87 87) u103 103),Z1112,Z1112⟩,⟨Z1951,Z6078,Z1951,Z1951⟩,⟨(R Z2785 u86 86),(R Z7191 u80 80),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z466,(R Z4234 u48 48),Z466,Z466⟩,⟨Z1383,Z5278,Z1383,Z1383⟩,⟨Z2178,Z6502,Z2178,Z2178⟩,⟨(R u60 Z3060 60),(R Z7412 u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z565,(R Z4587 u63 63),Z565,Z565⟩,⟨Z1500,(R (R (R Z5487 u63 63) u86 86) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2313 109),Z6795,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3417,Z7526,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,Z7789,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4990 u63 63),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1829,(R (R Z5782 u48 48) u63 63),Z1829,Z1829⟩,⟨(R u113 Z2553 113),Z7032,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4050,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1261 29),(R Z5156 u63 63),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1983,Z6189,Z1983,Z1983⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7248,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z496,(R (R Z4294 u48 48) u84 84),Z496,Z496⟩,⟨Z1408,(R (R Z5306 u48 48) u63 63),Z1408,Z1408⟩,⟨Z2209,Z6582,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7442 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z585,(R Z4628 u103 103),Z585,Z585⟩,⟨(R u29 Z1567 29),(R (R Z5527 u48 48) u87 87),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2338 45),Z6836,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3465,Z7548,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z941,(R (R Z5035 u63 63) u103 103),Z941,Z941⟩,⟨Z1850,(R (R Z5827 u63 63) u103 103),Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z7087,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4100,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1327,(R (R Z5186 u48 48) u63 63),Z1327,Z1327⟩,⟨(R u120 Z2070 120),(R Z6314 u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2978,Z7312,Z2978,Z2978⟩⟩,⟨⟨Z515,(R (R Z4368 u63 63) u86 86),Z515,Z515⟩,⟨(R u32 Z1425 32),(R Z5373 u84 84),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2240,Z6683,Z2240,Z2240⟩,⟨Z3317,(R Z7468 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z616 u80 80),(R Z4676 u48 48),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5580 u48 48) u63 63) u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2412 109),Z6863,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3508,Z7599,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3738,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z997,(R Z5071 u62 62),Z997,Z997⟩,⟨Z1868,Z5974,Z1868,Z1868⟩,⟨(R (R Z2678 u84 84) u124 124),Z7130,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4167,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1352,(R (R Z5227 u87 87) u103 103),Z1352,Z1352⟩,⟨Z2150,Z6366,Z2150,Z2150⟩,⟨Z3038,Z7371,Z3038,Z3038⟩⟩,⟨⟨Z544,Z4491,Z544,Z544⟩,⟨(R u29 Z1478 29),(R (R (R Z5423 u86 86) u87 87) u103 103),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2275,Z6758,Z2275,Z2275⟩,⟨Z3361,Z7496,Z3361,Z3361⟩⟩,⟨⟨Z688,Z4911,Z688,Z688⟩,⟨Z1759,(R Z5637 u63 63),Z1759,Z1759⟩,⟨(R u49 Z2505 49),(R Z6944 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3564,Z7701,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3574,Z7710,(R u1 Z12 1)⟩,⟨Z696,(R Z4920 u63 63),Z696,Z696⟩,⟨Z1765,(R (R Z5646 u48 48) u63 63),Z1765,Z1765⟩,⟨(R u113 Z2510 113),Z6951,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z162 u8 8),Z3765,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1005,(R Z5076 u84 84),Z1005,Z1005⟩,⟨(R u109 Z1906 109),Z6002,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),Z7145,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4182 u62 62),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1357,Z5235,Z1357,Z1357⟩,⟨Z2156,Z6382,Z2156,Z2156⟩,⟨(R Z3047 u124 124),(R Z7398 u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z550,(R Z4511 u63 63),Z550,Z550⟩,⟨(R u93 Z1485 93),(R (R Z5441 u62 62) u86 86),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2286,Z6771,Z2286,Z2286⟩,⟨Z3376,Z7514,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,Z7752,(R u65 Z34 65)⟩,⟨(R Z773 u80 80),(R (R Z4961 u48 48) u86 86),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1818,(R Z5753 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2526 49),Z6993,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z218,Z3825,Z218,Z218⟩,⟨(R Z1121 u24 24),Z5117,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1963,Z6115,Z1963,Z1963⟩,⟨(R (R Z2809 u56 56) u63 63),Z7205,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z476,(R Z4250 u63 63),Z476,Z476⟩,⟨Z1391,(R Z5286 u103 103),Z1391,Z1391⟩,⟨Z2185,Z6527,Z2185,Z2185⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7419 u80 80),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z571,(R Z4602 u48 48),Z571,Z571⟩,⟨(R u29 Z1506 29),(R (R Z5494 u48 48) u86 86),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2318 109),Z6807,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3433,Z7534,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,Z7825,(R u65 Z66 65)⟩,⟨Z895,Z5014,Z895,Z895⟩,⟨Z1834,(R Z5802 u48 48),Z1834,Z1834⟩,⟨(R u113 Z2558 113),(R Z7069 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4058 u84 84),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1293 93),(R Z5166 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1999,Z6250,Z1999,Z1999⟩,⟨Z2893,Z7285,Z2893,Z2893⟩⟩,⟨⟨Z501,(R (R Z4310 u63 63) u84 84),Z501,Z501⟩,⟨Z1413,(R (R (R Z5332 u84 84) u87 87) u103 103),Z1413,Z1413⟩,⟨Z2217,Z6614,Z2217,Z2217⟩,⟨(R Z3205 u128 128),(R Z7451 u80 80),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z595,(R (R Z4643 u62 62) u103 103),Z595,Z595⟩,⟨(R u32 Z1612 32),(R Z5552 u87 87),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u109 Z2360 109),Z6842,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3488,Z7555,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z959,(R Z5045 u62 62),Z959,Z959⟩,⟨Z1856,(R (R Z5845 u48 48) u62 62),Z1856,Z1856⟩,⟨(R u113 Z2614 113),Z7092,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4115 u62 62),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1333,(R Z5198 u84 84),Z1333,Z1333⟩,⟨(R u120 (R u72 Z2075 72) 120),(R Z6334 u80 80),(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R Z2993 u124 124),Z7317,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z525,(R (R Z4403 u48 48) u87 87),Z525,Z525⟩,⟨(R u60 (R u32 Z1431 32) 60),(R (R Z5380 u62 62) u84 84),(R u60 (R u32 Z1431 32) 60),(R u60 (R u32 Z1431 32) 60)⟩,⟨Z2246,Z6720,Z2246,Z2246⟩,⟨Z3327,(R Z7477 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4702 u48 48) u62 62),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1730,(R Z5609 u103 103),Z1730,Z1730⟩,⟨(R Z2482 u128 128),Z6876,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3530,Z7609,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,Z7725,(R u65 Z21 65)⟩,⟨(R Z720 u80 80),(R Z4929 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1786,(R Z5670 u62 62),Z1786,Z1786⟩,⟨(R u113 Z2514 113),Z6955,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z166 u8 8),Z3793,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1014 u24 24),(R (R Z5083 u48 48) u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1936,(R Z6042 u80 80),Z1936,Z1936⟩,⟨Z2734,Z7158,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),(R Z4190 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R Z5246 u63 63),Z1362,Z1362⟩,⟨Z2160,Z6418,Z2160,Z2160⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7403 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z557,(R Z4557 u103 103),Z557,Z557⟩,⟨(R u93 Z1490 93),(R (R Z5453 u63 63) u86 86),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2292 u124 124),(R Z6782 u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3385,Z7518,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,Z7769,(R u1 Z38 1)⟩,⟨(R u32 Z780 32),(R (R Z4971 u87 87) u103 103),(R u32 Z780 32),(R u32 Z780 32)⟩,⟨Z1822,(R Z5762 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2530 49),Z7010,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1169 u24 24),(R Z5133 u48 48),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1972,Z6131,Z1972,Z1972⟩,⟨(R u120 Z2818 120),Z7209,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z481,(R (R Z4256 u84 84) u86 86),Z481,Z481⟩,⟨Z1395,(R Z5293 u48 48),Z1395,Z1395⟩,⟨Z2189,Z6542,Z2189,Z2189⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7435 u80 80),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z576,(R Z4615 u62 62),Z576,Z576⟩,⟨(R u93 Z1536 93),(R (R (R Z5502 u48 48) u63 63) u86 86),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2322 109),Z6813,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3454,Z7539,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,Z7846,(R u65 Z70 65)⟩,⟨Z907,(R Z5020 u63 63),Z907,Z907⟩,⟨Z1838,(R (R Z5810 u48 48) u63 63),Z1838,Z1838⟩,⟨(R u49 Z2579 49),(R Z7077 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z298 u86 86),Z4074,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1310,(R Z5173 u48 48),Z1310,Z1310⟩,⟨Z2031,(R Z6294 u80 80),Z2031,Z2031⟩,⟨(R u113 Z2933 113),(R Z7298 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z506,(R (R Z4338 u86 86) u103 103),Z506,Z506⟩,⟨(R u32 Z1418 32),(R Z5345 u84 84),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2225,Z6634,Z2225,Z2225⟩,⟨Z3209,(R Z7457 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z605,(R Z4655 u48 48),Z605,Z605⟩,⟨Z1659,(R Z5566 u87 87),Z1659,Z1659⟩,⟨(R u109 Z2364 109),Z6850,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3495,Z7562,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z5056 u62 62) u63 63),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1860,(R (R Z5856 u48 48) u63 63),Z1860,Z1860⟩,⟨Z2628,Z7099,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z383 72),(R Z4126 u84 84),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1344,(R (R Z5206 u62 62) u84 84),Z1344,Z1344⟩,⟨(R u109 Z2110 109),(R Z6343 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2998 u124 124),Z7345,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z534,(R Z4438 u103 103),Z534,Z534⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R (R Z5392 u48 48) u84 84) u103 103),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u60 Z2258 60),Z6737,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3339,(R Z7486 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4706 u48 48) u63 63),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1736,(R Z5620 u48 48),Z1736,Z1736⟩,⟨(R (R Z2486 u80 80) u128 128),Z6918,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3536,Z7688,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,Z7738,(R u65 Z25 65)⟩,⟨Z729,(R Z4936 u63 63),Z729,Z729⟩,⟨Z1791,(R Z5675 u48 48),Z1791,Z1791⟩,⟨(R u113 Z2518 113),Z6962,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3800,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z5097 u48 48) u86 86),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1946,Z6059,Z1946,Z1946⟩,⟨(R u120 Z2762 120),Z7177,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z455,Z4218,Z455,Z455⟩,⟨Z1380,(R Z5272 u48 48),Z1380,Z1380⟩,⟨Z2173,Z6443,Z2173,Z2173⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7407 u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z562,(R Z4572 u48 48),Z562,Z562⟩,⟨(R u93 Z1494 93),(R (R Z5476 u48 48) u86 86),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2298 45),(R Z6790 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3408,Z7523,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,Z7774,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4979,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1826,(R Z5773 u63 63),Z1826,Z1826⟩,⟨(R u113 Z2550 113),Z7025,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z256,Z3875,Z256,Z256⟩,⟨(R Z1173 u24 24),(R Z5149 u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1978,Z6150,Z1978,Z1978⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7242,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z489,(R Z4276 u84 84),Z489,Z489⟩,⟨Z1403,(R Z5301 u62 62),Z1403,Z1403⟩,⟨Z2199,Z6570,Z2199,Z2199⟩,⟨(R u60 Z3076 60),(R Z7439 u80 80),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z580,(R Z4624 u103 103),Z580,Z580⟩,⟨(R u32 (R u29 Z1556 29) 32),(R (R Z5519 u62 62) u87 87),(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨Z2329,Z6833,Z2329,Z2329⟩,⟨Z3460,Z7543,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z933 u84 84),(R Z5030 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1847,(R (R Z5822 u63 63) u103 103),Z1847,Z1847⟩,⟨(R u49 Z2590 49),Z7084,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z316,Z4094,Z316,Z316⟩,⟨Z1321,(R Z5181 u62 62),Z1321,Z1321⟩,⟨(R (R (R Z2055 u8 8) u48 48) u56 56),(R Z6307 u80 80),(R (R (R Z2055 u8 8) u48 48) u56 56),(R (R (R Z2055 u8 8) u48 48) u56 56)⟩,⟨(R u60 Z2950 60),Z7309,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z510,(R (R Z4362 u62 62) u86 86),Z510,Z510⟩,⟨(R u60 Z1422 60),(R Z5353 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2237,Z6678,Z2237,Z2237⟩,⟨(R Z3260 u128 128),(R Z7462 u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4671 u63 63),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5575 u62 62) u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2397 45),Z6858,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3503,Z7585,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z991,(R Z5065 u103 103),Z991,Z991⟩,⟨Z1865,Z5954,Z1865,Z1865⟩,⟨(R Z2651 u56 56),Z7118,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4158 u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1348,(R (R Z5220 u62 62) u86 86),Z1348,Z1348⟩,⟨Z2136,Z6359,Z2136,Z2136⟩,⟨Z3015,Z7363,Z3015,Z3015⟩⟩,⟨⟨Z541,(R Z4452 u48 48),Z541,Z541⟩,⟨(R u29 Z1473 29),(R (R (R Z5411 u48 48) u63 63) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2270,Z6754,Z2270,Z2270⟩,⟨Z3353,Z7493,Z3353,Z3353⟩⟩,⟨⟨Z684,(R (R Z4731 u62 62) u63 63),Z684,Z684⟩,⟨Z1752,(R (R Z5630 u62 62) u103 103),Z1752,Z1752⟩,⟨(R u49 Z2494 49),(R Z6938 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3542,Z7695,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,Z7743,(R u65 Z29 65)⟩,⟨Z750,(R Z4942 u84 84),Z750,Z750⟩,⟨(R Z1813 u103 103),(R Z5693 u48 48),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2522,Z6984,Z2522,Z2522⟩⟩,⟨⟨Z194,Z3818,Z194,Z194⟩,⟨Z1114,(R Z5109 u87 87),Z1114,Z1114⟩,⟨Z1957,Z6082,Z1957,Z1957⟩,⟨Z2787,(R Z7199 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z469,(R Z4235 u48 48),Z469,Z469⟩,⟨Z1384,Z5279,Z1384,Z1384⟩,⟨Z2180,Z6506,Z2180,Z2180⟩,⟨(R u60 Z3061 60),(R Z7413 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z566,(R Z4588 u63 63),Z566,Z566⟩,⟨(R u32 (R u29 Z1501 29) 32),(R Z5488 u86 86),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u109 Z2314 109),Z6798,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3422,Z7529,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,Z7797,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4992,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1830,(R (R Z5788 u62 62) u63 63),Z1830,Z1830⟩,⟨(R u113 Z2554 113),Z7039,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z273 u8 8),Z4051,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u93 Z1281 93),(R Z5157 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1984,Z6191,Z1984,Z1984⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7249,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z497,(R (R Z4295 u48 48) u84 84),Z497,Z497⟩,⟨Z1409,(R (R Z5312 u62 62) u63 63),Z1409,Z1409⟩,⟨Z2210,Z6586,Z2210,Z2210⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7444 u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z588,(R (R Z4630 u48 48) u103 103),Z588,Z588⟩,⟨(R u93 Z1591 93),(R (R Z5531 u63 63) u87 87),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2356 109),Z6837,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3467,Z7550,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3710,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z942,(R Z5037 u48 48),Z942,Z942⟩,⟨Z1852,(R (R (R Z5830 u48 48) u62 62) u103 103),Z1852,Z1852⟩,⟨(R u113 Z2604 113),Z7088,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4102 u48 48),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1328,(R (R Z5192 u62 62) u63 63),Z1328,Z1328⟩,⟨(R u72 Z2071 72),(R Z6315 u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2979,Z7313,Z2979,Z2979⟩⟩,⟨⟨Z518,(R Z4370 u87 87),Z518,Z518⟩,⟨(R u60 (R u32 Z1426 32) 60),(R (R Z5374 u84 84) u103 103),(R u60 (R u32 Z1426 32) 60),(R u60 (R u32 Z1426 32) 60)⟩,⟨Z2241,Z6684,Z2241,Z2241⟩,⟨Z3319,(R Z7472 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z617 u80 80),(R Z4686 u62 62),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5586 u62 62) u63 63) u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2420 109),Z6869,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3510,Z7600,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z139,Z3739,Z139,Z139⟩,⟨Z998,(R Z5072 u63 63),Z998,Z998⟩,⟨Z1869,Z5978,Z1869,Z1869⟩,⟨Z2681,Z7137,Z2681,Z2681⟩⟩,⟨⟨Z406,(R Z4169 u48 48),Z406,Z406⟩,⟨Z1353,(R Z5229 u87 87),Z1353,Z1353⟩,⟨Z2151,Z6367,Z2151,Z2151⟩,⟨Z3042,Z7374,Z3042,Z3042⟩⟩,⟨⟨Z545,(R Z4495 u48 48),Z545,Z545⟩,⟨(R u29 Z1479 29),(R (R Z5425 u86 86) u87 87),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2277,Z6765,Z2277,Z2277⟩,⟨Z3363,Z7497,Z3363,Z3363⟩⟩,⟨⟨Z689,Z4912,Z689,Z689⟩,⟨Z1760,(R Z5638 u48 48),Z1760,Z1760⟩,⟨(R u113 Z2506 113),Z6946,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,Z7703,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29693 ok29693)
