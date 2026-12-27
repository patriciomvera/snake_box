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
private def s38078 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1007723) (lf 7969885230639977381902) (lf 57349)) (node (lf 1302683) (lf 89620801503262) (lf 1302683) (lf 1302683)) (node (lf 125907840344261) (lf 1144026463994478632) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810643) (lf 138004682096672) (lf 1810643) (lf 1810643))) (node (node (lf 13356032135) (lf 3391773) (lf 9002902903167637831702) (lf 13356032135)) (node (lf 127005875298439) (lf 1135017065582231619) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668971721) (lf 9298167918430513791028) (lf 128107668971721) (lf 128107668971721)) (node (lf 123709890961617) (lf 1130537660042870852) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1712265) (lf 3211591) (lf 6789149506826970382372) (lf 1712265)) (node (lf 103916265447573) (lf 109961363914776) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750412361) (lf 9298167936022699835476) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781959) (lf 8707502788712033533960) (lf 16577781959) (lf 16577781959))) (node (node (lf 84023517546408279781031942) (lf 3482023) (lf 7674728341350577111096) (lf 84023517546408279781031942)) (node (lf 12416614552) (lf 10603560990) (lf 12416614552) (lf 12416614552)) (node (lf 103367511432038939215151174) (lf 1130512367651176462) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329415253) (lf 6051171644292049518604) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1204363) (lf 1148555360443678942) (lf 828743699054985236) (lf 1204363)) (node (lf 990895282651873428) (lf 1335340) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98531217821732469624815622) (lf 13422362668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510321741) (lf 1062939682415673380) (lf 6510321741) (lf 6510321741))) (node (node (lf 900803497552822404) (lf 3260709) (lf 1071946878649925664) (lf 900803497552822404)) (node (lf 89464347826474012186542088) (lf 117653516173379) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1053954476615417994) (lf 112163608428616) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1876163) (lf 1130538759688732742) (lf 1876163) (lf 1876163))) (node (node (lf 46731190509587) (lf 3457359) (lf 9076626836764408348708) (lf 46731190509587)) (node (lf 34638441930791) (lf 954846689524039704) (lf 34638441930791) (lf 34638441930791)) (node (lf 1712329) (lf 828747552714588168) (lf 1712329) (lf 1712329)) (node (lf 16040943819) (lf 936823494652723208) (lf 16040943819) (lf 16040943819))) (node (node (lf 6715326495144419672198) (lf 3359103) (lf 7674737355146901635140) (lf 6715326495144419672198)) (node (lf 2056383) (lf 117658348077086) (lf 2056383) (lf 2056383)) (node (lf 9076770979996205891734) (lf 936833944576983060) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041811574325428) (lf 7969732107153134878732) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 7674728321559367811092) (lf 4630814725)) (node (lf 18144022470681) (lf 918834384642531382) (lf 18144022470681) (lf 18144022470681)) (node (lf 44535120453641) (lf 12214255662) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980353229) (lf 1130537658029604902) (lf 16980353229) (lf 16980353229))) (node (node (lf 9887797112474035109892) (lf 3359023) (lf 1098979471933243424) (lf 9887797112474035109892)) (node (lf 11142112669538808283150) (lf 85772107743256) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 112713566560397) (lf 16912449614) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047258149) (lf 1130531064315183192) (lf 7047258149) (lf 7047258149))) (node (node (lf 117110136283283) (lf 3490135) (lf 8781587017975575740452) (lf 117110136283283)) (node (lf 135802102669491) (lf 1134992876326158364) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610133) (lf 1130538755527983112) (lf 64327403610133) (lf 64327403610133)) (node (lf 61030076637231) (lf 8560036922513145774088) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 31338296188949) (lf 918817891968114712) (lf 9002947965552190685254) (lf 31338296188949)) (node (lf 16980091061) (lf 5234868264) (lf 16980091061) (lf 16980091061)) (node (lf 5973385289) (lf 1130511268676403222) (lf 5973385289) (lf 5973385289)) (node (lf 135805189939383) (lf 9076842996352382992396) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4764803079) (lf 3326221) (lf 7305649325995941199894) (lf 4764803079)) (node (lf 88255274378863047984037892) (lf 14362001475) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614661) (lf 100067638165556) (lf 114912455614661) (lf 114912455614661)) (node (lf 15101321375) (lf 1130534360702631992) (lf 15101321375) (lf 15101321375))) (node (node (lf 9961448981879698046982) (lf 3522871) (lf 972891874627551264) (lf 9961448981879698046982)) (node (lf 29140480991253) (lf 918817891967893528) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523139599) (lf 963880277192065096) (lf 44535523139599) (lf 44535523139599)) (node (lf 1892455) (lf 1099008061853302892) (lf 1892455) (lf 1892455))) (node (node (lf 7822230220957885309060) (lf 3195235) (lf 8560118003799113007142) (lf 7822230220957885309060)) (node (lf 9076653868811560468630) (lf 138548935098396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 1044920335097200652) (lf 134704470204565) (lf 134704470204565)) (node (lf 1941737) (lf 7674737322161552801800) (lf 1941737) (lf 1941737))) (node (node (lf 119309428007063) (lf 918841536836894748) (lf 9076897092324469669996) (lf 119309428007063)) (node (lf 614467) (lf 14362001448) (lf 614467) (lf 614467)) (node (lf 1008925627905638600) (lf 107762541953056) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 7986683961) (lf 6789140487533087719438) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 155659) (lf 2056427) (lf 7969930266636251168782) (lf 155659)) (node (lf 18143888187405) (lf 1008893184392585246) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289221) (lf 1135023662652096552) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827027) (lf 135250333057056) (lf 1827027) (lf 1827027))) (node (node (lf 40134926082057) (lf 3522845) (lf 8560262110191096102934) (lf 40134926082057)) (node (lf 1035927981061849222) (lf 954875276826345539) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7969930299079227113608) (lf 12214452278) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 123709958095056) (lf 936857582399258694) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 3422724115) (lf 3342663) (lf 7969741127546529169444) (lf 3422724115)) (node (lf 134702591025301) (lf 117657945423896) (lf 134702591025301) (lf 134702591025301)) (node (lf 1513254010252525640) (lf 129752774959212) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1908841) (lf 7305577260705321746440) (lf 1908841) (lf 1908841))) (node (node (lf 87421443301511) (lf 3375481) (lf 8560181064089500958776) (lf 87421443301511)) (node (lf 417835) (lf 6715425577628246376478) (lf 417835) (lf 417835)) (node (lf 103367511432038389123694614) (lf 1044920335231418382) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329169461) (lf 8559955859918876213260) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1597587) (lf 9408965512754617893054) (lf 1107966880112705556) (lf 1597587)) (node (lf 18144022421519) (lf 123151745310764) (lf 18144022421519) (lf 18144022421519)) (node (lf 1035945575462789314) (lf 14362001452) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8389369941) (lf 1130511269750145062) (lf 8389369941) (lf 8389369941))) (node (node (lf 2885804043) (lf 3227943) (lf 882796790993436704) (lf 2885804043)) (node (lf 3154468875) (lf 139646433083459) (lf 3154468875) (lf 3154468875)) (node (lf 42336231399437) (lf 123158724870216) (lf 42336231399437) (lf 42336231399437)) (node (lf 1892547) (lf 1044949473161969744) (lf 1892547) (lf 1892547))) (node (node (lf 46732801155093) (lf 3244369) (lf 8560172045895129923620) (lf 46732801155093)) (node (lf 30239992635415) (lf 8265096191712208519192) (lf 30239992635415) (lf 30239992635415)) (node (lf 7718215763) (lf 1130512367248523272) (lf 7718215763) (lf 7718215763)) (node (lf 59930564993069) (lf 1107960283042938888) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7896026205551489900678) (lf 3473791) (lf 9076689904751377694788) (lf 7896026205551489900678)) (node (lf 1400987) (lf 900806792127774750) (lf 1400987) (lf 1400987)) (node (lf 53332287348821) (lf 1044920335634071572) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800663) (lf 9002749775282748817420) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 8560226080294565445652) (lf 13221568645)) (node (lf 1297054836638056472) (lf 1135007169977540662) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 48933703852101) (lf 639022) (lf 48933703852101) (lf 48933703852101)) (node (lf 6510338135) (lf 1130512370469748792) (lf 6510338135) (lf 6510338135))) (node (node (lf 13758472331) (lf 3522863) (lf 1044942872669356064) (lf 13758472331)) (node (lf 1466419) (lf 86871619387416) (lf 1466419) (lf 1466419)) (node (lf 114912724033677) (lf 138552693194836) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852564549) (lf 1130537661385048152) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516071190661) (lf 3359067) (lf 8781623046772594769956) (lf 99516071190661)) (node (lf 101717107859607) (lf 10469359644) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 137998104789004) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13503584176538450182190) (lf 7305739390291907379208) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 48932092846101) (lf 963853888912908312) (lf 8560262142076933308496) (lf 48932092846101)) (node (lf 4228309039) (lf 918833285130780712) (lf 4228309039) (lf 4228309039)) (node (lf 5973286937) (lf 972859991139221526) (lf 5973286937) (lf 5973286937)) (node (lf 1112522164304265398) (lf 675618011578810382) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617434119) (lf 3260687) (lf 8707601875600417259542) (lf 2617434119)) (node (lf 125355399856260) (lf 15033983072) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311039013063) (lf 116560312827956) (lf 119311039013063) (lf 119311039013063)) (node (lf 1144037465621446814) (lf 891820486613844036) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 10671480971) (lf 3473723) (lf 1107999865461932064) (lf 10671480971)) (node (lf 64325255864341) (lf 1134990677302935576) (lf 64325255864341) (lf 64325255864341)) (node (lf 52232238784527) (lf 8265096218100487585864) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449927751) (lf 1108015258960576620) (lf 7449927751) (lf 7449927751))) (node (node (lf 30238650343447) (lf 3211625) (lf 9076689888258703278118) (lf 30238650343447)) (node (lf 31339772715033) (lf 8265042150715703230492) (lf 31339772715033) (lf 31339772715033)) (node (lf 9002984002601856041108) (lf 1130534357749841932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1990771) (lf 7969930263337716285448) (lf 1990771) (lf 1990771))) (node (node (lf 119309428007049) (lf 963856087936163868) (lf 119309428007049) (lf 119309428007049)) (node (lf 1663171) (lf 918844280247222312) (lf 1663171) (lf 1663171)) (node (lf 1008925627905540248) (lf 108862053597216) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852597337) (lf 7969732108252646506510) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1138821) (lf 1139548161054703836) (lf 8560262105793049591822) (lf 1138821)) (node (lf 51129237020685) (lf 1597480) (lf 51129237020685) (lf 51129237020685)) (node (lf 8412634141899923931268) (lf 1144037459110920232) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1728715) (lf 828752501791981604) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869319544422404) (lf 3473695) (lf 747687700647411744) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 1008918477656555596) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443753096) (lf 138550679928886) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 827459) (lf 1044943975603830854) (lf 827459) (lf 827459))) (node (node (lf 82814444134824463330082835) (lf 3391821) (lf 7231952429390097743908) (lf 82814444134824463330082835)) (node (lf 6936804533563976614036) (lf 900803493592891416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 1130481580922486792) (lf 123709085556937) (lf 123709085556937)) (node (lf 15638257865) (lf 6124994647185017716744) (lf 15638257865) (lf 15638257865))) (node (node (lf 118207768879239) (lf 3219847) (lf 8707800052675719594040) (lf 118207768879239)) (node (lf 1564861) (lf 100066161770526) (lf 1564861) (lf 1564861)) (node (lf 119311441649815) (lf 1071941932995690510) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461525) (lf 936825693675978764) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1409359877) (lf 1024097) (lf 7305649324896429572116) (lf 1409359877)) (node (lf 86441664369572614550798350) (lf 10939383854) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1035945575395639430) (lf 1008916274136809516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389369885) (lf 1130517866820010022) (lf 8389369885) (lf 8389369885))) (node (node (lf 11476770955) (lf 3375401) (lf 1071947978161569824) (lf 11476770955)) (node (lf 59926403915789) (lf 1135023662652096579) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 116561923440716) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925283) (lf 1071971070926241872) (lf 1925283) (lf 1925283))) (node (node (lf 83417800140907063963435012) (lf 3424597) (lf 8560181053094384680996) (lf 83417800140907063963435012)) (node (lf 93694038668630720082395158) (lf 711654505716105244) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295916691) (lf 1130522262853320712) (lf 14295916691) (lf 14295916691)) (node (lf 13429720636300764741676) (lf 7969732104954111623176) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13745439023113) (lf 89620398538776) (lf 9002947964452679057476) (lf 13745439023113)) (node (lf 1548349) (lf 7896161313535881281566) (lf 1548349) (lf 1548349)) (node (lf 53332287348809) (lf 1130534358286712852) (lf 53332287348809) (lf 53332287348809)) (node (lf 65428660084791) (lf 7674674273965792755724) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 11074183301) (lf 3293449) (lf 882787994900365334) (lf 11074183301)) (node (lf 303139) (lf 13691543628) (lf 303139) (lf 303139)) (node (lf 48933166948361) (lf 16912449582) (lf 48933166948361) (lf 48933166948361)) (node (lf 6376054863) (lf 1130517868027969592) (lf 6376054863) (lf 6376054863))) (node (node (lf 13758603405) (lf 3473717) (lf 1107993268392067104) (lf 13758603405)) (node (lf 12148170899) (lf 7895918115857467949080) (lf 12148170899) (lf 12148170899)) (node (lf 130305886822541) (lf 139652339056726) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241477) (lf 1062977065811017832) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108525670533) (lf 3490139) (lf 9003056033251550101540) (lf 117108525670533)) (node (lf 135801968418967) (lf 8264952078723155656732) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726246480931749908) (lf 1130504670935449612) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114718439) (lf 8707691939896383438856) (lf 17114718439) (lf 17114718439))) (node (node (lf 48932092846089) (lf 711654507528044572) (lf 8781713142954398154832) (lf 48932092846089)) (node (lf 8523341871) (lf 900819985864507432) (lf 8523341871) (lf 8523341871)) (node (lf 119311441764505) (lf 1098960780705824790) (lf 119311441764505) (lf 119311441764505)) (node (lf 7986913385) (lf 891790796242812942) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 10134560903) (lf 3195157) (lf 7305658333195195957270) (lf 10134560903)) (node (lf 30239724216359) (lf 17046986878) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125705) (lf 139650057355316) (lf 119310502125705) (lf 119310502125705)) (node (lf 6510321753) (lf 972885282054144068) (lf 6510321753) (lf 6510321753))) (node (node (lf 1171597) (lf 3547567) (lf 1062977062656868384) (lf 1171597)) (node (lf 93091568025198314593337364) (lf 83568118579224) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644900102929465414) (lf 1135019264605536332) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 6912794663) (lf 1130538762775740532) (lf 6912794663) (lf 6912794663))) (node (node (lf 47830836371475) (lf 3178861) (lf 9076734924254977064998) (lf 47830836371475)) (node (lf 3825639465) (lf 8265060165114212745244) (lf 3825639465) (lf 3825639465)) (node (lf 48934106587207) (lf 738668406630473742) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662547) (lf 9076734907762302648328) (lf 16443662547) (lf 16443662547))) (node (node (lf 972878684850667656) (lf 1144000075715338268) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 55531042086981) (lf 1008916274136809512) (lf 55531042086981) (lf 55531042086981)) (node (lf 761931) (lf 118755510911008) (lf 761931) (lf 761931)) (node (lf 860217) (lf 9002749776382260445198) (lf 860217) (lf 860217))))) (node (node (node (node (lf 1138823) (lf 9335178535360133824700) (lf 9076861011850404134926) (lf 1138823)) (node (lf 85837127663780156267462668) (lf 112163272884264) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 47834058006599) (lf 123151745138732) (lf 47834058006599) (lf 47834058006599)) (node (lf 1663131) (lf 891802894427799588) (lf 1663131) (lf 1663131))) (node (node (lf 13490004103) (lf 3277089) (lf 936838887815544864) (lf 13490004103)) (node (lf 31338833158153) (lf 1144026463994478659) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302214667) (lf 7896107283534492270646) (lf 5302214667) (lf 5302214667)) (node (lf 106994141370981130044981282) (lf 1071965573368102982) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 12013723795) (lf 3539277) (lf 8560118002699601379364) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 918817892102406168) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206733) (lf 85221278220296) (lf 15101206733) (lf 15101206733)) (node (lf 7449976939) (lf 738665108095631368) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615985488007) (lf 3441021) (lf 8707908139066776682552) (lf 100615985488007)) (node (lf 2056381) (lf 109961766567966) (lf 2056381) (lf 2056381)) (node (lf 135804116066455) (lf 1130494775867523092) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980628) (lf 6789140486433576091660) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 7674674278363839266836) (lf 2483134469)) (node (lf 999886538786652302) (lf 900818886352986164) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729259987013) (lf 1008923970718318636) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101304989) (lf 1062940781927301158) (lf 15101304989) (lf 15101304989))) (node (node (lf 7453250302387237781643) (lf 3440941) (lf 936849882931986464) (lf 7453250302387237781643)) (node (lf 90673421238057828838834188) (lf 1144031966183538774) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947084) (lf 139651667968076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1876069) (lf 1130537660848177232) (lf 1876069) (lf 1876069))) (node (node (lf 99516071190675) (lf 3359063) (lf 9076689887159191650340) (lf 99516071190675)) (node (lf 93696104730989123407757334) (lf 85764994301980) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 46734814781461) (lf 1130533257969762312) (lf 46734814781461) (lf 46734814781461)) (node (lf 15906676941) (lf 6789149491433807593480) (lf 15906676941) (lf 15906676941))) (node (node (lf 48930482233367) (lf 10939990040) (lf 9076861041537218084932) (lf 48930482233367)) (node (lf 4094009373) (lf 109955994976296) (lf 4094009373) (lf 4094009373)) (node (lf 5973401625) (lf 828747553654112278) (lf 5973401625) (lf 5973401625)) (node (lf 135805995245751) (lf 8560226075896518934540) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1105927) (lf 3178765) (lf 1107967979624333334) (lf 1105927)) (node (lf 1400995) (lf 639043) (lf 1400995) (lf 1400995)) (node (lf 57729796874249) (lf 117653516173358) (lf 57729796874249) (lf 57729796874249)) (node (lf 6375989279) (lf 1130531062167699512) (lf 6375989279) (lf 6375989279))) (node (node (lf 25840603750411) (lf 3408183) (lf 1062958370958917664) (lf 25840603750411)) (node (lf 8929043885775664726162) (lf 810731499300388888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132620) (lf 918844280381472840) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676901) (lf 1130537662458789992) (lf 15906676901) (lf 15906676901))) (node (node (lf 7822122132367603810436) (lf 3408225) (lf 9076861023945032040484) (lf 7822122132367603810436)) (node (lf 9076653869361651925158) (lf 10469621788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771141) (lf 936833944040112140) (lf 134704738771141) (lf 134704738771141)) (node (lf 1958125) (lf 7674728314962298044424) (lf 1958125) (lf 1958125))) (node (node (lf 101715094462613) (lf 10469531676) (lf 8781713156148537688168) (lf 101715094462613)) (node (lf 17114325151) (lf 13422362664) (lf 17114325151) (lf 17114325151)) (node (lf 123709622493385) (lf 137999849668640) (lf 123709622493385) (lf 123709622493385)) (node (lf 974937) (lf 1062927584633028622) (lf 974937) (lf 974937)))) (node (node (node (lf 11208351879) (lf 3277079) (lf 9002839852772854530070) (lf 11208351879)) (node (lf 88858040197222780681601030) (lf 918844288233209928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455598217) (lf 7822338320538517733428) (lf 114912455598217) (lf 114912455598217)) (node (lf 53332287299617) (lf 1062957274601717828) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1712271) (lf 3260741) (lf 1071986461069115424) (lf 1712271)) (node (lf 101716973740197) (lf 7896017195049270280216) (lf 101716973740197) (lf 101716973740197)) (node (lf 100949364644899552838074382) (lf 8265105227498765598796) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15638257831) (lf 6051171642093026263048) (lf 15638257831) (lf 15638257831))) (node (node (lf 84022336846697872777953286) (lf 3211631) (lf 8781713119864653971494) (lf 84022336846697872777953286)) (node (lf 12416630964) (lf 900806791724859422) (lf 12416630964) (lf 12416630964)) (node (lf 47834326425623) (lf 882790748645785614) (lf 47834326425623) (lf 47834326425623)) (node (lf 9224480056519836713138) (lf 8781713103371979554824) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 253979) (lf 10603749406) (lf 253979) (lf 253979)) (node (lf 97926681079912863791333380) (lf 954875276826345512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 680011) (lf 129752774836256) (lf 680011) (lf 680011)) (node (lf 2056315) (lf 7674674275065304383502) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 90117) (lf 2072827) (lf 8560181040999756775438) (lf 90117)) (node (lf 1269907) (lf 86866653634590) (lf 1269907) (lf 1269907)) (node (lf 112713432342661) (lf 117653516173352) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810635) (lf 134150821412896) (lf 1810635) (lf 1810635))) (node (node (lf 7305658333200028598407) (lf 3440925) (lf 7969930271034297679894) (lf 7305658333200028598407)) (node (lf 100066766635142) (lf 1144024264971190339) (lf 100066766635142) (lf 100066766635142)) (node (lf 119311039013001) (lf 9371954894725486215220) (lf 119311039013001) (lf 119311039013001)) (node (lf 1013431976714764496) (lf 1107993270875504708) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 114358739894408) (lf 3227975) (lf 7231871364596804927524) (lf 114358739894408)) (node (lf 134702859493557) (lf 112160387203096) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750395977) (lf 9372081013107238862932) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781927) (lf 666607513789169672) (lf 16577781927) (lf 16577781927))) (node (node (lf 87421443301523) (lf 3391859) (lf 8560172056890246201400) (lf 87421443301523)) (node (lf 1007677) (lf 1008893184392396830) (lf 1007677) (lf 1007677)) (node (lf 103366625961301253300994070) (lf 936833944174329870) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566549) (lf 6789041407241773760524) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1335435) (lf 1148555360443678910) (lf 882786895388737556) (lf 1335435)) (node (lf 990895282651873420) (lf 548908) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98531217821735768159698950) (lf 13690830892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389402717) (lf 828753601303609382) (lf 8389402717) (lf 8389402717))) (node (node (lf 1138699) (lf 3309861) (lf 1098968476816801824) (lf 1138699)) (node (lf 10920940896786378440712) (lf 123151745400899) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1679437) (lf 13422411848) (lf 1679437) (lf 1679437)) (node (lf 1876131) (lf 972891879123910736) (lf 1876131) (lf 1876131))) (node (node (lf 46732801122323) (lf 3539279) (lf 7305793448880598712356) (lf 46732801122323)) (node (lf 31339772698647) (lf 963853888912998424) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843409) (lf 1130504670667014152) (lf 1843409) (lf 1843409)) (node (lf 16040943787) (lf 972852292208558088) (lf 16040943787) (lf 16040943787))) (node (node (lf 7895918115861830975622) (lf 3383707) (lf 7969885260326791331908) (lf 7895918115861830975622)) (node (lf 1466539) (lf 123155906297886) (lf 1466539) (lf 1466539)) (node (lf 9076798002144061472918) (lf 936830094608564244) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 8560027917512914272268) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 8560172037099036901396) (lf 9463472261)) (node (lf 53328528793629) (lf 100060793167926) (lf 53328528793629) (lf 53328528793629)) (node (lf 57730333745223) (lf 100060793061422) (lf 57730333745223) (lf 57730333745223)) (node (lf 14832738461) (lf 882806692436803640) (lf 14832738461) (lf 14832738461))) (node (node (lf 9887797121270128132100) (lf 3408175) (lf 1107986671322202144) (lf 9887797121270128132100)) (node (lf 11142328850567594852390) (lf 7379400274593406222360) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886871693) (lf 17046683726) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852630117) (lf 1062968269717995608) (lf 7852630117) (lf 7852630117))) (node (node (lf 86321931657349) (lf 3539287) (lf 9002947946860493013028) (lf 86321931657349)) (node (lf 105015777091751) (lf 1144000075715117084) (lf 105015777091751) (lf 105015777091751)) (node (lf 51132995510293) (lf 1130481581190922252) (lf 51132995510293) (lf 51132995510293)) (node (lf 61029808201775) (lf 8707610875103090622472) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 48930482233365) (lf 918841536568459288) (lf 9076734941847163109446) (lf 48930482233365)) (node (lf 16980091037) (lf 123151745138728) (lf 16980091037) (lf 16980091037)) (node (lf 5973385241) (lf 936831194120192022) (lf 5973385241) (lf 5973385241)) (node (lf 1144050111280365782) (lf 8781713105571002810380) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1543626759) (lf 3162383) (lf 7674584207470803320854) (lf 1543626759)) (node (lf 88255274414891845003001860) (lf 14362894422) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119310502125765) (lf 109963242962996) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587351) (lf 1130537659237564472) (lf 17114587351) (lf 17114587351))) (node (node (lf 9961593097067773902854) (lf 3359035) (lf 1044949469739221024) (lf 9961593097067773902854)) (node (lf 33538930286629) (lf 963853888912687128) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232238784583) (lf 1008916274136858696) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449944167) (lf 1130537662727225452) (lf 7449944167) (lf 7449944167))) (node (node (lf 1237015) (lf 3309923) (lf 8707691956389057855526) (lf 1237015)) (node (lf 1515577) (lf 139648446742556) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406084) (lf 1130531059214909452) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1941713) (lf 7969885227341442498568) (lf 1941713) (lf 1941713))) (node (node (lf 101715094446217) (lf 89620667285532) (lf 101715094446217) (lf 101715094446217)) (node (lf 680003) (lf 15033172008) (lf 680003) (lf 680003)) (node (lf 8265118743802991411352) (lf 107760394469408) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 958569) (lf 7231862345302922264590) (lf 958569) (lf 958569))))) (node (node (node (node (lf 286739) (lf 2072701) (lf 8560226076996030562318) (lf 286739)) (node (lf 33537319477261) (lf 1134993975838007326) (lf 33537319477261) (lf 33537319477261)) (node (lf 125907840311429) (lf 1008923970718318632) (lf 125907840311429) (lf 125907840311429)) (node (lf 1827019) (lf 135248185573408) (lf 1827019) (lf 1827019))) (node (node (lf 9740061028098481635332) (lf 3359007) (lf 9003056025554968707094) (lf 9740061028098481635332)) (node (lf 1035927981061849222) (lf 954875284275494988) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560226109437932765320) (lf 116560447045686) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 123709958062288) (lf 1130517868967493702) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 5570207763) (lf 3424585) (lf 8560036937906308562980) (lf 5570207763)) (node (lf 134702859460773) (lf 123155503644696) (lf 134702859460773) (lf 134702859460773)) (node (lf 1513262256791076940) (lf 138005084799003) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 7047274537) (lf 7674512142180183867400) (lf 7047274537) (lf 7047274537))) (node (node (lf 100615985504407) (lf 3424633) (lf 9076689898154307928120) (lf 100615985504407)) (node (lf 417819) (lf 98966650126366) (lf 417819) (lf 417819)) (node (lf 119311441748167) (lf 1130531059349127182) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664576213) (lf 6051207673089068548108) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 7158066364012550996100) (lf 1040509) (lf 6125057704176870785044) (lf 7158066364012550996100)) (node (lf 34636831121431) (lf 1335342) (lf 34636831121431) (lf 34636831121431)) (node (lf 963880284776317062) (lf 15033172012) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6241820701) (lf 891803996086911014) (lf 6241820701) (lf 6241820701))) (node (node (lf 5033287691) (lf 3260711) (lf 936839987327189024) (lf 5033287691)) (node (lf 128654337392778) (lf 139651063988302) (lf 128654337392778) (lf 128654337392778)) (node (lf 51132727140421) (lf 138551887888456) (lf 51132727140421) (lf 51132727140421)) (node (lf 1892515) (lf 1130531063778312272) (lf 1892515) (lf 1892515))) (node (node (lf 29139004465157) (lf 3342673) (lf 9076680879959936892964) (lf 29139004465157)) (node (lf 65424633258007) (lf 8265105198911463276568) (lf 65424633258007) (lf 65424633258007)) (node (lf 5704933395) (lf 936833943771676680) (lf 5704933395) (lf 5704933395)) (node (lf 59930162339885) (lf 6125057697579801018376) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 7896026205551422750854) (lf 3506559) (lf 7969930296323065118788) (lf 7896026205551422750854)) (node (lf 2056363) (lf 918821190637289502) (lf 2056363) (lf 2056363)) (node (lf 48934106603593) (lf 1130531059751780372) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523800631) (lf 9076536751577721241612) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 10000375941) (lf 3178761) (lf 9076861015148939018260) (lf 10000375941)) (node (lf 10625756950164884652056) (lf 1144021519950659638) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 57729796874309) (lf 14227767342) (lf 57729796874309) (lf 57729796874309)) (node (lf 6510338127) (lf 936849882931986459) (lf 6510338127) (lf 6510338127))) (node (node (lf 112710479093899) (lf 3375413) (lf 1062957271447273504) (lf 112710479093899)) (node (lf 3691421747) (lf 7379409281792660979736) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323533) (lf 139652204838996) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852564517) (lf 1108004263508508699) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108257235077) (lf 3391835) (lf 9076770951952484466724) (lf 117108257235077)) (node (lf 135802102669479) (lf 85767141834780) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 738675560435449868) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13503516619794991923246) (lf 7674674271766769500168) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 31338296188937) (lf 963877532842246168) (lf 9002983999846767853648) (lf 31338296188937)) (node (lf 4228309023) (lf 954862082686615592) (lf 4228309023) (lf 4228309023)) (node (lf 103971162662587912732344344) (lf 1130531059885998102) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1144050110474928310) (lf 6051207674188580175886) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 4764917767) (lf 3326223) (lf 8781388851895389683734) (lf 4764917767)) (node (lf 1026919682161262724) (lf 16912769148) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107132035271) (lf 117659824472116) (lf 128107132035271) (lf 128107132035271)) (node (lf 1843297) (lf 1130512371275055172) (lf 1843297) (lf 1843297))) (node (node (lf 10671480967) (lf 3506491) (lf 1044953867785797664) (lf 10671480967)) (node (lf 64324987297813) (lf 10200924184) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028331806735) (lf 9298113886230101524552) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449927719) (lf 1130538762238869612) (lf 7449927719) (lf 7449927719))) (node (node (lf 47830836387863) (lf 3228009) (lf 8560226090190170095654) (lf 47830836387863)) (node (lf 3825655849) (lf 9371846795140289593372) (lf 3825655849) (lf 3825655849)) (node (lf 9003002017000365523092) (lf 1130537656284774412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913395) (lf 8560226073697495678984) (lf 7986913395) (lf 7986913395))) (node (node (lf 828746454143238280) (lf 963877533110681628) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1728707) (lf 109956397858856) (lf 1728707) (lf 1728707)) (node (lf 1008925627771322520) (lf 138001997414432) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 7852597305) (lf 8560027918612425900046) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1204357) (lf 1139548161054703804) (lf 8707908115977032499214) (lf 1204357)) (node (lf 85837127537679366701088780) (lf 109962102112296) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8412670170696942895236) (lf 376876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056403) (lf 882795697320525860) (lf 2056403) (lf 2056403))) (node (node (lf 9740205152083657170950) (lf 3490079) (lf 828752495148040224) (lf 9740205152083657170950)) (node (lf 31338833174537) (lf 1008918473160097859) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 139650191573046) (lf 1663051) (lf 1663051)) (node (lf 827427) (lf 1130531063107223622) (lf 827427) (lf 827427))) (node (node (lf 10134659219) (lf 3440973) (lf 7305739405685070168100) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 7822320290746845429784) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 698139315229851656) (lf 14027432137) (lf 14027432137)) (node (lf 15638241481) (lf 6789077433839769534472) (lf 15638241481) (lf 15638241481))) (node (node (lf 118209782161559) (lf 3375485) (lf 9076734934150581715000) (lf 118209782161559)) (node (lf 1548467) (lf 7379517371482252951582) (lf 1548467) (lf 1548467)) (node (lf 135804250415255) (lf 1130534357884059662) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461493) (lf 1062926485121400844) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2483101701) (lf 3162371) (lf 7674584206371291693076) (lf 2483101701)) (node (lf 86441664369572064459407374) (lf 12080930868) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1646665) (lf 1008918473160097836) (lf 1646665) (lf 1646665)) (node (lf 15101305045) (lf 1130522264866586662) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624254603) (lf 3457321) (lf 1107976775717404704) (lf 13624254603)) (node (lf 11068316684945203691532) (lf 1135023667417153620) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928551661581) (lf 117661435084876) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990851) (lf 1130534362313244752) (lf 1990851) (lf 1990851))) (node (node (lf 83418980732527781374738436) (lf 3473749) (lf 8707755005684329529380) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855654) (lf 86871887822876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134419) (lf 1044920334828765192) (lf 14430134419) (lf 14430134419)) (node (lf 16980484331) (lf 8560027915313891016712) (lf 16980484331) (lf 16980484331))) (node (node (lf 31337759301653) (lf 810731500307120152) (lf 9076734940747651481668) (lf 31337759301653)) (node (lf 4094074925) (lf 8265105202209998159902) (lf 4094074925) (lf 4094074925)) (node (lf 6510288983) (lf 1130537656821645332) (lf 6510288983) (lf 6510288983)) (node (lf 69826975031351) (lf 8560117989505461846028) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221666949) (lf 3326217) (lf 891795194289324054) (lf 13221666949)) (node (lf 319523) (lf 13690830915) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 17046683694) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523604055) (lf 972878684984377400) (lf 8523604055) (lf 8523604055))) (node (node (lf 112710479093893) (lf 3506485) (lf 936857579513495584) (lf 112710479093893)) (node (lf 16308936883) (lf 8264852997332330070040) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132676) (lf 138553498501216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638241445) (lf 1130533264412213352) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136348821) (lf 3539291) (lf 9076843009546522525732) (lf 117110136348821)) (node (lf 105015642742935) (lf 100066027552796) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400518164) (lf 882790748511567884) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139654017663206) (lf 9002839845076273135624) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 84628054252200188107210772) (lf 878288799225069596) (lf 9003074071839315427408) (lf 84628054252200188107210772)) (node (lf 8523341855) (lf 918834384642424872) (lf 8523341855) (lf 8523341855)) (node (lf 123709622509769) (lf 1130538756467507222) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986913369) (lf 936826793187606542) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 11208302727) (lf 3277077) (lf 7674674279463350894614) (lf 11208302727)) (node (lf 25841275035655) (lf 17046683715) (lf 25841275035655) (lf 25841275035655)) (node (lf 128106595147913) (lf 7527172400960118521908) (lf 128106595147913) (lf 128106595147913)) (node (lf 6510321745) (lf 1130522266879852612) (lf 6510321745) (lf 6510321745))) (node (node (lf 14026924173) (lf 3178821) (lf 1071984262045827104) (lf 14026924173)) (node (lf 93091568007182266614972436) (lf 1134990677302951960) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 100948774286038799349235726) (lf 1144026463994495052) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040927463) (lf 6051162634893771505672) (lf 16040927463) (lf 16040927463))) (node (node (lf 47832446984211) (lf 3195245) (lf 8560262118987189125158) (lf 47832446984211)) (node (lf 3825639449) (lf 8265096193911231774748) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254343) (lf 738668412469018638) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662515) (lf 8560262102494514708488) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878684850651272) (lf 89620801191966) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 46734412128261) (lf 1135017065582231592) (lf 46734412128261) (lf 46734412128261)) (node (lf 761883) (lf 127553751547936) (lf 761883) (lf 761883)) (node (lf 729145) (lf 9076536752677232869390) (lf 729145) (lf 729145))))) (node (node (node (node (lf 1204359) (lf 2089087) (lf 6051207677487115059220) (lf 1204359)) (node (lf 103914386137229) (lf 116561319460904) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217821735768226848834) (lf 12080021548) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9224371956932425629850) (lf 936838892849070116) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 10268778629) (lf 3178789) (lf 972867685371379744) (lf 10268778629)) (node (lf 57728185999397) (lf 1144026468625399884) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772262603) (lf 9371846809433940754486) (lf 15772262603) (lf 15772262603)) (node (lf 1892581) (lf 1130534361642156102) (lf 1892581) (lf 1892581))) (node (node (lf 14161207443) (lf 3359055) (lf 8707691955289546227748) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 7822338305145354944536) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712333) (lf 738675560167014408) (lf 1712333) (lf 1712333)) (node (lf 16040960235) (lf 747672307484590088) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171532423) (lf 3473789) (lf 9003056044246666379320) (lf 118208171532423)) (node (lf 1564851) (lf 112160789856286) (lf 1564851) (lf 1564851)) (node (lf 9076798002144061571270) (lf 1130504671472320532) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980596) (lf 7231862344203410636812) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4630618117) (lf 3260675) (lf 7969822183543728963604) (lf 4630618117)) (node (lf 999903581552459926) (lf 1008905279020490804) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 40136939708425) (lf 1144037459110920236) (lf 40136939708425) (lf 40136939708425)) (node (lf 14832804045) (lf 1130533259983028262) (lf 14832804045) (lf 14832804045))) (node (node (lf 1155085) (lf 3457325) (lf 972878680487821344) (lf 1155085)) (node (lf 25841409253391) (lf 1135030259721961539) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939107644646129676) (lf 14227767374) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315726437) (lf 1107999865797787728) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108257235091) (lf 3408215) (lf 7969930278730879074340) (lf 117108257235091)) (node (lf 93696104730988573316399126) (lf 10469310492) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327135158293) (lf 1130534357481406472) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980484301) (lf 7305658325498614562824) (lf 16980484301) (lf 16980484301))) (node (node (lf 31337759301641) (lf 10201096216) (lf 7969930297422576746566) (lf 31337759301641)) (node (lf 8389107757) (lf 123151745122344) (lf 8389107757) (lf 8389107757)) (node (lf 53332287332425) (lf 828744803063103510) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310323415) (lf 8781587004781436207116) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1006706695) (lf 3195149) (lf 6125057705276382412822) (lf 1006706695)) (node (lf 1466531) (lf 1597518) (lf 1466531) (lf 1466531)) (node (lf 57730333745161) (lf 123151745400878) (lf 57730333745161) (lf 57730333745161)) (node (lf 8523603999) (lf 1062950677531951160) (lf 8523603999) (lf 8523603999))) (node (node (lf 43432789794827) (lf 3424567) (lf 1071965570347876384) (lf 43432789794827)) (node (lf 1482805) (lf 819738698689347608) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 8265060189303468556360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443547845) (lf 1130538761970434152) (lf 16443547845) (lf 16443547845))) (node (node (lf 7822230220957885309074) (lf 3473761) (lf 9003083054849314373668) (lf 7822230220957885309074)) (node (lf 9076653869361651925142) (lf 116558702215196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307415701) (lf 1130517865075179532) (lf 119311307415701) (lf 119311307415701)) (node (lf 16040927441) (lf 7969876220142187741192) (lf 16040927441) (lf 16040927441))) (node (node (lf 119307280507029) (lf 13087506460) (lf 9003074085033454960744) (lf 119307280507029)) (node (lf 139650796011678) (lf 13690830888) (lf 139650796011678) (lf 139650796011678)) (node (lf 123709622493337) (lf 101165472088096) (lf 123709622493337) (lf 123709622493337)) (node (lf 974905) (lf 1071934784021987342) (lf 974905) (lf 974905)))) (node (node (node (lf 13355835527) (lf 3375385) (lf 7674737329858134196246) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 109956397858851) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906181) (lf 8265060178308352278580) (lf 128107668906181) (lf 128107668906181)) (node (lf 6510288929) (lf 1130533261996294212) (lf 6510288929) (lf 6510288929))) (node (node (lf 1155209) (lf 3293509) (lf 1108015258624950304) (lf 1155209)) (node (lf 134702322573477) (lf 100065759117336) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712209) (lf 9371954907919625748556) (lf 1712209) (lf 1712209)) (node (lf 16577847527) (lf 6124958618387998687240) (lf 16577847527) (lf 16577847527))) (node (node (lf 84023517438318590189256710) (lf 3285391) (lf 9076861025044543668262) (lf 84023517438318590189256710)) (node (lf 101717040857240) (lf 918821190502776862) (lf 101717040857240) (lf 101717040857240)) (node (lf 65426781003799) (lf 882783600545136654) (lf 65426781003799) (lf 65426781003799)) (node (lf 2007157) (lf 9003074032256896827400) (lf 2007157) (lf 2007157))) (node (node (lf 221203) (lf 13087522846) (lf 221203) (lf 221203)) (node (lf 97926681115941660810297348) (lf 963882476215304232) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1007699) (lf 138004547862560) (lf 1007699) (lf 1007699)) (node (lf 1024123) (lf 8560117990604973473806) (lf 1024123) (lf 1024123)))))) (node (node (node (node (node (lf 155653) (lf 2089211) (lf 8707754993589701623822) (lf 155653)) (node (lf 1269899) (lf 954849988058832926) (lf 1269899) (lf 1269899)) (node (lf 117111478853765) (lf 123151745400872) (lf 117111478853765) (lf 117111478853765)) (node (lf 2056413) (lf 138005084799008) (lf 2056413) (lf 2056413))) (node (node (lf 1122313) (lf 3473693) (lf 8560226081394077073430) (lf 1122313)) (node (lf 126456052375714) (lf 112161125417036) (lf 126456052375714) (lf 126456052375714)) (node (lf 128107668906121) (lf 109963377180726) (lf 128107668906121) (lf 128107668906121)) (node (lf 1013431976714764496) (lf 1130538759554515012) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1204243) (lf 3260743) (lf 7305658340891777351716) (lf 1204243)) (node (lf 101716973625493) (lf 10201186328) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396644407632502292552) (lf 9298167937122211463254) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 15503777959) (lf 6789068426640514777096) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615582834835) (lf 3506547) (lf 8707746009480191049784) (lf 100615582834835)) (node (lf 516147) (lf 10603577374) (lf 516147) (lf 516147)) (node (lf 103367511432038939215151126) (lf 936826796073680910) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566517) (lf 7674485122781442850828) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1597579) (lf 1148555360443547838) (lf 972858889278324756) (lf 1597579)) (node (lf 8117414155484147122316) (lf 1597484) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118210990497927) (lf 639020) (lf 118210990497927) (lf 118210990497927)) (node (lf 6510321693) (lf 1130504672680280102) (lf 6510321693) (lf 6510321693))) (node (node (lf 1006739467) (lf 3162407) (lf 1107975676205760544) (lf 1006739467)) (node (lf 1400875) (lf 138546787237955) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 116561655005256) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925351) (lf 972891876976427088) (lf 1925351) (lf 1925351))) (node (node (lf 29139004497941) (lf 3178833) (lf 7674728330355460833316) (lf 29139004497941)) (node (lf 65424767508519) (lf 1008889885857792024) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 882790748243132424) (lf 1728595) (lf 1728595)) (node (lf 9224444023324234301610) (lf 1044909887320227848) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7896026205551489900690) (lf 3408255) (lf 8560181070686570725444) (lf 7896026205551489900690)) (node (lf 1466523) (lf 138549069316126) (lf 1466523) (lf 1466523)) (node (lf 9076798001593970114710) (lf 1130517865612050452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896983) (lf 8707601870102859120652) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 7674737328758622568468) (lf 10000343173)) (node (lf 53328528793625) (lf 963877534855512118) (lf 53328528793625) (lf 53328528793625)) (node (lf 48933166964745) (lf 13422362670) (lf 48933166964745) (lf 48933166964745)) (node (lf 16980353181) (lf 1130511270958104632) (lf 16980353181) (lf 16980353181))) (node (node (lf 9887797121271134789636) (lf 3457327) (lf 891820483057057824) (lf 9887797121271134789636)) (node (lf 11142328850567594852366) (lf 711652306692849688) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510062301381) (lf 117661971955796) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693637) (lf 1130533263338471512) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516339658901) (lf 3178841) (lf 9076734923155465437220) (lf 99516339658901)) (node (lf 105015777091735) (lf 10469343260) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327672045589) (lf 1130484879725854732) (lf 64327672045589) (lf 64327672045589)) (node (lf 69826438094895) (lf 9002758780282980319240) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 31337759285257) (lf 107212584894488) (lf 8560262136579375169606) (lf 31337759285257)) (node (lf 138551150149788) (lf 12080021544) (lf 138551150149788) (lf 138551150149788)) (node (lf 6510288969) (lf 1130517865746268182) (lf 6510288969) (lf 6510288969)) (node (lf 1144050111280365750) (lf 9076861010750892507148) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 2617368583) (lf 3211535) (lf 7969732112650693017622) (lf 2617368583)) (node (lf 98967120789636) (lf 15033720928) (lf 98967120789636) (lf 98967120789636)) (node (lf 128106595147973) (lf 112162266251316) (lf 128106595147973) (lf 128106595147973)) (node (lf 14967038111) (lf 1130538758749208632) (lf 14967038111) (lf 14967038111))) (node (node (lf 9961593105863866925062) (lf 3391803) (lf 1062963868517138464) (lf 9961593105863866925062)) (node (lf 31339638464533) (lf 10200907800) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028331806791) (lf 1135017065582280776) (lf 61028331806791) (lf 61028331806791)) (node (lf 7047274567) (lf 1108015258624950299) (lf 7047274567) (lf 7047274567))) (node (node (lf 30238247673875) (lf 3342691) (lf 9002839861568947552294) (lf 30238247673875)) (node (lf 31339772813337) (lf 7527172387765978988572) (lf 31339772813337) (lf 31339772813337)) (node (lf 8117540287063797563540) (lf 1062934733606715404) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1908945) (lf 8560181037701221892104) (lf 1908945) (lf 1908945))) (node (node (lf 119307280490633) (lf 107212853329948) (lf 119307280490633) (lf 119307280490633)) (node (lf 1614019) (lf 16912449576) (lf 1614019) (lf 1614019)) (node (lf 1008925627905638552) (lf 138001863180320) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 958553) (lf 7305649321597894688782) (lf 958553) (lf 958553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389566573) (lf 8707800029585975410702) (lf 77978150488493595035746308)) (node (lf 51129505521677) (lf 1335336) (lf 51129505521677) (lf 51129505521677)) (node (lf 8412670172896167502018) (lf 1144031961552699432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2056415) (lf 138005219033120) (lf 2056415) (lf 2056415))) (node (node (lf 9740205143286557491204) (lf 3408159) (lf 9076861016248450646038) (lf 9740205143286557491204)) (node (lf 31338833174565) (lf 963882476215304259) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262138234951729288) (lf 117659958689846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 123709823844560) (lf 972886381565771846) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 3422740499) (lf 3457353) (lf 8707610890496253411364) (lf 3422740499)) (node (lf 134702859460757) (lf 138548666662936) (lf 134702859460757) (lf 134702859460757)) (node (lf 1513262256791076936) (lf 698134917183275016) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7047028777) (lf 7969660047360073564168) (lf 7047028777) (lf 7047028777))) (node (node (lf 118208171548823) (lf 3449251) (lf 7969930289725995352120) (lf 118208171548823)) (node (lf 1007667) (lf 810734799580200990) (lf 1007667) (lf 1007667)) (node (lf 122610110881991) (lf 1062934733740933134) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664576181) (lf 738667307118886924) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1089541) (lf 8523849825) (lf 6789140490831622602772) (lf 1089541)) (node (lf 34636831121423) (lf 548910) (lf 34636831121423) (lf 34636831121423)) (node (lf 1035937878814244998) (lf 16912449580) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389369933) (lf 1130512369261789222) (lf 8389369933) (lf 8389369933))) (node (node (lf 80396297311661228071944203) (lf 3309863) (lf 1044926379994693664) (lf 80396297311661228071944203)) (node (lf 24741897609229) (lf 963886874261880899) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 139651399532616) (lf 59928820162629) (lf 59928820162629)) (node (lf 1990891) (lf 1062963871671484496) (lf 1990891) (lf 1990891))) (node (node (lf 46731190509573) (lf 3375445) (lf 7674737337554715590692) (lf 46731190509573)) (node (lf 34638307581975) (lf 9371954879332323426328) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430150867) (lf 1130517864806744072) (lf 14430150867) (lf 14430150867)) (node (lf 68726792233005) (lf 6789140484234552836104) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1253401) (lf 702645109250031640) (lf 8560226106682844512324) (lf 1253401)) (node (lf 2056347) (lf 963857187447881758) (lf 2056347) (lf 2056347)) (node (lf 5973401685) (lf 1062934734143586324) (lf 5973401685) (lf 5973401685)) (node (lf 7986667575) (lf 7674593209172499939340) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11074117765) (lf 3211529) (lf 738672804677025814) (lf 11074117765)) (node (lf 1297089471455674392) (lf 13422362691) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 44535120437257) (lf 14362001454) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523620447) (lf 936849887965347896) (lf 8523620447) (lf 8523620447))) (node (node (lf 10537246853) (lf 3391797) (lf 1071964470836232224) (lf 10537246853)) (node (lf 7717969971) (lf 7526983234382605828120) (lf 7717969971) (lf 7717969971)) (node (lf 130306960629957) (lf 123159664394326) (lf 130306960629957) (lf 130306960629957)) (node (lf 6778560549) (lf 1108004263844298840) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136316053) (lf 3440987) (lf 8707908128071660404772) (lf 117110136316053)) (node (lf 135802102669463) (lf 98966515908636) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632852) (lf 1130494775330652172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503584176538181550126) (lf 7969822176946659196936) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 48930482233353) (lf 1134990677303123992) (lf 8707908152260916215888) (lf 48930482233353)) (node (lf 8523341879) (lf 1135006070465789992) (lf 8523341879) (lf 8523341879)) (node (lf 123709622509781) (lf 1062934734277804054) (lf 123709622509781) (lf 123709622509781)) (node (lf 9372058511608756486326) (lf 738668406630514702) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4765048839) (lf 3490067) (lf 9002749780780306956310) (lf 4765048839)) (node (lf 1026919682161262724) (lf 16912449603) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912455614601) (lf 123157382692916) (lf 114912455614601) (lf 114912455614601)) (node (lf 53332689952801) (lf 936856485035114564) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 86871016292486) (lf 3522875) (lf 1098997064119549984) (lf 86871016292486)) (node (lf 93089501971846011145191444) (lf 900803493190025240) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 43435743043599) (lf 9371909869724328706120) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986798663) (lf 1130537662861443182) (lf 7986798663) (lf 7986798663))) (node (node (lf 47832447000599) (lf 3309929) (lf 8707800042780114944038) (lf 47832447000599)) (node (lf 3825655833) (lf 918820091125661724) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834291348) (lf 85221680873486) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 111830139851395719213236274) (lf 8707800026287440527368) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 972861642219094152) (lf 1008895937198424092) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1613893) (lf 954873077803057192) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 114359611818016) (lf 778333) (lf 778333)) (node (lf 7852466233) (lf 8707601871202370748430) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 1335429) (lf 1139548161054572732) (lf 9003056021156922195982) (lf 1335429)) (node (lf 85837127663781805736280084) (lf 109955995164712) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412670172895966150788) (lf 112155286683692) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1728667) (lf 891802890870751259) (lf 1728667) (lf 1728667))) (node (node (lf 9740205152083657170948) (lf 3522847) (lf 882795691481792544) (lf 9740205152083657170948)) (node (lf 57728185999399) (lf 1135019264605519939) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302231115) (lf 7527172402059630149686) (lf 5302231115) (lf 5302231115)) (node (lf 843843) (lf 1062958374113345606) (lf 843843) (lf 843843))) (node (node (lf 12013707411) (lf 3457357) (lf 7674674287159932289060) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 7896107267041817853976) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432137) (lf 1130484879457419272) (lf 14027432137) (lf 14027432137)) (node (lf 128108541542600) (lf 7305586267904576503816) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 100615985488019) (lf 3391869) (lf 9002983986652628320312) (lf 100615985488019)) (node (lf 1548459) (lf 7527091324072197799966) (lf 1548459) (lf 1548459)) (node (lf 135804116164759) (lf 1098956382659313678) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664330421) (lf 1107962482066194444) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 7969732111551181389844) (lf 4630585349)) (node (lf 122606218043535) (lf 12080144436) (lf 122606218043535) (lf 122606218043535)) (node (lf 44535120453701) (lf 123151745400876) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101305037) (lf 1044926383417786406) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476787339) (lf 3375405) (lf 882806686598234144) (lf 11476787339)) (node (lf 11068532865973856059428) (lf 1144030862041055299) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344237589254090412032012) (lf 123158993305676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1990819) (lf 1098992666072973339) (lf 1990819) (lf 1990819))) (node (node (lf 83418980840614172431630340) (lf 3490133) (lf 8781541981979301953572) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 8264852999531353325596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 1130531058946473992) (lf 1744981) (lf 1744981)) (node (lf 15906726093) (lf 8707601867903835865096) (lf 15906726093) (lf 15906726093))) (node (node (lf 18143619768329) (lf 819738699561877528) (lf 8560262135479863541828) (lf 18143619768329)) (node (lf 4094074909) (lf 9298167906335885885470) (lf 4094074909) (lf 4094074909)) (node (lf 53332287348761) (lf 1130538756333289492) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310421719) (lf 8707691942095406694412) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13221798021) (lf 3358987) (lf 936831191234117654) (lf 13221798021)) (node (lf 1351843) (lf 13691805772) (lf 1351843) (lf 1351843)) (node (lf 57730333810761) (lf 109956397858862) (lf 57730333810761) (lf 57730333810761)) (node (lf 6376054815) (lf 1130522266074546232) (lf 6376054815) (lf 6376054815))) (node (node (lf 918820095354028164) (lf 3522869) (lf 972886377069330464) (lf 918820095354028164)) (node (lf 12282388627) (lf 9297870665461944008728) (lf 12282388627) (lf 12282388627)) (node (lf 8117504253868195217548) (lf 139653010145376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443613413) (lf 1071984265065775208) (lf 16443613413) (lf 16443613413))) (node (node (lf 117110136283269) (lf 3318163) (lf 8781713118765142343716) (lf 117110136283269)) (node (lf 135801968320663) (lf 109961632350236) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112149942421) (lf 1130511268005314572) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040960233) (lf 9076626821371245559816) (lf 16040960233) (lf 16040960233))) (node (node (lf 84628054252200188107210760) (lf 89620666974236) (lf 9076861048134287851600) (lf 84628054252200188107210760)) (node (lf 12819292319) (lf 963870381587218472) (lf 12819292319) (lf 12819292319)) (node (lf 123709622509721) (lf 90170355646496) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986913337) (lf 972855590743441422) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 13355786375) (lf 3162391) (lf 7969822184643240591382) (lf 13355786375)) (node (lf 30239724199943) (lf 17047249022) (lf 30239724199943) (lf 30239724199943)) (node (lf 119311039013061) (lf 900818886755680308) (lf 119311039013061) (lf 119311039013061)) (node (lf 6510321697) (lf 1044942876092203076) (lf 6510321697) (lf 6510321697))) (node (node (lf 1171593) (lf 3195205) (lf 1099005860212703264) (lf 1171593)) (node (lf 93091568025196665124454420) (lf 98966247473176) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 100949364644900102929465358) (lf 8265096220299510841420) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577798375) (lf 6789032397843495747592) (lf 16577798375) (lf 16577798375))) (node (node (lf 47832447049751) (lf 3244397) (lf 8707908129171172032550) (lf 47832447049751)) (node (lf 3825541145) (lf 86864505929758) (lf 3825541145) (lf 3825541145)) (node (lf 48934106488855) (lf 1130494775464869902) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 8707908112678497615880) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269787) (lf 10603487262) (lf 1269787) (lf 1269787)) (node (lf 97926681115943860034904130) (lf 1144024264971190312) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 778323) (lf 138004279394336) (lf 778323) (lf 778323)) (node (lf 7047159865) (lf 8560036925811680657422) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 1335431) (lf 8523800687) (lf 7674521155976508391444) (lf 1335431)) (node (lf 846763051944411276) (lf 138551552344104) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98530627489893313900199942) (lf 1008905279020367916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1810525) (lf 1130517866685792292) (lf 1810525) (lf 1810525))) (node (node (lf 13490004101) (lf 3195173) (lf 1044925280483049504) (lf 13490004101)) (node (lf 57727112224777) (lf 116553870327875) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 8265105215404137693238) (lf 13758980235) (lf 13758980235)) (node (lf 1925349) (lf 1098987168514752539) (lf 1925349) (lf 1925349))) (node (node (lf 7748434236364146507923) (lf 3408207) (lf 8781478931584518651940) (lf 7748434236364146507923)) (node (lf 1499191) (lf 9298077831044803428376) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 747682759421771784) (lf 15101206729) (lf 15101206729)) (node (lf 15906726091) (lf 828737101985218568) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782210711) (lf 3506557) (lf 9076861034940148318264) (lf 118209782210711)) (node (lf 1564843) (lf 10603839518) (lf 1564843) (lf 1564843)) (node (lf 8191327264458147414166) (lf 1130511268542185492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513849524) (lf 7305649320498383061004) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 2483200005) (lf 3293443) (lf 9002839851673342902292) (lf 2483200005)) (node (lf 999903581552459918) (lf 12214362166) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 48933703852103) (lf 12080021550) (lf 48933703852103) (lf 48933703852103)) (node (lf 16980353237) (lf 1130534359494672422) (lf 16980353237) (lf 16980353237))) (node (node (lf 42333143932939) (lf 3506477) (lf 1044936275599491104) (lf 42333143932939)) (node (lf 34637770711055) (lf 1144037459110920259) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114897932) (lf 14362001486) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7852597349) (lf 1130538760359821392) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516339626131) (lf 3424599) (lf 8560226089090658467876) (lf 99516339626131)) (node (lf 101717107957927) (lf 900805692213231644) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610181) (lf 1098963530357309448) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135037413930598604) (lf 7674593206973476683784) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 48929945346057) (lf 13087473688) (lf 8560226107782356140102) (lf 48929945346057)) (node (lf 8389107741) (lf 376872) (lf 8389107741) (lf 8389107741)) (node (lf 6510288981) (lf 1130504671606538262) (lf 6510288981) (lf 6510288981)) (node (lf 140204310323383) (lf 9002947933666353479692) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1543577607) (lf 3244301) (lf 6789140491931134230550) (lf 1543577607)) (node (lf 1351717) (lf 14227767363) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 1135030259721961518) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15101321431) (lf 1130533261190987832) (lf 15101321431) (lf 15101321431))) (node (node (lf 43433863536651) (lf 3473719) (lf 1098987168514752544) (lf 43433863536651)) (node (lf 31339638579237) (lf 10200875032) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898083468) (lf 9298077857433082495048) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443547813) (lf 1071986464089030764) (lf 16443547813) (lf 16443547813))) (node (node (lf 7822230218758660702340) (lf 3514795) (lf 9076870031144286797860) (lf 7822230218758660702340)) (node (lf 9076626847213796245654) (lf 117658213859356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771093) (lf 972862741059141644) (lf 134704738771093) (lf 134704738771093)) (node (lf 1958121) (lf 8560172030501967134728) (lf 1958121) (lf 1958121))) (node (node (lf 101715094462601) (lf 900827138327379996) (lf 9076861061328427384936) (lf 101715094462601)) (node (lf 565315) (lf 639016) (lf 565315) (lf 565315)) (node (lf 119311307448473) (lf 138001057775648) (lf 119311307448473) (lf 119311307448473)) (node (lf 7986815065) (lf 1107963581577822222) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 11208417415) (lf 3424537) (lf 7969885235038023893014) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 109962102161480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502109321) (lf 1008905279020580916) (lf 119310502109321) (lf 119310502109321)) (node (lf 6510223393) (lf 1071964473856475204) (lf 6510223393) (lf 6510223393))) (node (node (lf 14026907785) (lf 3342661) (lf 1108016358136594464) (lf 14026907785)) (node (lf 134702322573461) (lf 7379517368183718068248) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535523156041) (lf 1008923970718318670) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911047) (lf 6789041405042750504968) (lf 16040911047) (lf 16040911047))) (node (node (lf 84023517546404981246148614) (lf 3309935) (lf 9076897053841562697766) (lf 84023517546404981246148614)) (node (lf 101717040857240) (lf 86866653413406) (lf 101717040857240) (lf 101717040857240)) (node (lf 52232641372183) (lf 1130511268139532302) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566579) (lf 9076861008551869251592) (lf 8389566579) (lf 8389566579))) (node (node (lf 221195) (lf 918821190502998046) (lf 221195) (lf 221195)) (node (lf 97926681115943859833552900) (lf 1008918473160097832) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 104576584825608356753915930) (lf 130849265942555) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 9002893891570336563214) (lf 1040507) (lf 1040507)))))) (node (node (node (node (node (lf 286725) (lf 2056435) (lf 9002902898769591320590) (lf 286725)) (node (lf 1286173) (lf 1008895937332641822) (lf 1286173) (lf 1286173)) (node (lf 125908377247941) (lf 139646433083432) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810587) (lf 135247849324571) (lf 1810587) (lf 1810587))) (node (node (lf 22541666164741) (lf 3490077) (lf 9002947939163911618582) (lf 22541666164741)) (node (lf 126455045701766) (lf 112163272900684) (lf 126455045701766) (lf 126455045701766)) (node (lf 8560262142083443769540) (lf 112162400469046) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 123709958095064) (lf 936857584546742342) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1543675923) (lf 3293511) (lf 7674593222366639472676) (lf 1543675923)) (node (lf 134702591025317) (lf 116558433779736) (lf 134702591025317) (lf 134702591025317)) (node (lf 12396644407632502292552) (lf 9371954913417183887446) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9076870068535266164902) (lf 7231790284410349322248) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118207768879251) (lf 3252619) (lf 7674737348549831868472) (lf 118207768879251)) (node (lf 1007679) (lf 86866653462558) (lf 1007679) (lf 1007679)) (node (lf 103367511432038939215052822) (lf 1130517865209397262) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852433461) (lf 6051198665889813790732) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1335443) (lf 1148555359906676926) (lf 1098959680723746836) (lf 1335443)) (node (lf 1302559) (lf 10939383852) (lf 1302559) (lf 1302559)) (node (lf 127007083520135) (lf 14227767340) (lf 127007083520135) (lf 127007083520135)) (node (lf 6241820749) (lf 882796796832153638) (lf 6241820749) (lf 6241820749))) (node (node (lf 2885787659) (lf 3211559) (lf 828753594659684384) (lf 2885787659)) (node (lf 3154485291) (lf 138551552344142) (lf 3154485291) (lf 3154485291)) (node (lf 59928551710789) (lf 117661166649416) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990887) (lf 1130522267685158992) (lf 1990887) (lf 1990887))) (node (node (lf 46731190542357) (lf 3211601) (lf 7969876235535350530084) (lf 46731190542357)) (node (lf 65424767508503) (lf 1134990677303214104) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 1130511267736879112) (lf 5839167571) (lf 5839167571)) (node (lf 1941613) (lf 1098953083653980168) (lf 1941613) (lf 1941613))) (node (node (lf 7896026202252887867526) (lf 3441023) (lf 9002902928456405270596) (lf 7896026202252887867526)) (node (lf 2056371) (lf 139648580960286) (lf 2056371) (lf 2056371)) (node (lf 1777753) (lf 972858889278283796) (lf 1777753) (lf 1777753)) (node (lf 7986896951) (lf 8781388846397831544844) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 7969930269934786052116) (lf 11074084997)) (node (lf 53328528777241) (lf 1008906378532118582) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729259986953) (lf 13690830894) (lf 57729259986953) (lf 57729259986953)) (node (lf 1826911) (lf 891813891691561016) (lf 1826911) (lf 1826911))) (node (node (lf 10537246859) (lf 3506479) (lf 936856480001851424) (lf 10537246859)) (node (lf 91277957943849737030778894) (lf 6641539518842936737816) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306155323589) (lf 123159530176596) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693605) (lf 1130534362850115672) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108525703317) (lf 3277145) (lf 8560262117887677497380) (lf 117108525703317)) (node (lf 135802505339063) (lf 1008892084880769052) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135043605) (lf 85221546655756) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503584176538450182222) (lf 7231952413996934955016) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 48929945329673) (lf 954846689523949592) (lf 9076861042636729712710) (lf 48929945329673)) (node (lf 1564735) (lf 900818886352863272) (lf 1564735) (lf 1564735)) (node (lf 6510288921) (lf 972859988789911574) (lf 6510288921) (lf 6510288921)) (node (lf 1144050111280234678) (lf 6051198666989325418510) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 4764852231) (lf 3244303) (lf 8560027923010472411158) (lf 4764852231)) (node (lf 125356406513826) (lf 15033172035) (lf 125356406513826) (lf 125356406513826)) (node (lf 110514274869385) (lf 12080234548) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114587295) (lf 891820488761327684) (lf 17114587295) (lf 17114587295))) (node (node (lf 9961593105864873598982) (lf 3440955) (lf 1098992666072973344) (lf 9961593105864873598982)) (node (lf 64325255864357) (lf 918817891967926296) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523106831) (lf 1144024264971239496) (lf 44535523106831) (lf 44535523106831)) (node (lf 7047274535) (lf 1108015261108060268) (lf 7047274535) (lf 7047274535))) (node (node (lf 47830433718291) (lf 3178857) (lf 8707755006783841157158) (lf 47830433718291)) (node (lf 3825655861) (lf 900805692616146972) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406036) (lf 1130533258238197772) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 130857723298000) (lf 9002902895471056437256) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 119309428007061) (lf 954870333855924252) (lf 119309428007061) (lf 119309428007061)) (node (lf 1630403) (lf 17046683688) (lf 1630403) (lf 1630403)) (node (lf 977398781112287384) (lf 108856349032475) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 958521) (lf 7674584203072756809742) (lf 958521) (lf 958521))))) (node (node (node (node (lf 1106053) (lf 114852565098911132447113276) (lf 9002947934765865107470) (lf 1106053)) (node (lf 33537050976269) (lf 548904) (lf 33537050976269) (lf 33537050976269)) (node (lf 7822338331541218279556) (lf 1135030259721961512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826971) (lf 747687708499165220) (lf 1826971) (lf 1826971))) (node (node (lf 9740205152082650513412) (lf 3440927) (lf 9076897045045469675542) (lf 9740205152082650513412)) (node (lf 22542605918217) (lf 963882483530252364) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769480) (lf 123157516910646) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 843877) (lf 1130522267014070342) (lf 843877) (lf 843877))) (node (node (lf 5570224147) (lf 3375437) (lf 9002758795676143108132) (lf 5570224147)) (node (lf 134702322458773) (lf 139648178307096) (lf 134702322458773) (lf 134702322458773)) (node (lf 1513262256791060552) (lf 1130480481410842632) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13282128667113555558440) (lf 8559955857719852957704) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 100615582834823) (lf 3187075) (lf 8560226100085774745656) (lf 100615582834823)) (node (lf 94905178124558540946620442) (lf 8264952079822667284510) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804250415303) (lf 1130533258372415502) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706483601589) (lf 882782497342226444) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 872488965) (lf 1040481) (lf 7231862348601457147924) (lf 872488965)) (node (lf 86441664369572614550798358) (lf 1597486) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8486466154191170060422) (lf 17046683692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6241755165) (lf 936839992360697894) (lf 6241755165) (lf 6241755165))) (node (node (lf 9597722763) (lf 3326247) (lf 1062940778772611104) (lf 9597722763)) (node (lf 33538124849165) (lf 1008922871206674499) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 13690847308) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925315) (lf 1130533262801600592) (lf 1925315) (lf 1925315))) (node (node (lf 46732801187861) (lf 3391829) (lf 7969885242734605287460) (lf 46732801187861)) (node (lf 65424633159703) (lf 9372080980121890029592) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309199059) (lf 972862740790706184) (lf 16309199059) (lf 16309199059)) (node (lf 13429788191944845590604) (lf 7674584199774221926408) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 18143619768341) (lf 878287699444989976) (lf 8707800059272789360708) (lf 18143619768341)) (node (lf 9224227824150015983770) (lf 1008893184392675358) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 48934106603545) (lf 1130533258775068692) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826975260759) (lf 7231952416195958210572) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 13221601413) (lf 3227913) (lf 828744798566613014) (lf 13221601413)) (node (lf 1297089471455658008) (lf 13423370312) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 57730333745221) (lf 15033172014) (lf 57730333745221) (lf 57730333745221)) (node (lf 6510338079) (lf 936849885817864248) (lf 6510338079) (lf 6510338079))) (node (node (lf 13758472325) (lf 3424565) (lf 1098986069003108384) (lf 13758472325)) (node (lf 12282405043) (lf 711652309242986520) (lf 12282405043) (lf 12282405043)) (node (lf 121509793800333) (lf 138552827412566) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443580645) (lf 1130538760896692312) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516339626117) (lf 3473755) (lf 8781695104366632828964) (lf 99516339626117)) (node (lf 100617327796375) (lf 7379508363183486566428) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974708232082422267924) (lf 828747552983023628) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114718443) (lf 8560117987306438590472) (lf 17114718443) (lf 17114718443))) (node (node (lf 48932092911641) (lf 1143997876692082712) (lf 9076843033735778336848) (lf 48932092911641)) (node (lf 4228243487) (lf 12214255656) (lf 4228243487) (lf 4228243487)) (node (lf 119311441764553) (lf 1130534358420930582) (lf 119311441764553) (lf 119311441764553)) (node (lf 974965) (lf 747675606019473422) (lf 974965) (lf 974965)))) (node (node (node (lf 9597689991) (lf 3522835) (lf 9076536757075279380502) (lf 9597689991)) (node (lf 1368103) (lf 16913031292) (lf 1368103) (lf 1368103)) (node (lf 128107668906183) (lf 138550545711156) (lf 128107668906183) (lf 128107668906183)) (node (lf 6510338081) (lf 1130517868833275972) (lf 6510338081) (lf 6510338081))) (node (node (lf 9597722761) (lf 3350935) (lf 1108004263508508704) (lf 9597722761)) (node (lf 93091568025198314593337380) (lf 918817891967942680) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 61028197523471) (lf 9298167929425630068808) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986798631) (lf 1130538762373087342) (lf 7986798631) (lf 7986798631))) (node (node (lf 30238650327059) (lf 3342697) (lf 9002947947960004640806) (lf 30238650327059)) (node (lf 31339638497305) (lf 7822338307344378200092) (lf 31339638497305) (lf 31339638497305)) (node (lf 1761367) (lf 78073580224526) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 9002947931467330224136) (lf 16577896691) (lf 16577896691))) (node (node (lf 972878684850667668) (lf 1135014318951071772) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 46734412161093) (lf 963880277192015912) (lf 46734412161093) (lf 46734412161093)) (node (lf 761939) (lf 118753161642011) (lf 761939) (lf 761939)) (node (lf 860249) (lf 8781388847497343172622) (lf 860249) (lf 860249))))) (node (node (node (node (lf 1597573) (lf 1139548160517701820) (lf 8781713106670514438158) (lf 1597573)) (node (lf 85837127663781805736280076) (lf 109964249595944) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 5234868268) (lf 1630279) (lf 1630279)) (node (lf 2056395) (lf 891802896575283236) (lf 2056395) (lf 2056395))) (node (node (lf 10268778631) (lf 3244321) (lf 891802890870751264) (lf 10268778631)) (node (lf 57727112241161) (lf 1135019269370642508) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181295691) (lf 900819986267308086) (lf 7181295691) (lf 7181295691)) (node (lf 843811) (lf 1130533262130511942) (lf 843811) (lf 843811))) (node (node (lf 14161191059) (lf 3490125) (lf 7969822192339821985828) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 8265042148516679974936) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206733) (lf 1130485978969063432) (lf 15101206733) (lf 15101206733)) (node (lf 1925227) (lf 7674521149379438624776) (lf 1925227) (lf 1925227))) (node (node (lf 118208171532435) (lf 3416479) (lf 9076770962947600744504) (lf 118208171532435)) (node (lf 1548443) (lf 8264961087021922041886) (lf 1548443) (lf 1548443)) (node (lf 122609976533143) (lf 1130537656418992142) (lf 122609976533143) (lf 122609976533143)) (node (lf 134705544077493) (lf 6125057699778824273932) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1409392645) (lf 3195139) (lf 8560027921910960783380) (lf 1409392645)) (node (lf 855771350710796430) (lf 13087703092) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 48933166964805) (lf 1008922871206674476) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980386013) (lf 1130531060959739942) (lf 16980386013) (lf 16980386013))) (node (node (lf 13624270987) (lf 3391789) (lf 891813885987192864) (lf 13624270987)) (node (lf 11068532865973856059404) (lf 1135024762163740739) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827885064449117683724) (lf 138552156323916) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8929278100447367282850) (lf 1098992666543030352) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321931657363) (lf 3539285) (lf 9002902910864219226148) (lf 86321931657363)) (node (lf 93696104703966975552176150) (lf 85764860084252) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135158341) (lf 1062934733338279944) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980484325) (lf 9002749773083725561864) (lf 16980484325) (lf 16980484325))) (node (node (lf 31338296188951) (lf 10200834072) (lf 9076843027138708570180) (lf 31338296188951)) (node (lf 8389107765) (lf 360488) (lf 8389107765) (lf 8389107765)) (node (lf 5973401673) (lf 137998775877654) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421687) (lf 7674737324360576057356) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 7231862348606289805445) (lf 3391755) (lf 972859988789952534) (lf 7231862348606289805445)) (node (lf 1368227) (lf 1335374) (lf 1368227) (lf 1368227)) (node (lf 48933703852041) (lf 112155421147182) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523604047) (lf 1044936279022436408) (lf 8523604047) (lf 8523604047))) (node (node (lf 1171471) (lf 3359031) (lf 1044943972181000224) (lf 1171471)) (node (lf 16308953267) (lf 83565971046424) (lf 16308953267) (lf 16308953267)) (node (lf 8707800064226900869260) (lf 139654889193596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676933) (lf 1130534363923857512) (lf 15906676933) (lf 15906676933))) (node (node (lf 6641530511650192507012) (lf 3375457) (lf 9003074047650059616292) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 112160655638556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510599237829) (lf 1130512367516958732) (lf 121510599237829) (lf 121510599237829)) (node (lf 16040960209) (lf 7305793433487435923464) (lf 16040960209) (lf 16040960209))) (node (node (lf 84122774184073) (lf 10940022812) (lf 9076861052532334362712) (lf 84122774184073)) (node (lf 17114325175) (lf 1144014369366392872) (lf 17114325175) (lf 17114325175)) (node (lf 119311441666201) (lf 91269867290656) (lf 119311441666201) (lf 119311441666201)) (node (lf 974953) (lf 1044913185855111182) (lf 974953) (lf 974953)))) (node (node (node (lf 10134610055) (lf 3211543) (lf 8560117995003019984918) (lf 10134610055)) (node (lf 56628540203047) (lf 918844280247222307) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107132035269) (lf 7822320306140008218676) (lf 128107132035269) (lf 128107132035269)) (node (lf 6510288977) (lf 1130531062973005892) (lf 6510288977) (lf 6510288977))) (node (node (lf 14026924169) (lf 3227973) (lf 1108013059601661984) (lf 14026924169)) (node (lf 93091568025198314593222676) (lf 7379508360984463310872) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100949364644900102929432590) (lf 9298113888429124780108) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15638257863) (lf 7674476113383164837896) (lf 15638257863) (lf 15638257863))) (node (node (lf 47832446984199) (lf 3162479) (lf 9003056034351061729318) (lf 47832446984199)) (node (lf 101717107974297) (lf 10603528222) (lf 101717107974297) (lf 101717107974297)) (node (lf 65426915254295) (lf 828747553117241358) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 9003056017858387312648) (lf 16577880243) (lf 16577880243))) (node (node (lf 237595) (lf 10940039198) (lf 237595) (lf 237595)) (node (lf 97926090784102505085681668) (lf 112155421147176) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1007711) (lf 129749620097051) (lf 1007711) (lf 1007711)) (node (lf 13872483031964266987576) (lf 8707610878401625505806) (lf 13872483031964266987576) (lf 13872483031964266987576))))) (node (node (node (node (lf 1597575) (lf 115457101795695841518534718) (lf 738671705165398036) (lf 1597575)) (node (lf 990878240020267148) (lf 139651063988264) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217785703672605851654) (lf 12214255660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510321749) (lf 1044925283906158628) (lf 6510321749) (lf 6510321749))) (node (node (lf 13490135177) (lf 3227941) (lf 1062939679260966944) (lf 13490135177)) (node (lf 57728185999369) (lf 117653516173347) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772246155) (lf 9371954895824997842998) (lf 15772246155) (lf 15772246155)) (node (lf 1990885) (lf 1130537660177088582) (lf 1990885) (lf 1990885))) (node (node (lf 1220629) (lf 3440975) (lf 9002839860469435924516) (lf 1220629)) (node (lf 31339772796967) (lf 9371864807339775852568) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206729) (lf 1130494775062216712) (lf 15101206729) (lf 15101206729)) (node (lf 15906726059) (lf 882780298318970888) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782145159) (lf 3539325) (lf 9076897063737167347768) (lf 118209782145159)) (node (lf 1564827) (lf 116558836432926) (lf 1564827) (lf 1564827)) (node (lf 9076798002144061571222) (lf 1130512368053829652) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1103514964915290292) (lf 7674584201973245181964) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4630683653) (lf 3326211) (lf 7305793440084505690132) (lf 4630683653)) (node (lf 8191210140077751713934) (lf 13087719478) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874311) (lf 1008905279020367918) (lf 57729796874311) (lf 57729796874311)) (node (lf 14832803997) (lf 1098969578946330662) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217805837) (lf 3522861) (lf 1062950674377408544) (lf 42334217805837)) (node (lf 61026049777679) (lf 1144052852273938499) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 15033172046) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047258181) (lf 1044953871208480856) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108525670547) (lf 3473751) (lf 8707800041680603316260) (lf 117108525670547)) (node (lf 101717107957911) (lf 918820090991149084) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972254741) (lf 1130537656016338952) (lf 48933972254741) (lf 48933972254741)) (node (lf 1957999) (lf 7969741112153366380552) (lf 1957999) (lf 1957999))) (node (node (lf 18143619751945) (lf 900827138058944536) (lf 8707800060372300988486) (lf 18143619751945)) (node (lf 12685058205) (lf 112155286683688) (lf 12685058205) (lf 12685058205)) (node (lf 53332287332377) (lf 882787998591647766) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204310192311) (lf 9076734909961325903884) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2617319431) (lf 3260685) (lf 7231862349700968775702) (lf 2617319431)) (node (lf 29140078370853) (lf 14228676692) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135164195684672269221896) (lf 1144037459110920238) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17114603743) (lf 1071957876786708536) (lf 17114603743) (lf 17114603743))) (node (node (lf 43433863667727) (lf 3506487) (lf 1107994367903711264) (lf 43433863667727)) (node (lf 31339638579221) (lf 900803493189976088) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523139655) (lf 9371864833728054919240) (lf 44535523139655) (lf 44535523139655)) (node (lf 15369543845) (lf 1130534364192292972) (lf 15369543845) (lf 15369543845))) (node (node (lf 7822230220957683957892) (lf 3162467) (lf 7674674288259443916838) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 123155772080156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330671253) (lf 1130522263121756172) (lf 121510330671253) (lf 121510330671253)) (node (lf 1958097) (lf 9002893888271801679880) (lf 1958097) (lf 1958097))) (node (node (lf 119307280507017) (lf 918823944650850332) (lf 9076870070726705397868) (lf 119307280507017)) (node (lf 581699) (lf 14227767336) (lf 581699) (lf 581699)) (node (lf 123709622395033) (lf 107756703186971) (lf 123709622395033) (lf 123709622395033)) (node (lf 7986815033) (lf 6125057700878335901710) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 13355901063) (lf 3375389) (lf 8560181045397803286550) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 109964249645128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595131529) (lf 8265096207105371308084) (lf 128106595131529) (lf 128106595131529)) (node (lf 106389051217826615441096736) (lf 1130534361507938372) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 1712269) (lf 3162439) (lf 1108019656671526944) (lf 1712269)) (node (lf 103916265447589) (lf 8264961083723387158552) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750412365) (lf 1135030259721961550) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911015) (lf 8559928836122088685576) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517546408279848181766) (lf 3342703) (lf 7305793459875714990136) (lf 84023517546408279848181766)) (node (lf 12416630936) (lf 1008893184392364062) (lf 12416630936) (lf 12416630936)) (node (lf 65426780905495) (lf 891797947900542990) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852679253) (lf 9076897037348888281096) (lf 7852679253) (lf 7852679253))) (node (node (lf 1286299) (lf 918841536971112478) (lf 1286299) (lf 1286299)) (node (lf 117111747322053) (lf 1135019264605519912) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827037) (lf 130852286480416) (lf 1827037) (lf 1827037)) (node (lf 1007731) (lf 7674737325460087685134) (lf 1007731) (lf 1007731)))))))
set_option maxRecDepth 524288 in
private def p38078 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x450a9b2c3df04a61bc413e8421063a4d8e2b787c8a67f44b489d8061228a4d6c47f898f10964cfa9b0c907268e09ea9afd13b21321a2c33d8ca8a6bb1c648a0535b87be1bb42b98420a6b30f649abc66704754d5618e837ea6a7003c00f86db0ab2104a9a8d22912014d3e3f19142a69b003c00d934b8aba0c240ae53498fae45129a3c95511594d160d681e903c644ec8198575020e4c9a9a1c60b09a54d069538966a67f024c99ec1cd21314cee35687988b470f74364853d07f516862d086090b454ce60409242a66f174499ac52d0b3d4cce3b786db0d6d4cc629f83faa64b0f7403584390afe4c8c992817ca65f1b6c2ac92b0a3ef0f948fb532d836a4262995c32f26194ca6019802f1f3d4c9e1ef842102f64c969848904a6471bb42bf8420a6432554428531f83be01c4050435f8e0201d4217435d86ba0e6c1af531d80c608a40bd531b8d9e1c5298cc063014a0032986c25326194c5e4548867930e219a98ac591085d4c4e009800f03414c4600781a2a61f094c149827b25920242986c6e700d209f2985c3e708514c264bd8878863701ec216431786360e4c18b53078c664c1632e8684a44f02049135303831a19942cf5301828e18fc2b352ff8b1e10a297ec6050bfe0f5c41252fb835240840e390ba835307140e89024834b06a400d81a4a5f34be497d909d053242f297dc29d053e424a97ccf251e3a0a6c78c52f784aa013413252f586ea2bd2979c11302ad1e8631985d90d091e763d0869f0f39032e01080cb23fd4bc64cd88bb930222ea977c7850f0e332245fc8f1117d4bb615382c484db1b7c13652eb8aaa186a974c76f0f354b9e3b786db0f3508f61cb83910cc208f21a3c34706820eba145c3d505154b9608981a2a5c723bc4b7426184a200e41588260a5c3044c0ae47cb8ede1e7a3e3c7c70d4e1f2a08dc2010236186a346c82b161d1a2e34685ff0d1523b61c788f111d9236e4c688daa5bf0f9436d84150c7e15848f252dd8f8a1f0c1aa859c844707fc11152db8cc21a12297c52f0ef14afe03092bea5b30c9413e52d7803a1ada96ac6f125a70f7c20f52d187ca104400884a0a59f0f7c0368420a59b014c0ac52cb84fa4b268fa884aa58f023c44ec89d258b264442652c3a3ea259a95cd2ad2572023a960d2a712494afe1ef841f257b023c95dc8ff2573263c42549a19342268c49652b78f0636ca95ac54925672664498c98d12614ac61f2847d0092104a957c6b7100e1dd430d52ad87be094c45288ff04fa1eb421052ab86da32124c5c00d1136263c41948419082262a954c3dd07f1106e1ef841aa54f263c47f52a584a209823b8c8070ee14a8e1ee86bf08960fe23b8c7710c354a863ca8814a53f044c0ac529d892a188425a529b8cce0f6441351f987aa47e294cc63b07fe135294bc8050cc61efc412529583f20f2c0b4822e8be307e41e780df046112f63c8878b0d6d08ee100823a896f12dc2f884bca5271614948d221111d205e320881682c3200c40a88170ede1b5435b415b82b6004c0b0528f8012001425780c0a51b095402386dd060e09aa945c053081d4a264269287801a20e641c8836a50b1c84250443180fe10c243ec98d10f910c61f385990e0210c2941c6d108194a063608260a4ff095c93f525187ce494293fc349051149f61eb8822a4f715742f252798b1e10ba93bc2570df20a1a93ac35524b149ce380876f069a1f22938c2d7075d49be31d84d8a4db0b3c1ac526b80a60572934c113034d20a64028828a4af0f9c92b526787ca095402a802aa4cb14b430d44cd8dae1334206526388ca494a930c99110e125de4c789769b23364c6c8861aa4bf1b7c02a8410a4bb255447d525b9322227292cc76f0f91495e2c884690855495623592538dee4922928c59108d210ba927c051061e0572926c02b0173081405c494792f6251a925c3e7085549261f3842ca4870f9c921488b804206aa0a8c1511115491e27991f390862242490d1f312414916402828b0dfe1c0c41452438e0a10b2920c703051148fe08981a09237246c0a8c9a312ad04fe0a8813f0055052e09d814b0055088631f8220a47b18ec2b2523b8e0248e61f38430a46f0f9c3828430a46b18d428884d4a46723dc42ec98710b948c64d1891aa45f23e4439c97b10e525d64c38974a45b1dbc3cc48d58c6a1352423c84711a948ae4018816a453264447a52278e0a0a22912c9571273268c49c522391022562421c843124122de4cb88b6928325744a05221908224f290fc94112ba237a90bc1ff242d4876467898d1105486e0c681f0a42f191490b4823900a208a90cc8f5132225a290bc3c30445485612f9092a42721144ce521184b2096c1d7520f931e23ca440c9971101046e08d823a919b265c466520d87d20fac30d520b85960bc2904c76f0f39481e2d685270a9948162938584a40707dc3188214a4030efc0a291e49093212449c8584a3ff088c10f83bf02b947f61628389066947ee1658334a3f308040c5823aa3ef1b6c20951f5931e2292464c847119120d641a895f0d3147ce4c089a8a3e30b144d488c593022312460c9a3118147be089802aa3db080411e51eb8a5a159a4cac997132947a64d1888aa3cf26ac449c95d1125221e4d189a0908b2114443422183fe051c11051e583fe08828f1c49b09a50ea639283a90c35) (ReplayFast.packedGroup 6 0x4e6492c856f08420de41bf88ff061206b44c79033109600c404653758e2e1ae412b86f905121c5418e9375228a4e4488a927f20c64de489286c527131d8489f537988f6119489d920f22594dd637c82570e2e0a241a5939122294d963649142a67f4aec049533d8ee60eba95cc7db22291c5e3b0913f0d8a44941f287170dee4e2238bc68f225a018438b86f90dea441c8a2933f0f624ae238bc061227e1b1489286c322861ae4348868f26ea44ec99e885311de24249ad91450ede1c5a99ed33d01251c5e348868f10a621444778955121222b421093650ade15d438b9106a6eb01841f287b108f6156404784132506214c02788ef121210842b785e10c6a4dbe26c85978c161a22043d13d010e165a907c1bd0dda4e52043c761010d25863ec913a860726444b08698810f021c181913b271a4da489280352276483c883805f052644549c288f51322213499e808ca41f1bdc12b920f05114da637b846526531b4438a520f8696257a4bed2c50119257e9c0911486074dd4043d12d00c244fc9c891152726441c4be86a70d361bcc37a91410e324ca40d6808712be0c0c99e913a92bf06b48a2837d213206fc819830926dd0c0e89f86f322821c6437a91450d361aa435386f104a60f7c18e895f1202241c4c8895512c223d4456869904fe0afc7f38303224a0fe425980f11f3d0c0e3b591431c3a11ec2ac93690f324a0c181881692bf1bcc37a86f107be10842b79379224a450496a84ef1fce451438c825301e21e947cf86990966257c90783f8a6f3451423d85e70ab24dbe3e79142a6534514378825300c20f7c994913b26b6240447f8991131e25844258699011a1dac01a80312286449481993638ac20c243cf5329a28a1bc4129806107be1ec4046884d10a62644477896112124e824bed13f26f244ec99e938d2726441c378939904a601841ef9363011a00c4994903326de10844808907132225544b0897d26ba1f1440d875d22821c643a384ef27354d8e1ef884d10a62644477896112124d749b18420a7334cf418e939520c60d349c6539580c20f7c2ba842111fe24144c7897b109621e49ca5379a27e4de40d6939906fa42640da81bf20c640cc18481132286069c2c993a2a73344fc9bc9399273a1b3c9d2d14327471f3c8a2539da27e4e4c883937927324514378825300c20f7c3ae91410e324e7447d88f312aa263c4b188ff27431a643d28420a73b44fc3ae91410e324e4c88393792732451438a847b224a0c743d886f104a601841ef83f907f612cc29a8f9f273a26444b086990ed64da48a18309273f40cc0df9098a73b1bc412988a704fe0afc9cdc0f11fcd4e661a6932d20c54de63d89393220e1bc4129806107be023442688531096213c4c888ef131e261c4b088f5106e242443a889725aa10842b7937926ba1f248a2932320c64e5e0f0837ea6bb1da434c875d26b94de6129831d26f2418c1a691450eba450438c87a50d314de62b79377020a041c0b8903303ce4dec9bc85e70cd611ec89283f909663e7c0258159040e092c84c539380c20f7c12b86f924fe0a24831831d06964514991857f11fe24144c7897b109621e49c9913b037a4e56046800502f94e4e03087b1265a02329c8c29324ee441a96cc71b22810256129805f0dde4b62049c093000202529c7c34b05114e0e1ee803507f54dbe2b7857520c649a60ec92688b2f44f43b08596a5c30f949b747178f920d548314597a27a44fc38b937522764e3c883805f270644542cb884d132223d49c8925308ca44941ee803507f60fe42d1853f270a14d42599143206645147cf8309065e012c83181d925c14e161ee93848b2f1bdc1f38e1d1c36024c04781bd038e00b401a932920c640cc89284650da2104c208842f0a5a157c26085970c354e4602f8253109a21444c8895511ea22b413e86950dde45149298465224a4e1601a83fb0b4614fc9c29143061240ca9c7d37522761bdc12b9383222a0a241a5938d8fb245129c5c88111194e26232842ca58b4b1447a5387806a168a9c2c03507f6168c29a91430d9e1f2a9c1d37527031fcc89d53758dee0f9c237842ca6d31da43b591430d9e1e7a38bd13f227a44b49b48061227a1ec4047885112aa22b438b831d255a4dd488353798bca17a429a847b26f14dd693b913ca6e3095c143536f80a64dba9b5c7db22894ab612986f104f91c5e03087b1011e214c477890907be1c5c8319323228a4dd49b547179096263c956911503c24dc438b910726ff1be493f5371a6e24dae9b5910690af215c05652ada6fe451437692ad26ea441a9bfc6f50b261f243b7937d8fce450a9bdc5350ab64de61fd9124a6ef05e400682270146036c0768fe6a6eb1be49b9c25705114dc637c825706aa0a223d8c02d006a00c49b84717a28a1bc412983df1c3a21344298851132223bc4aa8961121222b4210827d0ade1ec40d286990e2e1c648a086f30ea60f643338824a6e340cc892855b07ca1b449b7c47b08254b2e12981bb06464b2c049536d839642629b4d12d00c244ec3f9911526d2441c12b86f924fe0a24831834b037a451404992bb26b54da689d912d26d24cfa9b5c6f50de2094c1ef884d10a621444c888ef12aa1d744b08909115a45049b287190ed21a629b4c6f500c24cf4049885310a223bc4aa8909115a4d943b793678fca)) (q (ReplayFast.packedGroup 6 0x22ce37b846f2636450c3e5d2ff27451ec603f807501023cbc02c9107222a418c38b86eb26b91c5e14992ca8a83021c89e912d0e2e01cc2a04717a27a021c459920f220e44b4589871700ee01641bf831d1fce1bc412987cb04fe1ec445747cba7823f9a3d8c8ef12124b649ae47179e5e418c996920f20c6441c45980590e2e44b437883df227615d421088ff131e25144258f2f272a02341978031228a40cc3e590988e2f426479787b1241e020c8318b13225a441c37883df00b2003c00d8e1b011a2134429899111de23d44388909264610848a2856f0e2e40cc9b281590bca18e407891fea6cf1dbc3e14b13835a44b490791070de23cbc45983df00b24dac0f0818f03b244ec8198031011a214c477890908422c4c9b3536b835a44b490791070de23cbc45983df00b2418c041936b227615d421088ff131e251484c81ed271a1f2e89d867b0b961f9429a91430d9e0c243e5536b835a1ec404681e72066426483181ad07be2134429899111de23d443889092646451438bc6f5020e1ec41ef80f11f3e082409987170e2a11ec3b09125227e12cc36283f88e2f1b4436787172249483e79788b300b2007403e807926d601f4831936d227622cc896920f06fd4dee27793b125b1483e18e834b241e45129b6c07d20c64cb445987b100fa418c896805907be023442988ef12124c8c8a2834b06fd4dae89690631e5e3f9c9b5913b035a4efa0bdc031020e05ec046536b835a1be43d881e72066041c046817b0afe45141a58284916722cc88a938100e612149d6535f8aea4d7a459d12d1e5e4dac4af911500b222cc03e8077220e3f9c3d8936d0de24f0a459c7b1222a0164831937b1166441a9bdc1bb275522ce88a906303761ec41ef8059001e006c03c8fe7213208a4046884d109e22cc4c8898711ea225c9b28159040e09229b2d36526f54b6637484ef25a522ce819810700f23f9c37c911507be016400e801f109a214c4c888ef11ea21c44849323228a22cc23d912502f615bc9dd853507f604d4174868f0d721b148a192d3227e1dbc27792d90d6d05ee425898f10ea214c4778909109a264441b83df084205ec20e869701b60032459c6f9263622ca9b5d12d00b24dac03e8077220e445479782931fce06b4049885311de24249de92d4a7874c3c9e0c2bf26b94d7e1ef935ea6d744b49b581f0a77f1be43ae91410dd24e5418e8284a6d7016488a8f2f20c64dac88380791fce1be40d6801d0f620234425898f10c621d484c8229050a01e47f38059063a05e400480e3277b13bc9ae53bba0664eec8a186c90a8e0fea9ddc6cf0ede1e7c3cc87c9059e4ed61e08310a6bf0a4c9af53ab852602449648af6a6d70a4c37892caa6bf1bc49b58af786464ab2144c3e715ed021e0438f2f227a0a2498bc3e70dee2bde239842c95c7095c913456da62e03922b4c5690c0215b2459d033222a450c18b82e915ed0a2689680871e5e44f49af88b305110bce179914291672b8c4599062a68b18cc57cc6610d112b8e5718485227606e484c4ae3835a028402288d1a06606bc84c4289a27a021c797912d26be0a24459d37f0a83441c37893b526b90a2689e80871e5e44b49af854108fe449407d8f9f0076027c242913b07be418c035857505121bc42108901132223d443885a322864264150903305e70c241c042a18076041c29f820902650a26896913b20c615d4035913d010e0d8c1ef910704ae1be4144831d069645142d0932315c6241415087d312f622cc8a18879130205f4468810d020e0bcc819830915f12c4e2b78573228a1bd492c45418a82418c0ee80a1009201140218b128a834eac88386f100da4d147cf8541014201240228b13a24a40cc7cf8e1b21324ee4104913b158614fc10f863f16254ee68198f9f1c3642641048ac3043e18fc31c85ea8a830f7c0f481e3013644ec81990990aea041c01b8209084224044c88871026614d42a0853f2286449436793b787ca104a9a2c04301de028484c8fe704524d129d5c2570df20a2498d834b27494d7e88a935f275606b405080452066070484c53ab890a44ec0e79098a6d749e4210535fa22a4d7c35c93ab26d54ed603680fb01ea3e7c7f380a509de4ece15f92d3276303949c4c86712054dae88a87150dea4daa9afd11527124d7c83153af8c7e087a9afd3ab275e441c3ae914101ea3f9c9af82bf03be2bb29d7c2570df20a2438a83550d9e45143ea9142a71303ec7cf912d07be01ac93b91070de24eb4242847f227644942ba803b084224044c888f507f212cc9c453ada20e03d43ae8fe722820afc62253ab890a4e029d4c22916f14e9e37c932988fe4ca29d0c98f10e94e76191827c899f0f9402784ce8e9713bc3a553658ab615749b29124a737164c1a681a4a7330c242ae879ea7271c64398535d8eba45023a4c2530eba450437582bf0e324d7413f8749063a206c3e25391820e05f29bcc6f707ce11bc98a53478d521aac0155279a68e241a267c4d10821130626784c10c351c5e2a391428d230f9c37a846f24f1021e89e80870d221d8438b4961816a0aaa38bd1450d72387489f86c30d8a450c89287170d4e25849bac3e508f615643cf92830f320f0440b47178e2a11ec4b046918e2e4dd48838293222a017c35c86910d1e1bd43b08715227e1b0c3629143224a11ec232913b225a) (q (ReplayFast.packedGroup 6 0xd5612b835524810a2e12b828b046d09f69a0870e800b021c797827d053e44540028061274a44b20bdc70526e10016797808704fa0a5c88393850009032e1a48282800b021c797827d052e441c12b829f222a00140bd9062800b3cbc9968087225a1b941ef8f2f088e032c2b78421120a25ec43c88ff131e212c13e8297220e229403c8fe7011a00143d848a5810e44b437283df1e5e111c065856f084224144bd887904fa0a5c8838257114a00140be89cb863a0a0a452d12d010e1b941ef8f2f088e032c2b7842908411ec698e90988197021c797827d052e441c12b829f222a032c0bdc34900fa0a0a065c0871e5e44b422386e507be09f414b910720c6032c03c8fe702f644ec0de8575084223fc84c898f0452212c9938005011905ee043906302f640cc797827d053e445406581e7269a450c14b910727924e52065d063010e3cbc13e8297220e0a7c88a8413228a032c143c7dd2275032e797932d1e5e021c13e829f222a05ec81981e7225a0f7c2238297220e104c8a29323120a25ec43c857f04ae1c2470d89cb162a122c2ad8053050e0a0c34d831d082a05f4082802b02b2190c065417ba25a1ec40bd88a5228905ee0438f2f04fa0a5c88380791fce06c4223857f02f522960438f2f04fa0a5c8838257053e4f1c88a47b19e5e06c40188087225a111c1ef827d052e441c14f911508264514991842991fe263c425808c8827095c9c0427d9e5e021c13e843308a6111c22d9125225a44ec1f2841300b2017c02e910720c61c1498a44139e5e021c13e8453224a0f9422d913b088e44b421987b10ab6014c209869b0db6450c214858f27291ec6797808704fa114c892845b2276111c89684330f6216441f293bc8f633cbc8198031010e09f422d913b088e44b42199063020e06c4452856f0b1e45143d8817d10f225ec455930d2672441a452c0871e5e09f422d913b088e44b4229912508664cfc8a293750102441c452932aa6eb021c797827d088e44b42198453224a0f94215533f87ca4bfe38092fe925f265c497533187ba1afc998427d84fa4bae9e1913aa4b30f7c9df496f80fe48da428c55f25d51ec618e832f15c6441a13ec08704fa4eac3d8427d8f623cbc9e293a5010e4d2413e87b112de418c03f93c51e5e0d349cf933e84fb1ec44b7906300fe4f147978087109a21449ce899112aa441c47a88ad04a61b9c13e831d24d240cc018937500fe49a481980870e024d9492c84632286449435e93cb8a8e0fee1ee83fa92df3cbc4b7932d267d25be3d8808710a62144477895512de22b49ce91070dce4cac9869145063a1c0492c91430d7a1c3a9cec7b1270b095c0408705050d4cfe0498f2e9c3b094c13e4b1384a61b9c9ce47b1810e1ec4589859326912c4e8318f2f225a1ec42b7932d1625258638f89609627021c37283df1e5e018499f84208f634dd49e29385069a1ec49e28b13069a1f1c33383d91c3a209a9cfd269273d4d8612992d9057e4d829c2d12d278a4f2488390631e5e4cb483193cb278a3cbc0308087012200d4018938522494f2e7978061010e1b941ef885310a223bc4aa8909115a1084986831d02ea1ec43e38e1d25362dda3d8c0870df61ec29e4c257278f0d2c3818284a78b021c3f89114a7871fbc043522784ae489a9e0c031038e02429dfc57508414ef603f842aa777156c0f385e6a74b017c9d28257220d4ec62c093ad8bfa24f649e898d12994eae2c79348a74b017c02e910720c6489e1a49226a74702cc30d539b80f648e29cac7d122894e3e01a808ea70b40cc9a793638ede1b6c9b153818e064e3a9bec7df22894de63f88086a6eb4514971c7d7010d44f642992e30e1d1f2e97188528f6349649a7442da58a0242043d13d0f621bdc1f3808708661f2c2168f2e92f3078c4bc47cba27a1ec437b83e7010e10cc98d93692286449422887cb22754db62199248a6d701fc9bc536587ce01fc2cc842ea6bb18ec2b3520f8dee25161f3842d80ea10b2471c3e7010210b23d8c8e300b244b41ef913d241e3cbc038807300de418c8838fe704a61bc43d886f30dea45048a282bf09de15fc197935c8f63021c89e920f1e5e1ec48969329224a10dc89d81e926aa44b4471920f1e5e01cc88386f104a601bc7f38059227a1d743b09141227e0afc38c827f128a1d2a907d12d010e10ec8928445241e44ea4b9c99112e54d7613f927908454b2e11381a291c744b41ef8087086644f43d892cb2276111421b88e31e5e44948838049265201b437880a10de61bd40d681dd03c645048a29063206615cc083832f02fa21e44bd8905084613bc970c0f51fcd4b2e0438433227a1d743b09141227e483c892843b1e5e07a44bf80a101ea03ec819802d1fce42647cf927700ce029427782090966441c95cc0c1057e21640728863931e218a907d13d010e10cc3b08e1d0da21c5435386f526ea4e92589c1e1273522ce01080ec8f6344540438433227a1ec437a88b292ff07944bcc0450141251645788ef12fd1d263688748914b22944c7884b011523ee32f868891c7021c89e8445086e3cbc9d3912491674c6c9be47b1a57245123a4c55b25c115064d188e3071d021e89e80870a821ec403d8fe700ea3cbc04091070dee016400f88b322764da4892938d07ba1d8489f86c5270a23ec47a899112aa229c4bc89630e91) (ReplayFast.packedGroup 6 0x4a8607280c110b6219294ec0c700554a6e08992e5034e4a5e1ea928b8cc247b2942c0a5041200dc0609283849e226442f52818c720efc111527fa76e1b6c7f8527389ce3fa43fa8feaa4bf44bc3fa9130a4af18e410f4fef89ce13947f74991932244bc21f9146a48b1bfc9b851ff841240ae1748b4e9fcf3f9c8978435224d3f9e224843d22452bde81582091f2d15b615f856d04fd268e33585e8932f40dc21f90309323115421e9130931f1c14217498d8dee10ba4c3c70325b9261602f930e930707fc8ff428b84020a2a4c0c6e926c11d2e374874a8543070c150497b80da4d7a4b2c25724890ea640483a8804f0f94013496383ce4d2a4aec3e5266525561ef932292a701b457b495184a24a020d4c1cb0351253e40192a0926b13fc94e421583ee0852118c1f90461203e3fd880e84c70944131421783ee085a10cc1f70431084e0fb821287eb0f741fa43f787ba0fda1fec3dd07f908ce0fc8232845f07e4117427f84a609fa13cc25304f110861ef842084f7094c13d481f8ffa207a20ec3df0839108e1ef842291e3113c7f3411191e20442470c8f111c122564788894911323c444448e792ba239a41dc95d1075245e4ae893491df257448b483f91de20fa435c8ef10d52186477886090a723bc429483d92aa20f2483c955120d24564c08914921b2604486490b931a242a467c98d119d25364cb894c91cb265c4724855932e215242bc99710ad24464cb891091d3268c47440ad934602b246bc9a311ad22664bd88989253261c4944897930e225a42dc99110b520ce4c788328edb26143b6494d93061db234cc9650d31252e4b186988bfb254c2fe4949929a17f2475c94f0bf923a64a485fc91cf25442fe48e5929617f21c7c8eb071d21be473838e90db23a41c7485591ca0e3a088c86f022120ee4368110815b2154056400d90760032419c833001920f641e800c907f20fc00652518de201b427392d2a48307fc9d752098dfa4c2a8a2c06725b1450e0f3934ca2831734983513f80da4ab21afc3e706bd0c6e1f3831a84db0954136452f900e14ba130c6c704c144ee03692d4a25b0fa494248179006205a2f8c6590be144961f2928aa22b01fc92b44cd87ca1332883c3e52505426603e927e8ef301fc928411d84060472155c8070ef1096612c82aa904320144104825900a2092413c805104d0a1612b828489430fa4250421d83fe087210fc1ff043d08960ff822484d70954135426784aa099a134c25504d10a0e12b8282881f0f94207441587ca1052392c8090e49205640188149027200c409481190062042217c3e7085d0b6612d82d884cb09541324239840208e211fc201047d08de10082369033200c40c441187ca1042206c3e508190d5603e8354a0c71c049b24f9f80fa4dfa4b0c25912c123fe03c9276915f0f5c94b4879900a4a6a41cc3e524bd10ae033806d1fbd009e2648410800b0014896802700da21e48834087830600aa002c005107201c41f38087227611c4215459990c623ca215c5910855021e41c80870fea1f743f49115228a450c2cc92729073001441c807320c622bc035912d0e0a49240438f9f222a001483188af00d644b423888fe915f3e7c002883900e6009c457870526d93e7e89280051f3e44ec41c807320c601ac84c912ca24b00147cf913b107201cc01390998e0a40ce23892489f3f001441c80db2719257e23392489073418c883895f10724baa468c075247121c62fe838f10e2254241cc00500d2009c03a8471107200144bc88d090730014970800500d2009c1799145065e094c00281e9004e11c403a8979014203ec819802d009242647cf8107224a08a41ee8179263220e443b495f810e445447f9063220e44540438069004e0014179937c915f22bc4af4fe7807e4cc2457d063000a009c03a8471115e07a44bf80fb206642640d793b89c3701d4589c6fd249123d62388075248522be0438005004e0bcc8a287df22290bce23883e70b1e0d7a013d379222a0bcc01381ad1fcd0bce013906305e62342455d35125a50bce01381ad26f2445404387e305e521e6002808726f2445406d9348899f1b5c26748758cc217a2438c95d11d520de11480e2804f021c01387ef2275036e0398412804f036c0439379222a4b8c8a28027269d1dbe47788ae804f00140f280450aba0c243b7934b02b648249cc8029004e0f0c322869b0d3a058220fc29516250fe619e83ae81b7021c3f780da850f082406040dba25a0014043913b01b610e4892932f269d036e9e2913b050e441c8198087225a4904831934f000a07a49aa8005265e449401f810704a6021c37283df07f209fc45388af11562644477897b106e242443c800d083e05e406d92e087f3001412983f922820afc97043f9800a4cbc89281e90702021c083803f0d7e1b941ef800505b621d49698901132223d441b887107f2003409880bd258521d604386bf000a1d6489f930d07f223cc4c7883310ea00349bb80dd1c354c3600284b3258703ec7cf5241800a44ec0f48fe7810e0dfc1a693489e5f4b0c3874e1b80de3f9a4e5c04908fa4c7a143d3c5010e00140398413228a0a1c00293c500e6104c8a282572066021c89687d122864cbc8928e1b20c6041c4e593249c37001449ec0730197095c06548ff8fea44ea452c651092a1ec62fe893d0b09)))) (q (q (ReplayFast.packedGroup 6 0x3fbc67045cb9f9601240d68c731fca01ac2ba86e5084224144a385cb0cf23f322e5c5cb0fd214d493f4c7386be1f747f941ef801a01241f2810b000a406c368924d276e07bc0f281e9265e490418b8c732056139c53e8c75012e2fac5038371275e424a0f7d01b249a4ae4006901b0da200140248411276e49341f2810b03de4b0c09d925f09ce338453e809700561a2c24e8ce301724e741ce82371751497e89791130fda44da80dc00d00920f9408580052242497c0f281e9265e0c5c63984e714fa31d404b901b140e2ea45b282292749281e11c8609140d406e80d905d05d241b29d7c229173140ae18b901b20ba41b48ff902aa74b407c17490a2a3ff3e2c9d2904c98e70c5c7ce9097222640c489b92eb23fe0ba410f864318e54eae7c585751f41497e890925f2573078c34592b8a72b198411c538d9f3a425c1049030a5730014006804902164e3427392b8a71b3e749c0938d25d6087c3218cdaa573338467192b9272a4e029d2c209203520de7d09065014a20da9cfc06504a6407c7c6904d020e00dc0529286a71b3e7484b9381206208245b4525f800a44840068049021607bc961938d00e649149bb936d175233845b2925f272a08a483687ed20c94e769c09395045219e48325395a13615d4826538d82160014890800d271a139c6708beb26fa15d4833905d052a416a9c6d131225e1fd48895381a25e19e484b537da22e451c14a9108a6db13ac2739134a58715848fb512180ea492a215d2c322421f7488c400d800a0034215924d1fca10f47f481e9265e3f843f38ff0a49b01d44c6442b812e10aa5c4cf9d087a3e82215c00d274e10aa503c23704720e6c1ce860b023a4932500c667047d10ae00680490da24edc208863b0216001421581e503d24cbc2ed9329062e1d8437a84d906ba182c11c8a0126da2e2489087cf223d28065b28a01045242943ea90a294031f9c836442b809200344c686d1276e104431d84a307ca042c00292a1085604ec5c682290d16280411c860b0ec21362500c76109b212740158a010a02281a5c6d065087a4182006c10b000a2e3403a80732656003496c4b8d800a2e347f5931903d24cbc7f087eb1fe12e3608580052496264496c81e503d24cbc9968317001a4914956822926ee4df421f9031226e44d417484eb17194df68989151206e139c1748b8ca6ef08dc1ea8282a5634ac434d9370a6db2df42808b7ea55b419c21f9060801b26440f4932d03ca06b495683df087e019c8338fa3221640dc19181070452029401b825302f24c240064b8986d60dc45c45361a0ce08a484e52ad932244c4996932f0fd644da939d05b045242425b2d05d0452424a590c4af255121d603384e71f2e440c9ba80a501c62194433922912061a3e954868f25a5042e9b0937700e249cc00981a703460f545b2810b131a01140218049000a47b430485ff0cc221d42b292ad1f9a426c80f909509ce14fc9be8b20a6c34ddc939801316ca042c0028071034e068c1ea898d23da425c33092ac96cb01c4085898d24e6012400980051fce077c0d181a707aa21d48f6420f9fca10d47f1410ba4e601240098071000a4d849b693770346069c1ea938102160d541a4820f1fca08469228fee841f139c89891390fbe444a085c227008a010c024802d000a04247c08fe31f8e12bc8f68fcd0bfe182c104821f09aa2d92084c4e709c213a48988e151c323e748919031220a02941ee930f04a6019447988f71066218c42e810b02124a3c0708211041e0aec15e8870a7034ddc03892730026069c0d183d5000a01240219361008a4df4588537f906623ca9bec00523da17fc3058661043e13546718b6719b2091c84a84af1f194de62cc80e2a6ef026c939536180e24d829bacf97095e440a9b6c07124954d9690c9332a6c3492c986d30d2262112c891535f80ca038c43388a91c3a44fc3739130a69f11542249128a4e701c400292732496028498f81dd222e3f8488990930cf210f4273868b19c54d363f18ff0a6974ccc35f803f12d24d2691483fa962b16cc2e38b14a6834c8c89d533f8dca4b4a999c6bf0e1d4cc637e842ea65b446421f9112a6573fac21f8fe4a64f44dc3e89138a64b3fac2258fe2a6474b0428653199fd211547f55273a63e49ca98ad13b24f349e489f5273800a49cc98a80712496426c7e692a1212e019c2738ce10ae642941aa90912276240c43380fb1f1a029407282bf0eba428298ac07124964c7c4c8909b1f9a425c84e84e719c22fac2b98295214a0d54848530f895e4a8a986c43f086a44a2983c4af07ed4bae25184af0962448c89992e38dae1042970c037250d4b0e3f092c2a5bb0aac35b52d9a13a10fc84b52a1a13610f484b527380e2492c98f80a103ae4a8400280fb24e61a2c95651ff86c60c5c8188f9d23fe44da956d2b9255a4b563ae8feea55b3f94275875d226949ce925800524e60d5492292ad25aa3fbc7f284eb22694b5692b8ce124be2d9c96a903504123e8296ac57325871fd48a952ada4be3fbc95c5273800a1a2c9569273257319f467152ada20a44c489790311f3a0a5433c820917e2495c59e52a1800a26447f386d10822128c215c99101f61d7493b842b220a3f948188f9d226a01940528209006e0afc27592a0885710ac21e8fef1fd2442481a8fa12292029410480372571) (q (ReplayFast.packedGroup 6 0x1082004c0091fbe3fac0858fcb026600347e680e7052a3f8458081af03723f1c7f4897922864d320dbc55b276d002600691210266042c00280fb0012139c8309131220a425c7ce822901ce0a548898181035e06e4818912f008a25e48a192eb226e1af44d1850f124e48a42f393bb0a6a0fd4891418195962bb411b827107aa2bf2073c1ef0492108a004c00d01f64484099810b000a142c03185430012442c9398f970dca029493f4009800a042c00681332242142c5f580fb0a862c4403192511202240c482922910ce4c240db820f01c6039c0018009014a09c40c08f8d1f464eac0d78f8712f2450c2f393bb1f5214d495c86bd07f5083e099816b19c106de031820f01c602947c681b71f31150e03190971f3a08a40528b1101c606bc0dc8863206244bc492804525d6268c283450b81f64484099810b000a418482d8f8b00ce4944052890310ce24a407282bf20d61424258875920d10a86284870f09460a82211cadf17de05ac5bc420fa6c22d9414a927283df2b7c5f7816d17a104ce0068005026607bc7ef8073131e150c10741ef821604cc7e581ef001a0014034874d249a3f9410786f10da221a425188650bd24ca47f9866b0de615fc7f784232582142a3a6d32b1fd64c941af932f1fe61f447f8413382661d3444cc07324ed1d360998073131e0034002930d0a870124050417987220d82099c00d02f244840f7810b000a17a42f3866b272a18cc2a184e70e9a001407d87610d12182c26c8869026608a45ce486980921b44208474d80ce139c4a3905b00921b4499486f10822219437984a320de41ac28582bf124a47d4953897704fe108c3d9874c8a8700340f781790bd2042c9ca9121000a4184882909704521d749b69135057e2e1a0bcd121000a29ec085800d03de05e49968991255a4b642a184e70e1a44c22a1c86901f6150a434c22900c64c3405280e310d222642f493bb0cd6265c0d7820904952646006800503de4c349978991021603ec2a180a514fe139c3f1913094ff4ab496c822926aa4d7a0bcd30d0092028400d8a7b255a018c1918a7f052a03ec898936125b2150c27381b7014a038c434930902f2041c4cb855b0bc6056431c898294ff4ab419192ad25b206dc1148adb04922b1253ec6e70de244c253dd105087e442a4c8d151087e44da2a1cfa3087e3e720f7c00d000a07bc2a193191fd2493421e8fe483df07bc024886b80e60282432c6f50e29150e006810b2242150a42fc86b1255150e0028b8d254208a403189910eba03ec9b68b89014a038c433890311520b7c21e910922921bc415f842304fe05b457842dfa25e4e040dc8b25272a2b3a150c6b9082109261ea823684570b4408e4133a12a10d484b413198b205d462140c58dea4d9a006c0fb0019029e16a811c801b06b40858005001a0a840f281e910be44844328d731ae23e047f18fcb1f8e3f347f08fe5095e08240538feb25aa2d9c66c8643043d029e0358209020e12bc01d925f0dca4c3c2bc857d11e623dc47c92a710ba225c43992d301820314099813109be029c1d9854305be17f4476822b04912196085800d0542079400281ad10be448463988651f3a3e34273822914fa29fc5d4809b012e281a432c0050216003415081e5035a217c890886507ba31cc03180a5007612bc53d84e720624e3408380c110b2217441988f726ff1a4c9544a7b87ba018c6708a7b14fa29fc04d8097140e2ea41148171212e20cc41f88f312121a3a432cc7300c63e6c817909522460294083803704520f7c27380e310ca29ec943534fa6fe4c3a95cc0631f3644a484a9123014a1b9411484e724ff4b4c8ffd38901c531ce7c5906120be47fc052803b095e139c03380c110b2217495388f70d1d217e42f9325249a083a42fd121128e018c42f843509ce3e6c8179095014a00dc104822901c62194434885b11320304281824a90bf018c8918f9d212e4e3401d84af014a08a4060885910be218c44c80e30a02092a4a3d061086a417a150c00d021600140f782a11f023f8c7e58fe918e63f94035857524be3fac00281ef128d497e01d86e5261e41369a8842098e701d44c68c731fd540ae2b28ce38c221352150c2a1249a001400681ef0216338c89790652136139c1148ce1175215fc11b82390cce452c1ea87c699c70014150924d001a07bc085904d2056425c9c0822919c648be3ae936c99c7338c9ca8ba8a09b00147c5904d20c2417c33c84e7095e338c66c863509aa419e3058684915700ec98786e511553f9e03992448b333e2c833906120be1b942738067007622ac98742a1a242001400681ef02163f9c03182a1008a48bc273902b0b3148be89191311f3a4e04975803b261e23dc494850e85430014085800d03de44847f38063054244bc89391471f4240d41ef84e700764c3c052810714f64dfa150d02b224644c47ce9097206200ec987922f054140ae273857519c1406e2ba857722713f9e7c5904d20ca419c830905f0cf2139c2578c7580764c3c2838b4f925223da2e5c323052a2f422ccd127228e3e8484d88370076166498741ef9fce01d44c6934f224e112c8a3400d809200340f78f810b9607940f4932f1f8e3f347f08ff1062e08241748b4f2482087c321840e8b97042c0f7800d000a3fa42e58feb128f3fa40858fcb249a3f942ba80050eba) (ReplayFast.packedGroup 6 0x3f947e68679086603ec7c087ef1fd611fc7f184af25aa2d9a082c00908e601d47f587dd24763fca006c005001200342398105220a139c23f9103090a442421990910cf22ea404c80fb26ea3e5c052803b10c221d457b822725ca49ca082c0650012003423f84850866001408284e724a22404481885b10ce042c84d912701f63e84052803b095e038c060824316cd042e0048433000a041492889012452003423f80fb021219e42de90951f1a00ec9834109a4a2240c49484e70a190416004800d08fe11cc2428433000a44bc89193810fe6444c5d4809901f63e7405284af041a041491782de820b00148918f9d095e4b9494d9269068a0d348f691390bfe182c33384d519f61ea467c40e7920624a4480922907ea141429a866b0bc9003600480050216003407384e700ce027c082910b221249cc23e9103164a03ec7cb410580ce00142738009086649444818867020a042407d8c748213002423e8433000a4944481892910ce2404914806709ce105c08686bf041e03ec7c58f8d04520422087c4ad2545043682f80fb2571041684d80fb106d039e006810b0012001442c80e700ca041423891311c2a386484b906104221384274810f045201940864211a0c2425c1148005164a043e07d8f9c820b451c84d912f20ca08a403a8a7f01f62c947d0400d821600242198005049203ec00684e700ce0414087910b11563e5a087c009082e0fb42438067000a139c1ef807101f610cc12986f124a2240448189092452219c494876f1622043c35f810981c6000c1fd85350bca19ac2864105820a442423e9102820b019c273841707be01c407d843304a61bc4928890112062424433876f1622041423e8f9b021e31ca082c21115fa4df2006c00d01cf44142389108801b21641ee83ed049201c4219825300ca217c23891311f3a29f4052803b125600340738aed020a0a5408481a7222601141a68963264d217e0328253228e3e848978a7f1255216642c8471132d21668978467224d09260ef81dd228e1fc488b410b801210cc00285a7159e2e341f6848700ea09240858991000a00242d383ed090e01d407d810b0866019442f80050012169c1f6848700ea03ec08584330fba29ec91d8faa821713ac08592390fba1c0462c42498012169c5678b8d07da121c03a8433000a092464b8859132326448854c9789d6042c91c84310fba316637e915c90b3019412980fb0fde2162124c0090b4e2b3c5c683ed090e07741244acf800a139c5678ba918b2424482d857503722c8a62cc0090b4e105c243843301f60014273806724a2240c4338c750fd21f744948c590a1a19e45c990a526c6428a63ad3611f4631ce05280e298b3001492889031252240427383df18864e7a567cba9159e1fbc8854acf800a01c407d84e707be002421992511202240c4338929159e310e33c850c9753027c0044b93a13a1fd48494b8d8b4e00245c48487225201d43ee923b22552e2600484670fde44c25b3d13b2582141a42ec53f07ed0a1e01f80a5095e0a1a106cf9d007640c49c6853f018248cc1fb420b87ae0eba087d22900ca094c11381a3034a4b94082831d04fe0364943810f1f3600fc7c3410f841e00dc817410d814a083c00688f311ee043c086886310ba038494782bd0576082c1068870801b0f74032825300192c960529379041d2bf603881dd01f63e8405280e3044e068c972810515fa40d2588c07101f63e8c05280e3044e068c9728105206e2bf601b883e95e318dc4084aed80ca094c11380df03460694082831d107a22b413f42df8b4e001484b906104520b7a567c06504a63e3405280e3044e068c972810525c2407a565c39504452b1636b8414932303ec4c891031f2e4dd463a433f867e069a53fc4eb24721bf48a4485f9f464d8484e80a5095e19e4071885f0a0d29ee10784af11ee24a433b850690b321647d1492b87ba0294107803b14f623ca430c507018221844954859895e00ec05283dd14fe29ec29a853f10b240dc0608045040e4a7a53fc3dd014a12bc53d88f307ed29ee431883301c6041496549a38fe6444a4cbc47d224505c60b89286932319e4848494787b2142e33391ec849310c421541338c6a134a073c2530266039c1ee912281cf02940328a7d0266448c01d80e6842344bc8848fa10267019405284e724a24c54481831d10ce069411380e2821713ac91c86fd229d039e10788f323ea20cc70e8105063a069a006c0a500764d3a004c0e7000a0034099800900e6042c7e5898f1fca02840248fe300863e0410892771fd5084603586e5041e23cc953821125a5039e004807324ee0024039898f02660034085800501ce0284016804900860114124850a8e9b4b042844543a2323e6445591108a1744c48918f9d041e12bc05288f710ba4e34060414182820472107c03b261d039e039898f0142012402185988013042c0738009249a3f94099800d000a4b541078fca8493139c107c2491621060636483fa81cf00249268133001a042c00280e709ce0604107905a8303042c0068133001249340738067000a139c07d92511206219c0c0820f8492083a211c16d02d62e4a124cce102da05ac64b82491751083e00284e7162106067c580a501ca0afc3ae906a81cf00148309105212e039c1148181037244bc2f4875d272a4db45d441ef82da))) (q (ReplayFast.packedGroup 6 0x2bb67758ee715a32b0c13492f70d361a7417c937100320a1412c8343075d2b3e214914495870bfc1324a9f895e2fa213ec27d25a50b9601f82e504c529fe2428047263d29f603483231c3929ee2a68a13926225224d1c6dd04d5265e2ff859e93231a6c9244963829a47aa495c1870239249603881dd0141228636982688a87150c8eb48618cf243ea2e5c6090d09141e29f83fa850f4c7487d41af89924752084c575087a108201bc10123aa04248bd803700e606bc8dc844b24ee47720d7c1af23ae00dc219810922f601cc02493a70142477421f92b1238e17444c741af806e10cc4924037821245ec7f391df00e603d480c8037238e45142778901120648a449480fb1f8a04048ea927726e2477434d820f0a1246e42518049082211f48eb8c4321f5018e36f8268806f228408091d5021245ec382807321f600dc33c903323ad00de031904b21f6082407a901923aa04248bd8fe723be13ac01b80a5017601cc43084a3095e46e40248467081e263c920914116d1042607a90190b9604048ea90fb01f63f140d791d700c6412c0e182090cf204248e385072506018c82580fb1f8a00dc07a9019014a43ec104810123aa172c14380c12372128c024883910d2103c8ac91dd24820a4459e41af8b9603d480c81af08fa11c424184852372471c8ea91dd24a22404914820f114303ec7e2456d84c645620d7c5cb00c6412c08080fb23aa43ec7e288a1233a07a42b691dd125606bc846931f1396011c8dc841b22b212bc1488be89257412c87d8fc504122b7c5618291043a45641df8927808e0992450d0fb00c6412c0e0810123aa03ec2e580f5203215b48ee8295142e2b7c50980970136077c50393a92119172e2e584331142475c492c455087a477490791c6914310cc45091dd0adb018c82580f5203203ec87d8fc50cfa15b48ce81c1250a128c2578869237115b607a901901f63f14052806503d21d741bf91df063a13ac375856c914310cc21f844b238e46e403a8049265e02848f081e90fd64672031c04500c6475c0f288a1238e01d423880a09143018c8eb804501ea4064033810101f6475487d8fc509ce2494493917b1fce22848a291de924f018c8eb810123aa249407a901909ce03ec7e290fb00ce01144509250924b10fc21a91dd11571d248dc48a1814a2404481922910ce038c114908d263e272c24291b9041e47722ccd25b06ce098a16fc7e323c1018e07a9019008a018c84681d70b32471c08091d521f619e421e84e7114245ec7f382df23bd2286273843d2681166603885a721f6040407d91d51f8a19e40508507a3aa03d480c843308ce11cc8dc91dd041e12bc2cc88f722f624a47f3850709d6477a031d0fb00c6172e08091d480c7172c8ee80f5203208a407d8fc5014a018c8e3887580ea4c5a031c063087a139c2ba91ff0839172e07a90190452018c2d3845501f63f1405285cb238e139c372927e8b9713ec03a85cb02f705ec8bd45cb80ea172c23385988b9709bc0b189790b96467242fc873114121763f791d690b315740ae48378fe246722e5c35d0b951f663f591e08e3f05141df868f8c8647922ccd1d70b3246e48eb91d501f643ec7e2841b0cf212bc3458bfc8b330a4414a9159233a4a342a1c7e923c113762198463266646e226bc6e7052e09ea215c8d90669106e26b860309b90b5e01f885c85431b9421f92d312064a9c4948967054106e69b2820e821701ac92c40e78e0649d2006c0e7001a00140858fe517520b5c7e5841b1fd215d47f38fef164606e47e6441b8012003407384851fd6106c7f080db0fae3fca20dc0e7001212143f88fea85af039c0048005001a042c7f282d71fd212147f583551fe601cc3ef80cb1fc10b5e7e6843306aa3fcc2b986790dda3f9c7f793230835092638f80b0842300ec2578509124e249491492a70d1d04361678310820b0b5c29740e7801a0024002810d0492036c07390a5020a12143ec909a820b139c033843301b6429437692d3120248a484e8105213611f484a820f01f63e32073c00d00e649dc124821103d2002423e800d01b6001408684e700e610cc92280fb0856454c895915d1f561afc8a284af01cd10ae273841701964ddc27485988423003412480db085608448a344e9845215fc5d6442b801a01cc1249245000a036c08684e7001210cc33c842b05be4572215c10d00ce001427383df001210cc3ee935b0ae6240c4848a9f10ce027c07d8b1118e90926006889900120034039810d085611f4002806709ce0f7c219924509d244a48a791451202240c484922910ce0922274c073068a019c27380fb0dca4b4c48092290a861f7c895820f1f5510ae2159117228e1f7c1a2914a885710ac1a2c70326e10b7e9919144849310cc04f80fb18ea3e8c588803b095e4dfa106c561082904360068009021a083412482df01b61f5c89c42df8fe2444a145c723016302c412c4249801a002423887f1222e036c108c7d722950436006810d021644c45d489a30df2425c0398f9f01b6418414582290372406c568420d841a44c4242912e841b11c42399146820b041484e410d80121c242d3810b1712121a085c00d00e648da082cb930fba036c852400d801a00242198005020a3fa4242847d1fd63f8c07d8fcd1f02083c25788f7125219f42874105801a3f7c0048005020a) (q (ReplayFast.packedGroup 6 0x475421982a11f8a00bc0bd8eeb1dce2134425925b23ea098c2c687d90aae162c25f92490d361a949684557898a155c20691250db6412c17591e08b1b03948ee91df006e3df4040807b0b191f6601b8f7d01ca477422391c70866492a2c6d17b0a8640622c5c58d0b16186a150c0e523ba05ec01b8f7d054210cc22c844708b6114c8ea91c723ae46e402784c910c220e420786b90d361b6c8ac85350ab61de48f080332096423417581b1020e143642f8262854300dc7be82a100b63862150c2a101ca47743ec91590d8214348ef86e302f600dc7be913d01210a8607291dd0fb2456436091df0dc605ec150913d18e90a8615091c7006e3df402e805f211a45ec87d81cd23ae16444b74c758a1a05ec01b808f1ef91f66286817b006e3df4078901900b6023c07887d9203125ae01b8d711ef91f6601b8f7d00b6013407291dd23be212c8fa87d922f6150e15f84d68a1b477c07291dd0542471c01b8f7d006a46e401991590dbe21848ea8031209600b4371817b0a86478435e850d0e1e13ac4b69019264202bc03d809321f6499c0da8c7490c311847d4450d81ca477401680371efa00cc8ac8035237200c4825854323c21af415091c723be1b8c0bd870f12d624a4284850d094620e4231886123ad150e36f830f04d50a868ef80e523ba1b8c0bd80371efa105c0308fe325a64afc481802d006600d4018892922b246e482585430dbe475413e850905421af4251848f23c2157420a4fe389de139480c80f323a91f6607291dd1dd63b9c1348ad10dba1f648ce4fcb8fd2475a2b0c55b2249150e07291dd006e3df40198035006245648dc904b0dbe13247d4841508ea15842a1427d8dc6139413e4fc78da211dc7d44fab80a64b0a7d4c04f004d325e25c891511d522ae01b8f7d08ae113445591d698eb044c8464ba98da62e26182826a96d302049314afd85ce2bf2570c6cd25512a7e37b8c9688d71bac0178b8881cb03947e2817b23be00dc7be876523aa2b848eb84571f5203943b2817b08d64da454f4ae198ea2b8257ec6cb04c52b860bd80e508d61d9454f91d50da23f1401b8f7d005e2bf467d91c6953f47547e280371efa46e420d844d153d11ae570915908d610cc01b8f7d01ca3f140178ba902f6477c047884d24522c847d591b896431b34590446ba3aa31d423591c723be1ba401b8f7d01ca3f14017817b257e13bc5b44fab88ca3ea68e38fa18dd22b3e0178ace9f37126c3924ae18da609a40078ae124ee45ea570c6d304d2014482580552372099c01b8f7d01ca3f140178ba902f62b848ce8c75060e478436485471f1b0fec621c8fd10a6023a570d1df0dd6412c8dc80e51f8a2ea40bd80371efa0d8c0e28f8d109647d453e827b211a0afc80c8c4301f2475420d8b25095e471c570936b03e5310e01b8f7d089a10ec62191d5238e475c37b87789f1b00dc7be802f01152ea601b8f7d00be016c8bd88ff2031217e42f813481cb03fc0724b118dd609ea454d1d70fe7073487d40e5a3aa2c448ce80e522f622a45d487f323ad2ea601b8f7d11fe406402d86f902f6477c7c591b9006a023c42592a7228a2ea48e34f8b8da23e1e23d8714915300dc7be844d088246e49b491c681cb46740bd91df006e3df402f86eb01e2406427582bf04f622a44568867264203940018e150116113422b81c52372475c3a4904a9f0318dc9154b11a3aa31d47c08f8b16223e1c8bd4f8b806e3df4016803304d245627c0cc7502f6477c01b8f7d0d361b4c8ac803315fa471c7c58f8122f53e2e04093709f0f05ec8ef80371efa3e0670a8e1981e2406270ac6eb00be2e2615f808f259209ea57ec17b23be00dc7be8aed8dd22b3e27292be82f7477c01b8f7d15da00b40bd91dd18ea2e247e2804f009a012c8dc915920960a3c14c86cd22f6467437c88ff1f3e4064846805b15fa0234567884d238e48a41fd85070a8e475c8f0846f263535ce22891d6971305ec8ee802d001e00dc7be927722f60a3c8ac805500a246e48258b89238e1d948ea8b251ae306fc87d4c9788d60c6a5c4cc97006e3df402f8b89011933ee37b846f0e29325e01b8f7d0362071c846936b23ad2e26426922924aa494c8ea846f095e0b5c8eb417b801e00dc7be8297053e0a748bd919d22b20154028804d2372412c7e2845302f6471c5c480cb21192e2601b8f7d03622e225c6d3cb23c12bb68ef80371efa2bb47e28b8d18ea477414b844722f64e148e34c75806e3df463a8765238e11048ea4c43806e3df422b8c4298eb00dc7be93690eca46e422691d498e700dc7be844118871d948ea4b8d806e3df45c68c4323ba22848ac828f053245ec8ce8f9f15ee423262cc07d24ed310e01b8f7d171a0a5c14f829d22f646748ac8bad00fa42340d8904b060a09925d6d3710d3609a25c6c0371efa2e348e38bad23ba0a5c9c2917a975b00dc7be88a122b20a3c8bd8ba9810249da5c9c465082105ee01b8f7d052e05ea5c6c0371efa2e2659291d5167a2da607c9018967b00bc5674b258dd2018401784e508524b4a567c05b159d2bb601b8f7d15da4564147917b053a477414c919d00662c467cf908d11fe1be48ef93710102471c57e9019006e3df402d80ff23aa11045674afd806e3df457bc1b521f52bb601b8f7d15fa4674576917b052e2bda57ec0371efa0a7c57bc8a123b9) (ReplayFast.packedGroup 6 0x43ec8eb85a323c212fc15e8d730cf6093c14382070aaa057a0d0c287022606bc01b8f7d2032016c00191b9006a023c42592a709ba45ec0d081a500fe15bc8e386f108410af625f81af006e3df480c805b000646e401a808f109a496c14382db0579155601b8f7d000646e401a81af2032016c047884d24524aa492d828700a2012c8ac8fc5017e4a9225fc00323720a1c3668ff322b10af6131830f22b106be07280371efa000c8dc845323ba11348194003850e13748bd80371efa406402d8ee51dd2014c25f8fc50abe15548eb87490ab64774001915900660aec047843308b206bc89242bb8d8200cc373805b109a212c92d91f512a2098c26b8e1d05960ecc15d82bd036f150445a82b6800713748bd828700a6157c2aa91d70e924774373855b097e3f1401b8f7d2032016c36f8d71036e4edc25184c9238e10cc8ea925109ce240c48492bf16ce219c429800301c6024c12290fa8abf0a1c26e917b006e3df41478293052e45648ce8ba923b9155625f8fc5050e157c8ee8fc723aa22ac2aa455f806e3df422d85558aaa00dc7be87f3012515562aa884b254e12fc7e2828700a613748bd90191f8e47544559251238e119496187e523c112fe1438053097e47742af92c323c23f2c25f91dd050e014c2af92c323c21af426e917b006e3df414b9019014a00bc02d80e50ab64edc20786df0946456457e884d011e11641504afd806e3df4017885b24b6030457e8263040e467416d81e702b5157e26e917b006e3df425f91dd052e4064219885f10964a9c2af91d708ea118c8ea9251238d157e25f85558fde477225fd019006e3df4017828700a613748bd874923ae2e4c8e386f1088a12fc23b91d509ce4afc14788a122b112fe14386d101ca02ec02993b70822157c82d86d1050e014c20884a3276e15543a491d7006e3df45c991c7088a406401784dd22f6016c30584bf0b36475492884e712122d9c67088530b6a02325c9c6d1050e1d2407286f300a611949db85551726182c929930b00fe167a5c9c2870da2014c23293b70abe2e4c07280bb20b71d6c26c503780621144283501b809a09a2143c28710bb40c48ee4287906e412c81891dd10ba40c48ee84dd22f61b9c01b8f7d052e00c480c805b050e023c990896d266646e438786b90d821af48ac901b23c131d636f8c74a06b487c2c24287806e3df4018805b01ca10cc22c844723aa471c37e8779261642342b781070362022c42593a1050d40ce3ad91d4a0631d74072502f913a098a80fc051175135ce01b8f7d006a14d42ae8d7307f51dce3b982d89fc748a401b8f7d005e099c5c6c6b90dbe1b745c691b89dd7013c20741b788c606da6b8c6df00aa1052568c0b322592b3e372844700661b042c548e384b20eba26ec0e50dfe00dc7be8eeb1dce13749b882850032003c3ae91dd053e0a748ce9159067b0d0c19e8ac311530ebc34bc72304b105c6969841d01c61a5c0b844dd81ca13742c6c75d23b9137607286ff203200dc7be84dd0b1a10cc22388e3238d163601b8f7d00b6217c7e2858d22b200cc047458d81ca1bfc01b8f7d1dd63b9c026937104d22b4403e86df233a42348dc81bb0aaf00d404844dd81ca1bfc01b8f7d2032016c42592a726e202048e384470dca4b4c27382a18ebe47520bdc6ad0d3a1e7a072c4dd0b1a42342ab82a11f8a477c07291dd0dc605ec01b8f7d12da4c8442f901900ee22a401b8f7d02f60a847e2855712da4c844b744dda3be05ec2ab80e523ba13748ac86c10dc61c3a4b7c02f011d217e017805b011d13764b791d710be4c844b6855705423f148ef80e523ba1b8c0bd80371efa4ccc3878d7123721ae435e91d500aa47845678559238e13749db496f9fc6217e2c6908d0aae0a847e291df01ca4774371817b006e3df442f80591153017c030917b0126471c4b791d5037246e4454859108c6263a4b7c705006e3df43bc88a890bf155c01b8f7d05423f14017817b011d16362ab80371efa0a847e2802f02f601744b7885f22b200dc7be805d0aae0a847e291df01ca4774371817b109a4c84914896d0b1a47545678861041e471c35c86bd2372478402a901f233a1fd48eb84dd0ab24eda80fc85f22b203948ee884d24520a847e2858d23aa083c8dc8055006e3df48ef817b0aae017443086bd23c21ae470c458d90be45642c68fe323ad406e02a8e189fc7406c7f191b8a03721349148557006e3df41508fc5005e03948ee86bf0a0e168c82591e11fe7014418789a29fc703948ee86df00aa1fd43f4919d23c23866183826a9ae3155c8ef80e523ba1b8c0bd870f26661ae435e91b923c211d42ac8c7580aa4eda2c6c84b254e47d401b8f7d00ba155c1508fc502f6477c07c9019228a11ac8e3917b0b1a11a4921496f95ee0242430c02f0dc6162a42fc0e523ba1b0401b8f7d00ba155c1508fc5005e477c371817b0b1744f4047455781ca477442f908d0b16456436085568b1700dc7be885f211a01741508fc5086603948ee845923aa111c8e3845b23ae114c8dc802f02f63bac77386df1072015425f84c5276e162c2ad904b0362022c925884b23ea163242fc0e523ba00dc7be845923aa111c8e3845b222a475a2abc2a11f8a00dc7be802f02f601742ab8af701151f6625f84c50b15155e01b8f7d01ca477422991b908b6475c22391c708b2))))) (q (q (q (ReplayFast.packedGroup 6 0x45761e18220a2b31c9c91548b9919e22e28a9c4950971453e29385ad0b09452e32e8688a2931a24345865d0aba179a8a1c65f2273148c34451379262153289ac83d129544be07a80b8a25716b42a69127125944a62ed8ca50baa329c293865503f2449e4749123892a328a888c5190c6a1a12882c60b09b1440e49884930a920fb426a50fb89b2426e26a90978dae4eda84ac8e71339423638487f6a113211c49b50718c6618dc6528783195541be2d385d50bb6329c652865502ea1eb4902506b906232aa832c3cb0caa05d43d68233066a418646d888ea0bf1b6c208505b8dfe0a12825c82b195540ce298811ca06324dc42382f6a033197c3435011911224da7f1c5230d1533866708b549f970cc411482c09f8b196406f82329f5314b42ce4f7d84e20cca64cc7ab19313cee32e85d50d0d3c5624a84f49e23053418a4ee9a3e613d2772cb55160209045cc4d738cc247e2670c243195131ce165827110da23141614ba98df61f0a5c9c701261515ee06f86590ffa1d1427a891d1246210c4728895135208cc2bd881e971b1c9c25c4b798cb205d420c92470465248649084f096cf049410a49219242207a57ec15323c92bde2c6881e95b324e4487496b91ce26aa4a2c9310a9122ce32b84190f6616ac2938580915705b419a48418cba210244ec3b30c4e02fc42ec12f043121662ed86330d0d21062e68686906f1be414247f39192248a38bc8411331168e48a88848b1b25044d5457d8e0225122b6c8ef1339157e36e82668aab40448758229211115162b1805325c5138e028826489bb210c27944d78da6099a25fc6390445126603f924a80d31264034806d00d63c42034c4991e7601a478a449980ba017c0309070885b017c22286f101224aec210441f83ae4b921bec6d305cb011c13442bd838a0b94157c89d01250ab608981db00962162150c07723dd06be378827a82ff157492740e580ee22cc0d540378d8200cc426884b24b647d44a8826309ae0ecc15386e700be135c15e8e1c800705fc00180d701ca1cfc01b8f7d1dca3ba40d0917b00be06bc8ac80330542023c426884b24b647d40788fc52062477437386c112a2135c70e8263055e0ab415ec2cb07920af216fc3d90cce209215ec85511860b12154c65f10490a8600180e5006e3df421981d9238e111c63991dc83b301ec58941af81ca00dc7be81af03b210cc58991c7088e110481991dc850f00d40e8842d0b45076607281d90b1906062a3818083b300dc7be80e5000606848bd805f02fe076441b8287209601447f9830523c209ac35e86df237200d4048884d0fd248a48eb83fb03ce1e1c56c4287906e07640728003034245ec01b8f7d00be05fc0188091109a0a1c18382de850f00dc7be803124522e34135804d1fc63f120ecc1d912d6412a0eccff305bd06be01b8f7d000601dc8468af7000601dc03d91c7006e3df481891dd088e06bc07281a122f61bc4846805f02fe07648ea82a1060a412c0188091109647d413d8107227e0f2401b8f7d088e05fc02f8305209600c4048884b254e44ec271884d24c20c1c8f082db026a14ec14342a183b200dc7be800300f6471c81891dd088e003c07281a122f6017c0bf826b0d721b7c36e91b90916478401a8bc7012221343c39348850f00dc7be84470de20f7c02f825302fe000c06b80e50e7e3b9477482db060a0c1c82591e100620244426884b24c24a1c8fa92a7026a09ec89d85450552137c16288c90bf9076601b8f7d000601ec8e3903123ba111c07281a122f61bc41ef8077211a017c0bf80d70e7e3b9477484fb03b222b489f8093109a212c953913b021610848eb857d0af205cc0ba8287237211d40758b78850f48a402f8253006a1afc94383fb25521264313824f89ea210c47541d982fe00dc7be9321120e02440858035005e475c8dc8fc50dbe11d47d441af81ca000c0d0917b0de2423401b8f7d00be1c5c8ce417f800603940d0817f22f5068603c924482ff039401b8f7d052e1632001c0371efa13748bd828700060a3c2af805122b1000e01b8f7d000646e401a828709ba45ec80c805b01ca3b9477481af011e2134914925b02fe06840d681e703b2475c87d908d0b4608a48f084bf07f64aa47f99159254a16344278897057616f405f824a834305fc0d780371efa406402d8003237200d4047884b23ea13748bd81a11c3a0c7412791dd0d7e0df40bf81af006e3df480c805b000646e401a808f109a496c14382db060a15b2127c4dd22f600dc7be901900b606bc00191b9006a023c42591f50342387418e817f109a496c143901f22b20df4366824d85b6098a0d0c4dd22f61b9c42e417fa33a00dc7be84dd22f605fc87d81cb049e0684846832315b506860d780371efa406402d8003237200d4047884b254e13748bd80e50342471c92882a0834305fc01b8f7d233a43ec0e5824f0342089c1438113035e406402d8003237200d4047884f112e01fc0d3859123ae19ec126424f806e3df40d7901900b6000c8dc8035011e212c8fa84dd22f6039418e8e1d0dce16320bfd19d035e00dc7be901900b6000c8dc8035011e212c9d091f509ba45ec127908d12a60c8c38b841f238e1b848ee90fb035a08a40f8817f08de15bc985424f835a06bc01b8f7d2032016c00191b9006a023c4278897109a48a4143811303b6) (ReplayFast.packedGroup 6 0x114c22c8e6c9a4b34ac2258d24a6f311d426393778ab210329bac5d1085d4db63e59332959f0184567536780c210829b2c6d7098e10429b0c06105324d829b1c29326c307440485347840608149a34cdf903a337a9afc6a50e790abe1578260a6b708049aac0091bf14d3e2348b12a69b37a421c8df2a6934d2402a80491a354d2669280471c251f2e3e5808ea68315bc18e805d03624e42996c58f06b54cae101820504d20954350802a929f18f41e0894ea64f0c1c1335325817e085a98ec7350e721ada2d1c4ff0c4202fc10b85a322a54c6636b86d50ac54c5e390861aa61f18fc05b80af0c360e6411152d98c4a2d9a968d217009641c2961c513080612420cdc197033600aa960c3e507d2134a8a9c62122a54ae639b87330d6d4ace3c687930d6d4a6e1ea8665033a08ea92fc6a70d361e7a927d2170c8a0f0c8f2804b082a4b7c39b8818a2f7124424486f7247145661ea818b046d4526332818d047144ae2799129908624fa893c665031a08ea891c3d5033208da87dc6110c16167a772c5d125b133868d68f6b087646f217ad13712250ab63148789101e4acc5b24009855a2e640048ee505ea32a431c90fb195a338482550fb9732002417a8ca90cbe3b9431c9138a05b4b5465642ad9732002477282f519520ab41df863923ca148c8a44b658a4e16bc2a642ad80120e040048ee517320bd46548b0116ca3084631902d01f603c41568bd8a05b00245cc8ee505ea32a490b92570f3a15743458b9900120bd42918ca896cb268c066805124ad0ab612f836f1fc23cb45b281bf039a40b4156911685eb091458040099732002417a50718c8a4b0a837c64519c30f0c40a499d9e6a453414b910c85eb33846108ca905ea328432180d1043e050c0a28c630a362f64132825f0cfa001217acce11842267417a87270e5a32ac79dc64522f526761dd83b31956318c4cdc64525810bd66548621184233844cd8cab0c8a0f0c90b92c3258202ec08f8c63194613fc24a84b91226246446788bf24be0bd412f8bd885eb0ae41c482f4933720c465448e789fe328a29dc1472481010e1df924e80132e640048c210772010c30e86350c6e328465587fb0e5a14ec838880f2252264a29dcc210086187431a8ca10c6e32ac3198ca50d161cb43fd80bf077207e427d8ca30cb2125425c890f1232245447488891336086429d919c8087010c7f18c210c5e0ee40fc85a70bb617546528ca70a4e19544738cab0ff61cb43c1880f224e264a473cca71842195429380bf0c5e07e429188fb195a328c3fe83d30f52125447388e911ca26ac43f890f1276207c44e858109ca318c25c83c122b1010e6508519008632ac34586890bb6182c39d92d110210bbe39d84d28087146494d400985de2e640fc8b550c7248cc6108c63076644ac65592b9001232943c48f3b194e195429390fb008632842cb906e808732ac6318ca50f120ecc8ce8043133943ee3fd85191942328c8ce84952129010e6558ca50ff607e432a85272246239a004d23318c6308431c81470bb607cc10f90fb008603bc956826517b2097c00452b98c5218b465292b9194144ae9198c630c7207e41e1921725860884068811f194a328407f92ad2592329c65686550ffa149c313878722554c1e29388e8a5d718e434452e18a4618e447d52738f7e49ca96cc1470ac941be31c80d120de495a87dc1f301fa087a837c143028e43ea5b5c7a9229d0bbe5cc82ef06ee2dac96c8c211956321465683bb1fc6176c83791df194a24ec6508783132a467296ccb6b209548ce31c920096d70bbc5cc863725822dac5aa8377190a148c31b92ad194e196c3fe83c103f2328c345922b129e41bc39d8ca5244232843158527092a25225b5cb9905de18dc1e0837716d630846428cad20324b242ed906f245613ec28c8ca51276328c3938ca10c5624449194b6b85de18dc9608b6b25ab148c96452c1828a4b0a177cb9925820bba968c4d909a6033c8fb52cb81a2485a964c63711f54b0e1e191e489970f0c2659216a58318dc96083c323ca079c7f144cb8996205a960cc6318422d5431b85230d1623ec95685a70bb6328c6568ca7194a0f4c315812f0f0e149c2a6892d188a2304153923b81be1d1416242ef86c632ac1778523253618d4319923aa53723ec94d42ef9842318c6558bd90f0a0eec31c82ef233a32848ef929a85df097c3c283bb1332266c46788bb24b20bbc08f8389043e02ec15c872d01a2328295cc1472563034410f523b9842318c6558b55194248ec65252ad8cba175434252a199564a6e4158cac99d71e143c38ceaa51f082415951f18e8a47c440f48b9a4b222e415952858e060a128f3c65b07a61ecc8f3528380f20a0a93fc2a704e20b0a93ad063131e0d62939c19306b549a628c868aa4c3233c177525f8ef6205292cc3b304be0dc417b524f828a0872926c6d904d11fce16287f309e948ee1dc889d0f1222244cf919ca46702fc8a951e782ea207c8f38232a45f037c83251dd81764772909c541116a0ad28ffd1ef058947ce03e82829f971b64133486d879607e4437886d11b623147e551ef9126231a8f5c271058147868ce92130431477e28b863511f521063198840a3bb047c10e51d785960d9c17751d5917a211410c51c78dba1b6440c51b98b7a15328cec72d0c5a203a8bdc3c32455)) (q (ReplayFast.packedGroup 6 0x3ec69b844d00b611bc0478691109a213c914925b112e035457083fb04c6012c25584a5076636b429c82e1025204bc0919287015237e40db82b7045a22d4125866d11d111be0b78e21051e0a7414c8e391da211bc72d46918d9a010430ad2c725490ea605e80f11ac905be05e8d6509f605ba13cc97d030105be026861903fe181c10280d500c6134a084c29f0376024a05ec2791b1a042405e89d51c71042608489b11a6e13ec30c860701761364219844d107239e205ec9b11a6e017c137810904f2363405e8293177e396c80f8dad075201ec03b8e951b9a06c4592816e8753042480f8dad0da626c469b802f040608149338e791bf206fc046884d245206049938ee0817b042412a89b11a6e09e46c684fb0c32181c05d84d9040607fc10280bd24ce39e42578a19167e00ac02888631bf102f6017805f011e212c95391f5109a094c30c8607017613640ff820100f601dc74a8dcd07be1bc489f842102ea05cc5bd8b31017a4a1a084c9b11a6e00bc13c8d0903ea38840848ed108b20a7436083a91c72017c4308037011d0ea613c89d51b19042613c8d8d021223fc71c41099c42289c73c83a9136234dc147810887531b441f289b11a6e13ec30c86070176136430783a50c2a10cc2208457106610448838e951d860ea400780150dee1a442ac92dc821326c469b805f005e09e46c68201011e212c8fa92a726aa0804232847b1d2a3b0c378913f0212108418e8dcd0ade0392513c9b11a6e00bc13c8d8d089a2c8447e88ff10a638e402f89e3851e023a4d8c27901ea3632239c6eb08960a440dc42798406081413c8d371a7a38e44f184eb09ce3b7474a83e70dfa01d492484731da2027401582551c4234ac14889b11bf1278e13c8d3709f6186430380bb09b2278c03a8e95144e39e403a8e95040202646fc800910d210fc7684a27895e10d404c8cd893c709e469b84fb0c32181c05d84d9040607fc10289e31cf212bc5428b6c93c707fc9c889e3150a02fc5134d3d84f234dc27d86190c0e02ec26c820303fe081412b8073272239e47f384af1dba13ac5b6ca8716da00ac6fc804510c708246d6417180b649149c2807d1d2a37341ef84e703760234426884b254e218c0b8446f9f3e1be430786150102104c924923908de167a419c4590d2b1d747684279810a035c05d84fb020505be3ae8edc81c3094c43191f504f609e4070869502de20ca697c5df0baa4c2a695c09b013e34969a392489a3307fc1008d1396b234365ce824116092ebe1008df91d2a373411484e7175d2efe71c82971da12dce00780ec969f080468c8d331a4a002259bcb4f25512b5e1218b9a93bf1aec14b870e93ab081410089de82af081410089d502ae277e03c80ec82af181c307876313aa1a243b0875901ea055c4ef8d471bfe37cc6eb8ded08b2017c14b88611d7e1ae435e8dd5264e380a4efc1ff15ae35647588ea91c5e277c01786e300be2f8c33d8ea3166e1b5c5b9807b177e014c6d0820916752efe23183e5040608140159347212e4dd45df4b73840a080474380ed159e003c1348004966f34949b68e6c95af18640ff860715ae358471a867d17c60a3c70f86d904d2015402884d51cea36a4257820916e12b5e33e8be3052e0a7470786d9264e1f8c71f41578c0e183c34481ff0c2a34ac6998d191a3a343433e8ad717c60a4468d86d9264e09a40ab8d3d00aa4d2468985470ad608245b94ad79a6634ac10282011a5e1154004848f00f603b24efcea9052e38ba4eac7630eb21d8408189df1d52360c7588ded13aa38bc12b8073270a4e449b88e871cda1aa421c8de093ab37b46ac82bf189213bc74383e700ea378456b8433000a4924148934713aa2cda4efc1030eb2183c3b086070d12354c6b689df086635e473e80751afe37a46248d89087e3a6415f8e2a9b1338d415f8ed49aff362421f8d7e9cfb01249c893472492295c713ce8d1bd313ac2738e989af3389c73e8de91b12112c6bc4e7d9daa112c73e4e279c6a112c71349df93be0f9c03a8de09adb35b46ff8dd71bd313ac15f8c489bc3080c10282010012027404f8bbf0055277e10089df1bc2002404c809f177e4e426f0cd6d1a8e37a46ff8dd7014a1394374806727652efe0ff820113e737844eb49df8c32080c0ff8607040a080426a8bbf0012026404e809f13e600ac6f089e313be13fc4f64de1937209044fb4d538c0e183c34486150402095c03980db270a4dc41419391268e0d2404e809b0b4a17a45ba8009177f351c6b68de91bfe2efc6f084e51aa53afe22c86c1053a2182746c6190c1e181c30a8d831b2213946bf4e7188823e82254c4a911d125ee222897a9ccf06f42ba842c96eb399c5ba8439089e3a32733ce671cea110c7384b7596ea3a425dfd34d1bc12dd621b8ebe967310fc2258e6695af011c99549f395ae080452a89fb14b629a412189f295af07fc4ed49f389fe37b2156c1290559275630c81ff0c0e0804024809b09aa2dd459c8bbf15ae02fc1208d46936307fc10089f3136209044ea5391840608141f2804900554e3621a8e749aa7019c1084b3783fe01146d08209166d352e10182051a96499c6a95389a4524a1c09083f682af080c0ff8051060a079c0ab537788ea4dda6a9c02f006a354a9c0cc2b26ff2d141218b809a9700cc0178d4aa6fb005c35b4d259a4a) (q (ReplayFast.packedGroup 6 0x2b3e14e8ace8a87017c2a1494d80722c82283c03f0a0d0cfe08c833e83f7171458a411183f6044241dc1fb10751db63ff876c83fb1ffc4a640ad83fa02b242bc1fd10ad2dd61dc8b7492fb0ef44be4ae180822b820d7c06d035d2e1e36e932696fb11449c34181807e060220fc071083d2dee1dd919c95fb18fc57e49558c6e4062073c59301cd21a61f392fe8ee701ac4aa43858db20e1217ec2fd0ee5083636d820c80c70154031447f88fe21a24c7c081131d09b602a826c96eb18bc9924b6d8cc2176c3434b4f8cbe0f5c4124b4b81a214ea59fcd5f1aba186a59cd293045d2cc600483d913012a161df8220944f19540b5822e940316a490249d5892a189c2fe49b183160f541ab4981a3da00224bec631042d225e321822290c719644128821078e1cfc774823090c30f64500484f863e0b021c2c04d04d50ce601a86bf0dca0ce4048884d109648a495383fb0b5a4d9a19cc6e5006a1afc2e185b9209a0fea19bc339070a0cda1c5c38d071623aa419c6510a4e44ac2c14773822a1dca106c05304191bb623f920e8d2b010436683fa85d70bac13146918dae4de2336c06d04f91866797827a8c1f01dc076460780da2602252c0410d9a4a92237c01f25ad0ea623b9364874b090c56042bd8d9a0af21cfc4e7257d0b8635f92a8845b11849b240a9809a4932013c02701520e943b082e113aa08b2170c39f1a66347414a8d20845b1d8c116924d009a02a4081422d874a02a41168d2105c21d84699422d874a08b43b084a4845b02a43b0822c874b1d8c05481ff040a11bc007924d0ec2055c1d283a901aa1344040848a88df11bc926804d02ad11be3b0846e895703b4081446f8ec602a41d29371270a4d1c05483a513aa040c1d4804f09150ea605484cf07510e9623783a51a650ea65a784ab040200241d4829d08a6384a1d4c201001211bc73a933908763a4414e8e16873f0e7c1d444ab9baa0a746f944a59cae0a74708422d853e08b2237c46f1c6a0a3c70f446f852e0a7470743a99cae0a5c71143a59a3a0a4468d439f853e0a4c71a42e185360a7c68d422d9a660a6470f40a984020ea415d8619045a0024237825700e64e443b080a90e0a0b82054c2bb015211bc039822d075208040048761094a095c9c8861926e60e7c170c10105c20a6c59c800485c30b84754439f80e60e7c1d28691246d129612b80732722490c5ba446f8c320aec054846e845b186415d80a9045a11be2378761094908b611680730866186415d83a90956183c30381010d2912ae7f389d500e610cc2558483090a177c2e98d19001a389c14d8ea88c330ea405482010c323f9c72f87610cda00241168e4702023934272809f1a3108b61f3809d045919b672b807304ae4e44721839f074a19b42278ae3246e394c348c59126591866054861901ea35da30cc0a9057611bc72b869100e2388c30c81ff0c0e040407d8e4d1a9e1d7472f82bf09d628c460b8b4b272202fc26a8c568d2302a415d846f1cae0ea46dc822902021d7434846958d0a12aa348ce4d1c46080472f82bf09d62e1a336ce571c8e10e472144ab83fe3784255850d93b6090c53444ab840227ea1d4c7610751129670f828d1c6911be237829b052a383a237ce110522388a1d4c0a91bb637cc14d82bb1ba904c615f84ef02622e1a170d38d1d210aee023924c815303ec0ab4027804e02a42908eac81b34b149e040bd8dba3862013c0a91d5a03649ad80271b1a01ec03780bc81c31b2c175850c804f4d6c06c80a91d5a009c6e6807100fe02f669b8e95088e1d947684027817a39e406c800f01523ab407082bb1a6e00cc0178e211aca1b7c01340e181523ab407081011a6d038617080a91d5a03843b28bbe81c30b8471c80d900b202a475680ff1bf235940da80a50116212c07082bf0ebe3b72170d35b017a39e406c808100e63a5469b8447088a3b4476186d10df23e1a05ec20126aa0aec69b8453017a3b4215dc0a902023ab206cc0d91aca02f476880a91d5a080c1028201020203e469b8df91b1a352c00480a500b6111c229845b1d2a39e476192671c421b0414e8d2500a636b40df82090116213442d925b0182098c25182eb1dc2092e36d937683eb10ec969416f8ab21e7a06cc0a901fe3ab205ec0a90eca3ab2054c0bd1aca03ec06c8d37015205bc22c84571da23b0c0b8c6f71f1505be05483e5017a359402780d9045a38e469b846f0752363402d816f1c4200cc68481f5011e385415d86951db903661d48d8d1a6e016c0b78e21006602a474a84e70882036472d8171257e4b4c147829d121238e476888530df242643688f87011a37340de8ec282e31bc43768e3927923b9a06ccd371d2a11041d48d8d09ce05bc710803304020a6495f86e90de23b7471c8b7d178203640b8422d8406081412b8081005502a605e8d6501f605bc7108d3701520a74768824b045a396a054c3a91b1a39e40548e95086a139c0b78e21008213ec303861909a602f46b281ff040a4afc37486f101aa3b7471c800f2489092e73c80a91d2a10d40b78e210d9a13ec303861909a602f46b281ff040a0a6415e8dad00960352116cdf9075236340548e9509ce183c27d816f1c42181c344867d180a2ebc1478f9f1c7102a60b78e211cf21b3402083dd09f6181c30c84d30752363412880bd1aca34240fa81ff040a) (ReplayFast.packedGroup 6 0x16f46524f7d87923df29d7c6230c42187c67b53ab8c0204729d4c5bd160d376e9018ddaa74b19242c04d5d803235729d0c6b30d521f229cfc65502ea08ca9cec3cf144d4e4605f91fea71b22dc15a538780c63f2c9bed2f708354dee31e84bd10294d863c393609c5f16e40b59243144d22a6165936485a722a41694d01879638ba63fc6dd0f352ece5d98d0119012ece3c28c7e975f18fc5d74ad382320eba454cbb315a51c6e01082d511510d461ec81ff100a0f0c908871a82330d4408c534da69a31b2993c663104d1dd690687750c3539f673e829f264d3fee7f08ffb053a39f29bcc0bd0dba4df216cc55f1f96204208cc1190eee0b62830c3cb20c10a06140835c90bb0ed4315885c966b07dc0fc8b3481a7190c0a180d2a6ef194c29389d5197d3c961e68f24a6eb199499a4c7f8f0631fa069c0d3043d4abe38092aea6e7149c1f78548a6db04a45b24e2ba6da38aa717c88f11b638ba9b6c88f11b61eac7175365854e0ecc42a4e2f85960d947175363a0e24b440ae5361876a4c3c99240578812015a979c365066934063c38d0085db0ed409282ed16414b765af8b0b25ba049482792f320414c4e6368367191d4bce98992f29d471eac7514f258ca63c929add29b19994c3e097930ea6ab1cec4084985888a1bc44c25261a4c221ba9a6c373161538861eb8e20a69304bc9a3c78705e14cae37b86b6a46f149c2a5501987aa40627a0d237110526c68ac818b1e8226c26e6c6d304d5144e2898dcca64f0a647f5523da47a184494c5325876a18ac09782149a570f2c69542ed9106233c176506182ea195419a9061045d4c3e90e82f0933f18c41de899f12f94c0602689a29dab3b5485e52ff809a012c18852f18f561eb468352dd97462c2c0b48c8ea5b30f0440b52d78f5a453a963d29f24c94afe32d83d3045d38fe1e087950c7a2062674c88912852ca671f8c8e962f499402383108b932c5c2e485c319d12c5e59485c1162d4a9636986cf062d2ece0b6816917654a4e35686a50f9149ce2e7852d247b0ffc91e52658622480c1344f258f66207a78dc52d0b9e18ec1ff8562833306640ca802a9adb201c6b64f198c76499234bcf251e360a4478c40b5816a1a5a70cd27319a51c6e32281ff1e76386438d8878a5131df441a527390563352455c7ad115536ee6dd8854a4cf0db43d69196a487223c91bc87d03a5483e08f8b64a40b480c80d8310a4070c4436e8314a3ff0eec15b92f1101d3aa632a85af1d5147c632b91f0a3fb26ac40f51b98c821cec40c4df39be60ada8cec27704ea44d28a9c2a7056544ae3289231127242ae27a85f90b0941362568ae0a03319940ce823e9faf1c043e24fcf8f5a149c2d681750b093f2694480909f4337cc159484f911a224442a88c5109d267e444899e9e8339e41ad4f398daa1b3c3b34f2b9e723cac14d8f409f373a541a2835a9c3f1d3c70f4f878c2618142b24e5f9cbe3c74853829721793cbe32b8cbe9dfb199c90648298de620a2773c7ad1dcb149c59cc65516713b763158edc9dc341c4184906e9dbb049c10a4ed58522429a70cc80305be21e433386fb1c313b465f1837516153b0e0938b649d63005c01481589d233a444474ead877a480a754c52716713a8e3d48c9c9d3310e47b04e95859e0d5a748c87d03a93a363a88878933f267c4074e87847601dc8f648298dea20a273ecef91dfa0a6c77f4e798e0639d603c93709cdb39b414c8293212139b678d828d1e31397e72f829505263c9272fd0ad053e3c6a72dc8d710fd3936726881e9caf0a6c8484e538eba21e2726c745197d391e03c807d1f91390e03881a69c7f0db45854e398e4e136271ac5af240938be0b4833492e325dc4b84d478c7e351a715c65b2529259633383d912c9389e16881130621388e333887905be08ec8f6873f0f46058c06b91fc9c431efc4144e1f8e6a3e6a70cd20d02c1205e39d88169c2f078411d4e1384b63682708c4b32301383e2ff9104810f0624043450b87b2035c2854e038e4e203a0c1c183206537fe2e8852d260137e62eb81f09be722ec4424ded87120b026f4c07d26e1378633391f89bb71e6418a4dd7918221fa6eac13d029e00aa6a9c63b1aa537361ff841a9657151c9a5496592ca01e42854ad3965605d45694b97827200aa57fc23b0236069a169caff193a05ac5cb42ab85a60aaa6dcc313062a36b602882689b5318b43188b709b430b440154d218c760ffc69085629b1b17c41e791fe932b26544074d89892a32fa6c1c0a9063134f63de8d3c9aff438c0028291215535e67e78fcd05223f5a6bbc04d114135b616983ae9acb1a7c34d87c89ac325d444f4d5f809e10526aec021034d1dd63ba86b691a3124446884869ab301cc1414d5387fe134a6a7c0b504b10be617c83ae9a97199c1ec88289a8f054c1124d3d8f6e1ada69bc73f10f134ce44a89d495fb0efc57e4d2b82ea349632a822e9a43184426947818f020c0a68ec3bf23c92de61e58b78842310d4108433988720ce2336c43f0cd9277e37389de9a3707fc98745a38772168a68cc05f26c534262229360982f187c8dc4bc180ce4dea13ec43f04f906e622581b888d701942354a018c922802175c6cb05d507d603081f4977f0f5c93942ad876e0ab25d7c52d1dc92d9e27f9152964b091c96c4b21876a2d9a58ac4411649)))) (q (q (ReplayFast.packedGroup 6 0x26440318d2693232b6c2298255132225cc227844b05ca347c403880907ce1adc37e8d3b0c1a181430b83ad255e35046968d3107420e9c88a8d1706c20cbc3868805103a2f5aa43c97f03d20c524c8cadb0896113c22983ed08661b743b78d2d28ae3ae40238075014207a43f58e508edf1b7436c869b0d7e0f7418d899100b201fc04080751a2e347c6988d391a7e3444373875f1a761c6415f876f28ee35023b7c2530ed60cbc34c876f04fd2b6e995843315b634d403a899126562b6c1728d34a6570954369932a95b711442268eab1d822b6ca3b8edb18fe52163e78ed895b710cc88a87d59cb2201c30683a1100620141d38dcb03764cb471b835705260c8c56d8bd728b63b6c3ea87a91db22f5436e93370f31516e40388050e02516a996cae3265a263aa41c05d0376155aa40d42d1be951fe72c8e451cc62cac6cd547d892249229fcc035021d25ce404880707ce4fe23c0c9730f021cbaa3dd2bb0839284e31385270a9a12543288a12a8f3201c40287030f8551de403880528e53f5e40388051fad51d63f18d3ea8e71c042c787c2a8e33a043f48e72a8df1afc2299382a8db1fa4747546b8fa2000aa34c7e31d013bbe3e88eeea8832024402944082cb05949434c7f900e200c63f5467900e200c75087d11d3e31fe1838c7ea8cb201c40287c30f8a15bc18e9278a5574aac58054638fb63a8293cd279259d4cae404880707ce4caaa30c11303b6069aa2fc8090c2e0eb430686051d0a39ac1f392aea8bb26046f25459900e200c3cc543d89664aa22abc4530aad1f3602f83e71012201c4028255287a1adc36e945d28b21f342c788070c1a201430987c50b3d5176a2e8807100a372c76d8e771db206ec3e680350122163c4268ec124522df2a2ec807100a517476d8e770f9a11442c78ec0a8bb201c402845b08a63a14739945b8b1e1f32525c44708a639aa522ca4b0f522912a2bd4571ce6112c75354598fd63bc2a2bc44f08aa39baa2acebd0fbe3942a29c3a5161651465d1824116bd513e3f887d71cc95136a26843f089639aaa26ce8b087239baa25c7f51d1d512636e8798a88f50b46ec54459c9201b4712544393023762a20c6fd0ea550fe34d87c2a87b2024403825507ca1b7c35b543b8fbe3bbaa1cc7eb1dc550de3f88e44a86b3a4c73b843b1a692cde35f86bd1d01143e25686c5166e143a969c82b0e5d000621a84ad0d8a4b4c00092a88e631c64158873099c718ec671856aa8670c1497b46198dce1862a18c697053a0a5c84851fd8cb60f442f88745112647f2a17c1271e823b72a16c23b0011490e0b4929506ca490aa15c0350d8a0fea980c307260150a618e913ea84f034420d542589ce14224f1c03313c54b3e37892cea84710646605421a126429c1478f1ca83f0a3479e541d901a3cdaa0dd41b1e6a3d441468f42a837506c14c82932219506e88d828f22c5506631d8562a82f01cc9b85415a44619fa756cead271608baa09cb212716289a788c2cf06ee3c42a08c25f0009503e37b930aa81b037c774540b876a08527fdc7a90b0d39f673e8ffa9f9f19547e7433980c20ce2684c0331a114e7e1e5939e830704ec0c14da98c4636a25b6c63316d90bae01e82ea964b0ed459254098066001201bc297006d4e261ee938898e70f24639457b87a615ea93ac07f24e94fee2c893faa77f4efc4ab5407a7ce451c7ad844b1ee550161dc8216a7ff19ac9ff4d478772351aa01c019001e0352a00cb75183d24ae09c892aa7ff14344fd53fd8db610529fdc07f085d4fe638286b69abf013c20844d189a2357a7a4cf4708723d228c4d183087646229f4cf5b27d23dca2b3c6110c06159a9fbc3b904294fd61cd91eca7e70e6c1c883129f2312cc7c853f18c8a20629f7c5dd091d4fb624583e508021ada6a3c3bd185914c61df8d46828314c40a053eb9baa47929f3d3e7236a10ec8e253e988723d8a9f3c44708a6468a9f2c6210c3e32c29f1c6d90e7924ae299892aa67720e420691250db60c5a6dcc6d526761cf2353cdb90d4e1e629f0c6cf0da60c4a9efc6230c3e33229eec053062d4f6e9ed8b070b6a33129edc5bf0b522c225b7c6250c42187c5b74bb18b6616f45d853d987824acc40c4f219e42438c8698acf00094f5e2e28ca6a7ab2e045ba8b32a7a7033c01542d1859e0f5c1ab414185a20502495c2d112554d7e34d935ea7a30e8c1ca8b16a79f0e6c2974ed59daa424a9e6d0af21e20a4484f53cba6321cf29e3cd4b07b2418c11d517393ee090c4eb4e119c224642885d10b16ed2e5e0258b96a2c30f3c6235147a37647242238f6895af2b5c5ab510b84862cea1d2c3a51592091c59943a5848a0e9236bc6d70819357e36b8d5e86330e6c1c88318a213011418c4f3f82a208ba17cc2ff05f1082e40282cf04153cce0f6830503e13cae79991091e7e0a4414e8f2aa2133ccc14f82951e553cfe796829722013cce7998f3f051a0a647954f3fa2c20a3c7a74f33a232442c1498f329e63451c7988291053a3cfa798cf31052e44228a3d1471ee60a3c8b953c58b6616f466253c385a204e408e4e9580ee01e474a499f817e1e0c4cf53c18c46188465b53bfa3d24a526d0c3bf03fe48446d083aea77b2ef43868c44a7771a9c34d8798912f034444b53b98e5a47fa356c3bf03fe1ab46a78d6ca753171c9d453b38b8a) (q (ReplayFast.packedGroup 6 0x3904778832517a50ba603684d304ff200c5ff880510563002073c06d09a6369418a827f01ce2fe44018bff18fe4ada13fc06d1b4a0c5426981310c0a184c2b58f870dba0ba413f8daa862b12b42578daf01523512174c80517d230042e78bfb018a1ea46da427f8dca406c0dc8d4481cf01b42698da501ce201c401879900da369420b81311012201c1cc8803074e09546d98315289a09ac00b8047009a1adc68a848b1a8a39c43798db081cf0e643028803074e184c36c86dd240636bc6d9856b095a2fe45ff8789179101b603687ef01ce01b42d38765082e04c430286131cee09fc2b18ed90a7a2fb4080848c84ff01b42d383aa81cf1d940738e7700da169c20b8101091a04c430288030c260eac2b18ed919d61fb429e87d318ee396476d830504fe36aa073c10100da169c20b88070c1a201430987e90fba0eac69f8ef1052e261c720406d80da1f8c073417da44a19fa036cd870eca3b6c7608e7701ce01b409888070c1a0e8440282e90d361b643e187c51da615bc2c9831d1b9605f469a8483290105f60be875f1dad05f672c81bb006a01ac36483df02621ba438c842112022414483922926120fec0be800b0efe252a174cd870eca3b6c03680e71b5a0ba23d8c1011a690ba672c8e770ef6202440383990c0a0e9c3098255062a15ac6d5826b05d2151c00b804717961adc69a8703052638da073c06d1b0e1d9409888070742200c40283a701ce39dc7608e591db23b6c36e8ff31b561e6401f85350ec63b4c36283fb11e64a9c3d887f91c6e0a4c9678d350ade511a3fcc8030dba201c3cc81311012095438194791a2e1adc2e885cf038a26fa3d8c0e70eca3b6440186dd0ec63b4c73b86170c0a201480d8d6309b612cc07ecc0110562ffa073c06d01ce1afca1b40e780da361c09887f90c1a0e84681896912ce25b491492a7264248140738e631a163a0459b80fd1a7e120c6e0942d1c0903f637280352706520c9b381f52552149c32884950c4e1ec2073c06d1b0e04c412a86dd1fe6039c07e8e851c8a367450b84831a4e01840188dbd838a024250bd2a723ea20244038805142e2fd435b87030df638a473f913b0e8a06ba07ecff30dba04c440388030f3214d41fd946f007e00ec68a80fd1a892b6e30b860d0c0a184c3b18ada9a074814372806d0262340c38780e79fe61b74372806d1b0e04c440388031a3e39947228d9b007e1e6429a83fb11e64a9ca2280e728f236f42b7806b08415116372841702620e8440283a7288a389421082970ade348ca23c7c71b820d5a68fc1310c1a0e8414f82951a2e347c2418dc1288d345e7f986dd02622024403880304aa04046a08d1501ce1c0c3cc94791a2e1adc2e785d1036626fa681c7f11cc52cde14f948480db361c3b2813118fe340c76c8ef10dca2cdca438e4100da259c3878297290b040469f406da90e390403686e5100e20148fa92a7084215bc3e187c70df60c74776913f228a0a5c6cb80f51a7d340e6c387651a061f8c76d4d0398fe1d9409887e304fe515c6d5427f9cee1b24a438e3700da1bc412983df0c0a200c4028613023e151c0c0856b11e647d49539485259e44ec37d856f1dae1f1c18e827f0e8a1d049448d02a90f201c402870306961f12a42c807100a1f0c3e2856f06964b3c71b5457860a138aa26cbf317da1e245e354358fc63b2256dcec520362b6a902cec907571b741d54e73a91239da6e0c04709064c7a6c3ce731b82361a5c4c051171144be72e829f1a7139ce3b28b3f18fe524a6e0cc7f0f46513a6c3c765167f1f5ca424095852602521d5c80710063fcc1d54adb89662cfa525c81d000526465fa882b17e50eae7c38798826304c42198a4b107226441d5876515b6110421d8e6e95b734b421a8d26932304c42198a4b107226441d58d291cd611343b28e8a9497018c28d84d38c2e181426a80a909a50eae1d581311322018ca1a43ab932204c40318a4b1a5210e4693413187420eac037860d00e208fc039899108660e9c309810115b6018c73986d310ca1d741b085a51b8210d46c38e311b8a04c47594dc18742183411f8e291afa37040988e7e9ce751347394adb8202264417286d30dbe513474943ab808e264421980a107560f9435086a904d604042198399074e2b6ca26948726363a4c739ce77086a3aaa1d5c433008e02841d5861707320e9c739948d225e515ca4a826ca25f185c1d58433008e39cca4680a113220e641d38adb12fe07a4897920504c944be30b83ab225e39caa46c0fd01ee02e2739c04708660e9c30982550056525c73954579322018c56d4e73932210cc30b86050576040407d84d910722b6e56d8e731d1e10d47534e73889210dc7454adb9cd639bc21e8e72932310cc1d586170c0a0e9c309825507ce2644a468adb008e01d4a4882bb020203ec07a84d9017220e40159457292f4c7c4bf811ca92b4cbca435491a656018c73b548da91a4cac4c88e770c1a0f9c12a86051012185c1d686df255e3b6c13694911d8252543e98ed8a92b0c1ca49c7db1cb15246a46932b132239dc36f843304aa18341f386051012185c1d692af18ea156476c948f8f9e3b6aa46c9910866116ca45d47318ea1f5c30683e704aa18144048617075a1b7c9578ecf0ab21f8c7785473900e2014739948928e63a12a44c7df0fa2391463f8e8095b7) (ReplayFast.packedGroup 6 0x2282243ca6f084320ac53a4413901a2aca13fc27f0eba039c20984ad095e01b426983251da6359c80d86dd0fc63b8a209c06d09a60c94209827f018a01b42698131101220142118421090e12340788d4d052e03d4687448d9aea350c14b80fb1a21121e40284e701b633cc4818929105e1412210c8031da6358c80d80f10dba362c76c84e7101a33c2209c27f01ce031403684d3082e04c44048803100a0ba4209842308423b4c6c5848718fe03d476c848b101a3372243ce371cb20a4c07a8d3488432014404827f0846039c174820f11e64a9c21044238dfe1d4a210c131100e20141ac92cf0ade10845d4944e884303141ac829718fe108407a947488431f8c6cb441380da0fde269832486b338dc3f187f11c8231fc71242e980ce139c108427f80da134c13f82e9064a3b7a18aca9b10562a5a174c27f01ce0ba469d80350262143c33e8e0085d3039c256827f00da134c09886170c1a181430982e91dae03d46c884e70e9a036a174c1311012201c12a86d305d2139c07a8d9284ff01b4269832500da1d9c2728809100e200c40282550da60d642728131100620143888ce51056339a073c06d026220244038803100a0954737827f1cee1b4c0738e7b0eaa39fc27283150d6e1bd43888e85103a339a073c06d1cde0fdc73f84e501cd0fde13f875d1ced039e13f8e770da601b473784d302622024403825501ce0ba21acc6b7062b2a9c4158aaa85d33364543897e84ff01b473780c509a604c418a827f1afa036c4818929064a39eca448e8506b2355480d86dd1d021fac72282e9290e349c14b8e2886b312c428443259012200c9f142e9a51a51a213fc0c505d2391414f827e85d3031407a8d27052e38a403c841305d10c560368e6f018a13942738e7f1afa0684714829704ff03d469340fd8ea639fa06dc06709ce4cfa062c0c501b635540548b371cf5036e06280db1b3a3fcc740805100da39bc2698803249a39ec258842081b703141cc8605023e036c73d80a91aaa0894401827f105603f45a0427f900a2d0c07ec2091bc9036e03684d30262200c50b80c501fa39dc372813100da105c245827f0d361b7418a8e8501b6519471440db9d0239dc08f80db0fd651fa18ac0c501fa39ca13fc0fd018a39dc13f82e9a9123a1213fc0c501fa39dc35d806d1cde2024403825504fe1adc38186fb1c5219b473f427f80da031473784d301ce286207ec06d018a1b4c73784d304fe039e258901b1aa9031603684d3026220244038255018a03f436980e7095a2fa450c897e81cf03f436980c50d8a039c01f811f00da04c412a82e928b214d47c383fb18fe23cc47e8e51254e214c18a8d2d008e121498f88651b8a1dcc75e431580c236f2174c11f1012201c30286130ad63ae45fb8547143625fa07ec0c501ce00fc08f806d09a604c4302861301fa1b742b582e90dca0c545958eb8862b043c90c835885d33aac76c84ad0a8e2fe207ec0c501ce00fc03684d30262200c402901b05d203f475542e98d8a1b9438789692452043c4828d5a818b039c0368131100e200c12a80c51d5e1b641748eab0dca4d2c29a85470f323ae2174c809100e200c40289910e221adc50e882b143d031606283ab01ce047c0628f8700da105c09882e90e12121c5f6853f0a8e3b22174c0e7023e03147c3806d09a6105c09883250846151c5f68a1b090e0fdc3ee40c581ce01b42698131018a0ba418a83250846151c5f68a1b07ee1f7476943f79012201c12a80a90db225fc6b14325895e2fe42a38ee3064a1d5476c43158dca06e407380c505d21b940988b2b08450ba6403880328910316073811f00da134c09886050c2615ac17480c50b9e17345f48bf109fe2faa062c131100a031418a83f717de176460584ff18050fde40287a917ea176460884ff180d0c5660087a917f5031636e880910061cf44028ed3018a000a174c5350dca4d2a073c06d09a604c430288050c26039c7f982e90a6a158c3fc8315007612bc5f48a1918020fdc2e788f317f647d43d48987091a1b940dc49879012201c12a86d312ff1c4435b448d900a3b6ca3c87c7285238da18ac7f901ce3fcc309860505d2158c03684d31006201418a80fd895a03f21acc6e526650c56a2b8ff308460c5424680a906b1123672e87eb1da5108e77180a91ad50c5629a8ff300a2105c80f8dcd029a0c54211848d130e02a43648ee28847407c36981310c1a0e8440283a70c26121453f8bf512fe2b7c43285a500de0d6c5f7823f17a2108c3d98dd2930f04c424680a91a72018401a8f8c862b200c2568bff101a0c523fcc0e71fe601b475c84d30ff23abc4c38d5b166f03ec59b4987900612cc210c80d17fd0ba60738ff300da105c098880305d23ae44c3842109162f4a210cff31d72407c2104bf790062f4e5f68bb98f062fca59bc06d09a6105c098880320361b4c2458a1797e62fa44dfc72d1771261e174806d130e03ec6ad498785d201b426980e70ff23abc7f98eb9100612cc5ff878317f1241601d943c8ff33fcc75c86d9171210863f38e5085d3039c02882e9095a12bc210924d0fbb1b4c80d8d66891b04c46878d67006a1d545768d68884312bc2568ff328ae0d647f980a91cba50e476943599aa235ac3f58d62864b3bb42728bf6862b398c50c8809100e0e841d382550da61adc37c86f506b2))) (q (ReplayFast.packedGroup 6 0xa1c74b80fb1aae00ec25683990c1a0e843028deb0446143c07a91ed15ad039e06284fb09a603dc13f80e7064a34e2143c0c509f60fda073c06d04aa039c14380c509f6134c1d582f30fd20c9477142f387ce202430b83ad0c1a181412a8ec51d921b643e892af1d9d0a1e02380c509f6134c098860d07420e9c23882f3050e104c98f942d15c612bc6db8c951bb20cbc7064413808e04c430683a108e24c7ca168dfb0152352213fc0f7018a13ec26981cb864a3b4a07bc3e7018a13ec26981311012201c302861304aa03dc0e5827f1cee3b5c25686fd0d6e1b7476c84131d82158c29e8ec109f618343028df50d0a19e467a44138c1a0e8423881d9130237d213fc1310c1a0e8413f8e7f082611c40ec945c88270954403880907ce1bf435b86dd28e109fe03a804707420e9c12a827f15c625cc36e8287248a1424776428780ea11c417980a1263e07a41ad427f818a12b402384fb09a604c413f8e3d050e3b1c07d8d691c0200ec33c850e850f01d42388be901420a540f48e6084ff031425683e709f6134c0988809100e18341d082550dfa1adc36e827f050e11c40ec9442850f390430288030c26158c719853d101a33da13fc255100e20241f386fd0d6e1b7406284fb09a604c430686051006184c13f829517d22ffc23885630d062fe45fe87830b7a3b2213fc255100e20241f386fd0d6e1b7403a8047026218341d0827f08e20764050898103d2377213fc7ef2869072e07b83e71012201c12a8d351a761bf435b86dd1a7e1f443f48d4128ee34c207bc0c509f61cfc3938766818b01b406280f703961ec499581011a51072e07b80c504fe01b40988809100e1814401861304aa072c7358e9307ba1b143698287203e31fc6cf856b1d3e06042a388f3064e104c35b43278dc21bcc37a86f91d363a8471687190ed6094c41a42878da601b472482871d1e0c9c37a87e11d410c9e12a880710121b4c24686b6850f12044329462839703dc99582870396396414993851c6d072e062932b01ee31fc76c81cb265604c430683a108d24454a40428781ee4cac73b80c504fe0a1c63f8ed9064e51dca4743279db239dc30288030c263b042b1853d101a3022143c0350d8a4cac0988e59270a38dc02f83271d823464143884d1db248a436e8ff3120a141c80d8f88864f4cac09883a1100a0e9c23487d517ea16448318bef24ea3b6c3d98bd083971f9476040f7818a072c07b875f1cfd03de0e580c5064e01b423680f71a523924282944a88db19b407bc0f70ebe34ea07bc1310c1a0e842368e1b01ee2604700466d98fe01b46948e9f28da1416098860d07423704241942d1bd50c9e03683270a0a31fc3f18e9e8a0b01b43f88e48864f072c062827f02620c9c63f875f0a0a3bb2284c7e91d8d141640185051c7a0a5c4ef87e912d23b1c9148469177250aa282cae306963bba193c1cb018a14243af84690e1204c41d083a71cc20a7c2828779265a0d5c6e78e3d17a20c9c3e64509839603143af8ec70fea3982282c7012875072e062866d03960404371827f0262200c28486ff24521f8c28285a708d21c0c14f8bf3291600d44df82e08a0b09fc35d806d026209543a6829f0e1e259c4b691f52642141474086dd12e6517c04a8e288a0b1aec0988035120a0b842828ec90dba2b6a282c131006a0a7c0e888f11a32155c02d85051ad603c46cb450584aa1b747f985048e9b391472a8e6311e23fcc6cd470384fe1aec098860d074239144828d5101e226046ee46ff8dc61aec098825512d21c3c4ef829f1c4a25cc36e8e630fd24ce42348e548a1309fc35d81311a4614244b4870f0fd61f7c3fa8d3f1a3e34c2284cd2704fe1aec0989229120a343c80d87f50a1119b60e5810104fe1aec098870312d2259c91491f518fe19b437f8d271a7e24140c08d0f2866345237fcc7f245209fc35d81310dfe150c7148e41120a06046a694331b311bfe13f92290dc61c6435d81310e9a094c14b805f1c3a0c7437f474d9c5235d448280f11a991bfe914827f0d7604c437f8c7f1fae3a1477883dd28561dfc181470398fe09fc09886ff0fc634fc77889df290e390237fcc7f0e122cfa0e5c10104fe1aec03681311cd634a40e586ff245225a44ef8e2d290e519a37fc131120a355c98092f71d3e0c140c08d9e83971b8c35d81311c920a7c999896912da48a499089051aae03c46c0805b1bd6072c2ab466d8c1a184c3828ae30102489c1a59249247211a42cf45099a6211a43b7450592e6366213fc06d04fe1d8c74b427fa65609fc3b18ed284ff1d7c09888050ec63b7c13f850508d22fd4284853f9dc61f44a3b80028a131d8c1f388090c2e0eb4306860504aa1b749578a4a8a0b3b143f483ab1dc509fe3b181011a7204c4404880704aa44bc14b8e3b0e0a2b8c9bc834b1dc6000c13f84690fa63b1213fc705213218341d0942d1bf5039e73d86d92912517a062c06d1d164cac75580c500da3a2c9958eab07ce202430b83ad0c1a181412a86dd255e31fca2a40c59d721f443f48ebd28ee3a9a036c06d018a09fc0738eab0a0a1f8c75c45058dba09a45c380471ca20a7c69640e780da134c19286d304fe039c03681311012201c12a8eaf0eba3acc3748719091a1adc37a86f91d7a38c42828d771ab5141612986c507be241447992a7106a1e94967448d802e) (q (ReplayFast.packedGroup 6 0x198c2f043eb8a3a27ec1fe8521149e17141d687d10cd60fac2f086630ae61dba1f5c53f07fa14843e88a5b0c9614744fd87790cd61a8435983e507d61f3428681470c7e15ac3d8879a8f9b0ff42908a4f14b614744fd85c50c961f4429f867f12ae47a42f88a2e8ef3293c2e283ad0cd626f42f48245115e19fc9df8a3e8c27091c3bc43fd87fa27ec28ec2010dfe14744ed86450edd147629f8a5b0fa2080437f851d0b4e0f64333864b106229bc177887905be295439f8495128e035c27a884312b619fc123823b137a062c30943fd8ede1f443e6822714b614fc33582ef129e0f0452a8a5f07fa169c2b985ff0cc648ac2f28727240228944ed93ff0b450ff61d68a4f07fa16f44de824521c11f46311862114de0bbc52a47cd8a7e28dc3508017142209ac002825f144915ce1138a5b0c9614fc2b98a2f27fe1f160a885f08f6341c428647a58252490a3bcc67f24462c920a8c1510cfd1dce1e794128a7f14fc177876f906229ba3b5c16d285d14fe29f8a548e9b02eca02474b8be2125406f84ff1dd11c0e8fc861305bd1bfe4028efc8dc318ac343c787240d0bbe28d864105dd1a169928683a02215322bbc57723123d3a33cc4db0ec61352336c2a701be363230bc3e907ca190c28d80d109a918561e182248c271aa435987c90f8a18361ec91268c0b190c95845779e92111c229917e8aeb0b2c1b387ad20c115ce40181ff0c8a48322b1c48d13f515564d789eb02d6274a2a3c75f10f1150e73694208a7f13fc52d451d8a3a276c3228a6f1fc620c4534451d9fc629a44188a6f0c7a297c2de8a5f0a3a081c1d68a4f07fa26f4758842287fb0f9c1f283fc8a3b3f8c53483ad149e0f9c1f28247137a0ff629083fc8a0b22244ea42ef87d20f9417744d38a3a1a2a246c9bd0482276a227c63710060fa41f5844e864b0c9400443f783fe18e41fb444f840214fa224c65d0b3910de32e850514c50eb61d684d307ce12342a18437089e11248de454387ce0f942a191a508aa46822a1c443087a46b229fc6610c3514f652a83ef14bd0eb608083ac89a70eb41f383e5091a134c8d191c50202112c8dd44d38202134c8d584392391134e21f84352369123621986a90d421c521d6c48d07ce0f941d6876508a34f9c222845b08a24692246c4330d521a84246871507ce0f942698509886e110c7ae45058832296a246c3ad0eca14121d6c3ad091914161f383e527d1134e7ab844f1ec912361f383e5091a3d6c7b184351ed112361f383e5091a110422691a2891b0f9c1f291ab087646ea240c6352581108e0939024875b0eb41f383e5084511b62298e988847104c7ab843d1eb1104e22484371ec10eb622883ac87fb027c24443fb910624c42a543f98962432a1fbc8050cbe48321d6c3e707ca115c22291a08757151c1fe434386860fe21d3c07312f10e6602d8459011d07be8fa92a703de38721acc06100661852197c6c10e1d0c9e0528bc0864b198434343158f2a3c42098c6c5120903f609880fd21d6438421f90d485e7415c33b9054850f3f5433b8fd284ff09fc829857721bd09fe2ba857320b1072e083898a826304c40e5827f08aa41fc114900284ff41f41149000839710f421f8554826304c4114900b2012110c7ff4131a10a41ec221908281fb03f4871844321a503f622a843d21ad039e3198684818b442c5f140958e321d2a036c04107f500ee031806d270a0254036932b0076021406284fb09a604c40738e771c6e00d436284ad04a6017c95488f311fa214c04782931cb231fc76c94411dae072c37580fc8397362c71b8ed7057e13ac62b40fd9cee1b141ee84fb00f6510476b8719106a1dac76d870128ee51f2073c095007603140988809100a039c714829713be259c8fa81cb0962355480d80f10d3635f42a180fc839701b4995803b010a031427d84d302622fa424885a728e5039e098803b012a03149fc922912d2277c036932b06b10256036932b07ce00ec06281311012201c12a8095050e39ec7698035095e359c02680e71dbe1bf435b86dd1dc6072c71d829700be0994047884d245206043f58daf060a39720e5c28700da039c76f80f781024912073c28700da4cac769825501ce38ec4b986dd1dc61fa476280810e0a48e42c7946a81cf0a1c06280951cf612bc6b3806d26563b4c01d803502620a5c70a80f11b1d025606284fb09a602541928e7a812b01b499580c509f6134c0e5803b006a0214036932b018a13ec04a849109a6201495188f323ea039c600828701ce01b401d80f71c761b9c02f8e1d063a1eaca2d800281ef01b412a89730dba14fa073c06d0076031427d84d3053e0c9472e8c7f0a7d0256036932b0076031427d84d302622fa41928ed3052e4ce471d406d818a13ec269806d012a0c9474b409580da39ac04a8e930d7e031427d803b010a122c1ee84d3026220244018805095a4fe466e8a7717d223cc14f82971c9238b463f84231d3e3a6c38c86e3251102560368e6b018a039c74b84ad007600d409886c5255223cc8fa86d307ba2024403825509ae228400b86b70dea1be41938ea11c5a3a7c04a83071c91039e036932b1cd61b4c06284fb09a604c440488071006201412a80a90eaa355c74d84af062a1adc37a871119be3a8201dc03b00da4cac1be8d288077031427d84d300da04c40738e6b1a52) (ReplayFast.packedGroup 6 0x7044dc4a778e4e3cea12dc25b04aa4ed253ac30906f528be31b86a30d6a1cec28b8a2f083605bc4084a6f8cbe209a534c25704aa42c4850829121e5298e2ea8fe294bf139c3544a5b8ba61a2a522c201148928460ba8a1094ab20bc5384a4f8c824d52525c5c3285d291640283d9242118563228614947f1d1406f91e68847147c3d041cf8b7e108a0e1d17314c90706532824713ad06a60d481c3039a073c78241a983523d340e08f0c835306a40df903a8d2f50c434b90ad051e42723b5c5af0ed528de51b8a3f208a113481f4a3f887611048204a379e123c1c21a8f0a945f18dc88885170e764412512c1ff10060f0c9084a1f857e28c250ec83114d5286e16592f28e4b1ccc50d88270bfe182c91583950e49286e1c8839d2456180c3924a1991e249f24b1c7bb13c514263ca896288a31bdc9cd41b383663c5c83981c5203906ce0d98f0b037640e20d9c1b303623d2a209c451280e104c2848f56942f05d41b387ad079647ea508c5ad1dcd281e3fd862911c927fe330899093f717041f786270aa527be074801693d71e1c2a649e78a66065c2cf49e58f761ed435b40af96ca02bc51349e38cc620822fcc5f90b051a0e341821493c30f0440a49dfa81a17c2342c62b025e1a124eec16b1d5102be498888e809702bc025801693b747b44e9c3910445271631b86610786479425f92d1251608ec0578016938706c42b1406d8d9a158c962806c937f01ec92549bd883609b40024423848e108a4d7c5270c92160a4c8c6350a321a224c5c185031e03224c3c64f1e7e19fa3e1c7c904161f0a40cc6db1031261638e80b309410a8693e8378802f005c1504981802e4faa4bfc01727b125ce00b8e1292bf005c6d0495b802e4dea482c017172d23f600b8dd48333005c0cc4087802e021a478c0171a79066e00b819a8297005c0a54835802e4ae2404c01726391f5600b92b2827f005c09f476f802e281a25ec0170979058600b81608d6f005c35b402b802e00aa359c44d20991666373805f053200cc3598e1d0b320db404845998d82166442646b380be1b0414c8033114e22b492d932104c60dcc04846af80be00dc08d46a9887e4c8c06d46a180ea257a06cc0d9206d18663cd8fe28c2f156c935435b8092103a1a2c34506b60a0a2b1c03300ba024229ec1d11309121e4a692c512dd046e02f89e280cb0afc0328618822f045c08d839123c9084e0938212890b0ef405f91e0886f4c3400240c9802e03249e943f7802e033494e43eb95ba0dcc5e243e5a7b60f921f4c01326210f9e4178cb887cb331c66685af16150eb656b8cb48053094436680412269009620c91c2802f005c1fb83e9149e0eb41f58a690baa00a41f48a4f075a005c1f58a690baa298c2ed86a907ce1acc1f28a75090e1f0c01287a9100618dc29e8e83235210dc90643fd9262244a1f4c01707d629a4177c5df1fc500a632f87d4804b206c1778486803f197c41040178ede0ff42918fe30052007c00b802507d2197432f86610bce121c177879b01aa12aa1f4c523002e009434483e90c6a18e406a810287fb00a400f801701410fa61fb801f004a1a2431b848710f203b2014c3f70d5e1a841f483e500521dbc7f1851f0ba612143b3861701f603d42b183fd246a4b2439e43fd8d521acc3e1880907fa296a404d0e30fae43a230bc61707ee1abc350876701f6485c39e47f9929e1792014c0290edf0fac53440298a3e20241f383e509161fe4014844f8ec23cea014c6a90d663f8c2e992c90f8600a400f844f03460f9c1f2848b0bb2005c0ac8563106a1dbc93b835c906b0fdc1f390df21fa3ca487490c3205213940e289c490130fdc7f185d31012121c3eac82710420f5c9d045638faa158a404c65f090d1fe61c0837f0a420f941f3848b07ee0fac53487df090e197c3f0c3d7104d1f7e31b83c10ec248aa3eac3f710f2113c24347b1a16643f415f8fdc8f330ee476e43fd87ee0ff427284e71fb51c0e1238edc890310fc22c8f5687fb0fdc1f390d31fa213ac86d43f789020fac53483f707f912062408a6e8aab0f5411d448187fa10863ac8f3a87ef0fdc21043fd87d629a41fe85170eb21202246c3ef083213f48d043fd87d629a47f183e70052007c1fe848d13c218c43158a971516113c2ed85cd0bb2158c0d189ff13862a3c53c816b150e1064829448d87fa0fac5348fe307ce00a400f862d0c5e189c4f789e7089e176c2e685d90ac6068c2aa89eb13ba414c20c89e487fb29541f58a690a461f545178a5b091a0ff44fd85f1111a22043d843fd8cbe276c7f185a70d421acc1fe83d9089e1c0c319823b14de26f47588a5f02c60ef4093942f0f321f9c813448d94b612541f58a690cbe276c0fb8fe3259223ec53786330ff6297c24689fb07b20b7c381823b0f4626f40b1859314c6194429387dda75a38d2246ca5f259229bc52d8a2f0cbe3f8c350801f0d66009411380df091a03b42ef8b310f3213f43c1900e8fab1abc35487528fa703d400647d19f5a0a447dc453d8a7a293a1f5c3eb105e29d23e6c4af095a3e4a3d8c9db144a2dd452a479ba0de15748384779a18e3e44872476f948a1eac3d68ab88dff18943094573a82a4c9229fc4471eb1147648a895a8a1b106427843fd84021bfa1f5c3fd0a4219ac3e88a4f075a171428e89fb07d620c45378573129e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eac87f806f017b079c040406f80623eac87f806f01031fa4877406f80de00e4794803100a63824706855b224a4edc34d8081088e116486f90e90fb210ba040c0391e52017c3738033006e00c47d590ff0d7a162a037c0391e5200dc0188053003601bc86f807f20b20204877855b0c2e44940ac8301112d020622d81bd15bd01be00d805f0dce00cc01b80311f5643fc35e844715be002c874806f1fba01dc82c81bd03de43bc44d824d0c2d01be30390fd01fe0d647ca82b10eae000a005c6e70066002a01cc251006e00c402983a7124a25e40f190b320b2016403780751fba437c1ef810101f643a47ca843f01b6139c052803915be24040b29314806f00c401b90c300aa429414e82911e520e9c85940558dbe2e2201bc03100a60a7c14d82951e5242948598ab30dbe31d40a6826a806300dc86180310fe243da01bc03121ee00dc01ec6e501ee437a01bc03700c6429201bc47f006e42cc0e58f29006243dc360829d017a3e54040924521fa015401e846308ea437c874806104f9015601890f708fe072c794829d2052015422c887721d2496c26482eb049643fa01ec037216611fc0e58f290102491487e803121ee0a7405e8f95099e000c38c86c1205200f41288a15065e25a492d830305d6098c3b490ff05b61b6c0b74081806243dc14e9029007a11fc03c808100fa3f7486f9059088e0c9c4e190e9109a11d492d935305f5072e024847d03d221aa05ec037216611fc814855f21fe4cbc79480bd045a270c42f90591c8e032a05ec03121ee40a402a845910ee43a492d826080ab10cc22390df244e2b8c4c7934120b100de01b804f1f2a094c02a90a5006243dc14880bd03963ca402f896f045b00c487b86c1227900de1298055214a00c487b8291017a072c794805f205200f423f8e071c1608b47ca855f21fe1b6c2ac93b708c611d486f90e91ce20c9c01b896e845b094c02a90a5006243dc14880bd03963ca411687e321fd08b601890f7052240a401e847f0db6156420a93b70992118c87490df0017002c1938fdc839740a401e847f009211f499780f503d2272c05080fb142a43fc7ee905900b23e5417580a5039502f602a90a508fe00c487b822d1e52012405e422d886600c487b829104de11fc02f844708b2437c874822d001e013c9a78f9504c2226c8fa827b01f21ec2130c47f20520bac13090ff0d22000a116c22d00060e7c158841181fe3e521cfc22d000600c487b8291205200f413789511136227c8fa897504f61d7c87e87b1144a0e7c251869b082102f621981e90142040403a90e9087e437a02ac055017a43fc2afc0310fc643da07bc6e70dc642cc07b90fc88ff43bc018847b8fde43da230c0f521d2036c7ee4429a67242ca1cfc461063505c63f890c2812b4ce486f40318abe3f7401881711e521bb423f93a70eba4cbc86f84a30f6243f487f86af0e322034361809512e21cba0b8c55f00621d94874847b1fba05c486f84e708823e2c37986f90f623152193c441073d00c62af90ef00623ca4185c1011fba1bb486f875d21fa43a421e80fb1f2a0c9c44c87b0806343bc2af90290062071c21487651fba43a422b830b0e8f016c046884b254e494493b90b2885340a487781c70062157c7ee805b0e8e416403f807d21be42cc222875b21d210a4928475b9f8e1d6c7ca8b3d21f91d1e81490ef038e00c42af808502c607b404290ef0da2429439890b301060a3c2328adf0eca115c87447319fba016c040876521be09fc874844509ce51ec04646d1810a35dc3b281028abf157c85280551141157e814855f11fe42ca2afc0f51e520a3c2af90df08ca076454f90fd21d203c47ca87310d5f1d84001455f807a041c1fac0f921d1041e07a8f29051e1104078811b15da3e5442690fd24b61d54130800281c303d4794828f00661b44007807700f6416486f8e6721de11ec3a49353276e40a487f85350362041c070430ba4c6437a17dc2eb21fd002e00580f11f29002e06b8e071c1603d4794805f08b23afc3574007800e40a400590ff170e157c18582fb21862c5c09ac29f1e51002e01f86e30d7e0f743c1877d0fd21e143f5894b21de430c129800b216604d49139059036223d479440079fe6138c87f83050fd6430a000c4ad0e321b8c22586bf07ba13943a38001021e2b841fa8901000e00fc8528781205225de7f990fe8e8f139438c88f311ee25dc4ba92d30e8d268e861829b214a011c3f590ff1fe6268c18582fb162d2cde039804717592cae3f790ee925312b482688f711fe24a4a128fdc95ff18ac097854c95b718b424a85fc898307fc331852d09822eba55cc3c327e1274e11c82370bfe274a0d3c013001e069a559c04710d51cc625886c704c235843984aab97ce20ac5f24aa795ba2ddc1208b3a9537146ca134a978ca63fea4d7c5a9135d14262e8850894230f2c50842138c56084a242c62f09091b8609786e0875700fc1d54a258d764e4a236c44b08d9279e33289e6938b28944e2431587820c5206dc43f01b5261636792e88987130c4c24a8f8792388a545c2532339213e1e4884e950f3a1c57f403780be00da38dc03f2711080e101871a8af707e42bd4981877e260253fc3cb1c5522ae1b688aa94f30f448f842bd85320af217cc667278d00ee01d82f893df198c4f2882493734d5c4f789468383) (ReplayFast.packedGroup 6 0x121c7ca875d007d00e687786d319f6437c01790b300be002c8688d770eca3e54874875d21fa139410840379f2a03c47ee4017805e42cc02f800b21a200d47038e0b052600e48528037002e229c45692292642241c68c809121de06b40e281bb20524164089936b02fe437c87f92cf22761b2432892a92706125431385370fb9005e01790b30526017c00590d1006a310c01c90a50016434400b90df009641649b5807f21de49545be90e921fe135c187902905ae35dc2578f94809700e4852802f21660a4c00590d114fa1bac87e8755000604c46bb8f94802f00bc859829300be002c8688035257a00bc8598293227e0c7c0d7895300724294967913b0d5e194402f800b21a200d41298e071c161b14a1592a90a4e189c24a8017129221349108d190b09005e24a865120b2095400590d107ba381c705852707e2189c4a492210b0a141c814805b00a24a1c05180dd002e3f7201cc02f21660a4c02f800b21a200d47038e0b0d9a00dc01c884d109648a492d91f5254e2b8434a84a504c6189c16e82e3009643a402a8a9f21be06bc89f92cf22760a9c190806f8a4e194424a887080ab002c86891f5005e01543ab8067800604c4208405b8a5604444ea4055a16643f43d88b108097002c868802f2166017c01a84870d663e540018755007f03c487e8e151fb900e601790b300be002c868803705264e3a01bc00b21a200c62268054805f1d9401890290016434444c8f2921d2113401790c3057a429401b803f11fe35dc7ee8f9500b60294257808d109a48a442d92a901821a4c38d402f91323ca47cf905900ba002c868844d006e00c4814803f011a2134914818121fe00e47ca9301005e429201cc00b21a225345c390a4806f22647948031205207140d890c31f3e4162019cfe721f900c601888991e5100c63b290e90016434401a844d18b2416402e8031214a407c7f990c321fe06ec364808d109a48a495484ad095e000c0548f948063002c868876521d211349c290df0ec224a4001402f8d661aba005c031005e43dc3a490ef00163ca407a830a805f00bc86f800b1e5200c401b843308f243a401990a50072240c433804b1fba019c273809300e2075c07d8f95014a038c113841f247e15bc18e806f21660a4493c406f805e437c01b804b1fba002c794809308f243a401990a500ce1b047f3893d00dd024e0058f29006e11e4874802f21be012c7ee84e708fa43bc2d0827f013e2c8c2e386a880df43f44d1827c8097002c07a8f288073002c794803708f243a401790df01b603d47ee4033806225dc01b800b1e5211f4040402f80163ca43768467006e43da005c00b21ee00e482c802f21be01fc931402f8062002c87b8033214a407c8618e0900a600e482c8c5921660a4c02f825302261d2487781d104aa047c7038e0d1c160f7c222806f1fba01dc02580171f2a028c05b802f01263f2429e842d109a212c2b7857110b647d489f831d06420c7c0d5883b046a21446b884a30182030c1dc82a7071d01be01990a5001643dc018803920b2316485986f1203e430c1498d770eca3e54874802f064d00e6018800b21ee1d248778033214a407c861803921be25ec859927700f21b4201cc031001643dc3a48033214a407c87790c308ca3eac3f690fe8067002c87b803921be11945b490b30066038492940339fba002c87b803300ab1d9487440338062002c87b803921be2da4859828f00661d2487784571c2a1d7487e4039806600c400590f70e9243bc2228039051e0a6485990c311fe3e7c7ee876520b243a40de87310e8d00e6018800b21ee1d24877844500c2105c0198055216600e482c827f037a024442592a7083a23fc7ee84e70eb643a201cc055216600c400590f70e9243bc22280331f3e01f486181d1007243fc7d5847721d223fc3a38fdc80ab00c400590f70e9243bc222805300aa43a47e383a91f2a000c36382b106b10156019800b21ee1bc419381071fb900e636580331a120b9c14c902e801700c401b800b041a43fc01c8475010100e60058039006e1c24042803121d2123c04a855b1ae24292005c00b216600e486f8037086600c4200805521d20254852806f171201e403e90c31fba416406d92bb0211025600590b30072437c372829d00660c9c7ee807900dd015601b8433006211d426484c721de3e540018055214a0a7415781ad037a02f482c4055898a132401b847508020ffc00590b3010a00c4029806f1712006c03e81f113060562005c0370016100404a803100aa2e24852405580aa4c844b682970dce00dc219832e80170a5c01b8031041a43fc3f490ef0ab6118c23a8d7121be43a400590a480ab00dc21980550236429205ec11300a60ffc26484c513064a7a02ac09500aa00c204ac037086600c48618599214a1fac4bb406f8062014c037829d175a4292037c06f248a43f2037c03921be1b9401b84330062014c03790ef0fea430c5d690a5019641640de810b2576158a037c061006e00c42ad847521d209f473886bb1f2a13440014039806e118c595403780623eac87f87eb00623eac87f8037214a31d42ad8080806f430c01c8f2900de42cc01b8447012900de03790b304ae00dc0188fab21fe014c05e80f70ab644949db909717da1a6c34e85eb0c6a1e0c3c38bf312fe2f1a07bc0311f56020487f406f8062)) (q (ReplayFast.packedGroup 6 0x43e42758a30814b1d743b28761102e383c1c883c1104e28bc025408f814a113c12b8255011e485a052c3c320de1aac3518257002a007435a8255242e4b2c83880fb01fe113c96f8f2b2732124492480a388260022049c25f05ed023e07d8696807300e404787270d621aac12b82551e76024c3a9875f0eba4b2479586970382070c5228667078247e41bc4093811e1c9c79d803904ae095404987670d2e03e429181c3128e012a049c727011e02443b28f3b0072005400e802301260f0440b80d5020603b404ac8790095024e35586a30e2a1c9c04780910eca3cec01c8015003a1ad401180930f3e18f49158391009621e441380ed0c16040c6a980d481271c9c04780911022204c2ff8391104e012a048c6ab0d461ad47f186370e2a48ac40885d907821e7a01cc08f0e4e1ac435586a30d6a040401c8fe30c6e4b2491588110ea60f043cf87670bb24c6a02fc25704aa29a46bf84eb1af100e604780fb242e03d4080872704ae095452b8a2b144229940488a51007213fc002805f0eba1f42048ca65242e1904707841b245620441c8932f23da27dc0e180df050d023e0178a2114d61cb4528808da3be00ca040c5230c7223ec019c03314d501ae080802f00cf005400e868b0baa174c0504065877e225a030c4eb143d017e12b8255000a01741588f851f760afc7d6405da3a245b415f900c80b70d341bc405581be28aa025ca5514c900fe3e68f8e807b1de43e683f8807328844eb80bf14a100ce4158a708063095c12a909f215e3f6414882bf21e21d7487c402f943a299200bd05b250a2082005c5d32609001e1a9834f075d000600590d1002e43dc000844b08a643a40808f288003005c87b8171002e00c40058007005e122c8688f29006a000401f87cb002e002c01c90d100024ccc87b402f801643440038f29006a000401790df00c2023c00b90f7005e437c372800b21a20004990804a805f00c423490ef002e11ea003c0010016434400b90f7000e43a4017801721ee1b9c3718033216500be0dc802e800f00c400b805521ed00060008003007a001c794405589062caa01ec0552166005c87b8e091c1a0a7c14e90c3007a4292003c001000601548598031000e43f400b90f70016434402d90a50536430c59584710906437c87480fb09ca3e544a688f3254e4cfc49e806b20b1016e000805a80ab005c02a90f6800f005c87b80072166015614b82911e520aec8524007802e43dc7048e0d00be00f47f390a5053a3ca2000c0310016434400b90f70d7e0004859829705220a5479490a521862cac9468471090603d487f90df21d23f7425680db05d224047ca922925ee0eac1829028800300c400590d1002e43dc00390a5053a3ca45958fe708e2120c87e90df000243a2003c00b21a2005c87b86bf00ba491487e86e30e322cdc5d68f29009a3e5409884b311e623dc47c925d254e25d4439872f000e437c02a81f480bf005c87b90c3134604d202ec01721ee38247068019001e01cc794829f21862b0c134869b0d3a0a1412c8342807b1b6492682670022003c17f93710d4a09641a182828063019c02f90df002e43dc00590d100623ca401a803d24520b84a37853524b61afc87484af021e3e5400180650fde1fc43f190ef218643fc04090a504c60b6c92f93fb20b201742c586e708510206183838480cb005c03290f680bf005c87b800b21a200c4794803d245251bc29a86e500be42cc14b833921de4ccc372806112ce25b4953932126ce155c2b781ad0bcd017e0188f2900c2005c87b800b21a200d401e922905c21afc02f90fd00ce43a413e84af021e0202033c7630016434401e922900cd017e0188f2900c2005c87b800b21a200d401e922905c206847ee805f267e2424429808d0ebe43a2046c00b21a200d400b90f7095e043c1cc80819f2a000c032c29d0152429202fc00b21a2139c3ac806721d100f60188f29002e43dc00590d11c123834480803d053e0a5c14e870b218642cc852933921be07d402a90fd248a0064007833d20b501568a284e507ea3f7201fc05f00ba42cc9139058807b25a400590d1002e43dc9998039802e00f487b4031807200c486f40398852005c87b8039214a011c02a829521864a3487f803f21be01d405081e9010100fe00590d10072429400b90f70576000c07d8f95026223cc953803e80ab00e4852805500b70aec00140558016434400b90f70dce1afc3878969245204c40174039802e43dc3738291007225a402a4039802e43dc00590d1008248a401c801721ee0a4400590d10d7e1d643b190fd21d211cc0328f9501de3f7201cc003021e00e202ac00b26664342025c96d266500fe0808460806300c401cc10121d100c600590d1002e43dc07d80f51f2a3f74107935101b500be07d8f94802f005c794802f0016434401890a502021d7407d80f50ec243a420d87b11f2a000c25782b1182900c600b837d1e51005e00590d100621d7400b4037835a0e0200bc039002e430c01790b300be002c8688035006e0a3c852901f09ae40a418381c704f243fa01bc039002e430c01790b300be002c8688037214a407c81480d90d9243fc18384d6806f00bc85990fd006e43a407f8f9508d603e47ee4037805e42cc02f800b21a200d42438e15006d00e601790b300be002c868803500724294147876521d2) (q (ReplayFast.packedGroup 6 0x1fdc1b88a0e850f0f4c1208a26850b06fc530427f83ee18bc107c1bf0332293453085b70ffa0f8c1ef83e10ca61ea49d841c78c4e12d41fe854a837f3f8c2e68a5d038e29b431485a707c60f743c18549126226640df8a5316f6288a0dfc1bf038e29b427d8635105623ec53941c7837e13ec32e820e837f29647f1865d04fe27e40df82872536071c51e8a73050a1eac11d859300010a1e13f89f9050e3f8a0dfc27f13f23f8c2ea89bb0b9a29742d3929b147a06fc143c65714e6071e9ac859305bd06fe1ee83e307be0f84142928b01ae13cc48e891f037e24bc0e341bf833218e44e28a6d0c5206fa142c3df07c20f1c1ec8a73145a1eac3a2892084ff19647f185cd14ba169c0fc81bd14da197400e41f5879e07d213ec49b00bd09ee05d84b4827f0f8c1ef813e84f31e1c0c04269928e076417c4261814a00ac204856484b74a442c1404f809e47da129d30b1726094a12bc59d0e020c6a12ac7a30b01094e3a8801e84a34d645438d5d225906fe1ee83e307be242c498854b023e04a40df8d1d08be28e2126c77b20dd07d606f81f484971e1c342422d859e0ddc5df413f827e24ec2c141b9a56a203a0ccc19913f2147c116851f033227e433081b9041e29b20dcc51f033227e433087a114ba18ac0fb8a590d16169c2e981b90ca2298211ac92d0a9108c62ec868a845b00cc4ec42118c5216b40dc420f8c6e1a220fac3df07c21964923823083df478c03341d1937629748ae89d8839719540fc83e307c216bc50381ca8017147c00541cb9276066a0e0c09f03d906ee26e88ea8333134c2d385d30bb2177c0dd8198837b18a40dc41bb8b4e0f741f181bd125e06ec0e081c5038f276431581270a9507161ee83e3040e41bc3bd85490c4e070e52992cb13b107062ec8a5c8377174c2ec81bd125e06ec32a81c10c3a070c558862d1512144447d882b1569070e0fc83e307c2281c53641c18caa07e409f87fb14d906ee2d383dd07c62ab40dd8ab70f0618a42a441bb8376189c3158a8d259627a20dec5d3037a196432a8aa0837b24ec2d3819b14c106ee2d383dd07c6152c08f812720e227a20dcc3dd07c60f843fd8783035f25144a4419b87c60f7c0b5858283330f8c1ef89c9138e19540cc893b0b023f3c3d187a9136a2d3c4e7419983f20f8c1f08a07139a0664313862b13824b2c4d6419987c20f8c50389cd0c6e24bc1ee85490ef61e1c4f089b28303153c2f7855282ff1c0435041719c3205be418882f19ad05962e38b0482c338fc3ca8d8282b312542bd414b9642396c50d413f87c20f8c472413586da0d9c57a403f81ee2b2c05c403d807a00fa037c13701ed01b637886cd006a01b42b1884d109648a492d91f5254e2b842528263227e06bc9b381f50c4e0ecc15382cb065a01ba098c80b05b61e143ce90c0822f07fc08b861a823749f46a589e30349044636a871d00bd005600a89ee821f00544dc410b802a2862084c0151315041e00a89e481ef00541fb40c9802a0322077c015130103b600a93ec81c700543ba40e1802a256a06dc0151209036600a88fc819700540cc4087802a021a061c01511e102f600a819a814b00540a54095802a20d2048c0151011023e00a87d4811b005409f4081802a1dba035c01512b9019e00a84bc80c300540b0405f802a1ada015c0150055017699e881480ab0f5c142404b843a087c1c885ff047500e63a2866c8067198497540318f5a0002017d1431fc618cc2f340238cc2007631b9138802b28345108015003a008c3ac809480471d8c35886a313fe198434486370e79007600a8039003a251c07a8e53005d0076018801d00721ac435582570ea6008c8bc4031807204043b2802e8047007401c86a304ae45b452b84eb09ca3fdc8b380f5005e33ec345804a803b005401c86b10d56095c00e82550046035c0338101128e1d4c018800500ba47441488a3109de473414491be806300e401180d700ce040435886ab002a251c3a9803101f6020403082911f86476433e80331e76024405289ed017e2a42018d0e500c243e2011c01500720954011803101ea3fb44a38291202602440254031807200bc3ae80910129008e01c8023005e1d7443c8032804703d44a38032802b00e4355801d04aa008c076803100be0054080808d00aa40347f6829114ae404c3ae901700d6139491c900480ab01544fb408d80be27dc00e802301da00e412b8ff700ab015452b401580be00e401787650029019e01c802f0eba1d940338081051e3c040308f788103095c12a910d1fda01848aa402f84ae0954060401580620054017406784ae09548b68005051e3db200ac01d004603b40818081002a008c04680d480bf00c400e802301da1ac435187630e7a017c033810301a2023a033c76104aa095c34b805f8eb21d843b1801d004603b402f8031017a1a8c358873d112e0efc3b1801d004603b412a8a3304be0014006867d00ce299205ec6a30d621cf4047c08d038500c600e802301da1ac435586a3002a09540478031038627cc2918fe32592176c2ef8d2f0ea61c549db80090ece10dc39d825f01aa040c0f281e904b628ca018c01d004603b401880bd0ec61d6402fc05f14ad02f601c80bc818326740609175051e3dd2060c29d05223d0a05ec25704aa4f32018c01d004603b401c87610eca1d740188fd921ca) (ReplayFast.packedGroup 6 0xaf60a2892b008603dc0c8809703d9012e0259149028604dc14242bb8cca14b431f81ff047247b44ed80bd07424e8a13fc5bd138d012e0c691272292012c1cd839101d647949d580f68337199414282390336276a0d7c4ff14b104fe0e3882f038e04fc4ec82dd035e29cc13c8a6c835f29cc16e8a6d13b20f741f1906f06a21dec52e89f90c3e152451681af125a47a42f88a5884f33cec837873300ce08fe3a889628457200c26081470c290846331852d07b202f46a5823f26ea16942e781d8835f04fc4ec8a73035e09141a889f8835f2764838811f242e0f0c1ee83e307c226ec0e8860d044204dc2a589f9125a07e432788e9259603dc927819104f236fa0cdc0c7017904fe09f8a60833314cc0cb813d0455062632584f2827f27640c4813f0332066c8ae82210a760e4c1c880cd018e060c0d78211152a188455d42118332188c3168a92835f02ec0cc83dd07c60f840d78abb1526282451487fb03f2195439688e9121e12ea0d7c0bb07c60f8432481af03f229b43fd8210845f06140c780f6835f09fc505418383060a140438236833704fc0c4819b035e08bc15e8a5d20e2485c08f80bb07ba0f8c1ef854b125a24cc49c8915274a0aec4fe893514050aee8388137242e02ec96883dd06a20aec17087b3148224d452142e187ba2aa449a8a98857b41c409b811f25a206641ee83e307be2abc504854b06a20aec4968abd148e24e432987b30b0108be0cc822f155e189c54941af83320af430e85ed0be64ebc90081af15750af60cc83dd07c60f7c15e811f028604dc16e8a0b15762ac414282bb0a96251c524892d157e24e43d993a485bb06644188a6685af0a144e942bd94ba06645338a6d0c920f8c1ef827f00860af449d858302c6012c4fc42bd87ba0f8c49785490f1228d213fc0cd018e27e40439359105a29ca0cdc189027e09fc0cd822f8c3e1884544419b827e0624117819b121e24b453683dd07c60f8490b90710176047c2a58a8914ee12ea0cdc27f045e19540fc83e307be0f8449c88e90b060af40cd8a52857b485c536419b833641c4536419b8176047c0378279249e0af40cd8ab0857b13fc552427987ba0f7c13c427f845e19540fc819907ba0f8c1ef83e115762abc549921720e2493c313806f023e152c496893911d2160c13ccde31cd208a403d8d7a845f19540fc83e307c21fec11792010086187405d821191d2243c1ee83e114460844529422f8caa09e20d7c199155e06bc51d4189827e06643218b4b01a2480490b860501a604dc01f818914122aec1178aaf147607e40d7418984fe27e201fc22307220a1411b89db031200fc043428581d60a1215dd159038a0a16074802a84ff1924536827983f209e213dd35902e109e652e81af146908be0cc8651154506be3fd83dd07c60f843148789035d04fe09f89ba83970f7c1f084f1123619fa0e2c0eb224504fe0e3813f02c605ac0e289d1105e4d644f841c5827e05ac0e3816313f24d6453981cb105a29b20e1c3a3017104fe0e389d9038a0f7c1f186490b0624fc421893b1222070c09f41cb86a220bc539413f839619249688f3b20de0f0c1ee92cb25be378c6ef813f0ec619cc86341cb8c920f741ef89f914da1fec311882d027e29cc6f38ddf1bde118c13441c38cea19f44fc81c314da20b45398d370395070e1ee83e1242e09ec0e142118e5a12ea0e2c3df07c619242c18943112a07e4122822f070e04fc31086230389083e0469240807f182c01f41cb928e035c1ef83e10c9213e452c41c78332299a0dfc271066d06f6094827883370f741f183e1038d066652c81bd14e606fc530819b1376072c4fc8d73147a09fc0cc8a4d0b560f8c1ef86530f66160491089a71e4a1d1451641cb83f206fc53081bd14e6194c13f820f0422189c31581c4837b29640e589f9037a037c51641bd837e29840e589f90caa06f453692c909f609fc0cc8a4d0b560f8c1ef83e109e62de448f8a3d244209545a741cb837a29b496484fb04fe06fc5308199149a16ac1ef83e126b2251c0b180d7106629620dec19b137609fc0cc853507be202c0de81f703f227644fc923304d228d43c4879d1d3906f613f86290ff606fc5308199149a16ac0de89f926b2058c15d813e837b09fc0df8a61033229342d586550379066e0df8a61033627640fb827f0c56049c1ee8199149a16ac1f1854b125a0f840e58a6d0ff60aec47441cb837e29840cd89d903ee09fc315812707ba066452685ab07c6152c49681cb14e606b429a85e712a9072e1f183e10ffa194c474419b84fe06fc5308199149a16ac1ee83e3040e072c0cd893b125e152c3138629038b070c536419b837e29840e28a730ca609fc0cc8a4d0b560f8c1ef819b0b0627e40b1816d0cc20a120e2c1cb04fe06fc5308199149a16ac1ee83e307be07144fc83d926b227140b18a6d0c52152c49689390b060aee3288a58839718e413f811f0252347451a41c584fe06fc5308199149a16ac32a81cb033629b449d892f038909fe52e863304fe450c53942af87c60f7c1f0865109e244a42c042898e8a207a13fc27f14ba2764415861914d90a162aa8a3c84ff07dc13f828514ba083c529863114da0a2401189f88513194c1f183df0f52066452685b70b0224e44c49221134e18cc1e9881f0e7e253c51a85170e7620443b3877b0e12)))) (q (q (ReplayFast.packedGroup 6 0x66e33582c702e222bc0cd438b81ae12ea163c19b25360e941638245071610064178ba68717485c1e18645100607fc1eb86631c42080c568828b0c36082c2969362858f22bc13ac82f161d066e13a819b048a091c23b866b02e21994100880507b221e416f894726b23a1c05b859301d2065c2ca80bd0c3609dc07b863f2752053c1ee879d0801053e1df814f043909de4188b60833709d41228247105e066c5ab8b9b06a232e20cdc245048e09dc1d28ba703fe191490b8f3b20de198c0cd42779006080408b8b4916c62d645a983d910f20b7c4a39359092a192c1e4836d0e7e1e8c06b816309ea247c46d8a1b066a2d3416483c1016a0eba13ac82f15d62bec587834f0cc600b40fec3a503fe191490b8f3b20de066e36a84c30ee211d2016c663100a2c1458189b704020d4443c82df128e4d64560873f016e16543da80d701d2186c05e863d005a2c1c23a86b915ca192c24a84f51246232448e89111102210c1e48621054e0ee405f8857058e086425a8b6704ee09d429c8729071607f208bc66510063cec322921725a2130c08b819a870b09145cd426b905e330a028d1ed073a0e144ed404d84d601440268614898f351c10b44c58cc622bc00b44c18c76101c2b244bd8c7a186a25dc64b1e29052e1e4814a896717fc9a144a58cc63882243c07100ea3ea2241d22d062d11fe002847f1e960a3c8af447f8532507a146ced5051a0a5472b428da13a0a34856404980924ff223ec00508f711ec14d828d22d511ee8c7829122bd072697d8f031e3a07247914479906232da23bc831174911d613f810700be1d444f14473876e0ed45b0447190623302237c79d07ba4302235c83118a111a64188c6e88cf18942dd857288cb171c58744638b7a332a230c63d0a11117e13f823f011d0e1e3cb838680ff14b42cd807f266910de1f6841a885b192c24a84ff09e510a6311862516c1107e312861f16b506462cf859b03222c4a20ecccb18e24c945b14257831a199412b930283b3163c0ec441787f210562c9935888232d5c6328337190d101687a90a321ba2b3c7934401826a0dec8ca43f986f604d485d41d99a96076443043f7826a0dec85c43df82f62ae205bc721016e128209ac13507bd0fd62de8c4a87c731041b38c3c87c3193c5d543df95f60dcc63043dda5de31bc3c18c6887570db45e743a7874e2eba1d4c601132d0e9e82f8dfe873f0b3c1b043998f821ee4237439799c211b429f91a0870f101ca0c43858c0602e20aec01102ba18520c3c191030d0d661b58f7c866309c41984187830e00aa1a9c42509110d3e4188b0c868720bc5b1433d8036003c0ae411580420454471431f8c4216ec1f7867f0a3a12da18dc82f19a107f6090831f06361dfc29487a703f90ce666887ab19190cde165836726c10cce5ea87ab1819039e2ed80e6865f0fbc25a432d8806106a18ec32106650c2e185831c864f192c65e40b3900e49c2014c0b300510c860598a8a863f02cc41f431d8166252a18dc0b30d310c2e059883c860f3264676403d807a1de2182c49309b10c0e62683018be232f217fc1271d590bee4158cd085f332743e392f100010bae1ff85e90acd0b9e6b687c285c705a44c342e181be29e215cc7270626097415c42af8c9a13fc24a85f101be1d1477441cb9a024a520e3c40522f506be31d80c9081240aa0bfc70105cd05f6331852d0c7a200c408922b0f220e441cb8015262e209a059c1c7016606bc417883114e629b452c864b0396209c43c88230e4a198c4fc87a314c2090c2d9817d02fe13ec27f8a3d14a6030c79c8a4e839706bc0e3882f14e629644188a6d01661cfc3a8874f0396038403381f50726293c3938737012a288c52980150a5e13fc2d18a610f4619ec15741cb838e20bc539874f0e7e06bc52c864b106229b405983df07c2297417081cb048619f417589f909e20054333823b123e29840b19221135d072e0e3864b0166189417181cb146a13fc1e0881714a50bae0e3882f14e602cc121824713f226ec16f86670c1a47e46b241f58c7a019c40841af8722071c417883114e629b41ec89f9145a071c40b8a53035e02cc0e3824303ea29620bec0b3038e18941f183df02fa4e92174c5010cfd0b9e91c843100f621820bfc1c70c920f8c1ef817e85c702cc1f1824a85bb146c707427f8e9e1c920e8c12506e6482a059c0b3038d060e28a923c816702cc4ec417f82ea34ac9488588827f018c79540b3905e02cc09f82dd027e20c4059817f05ce060c13f860d05c607442de8a9c83a3192c09f80b303f20ba4113921720e204fc12289bb03a201bc2dd842500110ba690b8f3b09a21c9c837877b017641c408f83dd07c60f846f186710cee23a464b90c7125a132c54483dd07c6187c2a842e78786225c1ee83df249e19ec862422b81ee485a0bfc5bd156102ce09f8831105e0b9c059915d0b662ada059c2e70b4e08ac5d7840502fe06440c3802b05d214b431f81ff100a198c30d80b30a7508ae17385c5175e37fc36d814715022a0c30a822b1abd05fe0bf82e9a2ba2afa0bfcbaf028e198c99b8fa902fe07b2173c5c7139a273c2d98279139109fe2e3827e821f0f6408742e38b7a2812170c5bd14b90b762de8ab4830716cc16e4137844214ec1c98391019a031c0c1403f8c0a034432180d3026e00fa16ec5bd1559) (q (ReplayFast.packedGroup 6 0x488450085850a4a186c13b863f099d0fce1f98b5887f3066c05788790e7e18842e384710c9613fc25d867e86631f240b0c8790e9e0b7c1ec8201100a1ddc0b083ae84270ef439682a70a15058612c8d4f02c1080e82b87f909dd03860b68330815f066c016866b015e03842b385b5040609fc3228f3b129e1fe417187370ea2042c0d282131b8e37242a9824507f1154e3248621173a2e7c5c887ad092a149c9d68a0087f30fe431083cb0a6b261c27f8a111975080e101802d0abd0fe63108c410aa63222070c19b015e188401680e107f2091433e8b8b17220d9416584771e7641bc838921717021c9c3bd8b9d023e02ec1d9849505e214d425c43f9805a066c057856701c2084c0aec1a509dd03860ae83d703fe20140708203848a11da0aec56707ae07fc40283f901c309fc1e18f3b0e6e02ce08587510406038404a80b30516057412c4567974209142e3856689df04d41bd904e842705b40b58b90829705b40a540af8c4200b433584ef074a105c2e3855f129e17946f88def0ace084c33f84ff16b22e746248cbb079e049c4ee87cf015d084e4ab91e9042612544748527173e17c4625421392b224bc440895716b2084c65d4567882e18845d08cbd189a158e27f87c48abf156c1fcc5b50c4211dc1fc816b130e0f3c235455b9062333a277c621074a105c2e384ef0a132d746358509197913be277867f09fe2d645ce8c6708223122277c95712b247a444084ef144e0f3c5a48b21187914be0b687b31c690cc615382cb0766097c198938d11b1045608a867e833700b4335816f0a5e41bc0cd85c7063641c493d808d0f8e29d441792671925066e0cd82450801066e4178401005a0c6c2e38621033605ac4c38559879e314a297c52f048e0d0a297c02d063619242da852e8aaf1f3c76145558f124db22a9c3cf09fe261a298c0f1242d05866ae886082a70b3c0a981610a61153e05a84a886630f2419844a9a526352a1efc16d0f5a2c9450d83c91691084e0fb85271dba084c09383de86d31e1c9b642e78df60b9a198c36906610f7e2a5838309510236401808c822b13fc65e408da42e031c83883c30c8a07fc1ea81c501ee023407781150e660f7a1f0c64b07c114fe5908c648a7b18f498c817c8a730db41d982cb02524d1a29bc64b0c9a330a29ac8ef11a514ce0cd867e8a0f141c5b1452f8c4220bc5b185071102256433f84ff19850fae1f5836f25e913c6122864f09e1147627f867e8a2f0f2493f451196ea140ca0a450b96ea02fc6f9450989fe1bfa27cc64f0e9513c62df87a489870f443fe88a88977255c918850b039105861e0816088df1fec56d41c989fe12ea0d4c1a9039107662c881d883a30ed40e841bd8b8606f222fc3d9151d10461208772855709fc1e082e3011e18044098737012a041c155416582ca32bc2808ca082cb140c473402d805a059423c83f989fe11c21f9cb75184907f6580824716a905960b281fd07cd0b8e1e0808f102907f60168165033713fc1354165805a198c0b281fd03360d441238b5709fe2d620b2c02d05c622bc20b819b02ca2e6c6578c8709f2171c280816906da223c650887d03a60fcc1fc8cb087e7049c0948b5707e631920b2c417115e140c27f8b9d19460594644929502d20db4447887d03a6104465d83f9929e173c1fc4411824e04a45ac8c6707e7117c83742e3805a0f641a8827f002a22bc39b817d096a0b8c65884ff19750b8e17184ff08210b8e5ac84c31911066e58184ff160900b61f9802d0336311c5758b850c42132c4578c4107960b8a232c83119210fce33583f302e200b423b8479033611ba1f9c19b0a1213c44178cb90c42193c23283f30cfd141e5ba8c2e89e322bc28483cf033600b42838511190e171c0b484f1130d1446284819b005a11be237850685c7171c171446f8b8e188445783cf0c9e261c33f816912ae47a42374509805a10040168b9b0336141c4578b91079218842e3836d04fe14248378f3b0daa2e0423a8107054e105c3c689e30cfe2e2c1bd875712ae0b2c1d98e4b1c9e1502284c5c70c422ccc20b867f12b222045ba8b808a0f0d3c5648b030a0e2c3c1578b048a0f2b24331864f0c4209fc58285f101be12548f4886312ae1eec3da867f012a07d49d443f392ae47a42f88cc286170fcc1f8830a89f32c0c94a8c8689e318949f2827916ad13be5998b21171511be5c885f11911105e325864f17390fde310861f16350e2e5ba8b21183503cea008b52805b105c238841708f2105c335817109de105c016819b278220c432585c70cfe255c918838b19220db4028846f01e60fda237c05106f611ba277c41708e2105c23c8417005a066c2e3864b278219fc4ac888104ee13765ba84d1906230b21c5c6651c42406439f838a899f20c46644417822e00b40cd841716ae32bc32586250b8e19fc309895918ca2204611894f0f3232c2265c82f18a5105e20b8343005a066c2e3862104d6192c33f895911022dd4264c82f185d105e0cd83d904fe22bc16f80150f761cdc0fa93a9096a105a261c33718cd12d61e0879310250aee0938c68805b0d3c5758275253600b457d4199817a08ea079c6650a5a066468d80eb01e6083a0ccc63f0cca0aec06689da80a319940cc8051019a031c14282d7817a08e2028c6650332053c16b80bd050a0142163c8ef118d) (ReplayFast.packedGroup 6 0x13408d85ed05ba0f0c33785be823741bc16e837b16520f0c13f88171e76113c3b1875900c209e40ae40618786191492f924f00c2046c4f185e505a623442e4907482bb0b4c0ae466f991e29fc5d1464da4be41ba2dfc817084d0b766158c6d1616313c5f1836f04be19345af81250b7e514c94d8ccd197e19441ea8b5f18560a9c1d982f9198e030c66a83d10e8a1ea453c881f01ae26948f68881116e074c15982b5196a02ec39382dc8b7f19345af8c2b18da2f8c585836f070216fa061c27f097a030a326cc2b0c9731b45f1825f189e0a9c1d9906f20e2485c3bd811f017622e22f6c3811da2304461d9215190515c606485ec83a72d7c082862f0431052e09281d30ae2052a323c8c111ae162a30fc3d1247514f61e6837107660a9c29e41f3813e17740f942f9825e1e1c81886e0836f30ac5af810503ee06da070cb2d18be327c68380e1182100c617c861f0f8e00c464f45718ae221ea311c1950191187e3e38ea300010c4e31582cf021a0c4c08f877b0d05185e28a85dd1a4118563c3812f264a487492c436d82d20db452546138bde160a2dfc12504be16fc81044db84da3f2c26d4607813e145408145f3883244c22d0c6e1211216822f6c41b09b2102424e802a8b8f195432c8cfc8b7f138c84945bb8b5e50ba026c3c30c8a471c02645a39f9e4a449cf42c9813e37e212bc25722910ae6164838907820ae4409453d85961ff4639886f103a236c7be44e7800a12c488d447584fe11d225cc651092a0adc45a88bd127223bc2c084e7097111d629e8475002a041c3c593ce8aa72d1c60e8c39186e15b46f09380818709fc0fa80670e6e030c04a42e784fe200c31e8d6501c50aae100894707b20b7c43c8d4f05cd08fe11f82aa896b09fc2a992fd0f7a12d20dfc7ad06d605d47e7921f037d16861da93488b3f0ed442e8787261d1676666859b90ba4044370457b812e00aa2b3c2710acd04e609c8149005514f62e8852d0a79041661580bf16bd030e06181048adb149c2d6824a8a0b12543a28504849f194412745058c4e1ff43d4852712d6207a25fc6e120222272213cb031616109c25f8ac10a0a15ec2919141160e2c347f185d316021e0c25f8ac116062b9405f8b7b160a15b4197457b884e2c2c5848b03097e2b042828b0d0d1a2c348a18633160e1e0c3fd8b03097e2b0431781f715ca2c145bd84950b2a264a282c523004600747f192c91a1a191c32e8b0915ca1254587802315920f4c2d386370c5e1ea42828b070bb22c0427e857b15d514163fe80bf092a18bc0fb85270b2a1414472890f15ea269449d83c1103e160491584e5171912fe9708b0f160612fc9708b0f0ffa008c00e86191fc641c48378ac90cba2c1c2d38b05023e1dec0fc8a131611105616f84151fc5166629180328b2b1944983432f8c4e125427e832e8b170dac13881bf06b208a46f6450d8ca2125427e850c833319940cc450583ee227429385048acf0fbc854455f912a11ba0b0ca0702c112fe4158b0c827b0efc68e813d01ee088a213cb0b084e1a3497091430c662c0c572872d1582267c58344279616109c0118b0c884f2c2c2138b1d15ce2bbc56692d5163e00e458c44278abe162c2b386370a46186479d84bf003a41c490b868b249e1ccc171865d027a179c07b87110132109c245458b95d22bcc56a8b2f00722c9a2b3cac915d62b945608b7510fe47a42f88b04897f148c30c83c320de007425f90710d16493c92f865d067a179c91c80fb089e122a2afd2d5161914fe05f8fa116e914262d6923689df2b04583812f15e90f8624886f70911080e17983f9015e00b4335858b06a202cc0d2820287bf284465840b39e761cdc322827f078607fc40283d70aa602ca128c66707b2201412842f3815e159c0578b5707f202bc01682f310f21d442c583df07c20f0419843e18c4a32cc2da8c8702da161463243df8b1600b417983f905be21e43a78751015e19ac28487b7196602542da81f50bca056c277902485e702bc016866b05e606942c58203996616d42af820285e719ac31283f9015e00b41f0858b04fe32cc2da8b9b02d614fc44691e91102255c33f83df09f60f044a787f90aa60b3c17992fd07d20d34061929f2405162e057847886630cc416f45898cfe44ac4ab458586ca052e0a58b208ae317bc424454f8a9e09622b3c24716ad157e0b6816b1729053e9ac81c5128e065407b814f0509154e13f82e3097b1a6c25e453fa2c2289a284c27f10f20b7c3a884b58f6e030c04a84b489df04940938c78897b1d4408544bba7161e621b4c36910fd0fe605783e687bf14fc5ab438b90fe24e45004369927238d20cdc7a3037d058649d8584829704947a040af805a066c40280af0402199c43c82df0e7e1e8c1fc83510296091c337867b128e4d645ae8b5901ae02dc0b181c9123e4884500858516b6149425e414b805a066c05785c707f20d4416f87a310f21d443a7862106d21f240b083c1097619240a584ff0cfe255c4ac88d711020e2c07983df1699052e6248b5918ce052c64443698b8e18843db80c3012a07d425a84bb0c9213bc27f867f12b22204497838b169a0da45ad44ef96b2319c65d8527049512ee65e864b0a110fe60cd80af05be1e8c43c873f0cce0804402802d07f2091c337867b128e4d6406b80b702c611c42ad81c9123e))) (q (ReplayFast.packedGroup 6 0xc47e587610ec61d649af8be305660154795847d013e026c971853b051a00249c083ad09fa0ae44f185d1060a15a215cc25104be31f2159c827104618242ff82b3013e026c97183050ad50a260188fcb0ec24d7c3ce82b907ae015414442b980622f8c3ce815f0eb23f2c3b0876326be209c99388230bfe0acc04f809704a2087c9b8847b05120a342a98009075a097c27e8c7c85673f2c15c415f8eb21d843b1815f00623f2c3b0935f17c60acc1ce80551e56025c07a81e5014a02e424f86110c064f2a159cfcb0ec21d8c3ac8827104618242ff82b3060b1b5497442b38572027c0f2854482bf3f2c018935f056636e441188270bfe00c45f182b90136025c0eb937105120d5c1c982d50446057a15cc1031cf23caa159cfcb26be0f5c02a8db905134c4c5d9911f22ca466c1488be28227044c9664281a5063564081413d827a1634792425d868a0d5a126c0f1128d074e94f823a833f025c29085d706a505f68a4892b0509036e04386010bfe08ec11c839b01d60a1406d811c811b061c87d403180620f0440b808d185504f6329852e811b00c409e8cb5033e06b40e68cd5129e331c0468c8f079a1eac0be805116be0ee409381d310fe221c6278cbf0cae0a220beccd5191e1eac66385c30c4e1ff40d687c7199a1794329816d0a4e3b2c0be914e811b00c44a78cc7035a073466a808d16be07dc1dc812703a622249ad87fd26ed073625a81cc833f04f401883c1084e067c64781b719aa1eac4a78cc7049a452462780d7197e0a9c53c424d989e33340188427036e0f040cf8c8f19aa0f34797899b16be07dc65a8505197d07361e08879047e1d4419841b7878209fc30682aa833f0b3c8ac818b038a0ddc074813902a504f609e8c4e82fb24ec6c488e4827b2e8c09e8c8f02fa33543d5819f0cb60f2c7268be3135223144d388db0796162a0cfd1fd197d05f6018823f129e333466385a3197e037c627413d989e2e8c0be813d28a22d7c65a8b7510fe47a42f88cbe82fb313c65a813d16be04142138031062a331c1bb83b9096a33541e987fd059e07e41e082a702fa33340c98153023e074c43f88851106150445d893105721dec4fd82c9195105f61538031062a331c1bb8b5f0772041425a8cd507a6196c3fe82cf03f20f040be811f021a054c12e816316d6250445e82b282fb2d7c31783b9020a074c43f88851106150445d893105721dec9034153962e07aa09ec031196a266c2139071023e1914018813d02a6331c31384b519aa05f4666819f20de3cec77087930f1a1ccc1cc8281012905f632d816b0f52453c49d892f049a481a026c3d30f522772018cc2b18da00c4026915d039a05f45af8c8f03ee06dc66a80610e760b9e10084750cce0b7c43c89470ea202dc173417d839a00c4026915d166a323c0be851b05fa33540dbcc4f0a7a2f8a0bec031009a45740e68ba3166a4c4c6278c8f05960f2c0db872702fa335432d87ab09862694726417d82fa0c1466641b7854e457465a82cb07960ecc1ac8ccd08ea33543fe81b686b30b2c182d22f197d0bf639d827f102e07d41c8875110460bc637a8766839b013401880c3039a456494d80d719aa313c65f8ccd05bb0a9c3d48a78839b073462742d784da4df2070cbc301c2316a0e6c04d0186073466a8ba3054e0ecc5f1825f197e037c30f803914f2230c3e788b7119a4a3c92c42d385aa04ec8194251924e1f4a0e6c04d006245745af41bd854e02fc1dc82b70a16191c45a417b90aa23641ac404d98da0134989864b00620ecc0bd8cc716be323c3c3812f03ee0b2c17885a111963334306912719aa0f1c62787fd054e15020bdcc4f0c962cd41d9804d26260a9c6638ba316be323c3c3862b025e0f2c16582f10b3e232c46980bb020a150448b8cb50bf6154439d851b086d01360268c6c82bb170465440e189d65042026c64b006201348ac91f92536038439d851b01e2383a026c04d0c9600c459a8cd50ffa06f4320873b0a36205c408839307221dec92f817b198e2e8c5af812f0cb6073466682510176057442e42518326383c20d84d900d618441b093850b490736315859b0dc2149c05d892d060a23a20dec64b198e32d45af8787113a04bc0aec883119e49645f140e1998e038465a404d8c9600c413f83d7115e12f46f0804d0e76146c52781170176331c2ce8b5e82373ce408541179c1e106c0358824809b013466380e196be04142ce404d875a2dc467a856d19f100c66158c6d161600c416e8c8f009a045c0708cd5189e1eac1e687fd16be04940fb82cb06ca0ecc15384c30a82236443f88cb11560cd40e981d1199a058c65a877b0cca08ec1c891b8822f0b741bd8b0b00622d7c0928c8f05960d940ad8cc70b8614e42cf903b11a602ec08285eb122e32d429081bd0e7610da070c63d10f20184070873b04a1038613f82df02fa1cdc083406184fe0b7c43c86fb03e90136018945305ba2ca41bd92dc806330ac16e8031009a31b490b80fb20de0d441e18897084e41c41bd8b291e76045c39387c724f603847518f55039a465a026c031242e41c416e83c303fe200c83782fd009a0f6c1d782491e75013690b80ff01f641bc1e18897084e0b741bd8b2904fe3cec227875900c209e43cd82d3034a41d40e68f1280630b740268351242e4b440188531018e199416b404d98da) (q (ReplayFast.packedGroup 6 0x67628a80eb050a0324196417d87b2406425287bf033a06841cf4073928e4d640748197017a01cc72992c280ff199c40282011e32127424d852d070e041c108807f13ce05540d740dba402010c06680c701b505260be814902fa063404d81ec84372014100833f0a9e0eba03ec201100a0f6443c82df128e01f49ac420985960f249b2842a804f1ef43db8091004d05e61e78fc482bf18ec130411d82120b4c0644119876618bc29f838905d9038697b84da818300147e589bc81470a5c7ef40038146000c6364027883649bc203827c80072f8c1b880030a36009c39382d7006230ac669825f101a03841ec9359049a01e416f8e5310f20d5437d874f022e0304a0e40e18062334c3fd8c4f18560a9c1d9825f0006146c16b8ba303f20f3c93082cb191e0f5c65f80df01c21cfc33692ed118622dc466915305ee047c104860516bd038628d80050ece209c70784b301e24da47f78fe480ab015479b80c1a2a20a5c88740278062334c00180270a361fec1db8c2b189e2e8c12f82a703f20f3c15a9213116a0b2c4608c8f07ae32fc06f92ed0e7e49f441387bd0f6e17fc305809109b20b5c07040278a364d6403c82df0106394c01393c905ae0302070c0f11fd902d61bc8f2a8007000c051c03102e102761c9817880b7004c00781aa8007000c03c805a804f00dc0138de90d36099a03ec0b515a501e607a894680b7000c729808305be151c126935900b60d54018809d00fa04641aa866707b208044028031027e3cac133826509c61a740088259075e0f149208431091601e420985770b264c4c8fc85e2813b00dc5f140838eb221e202dc00326b2016c16f407d981e2eec3968bfc80f330c4677872d19b5015602a8291053a3d1202ad177051e3dda01bc15f006e0a5414f8f42806f45d41498f74804f009c01b829905363dd201bcf51053a4662013d11b229a0a7c79a4003806e03ec07f80f100624bdc0018be318da0dc465a80270ec21d7402a927700fa30ac12f909322363f8482e872d043501561b8941b1856097c3968fe1223a440415f8c5c804f3cac73e9385054a01e2001c03725ee03fc078803117c60e041bc8223196a000c3b0875d05420d2c4c28c6d1856097c14480051766009c396809d176a317467f80090fca037c2ee8fe8804f3fb488680e122a9000e018803717c631b465a822306f20e0497b80fb01fe03c401387670ea222bc041938527920d2402a80090566001404e826d000501561a4805517661e7461582510239020e0188c2b196a028c12f8009133a01540418bb30f3a08bc128426d800a41a47f6913309fa13a2128c25f0e5a41b47f8821b84522ed208ed1db22ae0a747bd4083a7021cb46694055a7de177491c9403031e051c0f6402786f20f5c1c0803118da2f8c97b80fb01fe03c4402872704921d649af8251004e0d1c413805506820d341e2821b0c12033406381ed023a30ac015808310d217745d9879d0511088e1bc8c6d17c600dc97b80ff01e2088c3ae82a1069630ac12f90911f9a03848504223870200c45f1803725ee03ec07f80f10d2e4e149e48f2104a2088c13693ef185632d4396809d19dd09b60188bb30f3a1012128c7590541088e7ec90f114be436204ec09d0445078e07a81010019057e8cc8f51052e458a04ccf6b228e110c7b04037806e02640af876509ae078a111cc3309fa30d20afc09902be148407c8101044609b413382650d36003c924937117c631b472f83710aee0022111cbe318da3cac97c8e7d06e24e14004822304be3cb488c84472225057e0af8099006e078e5f18c2b196a078c636407980f200120f1c37104be139c7cc4099806e00c41bc83d701321d9426b875d115e209c93e85ff0f7a26141c08be318da094407a81e303d24ca4006821f0ad2097c2a942518062040c22881ad196a30ac12f800504a212c43968fa71f3a139467f42519f4a45548998b151e6902661bc83d7006e00c404c85210ebe0404457882724fa2e4c30485ff069a0d2c1c08be304a209b45c384e30ad617840f642518d2e00246158cb504a226743968d0519fe1c342f940998132057e132892701fb004400784aa81330de401b838117c6057c04f809701ea07a40ee87670e7e3f9c58988af001a026400480fd1706097c5c7415f97c600dc0818767034230ac65a815f04a3097c6364099813209446bc82a584be088a144c25f22b6443c7f880e1857e0382128cc1d18fa30fc3368b8e82bf00144ce84b11f2e3e8c14b8ef282af00445b940a384be00144ce809d89fa1cb467f409997762dfc5e1866d180901ce04e8099005500de018807326be1d6402a80370145015602a93c91045028e213803100e6055c3b187591f961c9c4028be306f20a841eb88af104e18242ff80a3013e026c07a81e303d20034971821f0aca0f142a98bb3068e097c1528c8118f62d446d49390814700c41bc81570ec6028c29d8103078a25841a340a380620de45f181570ec21d8c7e5935f0d2e040c4b08347078a087c0f38143158a124498580a280e700c49af815f084e00c43ac87611f960a243b1807284472e0c60c80df186901e688c8a5f222501ce5f18fcb04464dc403c80730205088e795828d28a231b431f822307224c9c12882b384be30aa144c79d17662f8c9a6911f23360a741488f53282e45920afc28902be) (ReplayFast.packedGroup 6 0x306a0a8cb7502a232c40978c6484af08a42c142098a3607060c6866b27024e1ca08910a831b2e2c1218b4c83172e841218b5c81e703cc643411d87e632ba075c0b701c503a631d861b093a057a070c3c9059619241b385b30f5a082419a85fb2069015e8a480eb01d202940c685d10382095a015c63b23f245640e2818b0c1603a408e82d301c200ac052809b00ad095e2968256853700dc6148cbd113a21fc9188d3703910a6612f9152852f1924193428b85960d9c2d042859882312c62683e305961682116c0bb0b3508964178cac844705340f9421d80b6500c44580d48437037c5ac4215812e25cc58b42118c8a3cec39982e284170ddc08341d98f062d6a0e3d3e10e2906be2eb939b091506762838cb883330f2c57d40ed81da163c24841878f522f5a0becd7127b905be22091c4808f011c88440cf85b6033a0a8c3b90c4a0852064c01700fe00dc06480ce81b3036410e41118abe05e2064c0c904ea044406483a515fa2c1c4188b0d096a2bec582814581be168a088cac90193091433580c9015e2e6a067c0cf002e00dc5648831105e2c34587894f096a2c1c5088afa819f005c03f8037028a033c1018afd106216d41e7816b25b210a44c384fb144e47a44ab8891118a22344408649185a2d841dc8215042e047c05d83cf25b219ac0b8847101be065428983ff25321cd46718be50f1e04440cb84bd08c9033e0a283cf144e2234440820325b2054406785b502d64f7c4c38a27111e4884446892f03f2192429389dd135e05f45b0816f140d05f69ef8556819f33245ad83bd019d05be26f8b5882a3051410188310c864b641e78cc913ba1e8c1df81ff0cd605c450887db08ca38bc105927d023e0a2c112414582de080a063c92b028a010c06380cd01ee061c04b81ea822b193c2f8850102a102f604d857a802f05f43108017017a01fc01b8ba10c9e06644188ccf1336253c5ae93c504860c048f48957022906660578b0882fb005c05e8cb2802f05f405e802d00fe00dc0cc8017150a118413b8243033a223444084dc833b11840d74017833200b400b8243033a09dc11f8342833b19ac15e899b0086175c0b884d101760024116846508e20f3c06f883119922f9419782c7032d005e00b8199033a09dc2688b7510fe47a40d7c5f108e106760cc823f04d60abc2f8938b0a0d005e0cc802d0cd6480415e899b008617fc2eb81711dd608b4232801710623324655856717c9066623c823f07cd05f601b8477105e08fc5d340bd817a20c496c8cce817b05f403f92d9017a090c0328276817b4b6423883cf01be17c444888c50cd64b640b888af08ca13440cb80bc832b06541748caa832f0a9c8f541958b8a32aa0bec03702df4b6423b41558e7e19b20a0c5bd16b5044e3bf85290f4e0b343b6407f80fe30f2083c2cf077e0514021822f02a5032e281831e80ff20c403f803701962e141218c5113362d22065c03701962e14235894f105e31346258c53142212d462040cb88d608fc265407f80fe30f2064c06528a501fe06492d908d500de01b807f187a132c0db846a81932bac0578c4680ff01fc01b8c3d039a11aa03fc4cb006f032403f8037007e4d644a3816301ae37843068c6b18c2319c63287ad08d20b9c43c8c690e7e280489481c8819300dc0648af5015e3192064c03700fe0944234407f806e01ce4178c70807710648dd403782de01cc0db83d9035e25949ac894701d2021c3338e870136449c01b8e1700fe00ec05ec83117c901fe9e282950a42071a01dc96507b2080416f8e5325263cc46a7803a806f4d644a380e9010e026c1ec912710622f94126854705be020c729817f006e04fc245841b02ca0e5c6108cab0e5a3282039c16f00e607341a7407380e6032403f82f307b2199c74393590a3602f4311821a817b01fc179863b07b2199c9ac88050cd6069c543810f093602f43cb878f1d1a017a03fc35100fd0326039894701d20f643338e8726b2073403f82f30a36041c0ca80cb05be03243de87b7069a02440ce841b081631d40898482820f19ac2f29359034e043c13b81cf099d01fe4a380e907b2199c743821080e705f44b2802d07b2199c7439359032e03244a380e9033205f402881cd00fe146c16f87bb0f6a164c04880730836102c63a8113245a0dfc18b40cf8e06133a05ec611044501fe31d851b0cce0f6440282011e3201fc24e849b0b9e076405e8013001e033c0aa84090ae2338c39c878f0222041c41487510e0d02f605e886102820a12111c63b05d615aa0b7c16f035e20bc64982230f8e33443d680010b66330c29b80db16c618940fb866b02e219f41e0894f102e32e424a82970a42332c6498cd10f5a2d8c0fb85270f8e3aec472893b229e32e41e48c2f07720a9c05f88711f7e0ca4a01828322e10a5e6688ccb0a4e32b42f084191d9a4ec2111ccc30792036c5b18149224e088c8a485d70722332c06b8cad17ce20c41388cd7185e0a9c16088c31222205c65c80bf065d0a562d993d685131ea419c427d8b5216c4652416f82de0f04130c81707f209d201fc03f04c109b6302810f00a6020c54d426184a209661e2807c84a321e416f86fb07b2146c13f8a4f0e76093408b42238ba2052210dc02705bd08460a780d90cce0f647439359034e25cc4a383bf15fa1ab410d8dda835f0f5416783771361))))) (q (q (q (ReplayFast.packedGroup 6 0x1eb40fb8649140224ec4a189411102244447288e10226086449a838d10020cec096812107e20c8406e8856835f15bc16d8285035e321c64584bf183d06be0d7828b184d06be0fb828b173e4d640b180e082ff19245a48b3316a62d641e48879006e251c9ac82cb0f5a1cfc1b380d702c605fc19a41838c9216220bfc8dd11be210c4a090aa826f05fc16f4115995e2e746128cbb18ce0b7c9ac889d0f46058c1c540b388d600ec0d780b308ee09dc12186250c9215bc268813708ca0f5c23885f1111a223c8f488812442255c26393f70176047c08a8183278a19fc4188cc90a4e19b439f84e504aa208a08ad06b052a045209bc4d108d600ec0d780b308ee0f3c13b82430c4a19240ba8d2b111a223c4409221098e4fdc05d811f026e060c41892d7199104de01d8277048634ac447922102ea15bc8358295026e11c20a2c95712b247a444085f1028906be01d827708f211ac0d78477048611c432485b302c906be01d80b281d72014100866707b20b7c43c8de123da4a4c6b2875101d502ce0598036834b31040b28c888333308c632825f17b505665a28b4d04be2cea079c95712b247a44408d2b01e5051614f8b4881670b6c12c403b807606640a292cb01660af45878aeb16062c14310820302b106660a28227016600ec79d8733259641bc2b7866b0cd20bda0a2c03b016605141e18260828b02cc200803b259645749f29071023e485c05d8f3b0e4e41bc3bd8145188e31246258b670b52149c17a4145807600dc9659217017602cc79d872707ce132413583b3054e2d9c48c88bf056d02ce01d92cb06a202cc061894f22ba0be45648af505e62baa059c03b06a24b2c0a280b304920be40cc81f90ade069416680c90c9219ac5838af515d62b9413e8b0307ca2bec29383b3054e080c24a80df02ea0b2c0d788710a42370a124c03b25960d440a282f91591051601d92cb06a23cec322872720de1b543bd83c3101607fc4cd921720e202ec124811f055e1e7c02e83d70ade0a941598c6918c201fc0a28c66856715bc9e282b30602312a152c2a518450c06613825719150abe01d9071023e3cec90b82490176266c1a8864525961c9c83786d50ef60f0c0ff879f173601741eb856f17622e2c1598b9e83f71fec3c48a7a807719ac01d8170826f192428084190c26261a01dc13701a2146c136846b007607ec0648477079e0d3c1228a27111a24bc0b5856f08d2134415383b305324a6430582af07ae009c41242af88d211dc0fc81a508ca04d41bd82cb1b750a6623483dd27be4db426741fb807604dc13684770a3603445a5871f112e1814303839307220ec406b879d08d615bc9e283dd09a20a6415381db03ce07ec23282bf1cea0d5a0fdc1f902ea4e7c6e8884f20f100ee09b826d08ee146c2b7866b055e03241a785e903f605ac18082bf08e24c2c01d906a855f15bc3358b4b0e3e17842d9879d07ba0a66876867d239508d660f8bcf04be31820d7c649079605d49cf8987111e002491084190bf22de209bc479026e02bc1a741658c42158a09bc56f02ca051c9e28521013e11e4310846b0c9211c427f8495026e11dc0fc80df1062332429385a308ca082c15f846907ba1e7475b900f239616544ea939b125a262444a91c113d615240bc857f023e0fb40b181eb035e0d8c8464147950a051a09bc47909fe11ac01b8879026e036c6f089470e7e13441ee879d08ca035c0e482a707663adc75a83c9059623b44914165846a11dc2b7829508f21884235816508e2037c24a8831195610645bc842d08ca247410588b7125e11a41578cc9044214ec26883b101760a645f24235a6b20b7c43c8137128e058c3d1873f08e2035c11a42038cfa13fc1018b02846b059411a427d960a02bc65742358c9208d449f8843039213dc20c8ca0846b09f4324858714021064652413b8a4e04ec1f782348603069409a837b20e906160c280a685f302bc1c2820285ef45744cd80208457149c24a86490ffa239448e893b0a4e16a42868419103a4e92010c6d50c8a07fc3cf877109420064010822a85e72b9412b8afa85db032401b8ac685d716f463442e998a6037c661415f810e183a074c0e902bd02962e780a4807716c401d428990360a22171c3b505f1073632c89de832f0f240cb41b7836e073216bc65316d50b4e3148554859b0fdc21342c78c9e171a15fc6a50979080e0d6820281930b6c064401785b6005a15ec1ad07f102be25180ae857306b417942b587920c72036c43b00d90176403805c845f097c1b8911683e7016c0f541238f0e14ac0918c16828f027c0a392410bba07cc0f6822f06f103360a39241019a0e9a159c6210a4e1534496893311ae24545b38b9d142e3222157c78726e50a966328cb71966457483893e51962047c3c38687126e211c92c8bda8277140c29385a9092a106409d419fa0e2485c037915d249e067a046c663259620140ff85d11bfe2ebc78c840925ce127404642a187a6156214fc07f264a312a12bc1f902ea0382102c4d111022dd423c41ef848611d4061818b16a60b2c1b390648313146c04f85dd07fe0f8431d873b03de185a01dc501007504ee32792311272095c0c440a5813e14541ff8489100a14b43319273014a109409d80e9840a03a2052c09f07fe14549398489084a02920c1c5dd030505460a88c27264a) (q (ReplayFast.packedGroup 6 0xfbc487892d065e47740c0406f8cfa19d433d892f26ca17ec75b85490a420fbc835405d8cf600942ad8cb3197a01645ae818b1bc2251c17380d701b9016624a827f05b607fc1a8915d0c8a0f0c8378f3b242e41c46268ba1198a1dec92f8727185202ec058811f00de037c153809507662d9c02c876900ba243c48983d7246202b44678931191a10b40e491d7024606043748741005103ce2808466815f2454197402d805a2c240578cb281bb32cc14d8cc4811f25640a2888118ce4c9465d40619692090c5c2403b974e090c5b1402b86e6052a012c02b00c2023c01292d9129e00ec5b786490ade4f141a184c925b20f9c5ba888100f72564299402b80c2009416d803b068600dc0704025811e018401d8025005609d415c80678a3618f439d881100f608941ff851323c6019c388876701f61bf4245402b80c201cc01d8343004a16cc2b7866b02b6179406780b501ba19f40158521208d037629385b3049502d627780c9057500ae2b7866b004a178c1f2803b02b6107c030867d03fa00ac6d390470a3609f415c8b03161e08ac583402b89de03241238b4c804b023c03080dd004a1484015867701e500ae01d80610686023c06e802503120f9c264852102162dd444089590c4a19242994025811e037403084c900760d0c324856f052a0894012802b07ce146c03dc0f30a0209aa015c6250a210096030822500760d0c04780dd0ade19f407080b50a36205c015839104d61f1c071807b004902d6030808f01ba02d408940e38f521eb464940b5844a09ac20c803b068613241f380bf01c215bc039863d01c6097c16c8115131e492c9859121038a1bdc05a411581fe3e7203dd24b093201ec11b411380c2023c06e810b8cfa03ce03984c901c6097c00282671f961a6c34e81f481c720bc5f340dd811e018401d856f083e037428d8641102e1cec1c888110ef64f1406783430a4e01cc3428aff01c2038c49b888910ba02ec20d84d90c0e383c201849d02be08ea071c527011e190439d88110a3600ec32481f70ef619f4062812f15fe24b449b888910ba02ec20d84d91f56124c6d188e881bb018406e84c881c3090c20040dd807601841a180cf07ce02fc417859b18e1033e4178cca810f021c11c40c5806e0632061c12f07f62272047c66b02e2018601d808f00c2031411383a5019e19ac2b785b3018602cc2f2815b204a13bc0648b4d039e31a2064c12502522d6a061c227074a033c15c8ac115ea15d406e80c315f50316047803b00c2089c1d280cf08d200ec047834f00c209dc312841108d501860478805007615bc06280f304fe0324061863d129e02cc09a837b05722c0c5728ac9017e080433382df10f201846b2875104fa1d5c071820315a23ec2064c0c90216038415c8b070ada0bb2085c66b048e514c57a8b0704a2166c57280bf160503ce01d808f018a18942d9834f08ee0ae412382df006e146c0678b2101e6220c23289310532093401340f382da1612062cac116660ae412882768167146c17e408f811e02cc13f803b018a189412180f3102e1cec28d92d9149e0e441d882fd24be045c08580bb042e21fc8f485f1189615b403f40f38b66090c312864901ba030c4a780f30cfe044c643857518c9044e4a780c309fe32242ba8c6681bb16cc12186250c92037425a810b028a19fc27f8cb10ada3192085ccbb0ada319a06ec24301ba0f7c64340dd8b66090c32481a50b66090c31283cb02ea14d2062c08f016600ec06e810b16ae146c96c8b45169a2d642ba8b53018a05545a4410b969216cc324816516b1037601d808f044e02cc33a867d01ba4b6410440dd844e2d2410d80dd16b6253c0f7818c81bb2d2410d82270b462d4c25a818d16922d1415383cf16ae16cc32482570f0e2d4c5ac849501be04ec5aa8521018a1cfc3f940c587ae09fc413811b021617fc39b8810811f023c059803b018a0374070c51b25b2094417e8b8b0ada2e7a06ec03b01660314047856f01ba030c31e894f01d62e2c5c08b9b170a2e445ba87ad06ce0b2c43f88d71efa2dda06ec03b01660314312808f0ade4f1406e8b9b173a192427f867f12b222049ea40dd8c4a06dc16f8879128e4d6408a81510f461cfc06b816310fe060c49c84ff140232c2062cb331bc209442d98b5902fe13fc5ab408f816609fc01d808f102e1cec28d92d9149e09441c882fd1716497c5998b9f045a045a047c0b30076023c6f084b501862e6c9bf8b9f166612fc5c5408f8cfa19d433d80b30076023c4a782e717162e6c9bf8b91170a2ccc5ce81f701c20f2415382cb076a192424a81210c920b2c3d683c903ee125408980e102e60a9c1b383b50cd603742fd817b0189037606e849503ee0f2415380bf05960ed43248871274a12e43ff88011276250c395888111c2086409582b4824310642bc800910e214842ee8ea4822713cc48e891f26ca48842fd8580811f19f433d80b3007605fc0478b9d036e0452047c1f70cfa19d433d80b304fe00ec32481af006e01fc5cd937f031a2e444fa8b9f0f5a02fc1dc82a70782149c089817302ee04840048521013e04b406b84b902061c9ca018b7710260a0c138808f22e21d44178412d87920a9c24a866b0fe61d043a1812d1186065c062412d892a24444728857126a1ffc18541218a4e10641978ad92749044e29383c9092a) (ReplayFast.packedGroup 6 0x17c462840c1802a3304669851f0182296c66740c1802a334c31c8b6103ee18d465b84950c66332430e85ff0a4e194403f807319ae2c344a383d926b2209c16f812701ae058c39f87a3229e24ec49f8881125e23944218509070613d42578218802333240088cb71982005466986392286030466b4011802a334c0688433002218e4065909726dd032e00a8cd30c7203442cb84d4818301fc8a58cce816700546558ccf018216dc0598ba50caa334c32f8cc119ae10641e987a9018a48844d3806c818b00543d4865519a62a5c2c0816b0a4e2c342ed8cc8818300543458cd2802300540598ba519a618e40088013001e030466780f701de495c1078c6f02862c341f4816b07ba1e741b9838120f1030600a8cd30cba00549758cd2816700540198cd2815b00547f18cd2812b250404a8cc9014a2c340b582d6814b00541778cd2812b0054669851f0461023e00a934519a501fe00a84a30ca6334c03f8ba50cc201cc628842707a21d1409e8c9107aa08ec0b187a915ee453a03fc0150a4e189c24a87fd0ca607e4472893b0946334c3d485ad229e16040b58419084e0bbc655407b802a334c291865f22863f8c8ef80e70c3a177c65b8cc90a4e00546558cd318a219540fc856f1982094c24a80df09fa106474481ba80e700542b784a319a6148c3308d7301ce33240398cd71fc60b7c09b8cc10bbe3594655840d091901ce00a8cd30a4619840738cc90b5a35cc6488c5107921eb42b7881b0ca61f1c03989a72442330428288b31d96177c6554073802a334c6288d7319223c943a28cc080df005466991df19ae148c31a92ad199e1ea432b83d300db207c3a28c5080cf18e468e40618b2a21fa001c0150005017632a85f1092a106427e80df248d013e39d8a4f0966013c7074059802a0574663405780ae30243c28bca80af1e0c3c38bcc80970a3c036403f90562e9a01dc82b199500de4158cc2805b005465f402982ce00a2012c1f90221008697b84e3043d005e92f931a802b00543358171002e008496584c925b2019c417834300e6033c30a8be6804319ac00a8171002e205c1c892cb0686009418d80e1048e449c13a4017804a0054010801700e50086012802d002a0f9c18d8021105e00dc01d8057174e067443f91e904d6005441785f118a500ee4178b6305b618840678463083a092c44085f500f500de012802d002a0c6c0258417004a00b400a83e7063619ac0b88f3b22ba067c90b8727019e089405d80ca80430094016801507ce0c6c33e882f00422d8c01d80572536033c64982cb06ce167c05f84c880430094016801507ce0c6c335817120de3cec8ae819f242e41c43bd8727019e089405d811f07de27ec1fe84b6802b0094010801500c209fc037823f006e01fc6338b8b082e17c44468881007e146c0598817149e4b2c39d839124be306c5a6841f0e9a045a01fc23f18ca00b40b2847505d50056010802505b600fc13f80590cc622bc02e851b0166205c527825125961cec1c8925f082e005441281170d3e1b3c36e86db01f60de497c80ed16762f7c5ee80f317b1017602c88af0cc600b4306847504fe0b6c20b809500ba0294047815110fe47a40568c89066e32ea056d3e50be20fd428e8c46814b2d5c5a48b590282059202ecb9116660cdc5cf405980b202cc12892cb198a2e845ae808d2649016602c8b5d196618840168297197a13fc02e863d01d630a45d08b75011b21fc8f4830280bb4f142b98cc480b332cc016915d197a4f1402c403f85b60084012855b115e11ac23282cb07920174046842908e609dc0fb803f069e2c944418881108a233c4ac84d103a20a9c3bd83dd071e3c6c3fd85f7032a11c201fc08d04ee10a402e846b05b6008401f8477004a156c33182db08e217c44468881264a502c267811f0a5a174405284c126ba4ba40c889e2811b0174012855b115e11942358663004220140ff826d08ee193c046834f09e2072c26787a31e32278c412847109261cfc1c881cd0d1e19dc08f9242811b22bc16d808d06f20f743ce836721810176012855b08d60b6c010802d0c1a11dc02e827708e217c4102888c80bb00942ad802d0c1a11dc23c846b004211c432784ff09f2059439f9327072208841ee879d276614848734021804a0174030827f015a08fc33180c520de3cec9658279004102b6012805d00df005c6354061802e11a202ec67d05b6017428d806104a24b2c0e0406185b601841e2827700fa090c23b406185b6017426880610cc6146c33e826d01a2225c23b8391072a091499388251c3e0d3c3a887b5011a024408b83dd0182474c1588fbc80c300942ad82512596062a02ec025005a19f433a867b0cd601743068663115e01bc13f8475012a2b5c030824317222e7c16583670b3e02fc9c040618c1a198c13f809515ae11d445782db16a62d6c1b3806107de00242eb852106f24632030c60d08ea2d6c3c380611666086c0fc88af16a60f2c5a288af16a60b2c05688c3032e2cea056c92f26ca17ec2a44095a0de0bdc79d406f80ba183423b8471048609dc0378147019901be3068477048609dc4578465059611ac06f83cf03f20b6c33e867b07ba1e7426780ad09a20b6c3ce847908d60ecc153806f123a072439f932707220252056c5d70a42472a04ac4790cfa19ec83580950a823adc07c8d94812b))) (q (ReplayFast.packedGroup 6 0x7600e80148343186400a419f9fc60052089c113002901f6155807c832b0f240de41918ca21412022c63924ae01144c1418d83ca07a410a418b827a02ca086ce27062204349fa81aa825f1b4c6d640ad815a02cc4be938b01b901c65ef8b3b025e2f1200dc0711c864a5c0d140138026006c05041898e0a1be40154187896238420b0c375154d05560048155131a28da0a2c419001102d60d680b482772e045728c2f009a309a08cc11906ea0dac57d411987562b72044c089001102662478099001102560318d77005500be0a48faf095a3ec2015c48b028a0022011c3ef001302540178ca7108232940178ca70012008c5aa813b19560ef40158cad012a0464642816116020db420a8b9882c300bc6538a63012904660178ca7005622bc656402f805632b404a81610ade04645cc8d73005d046665181190012008c5aa8c45030e17c20b0cc850012008c5aa813b19560ef404a816116024aac3b58ca50c6600ac65691430129061e446888116ea30820b0c7ad001202540158cad0cbe05845cc8a1110b232920b0cca3005632b404a935902c6046409d8cab00462d540fb816116da32920b0c5ad02c1046608c8ca0816f0da476e4009812a00ac656865f1662035c004802316aa04ec65586310ff607dc43c873f016e4444192868b194218cc27d8ca5194612540c38415194d061e293824e816f00ac6568095016e477c65040b7805632b400482df26b2164c65385a70f46058c04a865f027632ac0118b5503ee02dc3448633194a328c0b0c527092a19440b040b7812a00ac656865f1662002443c84a3016e0b7c9ac8593194e169c3d181630402008c5aa813b195618c43fd880503ee1a0430d8ca30a4a229209dc095005640b208cc095030e00ae0c58009027600ac40d81188277025432e81888057206c950818b17320f4c004809500462d5431b818d00562c049568ca70f5206442d385db027632941e08377059e149c77281631842044c1dc8153061e0c4a0c8c095031a1a2a015c18b1732196c004802316aa0644653816b0f5201342dc802b194a253c6314191812a18dc8a5818d8a4602520c5c0950cc2062600e904a830f477c65641838f52207a011c0230012166404a4023994602549708cad0a46311431c818310561ea465591fd00462e620c1d14b194d05560aa818320821164821418388a61134824416d974209045ae41198f8e000418387a90f5a326a070c52713262664881859481b31fec24a909516f502c607080a480ef097c08c4051877e0144402935907b201dc0d38d5d12be036405887230951059e1dd808e80ef4d6403b894682cb005405641318f0a42ec860855d0261026604c816702ca05b47b141818d3e50fa0bfc637002905ee65b80c9905632e205ac0b501922d320bbc40d0dae20620b9d141129e2f842088bc482df46648c784b11f65028e0518eff1fea0a3c7f540a381463bec1488ef881470a74051416d82ce10fc7b941678132059422a843d1ec9059622c845702dd026604c914708b611148de4147828e2e6a0afc6010b9505760d08fe7020505160a2839708da12020aacf071e16112c78741518f8e00040a5c3330f5a061a0a4d185232212bc7da406d80da20e20a3c24116ad00c61208030824304845ce4145872e051422684351ec905167ae84412349050e03980c5018202cc0df80ca82830a84119413d81be00b2040c10101024b6a09dcb55194a0024653856d18c504d63018596825b18d44c88e0f0c16426a095c60320cd048e5cd8cb9188e32cc6578a3f190d001e00391f2824332246248bdd197606fc65e411b8d361a9a08ad23300ca03aa089c63713c1020604b809b03be079407d80f50101044605c80bc81c70a240718cd08217198421141058baa052207cc415005d03de1dc91d5056d03ce1b580ca81df01cc13880ca81db473c7e084af236d037603985f1005900d6226803501b900c632a816b05fd005600a803081d7005421340e1802a041206ec0150a1d033e00a9450819b005476840cb802a323a062c015198d030600a8ccc816700545d140af802a2c2a056c01519a5029600a8cb4812b0054654408f802a30aa03fc01517c501ee00a8b5e80e70054627406f891e01b4245403f8016004601f801080db17646b8405d80222d8201fc241007d00464158b62801700546168cd3015a017466785d5161a1734664865d001632ac4c88523196e00443138b61024e351c05f8219110a02bc660405d802a01b465b805d174a01cc66985230ade02b4005808f0bcd01b600a8cd300ba27fc5d2405d802a002c6558cd300da32dc0378cd725c201ec5b08b0d18a23304120805c80df005465b80ad19a602545b0806f161a176c660807f199101be03780ad0b4e05ac143888f24422a5a04ac01519a6148c2b7800b0c7202cc344406f8016508c655406d801632aca118cc100de2c340b58655015a01b44a1889502f23142037c0ad0b4e01ec6608cd7018a48844d3806e80db00542d38cd30b0e1e8c3d487ad19ae2d3c648400b802a0294669851f00162be45d2400b802a0294669800b199e01b48a18cd680170054052800b19a501b61e98cc10cb21ea404a89ab00d9029600a8cd30c722d840608ba5014a2c3412086331992032c43f8d471db9032e00a80c1174a334c31c8b61014a2c341208cc123d2) (q (ReplayFast.packedGroup 6 0x14c00d800316da3bac0198207280603ec03689470cc247b41ea80e3074208f49ca8201073a001c3e3801d012a023c345939728c2017408681550f3a0f7403880791efd006e001866100da47b41ce801b0206020404d86030172021a036c05301ea26fc001806d16da19848fc807501ae020c0018661003a002c03691f901e21f1c05080e3006e07bc7df406d937e03c407a80d70006198400e805300da03ac054800b010600dc0f78ef700fe02245f040a980da028606b80030cc2007402980330016020c05f80a88107308c65c8c47195e0b74659401ba72a040c009801a80ff3bdc7db8089028a2f7203ecd5d034e035203cc293038a45a202ed1931eaa07148c540338006148c3308033003a01ac02e406f89a6000a035c07f008f151c00192c926b201e48ef92e11ca6105416f8fe301061d9c09b806f00561bec3a7804700d601f41e28317069a4e5a03fc0790a8e000c330826900da039c30691f923be01d672982df00fe00aa036c0f9000500be0a48187005d014e4ff8002808f014c087403f872249b2000c0030a46000434580028003000c31a863302fe22bc000817b007b008c01d800a800300fc00188af0d0202cc319863502fe000401e806d220e103c266835b001e1d9c9228697155500f686290c7015a07143ae87611e3e433407d84e5007a32ba000c2cf0b1e1644000938506ba0d8404e80b120a2011c81183090f9e433a023c0eb03623c7c03a80a1008e4eec92440b180da10342b086db063100fe00188af253618d405980eb016205fc01f40c1973e09045ad40b3800617540c9837703ba07c2056c0ad016643240db90d6816707340e090c4816318e400140af86ee0b3c0a9839104b902b686990c70376438a054c82b185d029601b8cc08133174c0d44091a00e40540dd8ffc811f46cc8e181bd1ee101fe6b2840c80f73d9c0db8f6e80e7175490d405f931e0d72013c0bf004d016612f82e280ab500c08140518cb2072c2938175028a096c9cf40438776097c1b781290f1240c41694035854e05e48f7861e8063018c09980a911a900b61de83bb1689009e09380f6802b18c405d80fb021207ac0f8811f0b4e086407b8883101a44da001c0150016005403f804300f6351c0b880030c6200d4028802706ee01540478073016600b43f382a7079e037c02c8031017603ec02f4059811e029405893b880ab000c01a801500fe010c0b88051004e0ddc03d86311a8e023c03980b3005a0a9c1e780df00aa02ec07880ff01f63fe402c80a500bf042416881eb04de047c1608dd70431016639681ef23fe088c3c180c480ab005403f8043006a05c40288003004e0ddc0598073005a037c04782bf07ae00c405280b10e5a3e0c7da8e9501ea055c3b09371249a3caa018c377057e0f5c28d80310eba1d643a7815d0836045c1688063027e075c18b4031857e1f8493e8e0f0f6e0242013c01502e222bc03d945303ea146c05680bb011e01cc05980af005a03041e780310cda031439f802724f9014615f88af00f2151c729935905be04dc6f4834d027e00aa01ac01500fe010c0b8805106fe00d407581f5019e01e42a38e5326b20b7c4b2813f086200aa01ac37f002a01fc079804302e2146c02a9453006a356407790a6806b42e478e805900c642d401a90bf0ec202a41408e5e80b3150c41b92f880ab146c03c824d1ca6020c4b2813f0835014600a807f02e2016428d80510c1a068c03c824d1ca6020c9ac8137083602640f0813e80a3016400a807f01e605c40018051011e032c02a80b280b301fc079804302cd0156039814d100a00b406f8197118e224c9cf81790182058c33185d1125614b4074848703d9014600a807f008601ec6a380510c621fec077808f019601cc06280b30f06031c4c4899316f6203c0528727005a037c0cb88c7112600540b88003005a146c039808f054e0314262807f008601ec6a380dd10da05e40b1832b00be1d7402c809f0592175c0f68f330612015202cc1ab00b21fda02fc663104e258c4f18767073a1ed43848e1f0fee017c38981d0818f01cc047807f118204f40cb4051828601fa021c00315fa010c1b180cd018e041c06d81428087000c57e805100ca010a028c3bf002a05c4105814f115e002c0478073018a02cc01680c1015e1e0c31481f9079e0b1c06f816b0a4e08cc06c888d014a24bc907868e8087000c57e801502e2059404780cb014a01cc06282a70c5a1cb43c18b7b23fe264c05d88c111ae010c28b80eb00a21cfc059814302d2066c4f14167802a05946d4807b02ce05c4058808f0196029403982a70e5a47fc15b87cf116a065446088d708be02ca0fac07b011e0294109807283b320ac005400996b6008c5b081d90c52169c2938549125a24cc48689390a4e008c2d38b5903de19440a280090fae16020eec601075215f4224418b838206ec8d84085820207a43458084830306044324085810a0ddc0014085813e01fc0ee8363010a032c047807301de06ac15188b11182065c0c5801504f5002622e800883df13f400441d18b8200220e7c44d001107362258008839716ac00441c9888e00220e2c4410011070621f8008837b10ec00441bb887200220dbc435001106be22c800883571c3400440c38c5e030a0c8c3d10321009632c8024816b02d427741a5835a0faa0d1cde112c9) (ReplayFast.packedGroup 6 0x660038b81170a0a9c001852325c22ccc001865f000e2e0400492c90d122644005861d0c662e6c5cf872d004d005e04481d4802b149c76e8ce90b050036004800717022e2c021800a8013000c00486350a3223ec00180170032176c2ef80090036000c0048519003204d431a8689001a005c2ed85df255a169c003804f00161fec415802d006e2e9c5b18cd1185e332c1748c5303f218c4293878300a20a9c6498377002a13640708e02801b000c00486350a32006434480170bb6177c956804f00162aac415800d06e231c200dc51901a6034409640198006002428c8635003223ec587401995ca2bac0038ac90006002428c8635160a0a9c17087a922962c2200bc00324d2002600180091fc500366388cd1185e2d8c02c8cca8013000c291800301d6176c2ef80190012001c006802f01d6002400c801d000617540c7800d0bbe006c00185d50bb6177c00b898d0079007607580090032007400680030bb6177c019802b002e00f63b08af107ba00f48e08f6f037a46c2019c0030bb6177c003802f881e3bac07e401d8006007431c85df0baa263c01781e723ca2e4c04e402f8006177c2ea898f17260d7200ec0030bbe1754019800d800617542ed85df0b4e03d407d8085012e249c0ef81e506b6003492b8159009200bc12e839d003a0f5c020803f06be017a020d27703020d7201fc3dd0f3a02b401f80910452422a00ec01d026a18240538110807f1e741ee818b012208a4840402f800603ec07a83a305aa02f409a80b8803300240758019012e00bc0ef81e5015d00be04b810101f603d4001815f025600bc05e8139030900be1bb82cf01720e741ca8b1703ae3e6a00cc03b01d600241bb8003022a177c2ed85d52676148c01780190bb6177c1bb82cf0fbe010437a803f023501061bb82cf038e1c541c892a503b60d5a017c98f031200ac9b888ff00a90026075802f00760024001863703d217542ed85df06f21f7c1e081770a460062004c04101d600bc01d80030baa176c00480070016011c3968cb31736321c6588bdb037e311a023cc29184e307c5c08bb7037e304a004c0030baa176c2ef85a7008e012c5ae800916ad012e005802d001618c4025805b00ae014c5ef405b990e32c47e78783132a24ea02bc00b0c62015c0298c2680af002c318805319161eb40ca8c4a80a7149c01187830371012e3188c29196633143c180bf23fe0a9c6264047800617542ed85df0b4e0d8c0038b9f000e002c5d08b3316ee2e44016863103561eb43c187f70e2e203a020c003005e04541bc4033a49626fc02a402f800603ac0038033008203d407d8101013e025c0178637003a4b240cf860b2496176c1ad804700961d8402e404783ca026c1e0926503860632017c10100061a2c04f810101f603d4001800703ca176c92b835b008e0df40068053005e0482029d2a5062e4eec38a402f8ec2000c2ed85a7002e0f740ac8049033200bc0f783e301be403a024c00700c5011e00180f50202012404f85db06b603ec0f2925703be169c6ac80970136001c023805311f6015c13283dd0f3a0034090809102b2016c031cb9f17022e6c5c58ba10046149c061405b81be08a49de83e320ed015e301860103ca077c9e180bd27a202e2029c003000e040404f80fb0bb60d6c024804b8f8e048c09080e301da07bc8d981bb2385012600181e50bb6077c6ac8097013e040407a835f085e4cc400f869b27760b94006831707ba038c11a919f211e0c8c8be4047815a0d7c2179331003e1a6c0a882e50519010600380eb000600cc01d85df0bb6011c2918041003300640154047881e44940f940198006148c92589bf24124c2c00c800f02061d9c06a935f022a1932020c00301d600ec2ef8033281e000c075803b0bbe176c8838761106e148c02481eb025e010423f941b0096005c57880030a46011a025d10700ae044c01e880d0015010600180eb009207ac097875d0076177c2ed91070ec220dc29180410096014c02bd31b061a3e049dd405382264fcc5378aaa8097005c01e8af100ad0106002804100b6014c16d804b0c6e017600b881080b71b1c36691ae80830014a0480411eb1014e03482631136228c8fa932101163c5c79e8f6112a63d2a025c79d00ae3adc8438f6f23823ad48b7804b2361012600180eb0076177c2ed9107106e148c019800700b603944508103043a0454970844f0f3a1f1c0238057029600f404740478f3a11fc1ee803d807a469c0e28f5e807b073c03d403b9fc6000a019c0eb14c6000a003c00300a6001c94d803301d604148a4837901ea01ca019c0030cc200740358053001603240018007253606b408c837f0a464504330801d00d6014c0198207007601740238049005e1d8452d8aab007a06ac8c1404980c6012202ec0b502b60f7481e404982fa0c5c9f981d28077000c003929b035a04641bf85232282198400e80530f3a36e401d8047005e4cec1068098808f000c003929b06fe148c8a08033040e19840789395047a47b41cd92ff258d00ee0018661003a014c0038523228236e494d811906fe03ec024802e800f000c003810b00a600cc330801d008e002c02e85df01d6032401d812710561e0c2428c2e80bb01bc003c0030a46001a00dc4990055001e0298033040e000c330806d272a47b41ea801b00fa000c03693950932)))) (q (q (ReplayFast.packedGroup 5 0xa46258bdf19764e7406f866d11221cfc46287e1032e322a014c029169200745ac402982d619541dc80b70f321e8c43f82a923d20f1c513402782d60a846658b630976349200fc0110012000c97092cb00ca30bc5f38ccb0016010c638401b80320044004800502d6001c001801b003e2d246098c4b177a0ee41ba85ba803f4e744468881033a047400e8b5b184e2dd4658401d81be4e7444888c5079e15bc4ee87a3003e2d3c39f92ed008d006e0088009000a05ac32a81f900064b841508c53199632e466182e91a4a149c3138495112a00942fe800b0a6235ba00cc009000a05ac40d8011035a001c026813b1896005e01a8cba80230024002816b0006148c00885b900320f4c95f87a9111e2ce4415887d0bde002c0d0801b0bb2005c59d81731779006e00c882b033e002a00cc011000618cc0028009007617648a18018802f0dd400b40198b7205ac1508be71a4a0dd40448e90801b003460d4011800618cc29188fb00120014120856f035a16e40088b63185e2f9c57e837518e20e04010825f045e078c2ec80891e5900460028009048205ac0088015968a2d2401a8b58801b30f401a8c66800b001c00c8ba7001a2e7c002801183420762002c007000600140068b9f16ee00643198009007617640448b810ade06b40b080110016253c5c5838105b2097c0f18f2c801b001c00c8ba70ca61ff45c08b85054e00242d78527001a2e6c3138015166607dc1dc8127017e03dc0138218802b001c0068b9b0c4e00245c28019174e149c2d783d10ca62e743a2801520de41c43bd811f0f5215344d0881e802b001c00c81d9174d00360038b77002a00345994015800e00645d38b85173a1d140018009132218d429181350a4e16bc1e8865317020a9c3158127002a0fb42a5892d110e060a00ac4b30cf21c9c05d80f6800b001c5c28019174e0f4432987fd17020a9c5bb80030a46002400d8b9f0b5e149c00e8b9d0e8a00b459981f7077218ac093879910fe220c44388c111d224c440f82c3058a124c05584e1092e13b42a586ef0f5e09cc018800500520052016c01d000e006c5cf8b77001b4b2c032800c803b001c00e8b9c804f21fc44188e91262129c2a5401d800e2e6c00d8b9f00322e9c3fe8b81170a1d1400e81911bfa1d642108df70e5a002a00ec4950c4e2ccc9ea81f700c1006e0038b8500322e9c1e8865316ee2e0400485b90f52006c5cd8b9d0e8a207c4d288cd004e007459940278012001c5bb8375035a4b2c57e860500162e2c1c08130803b0dd40ec83b925b2293c5c5877b024a024a00dc009000e2ddc1ba8019174e2e04415800b129e06845c580771665) (q (ReplayFast.packedGroup 4 0x3d2c8c081b5037a41cc00bc591230d00560e790b4802700240d6800301f6004c0224001870200048a5400d800a00240d6811917c222bc5f38003000a2f8432e8523001206b4003800d00234bac553400d976e2ef40038b7700722f72002c003002a004400c8005177a003461e806500ce00940ec400d977a00446258c13002a0024021802120e2002a002c0190006005431c8011001200140b5865503f2148c00b85af0a4e007400d92cb01a20194005800d0c5207ec15684931c71006e004800502d6005400180190022005c29392e10caa006c6128bdd003e008400680a5004b000c94080fb0a4641bc227924f1dc208447f981891e55008600180150c720044004800502d615bc0d6800705b6097c1b78021067a4b941c0905c803f2f7461280190006005431c8009000a05ac8388d1d0016010c006401d823e04a468e800c80371ff40fc803502f234cc6114017802e309a00cc0050006005497082a1002200240b5865503f2148c174801f185e314c6658cc3028232e42d785271122223c44a89d508de2314910800b25da160c29884e51b090056004800500320904008816b0006148c0d6800701822d242938d13002a2d8c96491df001600940a340198022001400480070006006400d801f004e30bc6138c13003a3092013c0270cbe) (ReplayFast.packedGroup 3 0x452a000c00900020dd40064001800600240d6800f06fe174c000400f800617342e980090022441c1ad933b0ac2103c20686d71dd6003c34d86db002605bc00a8f4b0366072400b4015835e3bd42588f50802700249b8813f17f22f2409487872079004600185d30022004c85c90b5039a06dc85e8875216d004e00880030ba63c7400a90b88023000c2e685d30cba002400380112302006400d80230026030200dc009000e0072008c009000e004400d801d8026051a00dc009035a001c0f780131a250046004801b003a00240d680070022000a00ec0891e8e07342568f4f0ec23d4200dc009000e000c97581468033))) (q (ReplayFast.packedGroup 2 0x32f401c914319a100360008005001a003c005921701f603fc965924f20e214c40038ba120de3cec65e8ff30ec200ac5f08c4d270a037c051400f8006003431c803b0002001400481ad0bce147c41586890cbe3342006c00700120014000816d174230a46628b5d011a1e62000c03b0006148c00180010c6a) (q (ReplayFast.packedGroup 1 0x6b40038be1001e002c4a781a105b231ac0d2838102da4852007c001000a000c00792e105f5003e0028001185231340038ba100060034319800902da) (ReplayFast.packedGroup 0 0x280011852000c00686330012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38078 : (runProg 6 (evenMask 217) (s38078,get4 s38078 0) p38078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6283 := (m.poolC false [10, 57] [60] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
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
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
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
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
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
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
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
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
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
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h32 h60 h64 h72 h80 h88 h103 h120 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s38078 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 (R u29 Z3125 29) 45),Z7138,(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4222 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1750,(R Z5389 u84 84),Z1750,Z1750⟩,⟨(R u109 Z2314 109),(R Z6336 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3452,Z7367,(R u65 Z130 65)⟩,⟨Z982,Z4583,Z982,Z982⟩,⟨Z1861,Z5645,Z1861,Z1861⟩,⟨Z2472,Z6560,Z2472,Z2472⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3644,Z7490,(R u88 (R u72 Z398 72) 88)⟩,⟨Z1345,(R (R Z5002 u32 32) u96 96),Z1345,Z1345⟩,⟨Z2035,Z5845,Z2035,Z2035⟩,⟨(R u113 Z2615 113),Z6743,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z538,Z3830,Z7689,Z538⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z5211 u32 32) u86 86) u96 96),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨Z2210,Z6136,Z2210,Z2210⟩,⟨Z2952,Z6887,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3258 u128 128),(R Z7191 u80 80),(R u65 Z28 65)⟩,⟨(R Z720 u80 80),(R (R (R Z4326 u32 32) u86 86) u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1789,(R (R (R Z5454 u32 32) u86 86) u96 96),Z1789,Z1789⟩,⟨(R u45 Z2331 45),Z6382,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3493,(R Z7407 u80 80),(R Z191 u84 84)⟩,⟨Z1013,(R Z4627 u103 103),Z1013,Z1013⟩,⟨(R Z1920 u103 103),(R (R Z5708 u32 32) u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2509 113),Z6596,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z466,Z3684,Z7520,Z466⟩,⟨Z1365,(R Z5029 u103 103),Z1365,Z1365⟩,⟨(R u120 (R u72 Z2075 72) 120),Z5986,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R u113 Z2719 113),(R Z6785 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z559,Z3880,Z7733,Z559⟩,⟨(R u93 Z1492 93),(R (R Z5262 u32 32) u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2239,Z6202,Z2239,Z2239⟩,⟨(R Z2998 u124 124),Z6952,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3333,Z7249,(R u1 Z45 1)⟩,⟨Z778,Z4479,Z778,Z778⟩,⟨Z1825,(R (R (R Z5521 u32 32) u87 87) u96 96),Z1825,Z1825⟩,⟨(R u109 Z2363 109),Z6440,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3536,(R Z7441 u80 80),(R Z269 u8 8)⟩,⟨(R Z1169 u24 24),(R (R Z4910 u32 32) u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1957,(R (R (R Z5730 u32 32) u96 96) u103 103),Z1957,Z1957⟩,⟨(R u49 Z2526 49),Z6632,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z495,Z3722,Z7542,Z495⟩,⟨Z1390,(R Z5086 u84 84),Z1390,Z1390⟩,⟨Z2152,Z6024,Z2152,Z2152⟩,⟨Z2803,Z6812,Z2803,Z2803⟩⟩,⟨⟨Z577,Z4087,Z7773,Z577⟩,⟨(R u93 Z1533 93),(R (R (R Z5332 u84 84) u87 87) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u60 Z2256 60),Z6256,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3045,Z7025,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3380,Z7311,(R u1 Z92 1)⟩,⟨Z906,(R (R Z4531 u32 32) u96 96),Z906,Z906⟩,⟨Z1845,(R (R Z5587 u32 32) u96 96),Z1845,Z1845⟩,⟨(R u109 Z2412 109),Z6520,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z321 u8 8),Z3579,(R Z7461 u80 80),(R Z321 u8 8)⟩,⟨Z1315,(R Z4943 u84 84),Z1315,Z1315⟩,⟨Z1981,(R Z5762 u103 103),Z1981,Z1981⟩,⟨Z2575,Z6678,Z2575,Z2575⟩⟩,⟨⟨Z511,Z3767,Z7582,Z511⟩,⟨Z1412,(R (R Z5146 u32 32) u96 96),Z1412,Z1412⟩,⟨Z2182,Z6078,Z2182,Z2182⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6848,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z601,Z4156,Z7846,Z601⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5367 u32 32) u84 84) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2289 u124 124),(R Z6310 u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u60 Z3062 60),Z7084,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 (R u93 Z3151 93) 109),Z7145,(R u1 Z12 1)⟩,⟨Z682,Z4235,Z682,Z682⟩,⟨Z1756,(R Z5401 u84 84),Z1756,Z1756⟩,⟨(R u109 Z2318 109),(R Z6342 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z161,Z3458,Z7377,Z161⟩,⟨(R Z986 u84 84),Z4595,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1866,(R (R (R Z5655 u32 32) u96 96) u103 103),Z1866,Z1866⟩,⟨(R (R Z2485 u80 80) u128 128),Z6571,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),Z3651,Z7494,(R u1 Z414 1)⟩,⟨Z1349,(R (R Z5006 u32 32) u96 96),Z1349,Z1349⟩,⟨(R (R Z2053 u8 8) u56 56),Z5935,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2628,Z6755,Z2628,Z2628⟩⟩,⟨⟨Z543,Z3858,Z7699,Z543⟩,⟨(R u29 Z1477 29),Z5235,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2215,Z6146,Z2215,Z2215⟩,⟨Z2965,Z6911,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3263,(R Z7200 u80 80),(R u65 Z32 65)⟩,⟨Z729,(R Z4351 u86 86),Z729,Z729⟩,⟨(R Z1812 u103 103),(R (R (R Z5458 u32 32) u86 86) u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u45 Z2335 45),Z6412,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3501,(R Z7413 u80 80),(R u1 Z206 1)⟩,⟨(R u29 Z1056 29),(R Z4647 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1931,(R (R Z5712 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u113 Z2513 113),Z6606,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z475,Z3691,Z7525,Z475⟩,⟨Z1374,Z5037,Z1374,Z1374⟩,⟨(R u45 Z2089 45),Z5996,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2744,(R Z6791 u80 80),Z2744,Z2744⟩⟩,⟨⟨Z563,Z3884,Z7739,Z563⟩,⟨(R u93 Z1496 93),(R Z5269 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2243,Z6210,Z2243,Z2243⟩,⟨(R u60 Z3005 60),Z6956,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3341,Z7266,(R u65 Z65 65)⟩,⟨(R (R Z798 u8 8) u32 32),Z4507,(R (R Z798 u8 8) u32 32),(R (R Z798 u8 8) u32 32)⟩,⟨Z1829,(R (R (R (R Z5534 u32 32) u87 87) u96 96) u103 103),Z1829,Z1829⟩,⟨(R u45 Z2383 45),Z6500,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u72 Z277 72),Z3543,(R Z7447 u80 80),(R u72 Z277 72)⟩,⟨Z1254,(R (R Z4926 u32 32) u96 96),Z1254,Z1254⟩,⟨Z1963,(R (R Z5736 u32 32) u96 96),Z1963,Z1963⟩,⟨(R u49 Z2530 49),Z6644,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z499,Z3733,Z7548,Z499⟩,⟨Z1394,(R (R (R Z5104 u32 32) u87 87) u96 96),Z1394,Z1394⟩,⟨Z2157,(R Z6044 u80 80),Z2157,Z2157⟩,⟨(R Z2809 u56 56),Z6830,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z581,Z4099,Z7797,Z581⟩,⟨(R u29 Z1564 29),(R Z5343 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u60 Z2262 60),Z6267,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z3049 u124 124),(R Z7053 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3386,Z7315,(R u1 Z102 1)⟩,⟨(R (R Z932 u84 84) u86 86),(R (R Z4536 u32 32) u96 96),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1849,(R (R Z5601 u32 32) u96 96),Z1849,Z1849⟩,⟨(R Z2433 u103 103),Z6535,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R u72 Z328 72),Z3594,(R Z7466 u80 80),(R u72 Z328 72)⟩,⟨Z1323,(R Z4964 u86 86),Z1323,Z1323⟩,⟨Z1986,Z5769,Z1986,Z1986⟩,⟨(R u49 Z2587 49),Z6683,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z518,Z3794,Z7603,Z518⟩,⟨Z1421,Z5152,Z1421,Z1421⟩,⟨Z2186,Z6088,Z2186,Z2186⟩,⟨Z2893,Z6856,Z2893,Z2893⟩⟩,⟨⟨Z611,Z4167,Z611,Z611⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5373 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2293 u124 124),(R Z6314 u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u60 Z3066 60),Z7088,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3205 u128 128),Z7152,(R u65 Z20 65)⟩,⟨Z689,(R (R (R Z4272 u32 32) u84 84) u96 96),Z689,Z689⟩,⟨Z1761,(R Z5411 u84 84),Z1761,Z1761⟩,⟨(R u109 Z2322 109),Z6358,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z165,Z3464,(R Z7398 u80 80),Z165⟩,⟨Z993,Z4602,Z993,Z993⟩,⟨Z1870,(R (R Z5661 u32 32) u96 96),Z1870,Z1870⟩,⟨(R u49 Z2493 49),Z6578,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z429,Z3672,Z7512,Z429⟩,⟨Z1354,(R Z5013 u103 103),Z1354,Z1354⟩,⟨Z2067,Z5960,Z2067,Z2067⟩,⟨(R u120 Z2660 120),Z6766,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z547,Z3868,Z7707,Z547⟩,⟨(R u93 Z1484 93),(R (R Z5247 u32 32) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2224,Z6154,Z2224,Z2224⟩,⟨Z2989,(R Z6938 u80 80),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 (R u60 Z3276 60) 64),Z7206,(R u1 Z37 1)⟩,⟨Z748,(R (R Z4390 u87 87) u103 103),Z748,Z748⟩,⟨(R Z1817 u103 103),(R Z5468 u86 86),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 Z2339 45),Z6420,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3508,(R Z7419 u80 80),(R u65 Z226 65)⟩,⟨Z1114,Z4667,Z1114,Z1114⟩,⟨Z1940,(R (R Z5718 u32 32) u96 96),Z1940,Z1940⟩,⟨(R u113 Z2517 113),Z6614,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z480,Z3710,Z7533,Z480⟩,⟨Z1381,(R Z5057 u84 84),Z1381,Z1381⟩,⟨(R u109 Z2116 109),Z6004,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2757 u56 56),Z6799,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z567,(R Z4058 u84 84),Z7745,Z567⟩,⟨Z1500,Z5292,Z1500,Z1500⟩,⟨Z2247,Z6220,Z2247,Z2247⟩,⟨Z3015,Z6984,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3357,(R Z7297 u80 80),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4518 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,(R (R (R Z5540 u32 32) u87 87) u96 96),Z1833,Z1833⟩,⟨(R u45 Z2393 45),Z6504,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u72 Z288 72),Z3568,(R Z7451 u80 80),(R u72 Z288 72)⟩,⟨(R u93 Z1286 93),Z4931,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1969,(R (R Z5742 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u113 Z2551 113),Z6654,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z503,Z3739,Z7554,Z503⟩,⟨Z1402,Z5122,Z1402,Z1402⟩,⟨Z2161,Z6060,Z2161,Z2161⟩,⟨(R u120 Z2818 120),Z6834,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z585,Z4123,Z7808,Z585⟩,⟨(R u29 Z1568 29),(R Z5353 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2272,Z6283,Z2272,Z2272⟩,⟨(R u60 Z3054 60),(R Z7073 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3413,Z7323,(R u65 Z116 65)⟩,⟨Z941,(R (R Z4550 u32 32) u96 96),Z941,Z941⟩,⟨Z1853,(R (R Z5607 u32 32) u96 96),Z1853,Z1853⟩,⟨(R u64 Z2447 64),Z6542,(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3620,(R Z7474 u80 80),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1330,(R (R Z4971 u87 87) u103 103),Z1330,Z1330⟩,⟨Z1998,(R Z5794 u103 103),Z1998,Z1998⟩,⟨(R u49 Z2591 49),Z6704,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z525,Z3810,Z7610,Z525⟩,⟨(R u60 Z1428 60),Z5160,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2191,Z6113,Z2191,Z2191⟩,⟨(R u113 Z2927 113),Z6861,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4187,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1729,(R Z5377 u84 84),Z1729,Z1729⟩,⟨(R u45 Z2299 45),(R Z6323 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7092,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3209,Z7165,(R u65 Z24 65)⟩,⟨Z696,(R Z4280 u84 84),Z696,Z696⟩,⟨Z1770,(R (R Z5426 u86 86) u87 87),Z1770,Z1770⟩,⟨(R u109 Z2326 109),Z6367,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u72 Z174 72),Z3472,(R Z7403 u80 80),(R u72 Z174 72)⟩,⟨Z1003,Z4619,Z1003,Z1003⟩,⟨(R u45 Z1886 45),Z5666,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2505 49),Z6586,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3679,Z7516,(R u65 Z446 65)⟩,⟨Z1358,(R Z5021 u103 103),Z1358,Z1358⟩,⟨(R u72 Z2071 72),(R Z5970 u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u49 Z2682 49),(R Z6779 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z555,Z3876,Z7718,Z555⟩,⟨(R u93 Z1488 93),(R (R Z5258 u32 32) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2235,Z6184,Z2235,Z2235⟩,⟨(R Z2993 u124 124),Z6948,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3320,Z7240,(R u1 Z41 1)⟩,⟨(R Z772 u80 80),Z4431,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1821,(R Z5494 u86 86),Z1821,Z1821⟩,⟨(R u109 Z2359 109),Z6430,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z244,Z3530,(R Z7436 u80 80),Z244⟩,⟨Z1120,Z4692,Z1120,Z1120⟩,⟨Z1948,(R (R Z5724 u32 32) u96 96),Z1948,Z1948⟩,⟨Z2522,Z6620,Z2522,Z2522⟩⟩,⟨⟨Z488,Z3716,Z7537,Z488⟩,⟨Z1385,(R (R Z5074 u84 84) u87 87),Z1385,Z1385⟩,⟨Z2145,Z6012,Z2145,Z2145⟩,⟨(R u120 Z2772 120),Z6807,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z572,(R (R Z4078 u32 32) u96 96),Z7761,Z572⟩,⟨(R u29 Z1508 29),(R (R Z5317 u84 84) u86 86),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u60 Z2252 60),Z6250,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3041,Z7010,Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z88,Z3372,(R Z7305 u80 80),Z88⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4523 u32 32) u96 96) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1837,(R (R Z5560 u87 87) u103 103),Z1837,Z1837⟩,⟨(R u45 Z2397 45),Z6512,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z314,Z3574,(R Z7456 u80 80),Z314⟩,⟨Z1304,(R Z4939 u84 84),Z1304,Z1304⟩,⟨Z1974,(R Z5753 u103 103),Z1974,Z1974⟩,⟨(R u113 Z2555 113),Z6664,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z507,Z3759,Z7559,Z507⟩,⟨Z1408,(R (R (R Z5140 u32 32) u96 96) u103 103),Z1408,Z1408⟩,⟨Z2176,Z6070,Z2176,Z2176⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6840,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z594,(R (R Z4147 u32 32) u96 96),Z7833,Z594⟩,⟨(R u93 Z1595 93),(R (R (R Z5363 u32 32) u84 84) u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2279,(R Z6300 u80 80),Z2279,Z2279⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7077 u80 80),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3427,Z7350,(R u65 Z126 65)⟩,⟨Z957,Z4556,Z957,Z957⟩,⟨Z1857,Z5618,Z1857,Z1857⟩,⟨Z2453,Z6550,Z2453,Z2453⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3637,(R Z7479 u80 80),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1335,Z4985,Z1335,Z1335⟩,⟨Z2003,Z5802,Z2003,Z2003⟩,⟨(R u113 Z2605 113),Z6734,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z533,Z3820,Z7623,Z533⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z5198 u84 84),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2204,Z6130,Z2204,Z2204⟩,⟨Z2942,Z6874,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4211 u32 32) u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1735,(R Z5383 u84 84),Z1735,Z1735⟩,⟨(R u45 Z2306 45),(R Z6330 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3105,Z7120,Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 (R u93 Z3141 93) 109),Z7139,(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4223 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1751,(R (R Z5391 u84 84) u103 103),Z1751,Z1751⟩,⟨(R u109 Z2315 109),(R Z6338 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z139,Z3454,Z7370,Z139⟩,⟨(R (R Z983 u84 84) u87 87),Z4587,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1862,Z5646,Z1862,Z1862⟩,⟨(R Z2482 u128 128),Z6562,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3645,Z7491,(R (R u72 Z401 72) u80 80)⟩,⟨Z1346,(R (R Z5003 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2041,Z5852,Z2041,Z2041⟩,⟨(R u113 Z2616 113),(R Z6749 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z539,Z3835,Z7691,Z539⟩,⟨(R u29 Z1472 29),(R Z5217 u86 86),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2211,Z6138,Z2211,Z2211⟩,⟨(R u60 Z2958 60),Z6890,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3259 u128 128),(R Z7192 u80 80),(R u65 Z29 65)⟩,⟨(R Z721 u80 80),(R (R (R Z4327 u32 32) u86 86) u96 96),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1791,(R (R (R Z5455 u32 32) u86 86) u96 96),Z1791,Z1791⟩,⟨(R u45 Z2332 45),Z6406,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z194,Z3495,(R Z7408 u80 80),Z194⟩,⟨(R Z1014 u24 24),(R Z4631 u103 103),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1924,(R (R (R Z5709 u32 32) u96 96) u103 103),Z1924,Z1924⟩,⟨(R u113 Z2510 113),Z6602,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z469,Z3688,Z7522,Z469⟩,⟨Z1368,(R Z5030 u103 103),Z1368,Z1368⟩,⟨(R u120 (R u72 Z2076 72) 120),Z5988,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u113 Z2720 113),(R Z6786 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z560,Z3881,Z7734,Z560⟩,⟨(R u93 Z1493 93),(R (R Z5263 u32 32) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2240,Z6203,Z2240,Z2240⟩,⟨Z2999,Z6953,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3335,Z7251,(R u65 Z62 65)⟩,⟨Z781,(R Z4483 u103 103),Z781,Z781⟩,⟨Z1826,(R (R Z5524 u87 87) u103 103),Z1826,Z1826⟩,⟨(R u109 Z2364 109),Z6494,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3538,(R Z7442 u80 80),(R Z270 u8 8)⟩,⟨(R Z1170 u24 24),Z4911,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1960,(R (R (R Z5731 u32 32) u96 96) u103 103),Z1960,Z1960⟩,⟨(R u49 Z2527 49),Z6634,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z496,Z3724,Z7543,Z496⟩,⟨Z1391,(R Z5087 u84 84),Z1391,Z1391⟩,⟨Z2154,Z6032,Z2154,Z2154⟩,⟨Z2806,Z6813,Z2806,Z2806⟩⟩,⟨⟨Z578,Z4088,Z7774,Z578⟩,⟨(R u93 Z1536 93),(R (R Z5335 u84 84) u87 87),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u60 Z2258 60),Z6263,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R Z3046 u124 124),Z7027,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3382,Z7312,(R u1 Z99 1)⟩,⟨Z907,(R (R Z4532 u32 32) u96 96),Z907,Z907⟩,⟨Z1846,(R (R Z5598 u32 32) u96 96),Z1846,Z1846⟩,⟨(R u109 Z2420 109),Z6524,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z322 u8 8),Z3589,(R Z7462 u80 80),(R Z322 u8 8)⟩,⟨Z1318,(R Z4946 u84 84),Z1318,Z1318⟩,⟨Z1982,(R Z5763 u103 103),Z1982,Z1982⟩,⟨(R u49 Z2576 49),Z6680,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z512,Z3773,Z7583,Z512⟩,⟨Z1413,(R (R Z5147 u32 32) u96 96),Z1413,Z1413⟩,⟨Z2183,Z6080,Z2183,Z2183⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6849,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z605,(R Z4158 u103 103),Z605,Z605⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5368 u32 32) u84 84) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2290,(R Z6311 u80 80),Z2290,Z2290⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7085,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3158,Z7146,(R u1 Z15 1)⟩,⟨Z685,Z4247,Z685,Z685⟩,⟨Z1757,(R Z5403 u84 84),Z1757,Z1757⟩,⟨(R u109 Z2319 109),(R Z6343 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z162 u8 8),Z3460,Z7385,(R Z162 u8 8)⟩,⟨(R Z988 u87 87),Z4596,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1867,(R (R Z5656 u32 32) u96 96),Z1867,Z1867⟩,⟨(R (R Z2486 u80 80) u128 128),Z6572,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z415 1),Z3654,Z7495,(R u1 Z415 1)⟩,⟨Z1351,(R (R Z5007 u32 32) u96 96),Z1351,Z1351⟩,⟨(R (R Z2054 u8 8) u56 56),Z5942,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u60 Z2637 60),Z6756,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z544,Z3860,Z7703,Z544⟩,⟨(R u29 Z1478 29),(R (R Z5236 u32 32) u96 96),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2217,Z6148,Z2217,Z2217⟩,⟨Z2978,Z6918,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (R u60 Z3265 60) 64),Z7202,(R u65 Z34 65)⟩,⟨Z730,(R (R (R Z4378 u32 32) u87 87) u96 96),Z730,Z730⟩,⟨(R Z1813 u103 103),(R (R (R Z5459 u32 32) u86 86) u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u45 Z2336 45),Z6414,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3503,(R Z7415 u80 80),(R u1 Z207 1)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z4648 u103 103),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1935,(R (R Z5715 u32 32) u96 96),Z1935,Z1935⟩,⟨(R u113 Z2514 113),Z6608,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z476,Z3696,Z7529,Z476⟩,⟨Z1376,Z5042,Z1376,Z1376⟩,⟨(R u45 Z2090 45),Z5998,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2753,Z6793,Z2753,Z2753⟩⟩,⟨⟨Z564,Z3885,Z7741,Z564⟩,⟨(R u93 Z1497 93),(R Z5277 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2244,Z6212,Z2244,Z2244⟩,⟨(R u60 Z3006 60),Z6957,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3351,Z7285,(R u65 Z66 65)⟩,⟨(R Z799 u8 8),Z4512,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1830,(R (R (R Z5535 u32 32) u87 87) u96 96),Z1830,Z1830⟩,⟨(R u45 Z2384 45),Z6501,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z282,Z3563,(R Z7448 u80 80),Z282⟩,⟨(R u29 Z1255 29),Z4927,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1966,(R (R Z5737 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u49 Z2531 49),Z6645,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z500,Z3735,Z7550,Z500⟩,⟨Z1395,(R (R Z5107 u87 87) u103 103),Z1395,Z1395⟩,⟨Z2158,Z6046,Z2158,Z2158⟩,⟨(R Z2810 u56 56),Z6831,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z582,Z4100,Z7800,Z582⟩,⟨(R u29 Z1565 29),(R Z5345 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2264,Z6272,Z2264,Z2264⟩,⟨(R Z3050 u124 124),Z7054,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3390,Z7316,(R u1 Z103 1)⟩,⟨(R Z933 u84 84),(R (R Z4546 u32 32) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1850,(R (R Z5602 u32 32) u96 96),Z1850,Z1850⟩,⟨Z2435,Z6536,Z2435,Z2435⟩⟩,⟨⟨(R u72 Z331 72),Z3595,(R Z7468 u80 80),(R u72 Z331 72)⟩,⟨Z1327,(R (R (R Z4968 u32 32) u87 87) u96 96),Z1327,Z1327⟩,⟨Z1987,Z5772,Z1987,Z1987⟩,⟨(R u49 Z2588 49),Z6684,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z519,Z3795,Z7606,Z519⟩,⟨(R u60 Z1422 60),Z5156,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2187,Z6092,Z2187,Z2187⟩,⟨(R u49 Z2895 49),Z6857,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z612 u80 80),Z4168,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5374 u84 84) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2294 u124 124),(R Z6316 u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u60 Z3067 60),Z7089,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3206 u128 128),Z7158,(R u65 Z21 65)⟩,⟨Z693,(R Z4274 u84 84),Z693,Z693⟩,⟨Z1762,(R (R (R (R Z5420 u32 32) u86 86) u87 87) u96 96),Z1762,Z1762⟩,⟨(R u109 Z2323 109),Z6362,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z166 u8 8),Z3465,(R Z7400 u80 80),(R Z166 u8 8)⟩,⟨Z997,Z4603,Z997,Z997⟩,⟨Z1871,(R (R Z5662 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u49 Z2494 49),Z6580,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3674,Z7513,(R u65 Z434 65)⟩,⟨Z1355,Z5014,Z1355,Z1355⟩,⟨(R u120 Z2068 120),Z5962,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2666 120),Z6768,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z548,Z3873,Z7710,Z548⟩,⟨(R u93 Z1485 93),Z5248,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2225,Z6156,Z2225,Z2225⟩,⟨Z2990,(R Z6941 u80 80),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,Z7207,(R u1 Z38 1)⟩,⟨Z750,(R (R Z4426 u32 32) u96 96),Z750,Z750⟩,⟨Z1818,(R Z5476 u86 86),Z1818,Z1818⟩,⟨(R u109 Z2356 109),Z6424,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3512,(R Z7421 u80 80),(R u65 Z227 65)⟩,⟨(R Z1116 u24 24),Z4668,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1943,(R (R Z5719 u32 32) u96 96),Z1943,Z1943⟩,⟨(R u113 Z2518 113),Z6616,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z481,Z3712,Z7534,Z481⟩,⟨Z1382,(R (R Z5062 u32 32) u96 96),Z1382,Z1382⟩,⟨(R u109 Z2122 109),Z6006,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2762 120),Z6800,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z568,Z4071,Z7746,Z568⟩,⟨(R u29 Z1505 29),Z5298,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2248 60),Z6224,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3018,Z6986,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3359,(R Z7298 u80 80),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4519 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1834,(R (R (R Z5541 u32 32) u87 87) u96 96),Z1834,Z1834⟩,⟨(R u45 Z2394 45),Z6506,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z291,Z3569,(R Z7453 u80 80),Z291⟩,⟨(R u93 Z1287 93),Z4932,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1971,(R (R Z5745 u32 32) u96 96),Z1971,Z1971⟩,⟨(R u113 Z2552 113),Z6656,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z504,Z3741,Z7555,Z504⟩,⟨Z1403,(R (R Z5127 u32 32) u96 96),Z1403,Z1403⟩,⟨Z2162,Z6062,Z2162,Z2162⟩,⟨(R (R Z2839 u87 87) u103 103),Z6836,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨Z588,Z4124,Z7809,Z588⟩,⟨(R u29 Z1569 29),(R Z5354 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2273,Z6288,Z2273,Z2273⟩,⟨(R u60 Z3055 60),(R Z7074 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3417,Z7345,(R u65 Z117 65)⟩,⟨Z942,(R (R Z4551 u32 32) u96 96),Z942,Z942⟩,⟨Z1854,Z5608,Z1854,Z1854⟩,⟨(R u64 Z2449 64),Z6544,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R u72 Z383 72),Z3632,(R Z7475 u80 80),(R u72 Z383 72)⟩,⟨Z1331,(R Z4977 u87 87),Z1331,Z1331⟩,⟨Z1999,(R Z5795 u103 103),Z1999,Z1999⟩,⟨(R u113 Z2602 113),Z6717,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z528,Z3811,Z7612,Z528⟩,⟨(R u60 Z1429 60),Z5173,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2197,Z6115,Z2197,Z2197⟩,⟨(R u113 Z2928 113),Z6863,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4190 u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1730,(R Z5380 u84 84),Z1730,Z1730⟩,⟨(R u45 Z2301 45),(R Z6326 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7093,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3211,Z7174,(R u65 Z25 65)⟩,⟨Z714,(R Z4288 u84 84),Z714,Z714⟩,⟨Z1786,(R (R (R Z5432 u32 32) u86 86) u96 96),Z1786,Z1786⟩,⟨(R u109 Z2328 109),Z6370,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3488,(R Z7404 u80 80),(R u72 Z178 72)⟩,⟨Z1004,Z4620,Z1004,Z1004⟩,⟨(R u109 Z1905 109),Z5671,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2506 113),Z6588,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3680,Z7517,(R u65 Z447 65)⟩,⟨Z1359,Z5022,Z1359,Z1359⟩,⟨(R u120 (R u72 Z2072 72) 120),Z5974,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u113 Z2708 113),(R Z6780 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z556,Z3877,Z7720,Z556⟩,⟨(R u93 Z1489 93),(R (R Z5259 u32 32) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2236,Z6192,Z2236,Z2236⟩,⟨(R Z2994 u124 124),Z6949,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3323,Z7241,(R u1 Z42 1)⟩,⟨(R Z773 u80 80),Z4451,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1822,(R Z5502 u86 86),Z1822,Z1822⟩,⟨(R u109 Z2360 109),Z6432,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z247,Z3531,(R Z7437 u80 80),Z247⟩,⟨Z1160,Z4703,Z1160,Z1160⟩,⟨Z1949,(R (R (R Z5725 u32 32) u96 96) u103 103),Z1949,Z1949⟩,⟨(R u49 Z2523 49),Z6623,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z489,Z3718,Z7539,Z489⟩,⟨Z1386,(R (R (R Z5077 u32 32) u84 84) u96 96),Z1386,Z1386⟩,⟨Z2146,Z6016,Z2146,Z2146⟩,⟨(R u120 Z2774 120),Z6809,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z573,(R (R Z4079 u32 32) u96 96),Z7769,Z573⟩,⟨(R u29 Z1509 29),(R (R Z5322 u84 84) u86 86),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2253,Z6251,Z2253,Z2253⟩,⟨Z3042,Z7012,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3373,Z7307,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4524 u32 32) u96 96) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1838,(R (R Z5561 u87 87) u103 103),Z1838,Z1838⟩,⟨(R u45 Z2398 45),Z6514,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z315,Z3575,(R Z7457 u80 80),Z315⟩,⟨Z1307,(R Z4940 u84 84),Z1307,Z1307⟩,⟨Z1975,Z5756,Z1975,Z1975⟩,⟨(R u113 Z2556 113),Z6668,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z508,Z3761,Z7561,Z508⟩,⟨Z1409,(R (R Z5141 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2177,Z6072,Z2177,Z2177⟩,⟨(R u120 Z2872 120),Z6841,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z595,(R (R Z4148 u32 32) u96 96),Z7834,Z595⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R (R Z5364 u32 32) u84 84) u96 96),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2281,(R Z6306 u80 80),Z2281,Z2281⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7078 u80 80),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3432,Z7362,(R u65 Z127 65)⟩,⟨Z959,(R Z4557 u103 103),Z959,Z959⟩,⟨Z1858,Z5620,Z1858,Z1858⟩,⟨(R u64 Z2454 64),Z6552,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3639,(R Z7481 u80 80),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1342,(R (R Z4991 u32 32) u96 96),Z1342,Z1342⟩,⟨Z2030,Z5810,Z2030,Z2030⟩,⟨(R u113 Z2612 113),Z6735,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z534,Z3823,Z7625,Z534⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5199 u84 84),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2205,Z6131,Z2205,Z2205⟩,⟨Z2946,Z6875,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4212 u32 32) u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1736,(R Z5384 u84 84),Z1736,Z1736⟩,⟨(R u45 Z2307 45),(R Z6332 u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7122,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 (R u93 Z3147 93) 109),Z7140,(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4227,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1753,(R (R Z5392 u84 84) u103 103),Z1753,Z1753⟩,⟨(R u109 Z2316 109),(R Z6340 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z141,Z3455,Z7371,Z141⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4590 u103 103),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1864,(R (R Z5653 u32 32) u96 96),Z1864,Z1864⟩,⟨(R Z2483 u80 80),Z6564,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z406,Z3647,Z7492,Z406⟩,⟨Z1347,(R (R (R Z5004 u32 32) u96 96) u103 103),Z1347,Z1347⟩,⟨(R Z2051 u56 56),Z5855,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u113 Z2617 113),Z6753,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z541,Z3840,Z7692,Z541⟩,⟨(R u29 Z1473 29),(R (R (R Z5224 u32 32) u87 87) u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2212,Z6139,Z2212,Z2212⟩,⟨(R u60 Z2959 60),Z6893,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3260 u128 128),(R Z7195 u80 80),(R u65 Z30 65)⟩,⟨Z722,(R (R (R Z4328 u32 32) u86 86) u96 96),Z722,Z722⟩,⟨Z1800,(R (R (R (R Z5456 u32 32) u86 86) u96 96) u103 103),Z1800,Z1800⟩,⟨(R u45 Z2333 45),Z6408,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3498,(R Z7409 u80 80),(R u1 Z195 1)⟩,⟨Z1042,(R Z4643 u103 103),Z1042,Z1042⟩,⟨Z1925,(R (R Z5710 u32 32) u96 96),Z1925,Z1925⟩,⟨(R u113 Z2511 113),Z6603,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z471,Z3689,Z7523,Z471⟩,⟨Z1369,(R Z5031 u103 103),Z1369,Z1369⟩,⟨Z2083,Z5990,Z2083,Z2083⟩,⟨Z2731,(R Z6787 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z561,Z3882,Z7735,Z561⟩,⟨(R u93 Z1494 93),(R (R Z5266 u32 32) u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2241,Z6204,Z2241,Z2241⟩,⟨(R u60 Z3002 60),Z6954,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3337,Z7257,(R u65 Z63 65)⟩,⟨Z784,Z4492,Z784,Z784⟩,⟨Z1827,(R (R (R Z5532 u32 32) u87 87) u96 96),Z1827,Z1827⟩,⟨(R u109 Z2365 109),Z6496,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z273 u8 8),Z3540,(R Z7444 u80 80),(R Z273 u8 8)⟩,⟨(R Z1172 u24 24),(R Z4921 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1961,(R (R Z5732 u32 32) u96 96),Z1961,Z1961⟩,⟨(R u49 Z2528 49),Z6636,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z497,Z3725,Z7544,Z497⟩,⟨Z1392,(R (R (R Z5091 u32 32) u86 86) u96 96),Z1392,Z1392⟩,⟨Z2155,Z6036,Z2155,Z2155⟩,⟨Z2807,Z6815,Z2807,Z2807⟩⟩,⟨⟨Z579,(R Z4092 u103 103),Z7776,Z579⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R (R Z5341 u32 32) u84 84) u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u60 Z2259 60),Z6264,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3047 u124 124),Z7029,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3384,Z7313,(R u1 Z100 1)⟩,⟨(R (R Z930 u84 84) u86 86),(R (R Z4534 u32 32) u96 96),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1847,(R (R Z5599 u32 32) u96 96),Z1847,Z1847⟩,⟨(R u109 Z2421 109),Z6528,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z323 u8 8),Z3591,(R Z7463 u80 80),(R Z323 u8 8)⟩,⟨Z1321,(R (R (R Z4955 u32 32) u86 86) u96 96),Z1321,Z1321⟩,⟨Z1983,(R Z5766 u103 103),Z1983,Z1983⟩,⟨(R u49 Z2578 49),Z6681,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z515,Z3774,Z7585,Z515⟩,⟨Z1416,Z5148,Z1416,Z1416⟩,⟨Z2184,Z6082,Z2184,Z2184⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6850,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z606,(R Z4160 u103 103),Z606,Z606⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5371 u32 32) u84 84) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2291 u124 124),(R Z6312 u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7086,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3169 64),Z7147,(R u1 Z18 1)⟩,⟨Z686,(R (R (R Z4270 u32 32) u84 84) u96 96),Z686,Z686⟩,⟨Z1759,(R Z5407 u84 84),Z1759,Z1759⟩,⟨(R u109 Z2320 109),(R Z6344 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3462,Z7390,(R Z163 u8 8)⟩,⟨Z991,Z4599,Z991,Z991⟩,⟨Z1868,(R (R Z5657 u32 32) u96 96),Z1868,Z1868⟩,⟨(R (R Z2487 u80 80) u128 128),Z6574,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z420 1),Z3656,Z7496,(R u1 Z420 1)⟩,⟨Z1352,(R (R Z5010 u32 32) u96 96),Z1352,Z1352⟩,⟨(R (R Z2055 u8 8) u56 56),Z5954,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u60 Z2648 60),Z6757,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z545,Z3861,Z7705,Z545⟩,⟨(R u29 Z1479 29),(R Z5239 u103 103),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2220,Z6150,Z2220,Z2220⟩,⟨Z2979,(R Z6932 u80 80),Z2979,Z2979⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3267 64),Z7204,Z35⟩,⟨Z732,(R (R (R Z4379 u32 32) u87 87) u96 96),Z732,Z732⟩,⟨(R Z1814 u103 103),(R (R (R Z5462 u32 32) u86 86) u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u45 Z2337 45),Z6416,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z218,Z3505,(R Z7417 u80 80),Z218⟩,⟨Z1101,Z4651,Z1101,Z1101⟩,⟨Z1936,(R (R Z5716 u32 32) u96 96),Z1936,Z1936⟩,⟨(R u113 Z2515 113),Z6610,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z477,Z3707,Z7531,Z477⟩,⟨Z1377,Z5050,Z1377,Z1377⟩,⟨(R u109 Z2110 109),Z6000,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2754,Z6795,Z2754,Z2754⟩⟩,⟨⟨Z565,Z4051,Z7742,Z565⟩,⟨(R u93 Z1498 93),(R Z5286 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u60 Z2245 60),Z6214,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3009 60),Z6963,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3352,(R Z7293 u80 80),(R u65 Z67 65)⟩,⟨(R (R Z802 u8 8) u32 32),(R (R Z4515 u32 32) u96 96),(R (R Z802 u8 8) u32 32),(R (R Z802 u8 8) u32 32)⟩,⟨Z1831,(R (R (R Z5536 u32 32) u87 87) u96 96),Z1831,Z1831⟩,⟨(R u45 Z2385 45),Z6502,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u72 Z284 72),Z3564,(R Z7449 u80 80),(R u72 Z284 72)⟩,⟨(R u29 Z1267 29),Z4928,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1967,(R (R Z5738 u32 32) u96 96),Z1967,Z1967⟩,⟨(R u49 Z2532 49),Z6647,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z501,Z3737,Z7552,Z501⟩,⟨Z1396,(R (R Z5116 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2159,Z6052,Z2159,Z2159⟩,⟨(R Z2812 u56 56),Z6832,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z583,Z4115,Z7803,Z583⟩,⟨(R u29 Z1566 29),(R Z5350 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2269,Z6274,Z2269,Z2269⟩,⟨Z3051,(R Z7068 u80 80),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3408,Z7317,(R u1 Z104 1)⟩,⟨(R Z934 u86 86),(R (R Z4547 u32 32) u96 96),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1851,(R (R Z5603 u32 32) u96 96),Z1851,Z1851⟩,⟨Z2444,Z6538,Z2444,Z2444⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z3596,(R Z7471 u80 80),(R (R Z352 u87 87) u103 103)⟩,⟨Z1328,(R Z4969 u87 87),Z1328,Z1328⟩,⟨Z1990,Z5778,Z1990,Z1990⟩,⟨(R u49 Z2589 49),Z6692,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z522,Z3799,Z7607,Z522⟩,⟨(R u60 Z1423 60),(R Z5157 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2188,(R Z6110 u80 80),Z2188,Z2188⟩,⟨Z2916,Z6858,Z2916,Z2916⟩⟩,⟨⟨(R Z613 u80 80),Z4170,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1712,(R Z5375 u84 84),Z1712,Z1712⟩,⟨(R u45 Z2297 45),(R Z6318 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3068 60),Z7090,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3207 u128 128),Z7160,(R u65 Z22 65)⟩,⟨Z694,(R Z4275 u84 84),Z694,Z694⟩,⟨Z1763,(R (R Z5422 u86 86) u87 87),Z1763,Z1763⟩,⟨(R u109 Z2324 109),Z6365,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z167 u8 8),Z3467,(R Z7401 u80 80),(R Z167 u8 8)⟩,⟨Z998,Z4615,Z998,Z998⟩,⟨(R u45 Z1873 45),Z5663,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2497 49),Z6582,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3675,Z7514,(R u65 Z440 65)⟩,⟨Z1356,Z5015,Z1356,Z1356⟩,⟨(R u72 Z2069 72),Z5964,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6770,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z550,Z3874,Z7715,Z550⟩,⟨(R u93 Z1486 93),Z5249,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2231,Z6159,Z2231,Z2231⟩,⟨Z2991,(R Z6944 u80 80),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,Z7208,(R u1 Z39 1)⟩,⟨Z768,(R (R Z4427 u32 32) u96 96),Z768,Z768⟩,⟨Z1819,(R (R Z5483 u86 86) u103 103),Z1819,Z1819⟩,⟨(R u109 Z2357 109),Z6426,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3527,(R Z7434 u80 80),(R u65 Z232 65)⟩,⟨(R Z1117 u24 24),Z4671,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1946,(R (R Z5720 u32 32) u96 96),Z1946,Z1946⟩,⟨(R u113 Z2519 113),Z6617,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z483,Z3713,Z7535,Z483⟩,⟨Z1383,Z5068,Z1383,Z1383⟩,⟨Z2136,Z6008,Z2136,Z2136⟩,⟨(R u120 Z2763 120),Z6801,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z570,Z4075,Z7748,Z570⟩,⟨(R u29 Z1506 29),Z5305,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2249,Z6228,Z2249,Z2249⟩,⟨Z3037,Z6987,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3361,(R Z7299 u80 80),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4520 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1835,(R (R Z5543 u87 87) u103 103),Z1835,Z1835⟩,⟨(R u45 Z2395 45),Z6508,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z298 u86 86),Z3570,(R Z7454 u80 80),(R Z298 u86 86)⟩,⟨(R u93 Z1292 93),Z4935,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1972,(R (R Z5746 u32 32) u96 96),Z1972,Z1972⟩,⟨(R u113 Z2553 113),Z6658,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z505,Z3756,Z7557,Z505⟩,⟨Z1406,(R (R Z5138 u32 32) u96 96),Z1406,Z1406⟩,⟨Z2171,Z6064,Z2171,Z2171⟩,⟨(R u120 Z2867 120),Z6837,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z590,(R Z4126 u84 84),Z7810,Z590⟩,⟨(R u93 Z1591 93),(R Z5357 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2275,(R Z6294 u80 80),Z2275,Z2275⟩,⟨(R u60 Z3056 60),(R Z7075 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3422,Z7346,(R u65 Z118 65)⟩,⟨Z953,(R (R Z4552 u32 32) u96 96),Z953,Z953⟩,⟨Z1855,(R Z5609 u103 103),Z1855,Z1855⟩,⟨(R u64 Z2451 64),Z6546,(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3633,(R Z7476 u80 80),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1332,(R (R Z4980 u32 32) u96 96),Z1332,Z1332⟩,⟨Z2001,Z5797,Z2001,Z2001⟩,⟨(R u113 Z2603 113),Z6720,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z531,Z3813,Z7618,Z531⟩,⟨(R u60 Z1433 60),(R (R Z5194 u84 84) u87 87),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2198,Z6120,Z2198,Z2198⟩,⟨(R u113 Z2933 113),Z6869,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z618,(R (R Z4209 u32 32) u96 96),Z618,Z618⟩,⟨Z1733,(R Z5381 u84 84),Z1733,Z1733⟩,⟨(R u45 Z2302 45),(R Z6328 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3072 60),Z7101,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3216 64),Z7180,(R u65 Z26 65)⟩,⟨(R Z718 u80 80),(R Z4308 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1787,(R Z5438 u86 86),Z1787,Z1787⟩,⟨Z2329,Z6372,Z2329,Z2329⟩⟩,⟨⟨(R u72 Z180 72),Z3489,(R Z7405 u80 80),(R u72 Z180 72)⟩,⟨Z1005,(R Z4623 u103 103),Z1005,Z1005⟩,⟨(R u109 Z1906 109),Z5693,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2507 113),Z6589,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z455,Z3682,Z7518,Z455⟩,⟨Z1360,Z5027,Z1360,Z1360⟩,⟨(R u120 Z2073 120),Z5978,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2713 113),(R Z6782 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z557,Z3878,Z7725,Z557⟩,⟨(R u93 Z1490 93),(R (R (R Z5260 u32 32) u96 96) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2237,Z6196,Z2237,Z2237⟩,⟨(R Z2995 u124 124),Z6950,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3325,Z7245,(R u1 Z43 1)⟩,⟨(R Z774 u80 80),(R (R Z4471 u32 32) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1823,(R (R (R Z5510 u32 32) u87 87) u96 96),Z1823,Z1823⟩,⟨(R u109 Z2361 109),Z6436,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z256,Z3533,(R Z7438 u80 80),Z256⟩,⟨Z1165,Z4707,Z1165,Z1165⟩,⟨Z1950,(R (R (R Z5726 u32 32) u96 96) u103 103),Z1950,Z1950⟩,⟨(R u49 Z2524 49),Z6624,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z491,Z3719,Z7540,Z491⟩,⟨Z1388,(R Z5078 u84 84),Z1388,Z1388⟩,⟨Z2150,Z6018,Z2150,Z2150⟩,⟨(R Z2785 u86 86),Z6810,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z574,(R (R Z4080 u32 32) u96 96),Z7770,Z574⟩,⟨(R u29 Z1510 29),(R (R (R (R Z5329 u32 32) u84 84) u87 87) u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u60 Z2254 60),Z6252,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3043,Z7013,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3375,Z7309,(R u1 Z90 1)⟩,⟨Z883,(R (R Z4527 u32 32) u96 96),Z883,Z883⟩,⟨Z1839,(R Z5579 u87 87),Z1839,Z1839⟩,⟨(R u109 Z2409 109),Z6516,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z316,Z3577,(R Z7458 u80 80),Z316⟩,⟨Z1309,(R (R (R Z4941 u32 32) u84 84) u96 96),Z1309,Z1309⟩,⟨Z1976,Z5759,Z1976,Z1976⟩,⟨(R u113 Z2557 113),Z6674,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z509,Z3763,Z7562,Z509⟩,⟨Z1410,(R (R Z5142 u32 32) u96 96),Z1410,Z1410⟩,⟨Z2178,Z6074,Z2178,Z2178⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6842,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z599,Z4152,Z7835,Z599⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z5365 u32 32) u84 84) u96 96) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2283,(R Z6308 u80 80),Z2283,Z2283⟩,⟨(R u60 Z3060 60),(R Z7080 u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3434,Z7363,(R u65 Z128 65)⟩,⟨Z960,(R Z4558 u103 103),Z960,Z960⟩,⟨Z1859,(R Z5627 u103 103),Z1859,Z1859⟩,⟨(R u64 Z2455 64),Z6554,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R u72 Z392 72),Z3641,(R Z7484 u80 80),(R u72 Z392 72)⟩,⟨Z1343,Z4992,Z1343,Z1343⟩,⟨Z2031,(R Z5823 u103 103),Z2031,Z2031⟩,⟨(R u113 Z2613 113),Z6737,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z536,Z3824,Z7630,Z536⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5200 u84 84) u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2207,Z6132,Z2207,Z2207⟩,⟨(R u60 Z2947 60),Z6876,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4219,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1737,(R Z5385 u84 84),Z1737,Z1737⟩,⟨(R u45 Z2312 45),(R Z6333 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7134,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u109 (R u93 Z3150 93) 109),Z7142,(R u1 Z6 1)⟩,⟨Z671,Z4234,Z671,Z671⟩,⟨Z1755,(R (R Z5396 u84 84) u103 103),Z1755,Z1755⟩,⟨(R u109 Z2317 109),(R Z6341 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z155,Z3456,Z7374,Z155⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4592 u103 103),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1865,(R (R Z5654 u32 32) u96 96),Z1865,Z1865⟩,⟨(R (R Z2484 u80 80) u128 128),Z6570,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z3649,Z7493,(R u1 Z408 1)⟩,⟨Z1348,(R (R Z5005 u32 32) u96 96),Z1348,Z1348⟩,⟨(R Z2052 u8 8),Z5856,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2626,Z6754,Z2626,Z2626⟩⟩,⟨⟨Z542,Z3854,Z7697,Z542⟩,⟨(R u29 Z1476 29),(R (R Z5227 u87 87) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2214,Z6140,Z2214,Z2214⟩,⟨(R u60 Z2962 60),Z6903,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3261 u128 128),(R Z7199 u80 80),(R u65 Z31 65)⟩,⟨Z724,(R (R Z4338 u86 86) u103 103),Z724,Z724⟩,⟨Z1801,(R (R (R Z5457 u32 32) u86 86) u96 96),Z1801,Z1801⟩,⟨(R u45 Z2334 45),Z6410,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3500,(R Z7412 u80 80),(R u1 Z200 1)⟩,⟨(R u29 Z1044 29),(R Z4644 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1930,(R (R Z5711 u32 32) u96 96),Z1930,Z1930⟩,⟨(R u113 Z2512 113),Z6604,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z472,Z3690,Z7524,Z472⟩,⟨Z1370,(R Z5034 u103 103),Z1370,Z1370⟩,⟨(R u45 Z2084 45),Z5992,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2734,(R Z6790 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z562,Z3883,Z7738,Z562⟩,⟨(R u93 Z1495 93),(R (R Z5267 u32 32) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2242,Z6205,Z2242,Z2242⟩,⟨(R u60 Z3003 60),Z6955,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,Z7265,(R u65 Z64 65)⟩,⟨Z790,Z4495,Z790,Z790⟩,⟨Z1828,(R (R (R Z5533 u32 32) u87 87) u96 96),Z1828,Z1828⟩,⟨Z2382,Z6498,Z2382,Z2382⟩⟩,⟨⟨(R u72 Z275 72),Z3542,(R Z7445 u80 80),(R u72 Z275 72)⟩,⟨Z1174,Z4924,Z1174,Z1174⟩,⟨Z1962,(R (R Z5733 u32 32) u96 96),Z1962,Z1962⟩,⟨(R u49 Z2529 49),Z6640,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z498,Z3729,Z7546,Z498⟩,⟨Z1393,(R Z5097 u86 86),Z1393,Z1393⟩,⟨Z2156,(R Z6042 u80 80),Z2156,Z2156⟩,⟨(R Z2808 u56 56),Z6829,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z580,Z4095,Z7789,Z580⟩,⟨Z1553,(R Z5342 u84 84),Z1553,Z1553⟩,⟨(R u60 Z2261 60),Z6265,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3048 u124 124),Z7039,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3385,Z7314,(R u1 Z101 1)⟩,⟨(R (R Z931 u84 84) u86 86),(R (R Z4535 u32 32) u96 96),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1848,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1848,Z1848⟩,⟨(R u109 Z2424 109),Z6534,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z325 u8 8),Z3593,(R Z7465 u80 80),(R Z325 u8 8)⟩,⟨Z1322,(R Z4957 u86 86),Z1322,Z1322⟩,⟨Z1984,(R Z5767 u103 103),Z1984,Z1984⟩,⟨(R u49 Z2579 49),Z6682,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z516,Z3793,Z7600,Z516⟩,⟨(R u60 Z1417 60),(R Z5149 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2185,Z6084,Z2185,Z2185⟩,⟨(R (R u120 Z2887 120) u128 128),Z6853,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z607,Z4164,Z607,Z607⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5372 u32 32) u84 84) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2292 u124 124),(R Z6313 u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7087,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3183,Z7149,(R u65 Z19 65)⟩,⟨Z688,(R (R (R Z4271 u32 32) u84 84) u96 96),Z688,Z688⟩,⟨Z1760,(R Z5410 u84 84),Z1760,Z1760⟩,⟨(R u109 Z2321 109),Z6350,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z164 u8 8),Z3463,Z7395,(R Z164 u8 8)⟩,⟨Z992,Z4600,Z992,Z992⟩,⟨Z1869,(R (R Z5658 u32 32) u96 96),Z1869,Z1869⟩,⟨(R u49 Z2490 49),Z6576,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3671,Z7498,(R u1 Z421 1)⟩,⟨Z1353,(R (R Z5011 u32 32) u96 96),Z1353,Z1353⟩,⟨(R (R Z2056 u8 8) u56 56),Z5956,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z2651 u56 56),Z6758,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z546,Z3866,Z7706,Z546⟩,⟨(R u29 Z1483 29),Z5242,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2223,Z6152,Z2223,Z2223⟩,⟨Z2982,(R Z6936 u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 (R u60 Z3270 60) 64),Z7205,(R u1 Z36 1)⟩,⟨Z747,(R (R (R Z4380 u32 32) u87 87) u96 96),Z747,Z747⟩,⟨Z1815,(R (R (R Z5463 u32 32) u86 86) u96 96),Z1815,Z1815⟩,⟨(R u45 Z2338 45),Z6418,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3506,(R Z7418 u80 80),(R u65 Z221 65)⟩,⟨Z1112,Z4655,Z1112,Z1112⟩,⟨Z1937,(R (R (R Z5717 u32 32) u96 96) u103 103),Z1937,Z1937⟩,⟨(R u113 Z2516 113),Z6612,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z478,Z3708,Z7532,Z478⟩,⟨Z1380,Z5056,Z1380,Z1380⟩,⟨(R u109 Z2115 109),Z6002,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2755 u56 56),Z6798,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z566,Z4052,Z7743,Z566⟩,⟨(R u93 Z1499 93),(R Z5287 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2246,Z6216,Z2246,Z2246⟩,⟨Z3011,Z6982,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3353,(R Z7296 u80 80),(R u65 Z68 65)⟩,⟨(R (R Z803 u8 8) u32 32),(R (R Z4516 u32 32) u96 96),(R (R Z803 u8 8) u32 32),(R (R Z803 u8 8) u32 32)⟩,⟨Z1832,(R (R (R Z5537 u32 32) u87 87) u96 96),Z1832,Z1832⟩,⟨(R u45 Z2386 45),Z6503,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u72 Z286 72),Z3566,(R Z7450 u80 80),(R u72 Z286 72)⟩,⟨(R u93 Z1281 93),(R Z4929 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1968,(R (R Z5741 u32 32) u96 96),Z1968,Z1968⟩,⟨(R u113 Z2550 113),Z6648,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z502,Z3738,Z7553,Z502⟩,⟨Z1400,Z5117,Z1400,Z1400⟩,⟨Z2160,Z6058,Z2160,Z2160⟩,⟨(R u120 Z2815 120),Z6833,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z584,Z4119,Z7806,Z584⟩,⟨(R u29 Z1567 29),(R (R (R Z5352 u32 32) u84 84) u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2270,Z6280,Z2270,Z2270⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7069 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3410,Z7318,(R u65 Z115 65)⟩,⟨Z936,(R (R Z4548 u32 32) u96 96),Z936,Z936⟩,⟨Z1852,(R (R Z5606 u32 32) u96 96),Z1852,Z1852⟩,⟨(R u64 Z2445 64),Z6540,(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨(R u72 Z380 72),Z3613,(R Z7472 u80 80),(R u72 Z380 72)⟩,⟨Z1329,(R Z4970 u87 87),Z1329,Z1329⟩,⟨Z1996,Z5781,Z1996,Z1996⟩,⟨(R u49 Z2590 49),Z6696,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z524,Z3800,Z7609,Z524⟩,⟨Z1427,Z5158,Z1427,Z1427⟩,⟨Z2189,(R Z6111 u80 80),Z2189,Z2189⟩,⟨(R u113 Z2921 113),Z6860,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4184,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1723,(R Z5376 u84 84),Z1723,Z1723⟩,⟨(R u45 Z2298 45),(R Z6321 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7091,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3208 u128 128),Z7163,(R u65 Z23 65)⟩,⟨Z695,(R Z4276 u84 84),Z695,Z695⟩,⟨Z1765,(R (R (R Z5423 u86 86) u87 87) u103 103),Z1765,Z1765⟩,⟨(R u109 Z2325 109),Z6366,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u72 Z172 72),Z3471,(R Z7402 u80 80),(R u72 Z172 72)⟩,⟨Z999,Z4616,Z999,Z999⟩,⟨(R u45 Z1885 45),(R Z5664 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2498 49),Z6584,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3677,Z7515,(R u65 Z441 65)⟩,⟨Z1357,Z5016,Z1357,Z1357⟩,⟨(R u120 Z2070 120),Z5968,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2681,Z6771,Z2681,Z2681⟩⟩,⟨⟨Z551,Z3875,Z7716,Z551⟩,⟨(R u93 Z1487 93),Z5253,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2233,Z6160,Z2233,Z2233⟩,⟨Z2992,Z6946,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3319,Z7209,(R u1 Z40 1)⟩,⟨(R Z771 u80 80),(R (R Z4428 u32 32) u96 96),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1820,(R Z5489 u86 86),Z1820,Z1820⟩,⟨(R u109 Z2358 109),Z6428,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3528,(R Z7435 u80 80),(R u65 Z233 65)⟩,⟨(R Z1119 u24 24),Z4687,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1947,(R (R Z5723 u32 32) u96 96),Z1947,Z1947⟩,⟨(R u113 Z2521 113),Z6619,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z486,Z3715,Z7536,Z486⟩,⟨Z1384,(R (R Z5073 u84 84) u86 86),Z1384,Z1384⟩,⟨Z2144,Z6010,Z2144,Z2144⟩,⟨(R u120 Z2771 120),Z6803,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z571,(R (R Z4077 u32 32) u96 96),Z7757,Z571⟩,⟨(R u29 Z1507 29),(R (R (R (R Z5316 u32 32) u84 84) u86 86) u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 Z2250 60),(R Z6236 u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3038,Z7001,Z3038,Z3038⟩⟩⟩,⟨⟨⟨Z87,Z3363,(R Z7300 u80 80),Z87⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4522 u32 32) u96 96) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1836,(R (R Z5551 u87 87) u103 103),Z1836,Z1836⟩,⟨(R u45 Z2396 45),Z6510,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z300,Z3572,(R Z7455 u80 80),Z300⟩,⟨(R u93 Z1293 93),(R (R Z4938 u84 84) u87 87),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1973,(R (R Z5752 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u113 Z2554 113),Z6660,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z506,Z3758,Z7558,Z506⟩,⟨Z1407,(R (R Z5139 u32 32) u96 96),Z1407,Z1407⟩,⟨Z2173,Z6068,Z2173,Z2173⟩,⟨(R u120 Z2869 120),Z6839,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z593,(R (R Z4146 u32 32) u96 96),Z7825,Z593⟩,⟨(R u93 Z1592 93),(R Z5362 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2277,(R Z6298 u80 80),Z2277,Z2277⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7076 u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3424,Z7347,(R u65 Z125 65)⟩,⟨Z954,Z4553,Z954,Z954⟩,⟨Z1856,Z5610,Z1856,Z1856⟩,⟨(R u64 Z2452 64),Z6548,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u72 Z386 72),Z3635,(R Z7477 u80 80),(R u72 Z386 72)⟩,⟨Z1333,Z4981,Z1333,Z1333⟩,⟨Z2002,Z5800,Z2002,Z2002⟩,⟨(R u113 Z2604 113),Z6723,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z532,Z3818,Z7620,Z532⟩,⟨Z1442,(R (R (R Z5197 u32 32) u84 84) u96 96),Z1442,Z1442⟩,⟨Z2199,Z6126,Z2199,Z2199⟩,⟨(R u113 Z2934 113),Z6871,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4210 u32 32) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1734,(R (R Z5382 u84 84) u103 103),Z1734,Z1734⟩,⟨(R u45 Z2304 45),(R Z6329 u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3076 60),Z7102,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3237,(R Z7188 u80 80),(R u65 Z27 65)⟩,⟨(R Z719 u80 80),(R Z4312 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1788,(R (R (R Z5443 u32 32) u86 86) u96 96),Z1788,Z1788⟩,⟨(R u45 Z2330 45),Z6378,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u72 Z185 72),Z3491,(R Z7406 u80 80),(R u72 Z185 72)⟩,⟨Z1009,(R Z4625 u103 103),Z1009,Z1009⟩,⟨(R u109 Z1917 109),Z5701,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2508 113),Z6592,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z459,Z3683,Z7519,Z459⟩,⟨Z1362,Z5028,Z1362,Z1362⟩,⟨(R u72 Z2074 72),Z5980,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u113 Z2714 113),(R Z6783 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z558,Z3879,Z7730,Z558⟩,⟨(R u93 Z1491 93),(R (R Z5261 u32 32) u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2238,Z6200,Z2238,Z2238⟩,⟨(R Z2996 u124 124),Z6951,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,Z7248,(R u1 Z44 1)⟩,⟨Z776,(R (R Z4472 u32 32) u96 96),Z776,Z776⟩,⟨Z1824,(R Z5516 u87 87),Z1824,Z1824⟩,⟨(R u109 Z2362 109),Z6438,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z267,Z3534,(R Z7439 u80 80),Z267⟩,⟨Z1167,Z4731,Z1167,Z1167⟩,⟨Z1951,(R (R (R Z5727 u32 32) u96 96) u103 103),Z1951,Z1951⟩,⟨(R u49 Z2525 49),Z6630,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z492,Z3721,Z7541,Z492⟩,⟨Z1389,(R Z5079 u84 84),Z1389,Z1389⟩,⟨Z2151,Z6020,Z2151,Z2151⟩,⟨Z2787,Z6811,Z2787,Z2787⟩⟩,⟨⟨Z576,Z4084,Z7771,Z576⟩,⟨(R u93 Z1532 93),(R (R Z5331 u84 84) u87 87),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2255,Z6255,Z2255,Z2255⟩,⟨Z3044,Z7014,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3376,Z7310,(R u1 Z91 1)⟩,⟨Z894,(R (R Z4528 u32 32) u96 96),Z894,Z894⟩,⟨Z1840,(R Z5580 u87 87),Z1840,Z1840⟩,⟨(R u109 Z2411 109),Z6518,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z320,Z3578,(R Z7459 u80 80),Z320⟩,⟨Z1310,(R Z4942 u84 84),Z1310,Z1310⟩,⟨Z1978,Z5760,Z1978,Z1978⟩,⟨(R u113 Z2558 113),Z6676,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z510,Z3765,Z7580,Z510⟩,⟨Z1411,(R (R Z5143 u32 32) u96 96),Z1411,Z1411⟩,⟨Z2180,Z6076,Z2180,Z2180⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6845,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z600,Z4154,Z7844,Z600⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5366 u32 32) u84 84) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2286,(R Z6309 u80 80),Z2286,Z2286⟩,⟨(R u60 Z3061 60),Z7082,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3451,Z7364,(R u65 Z129 65)⟩,⟨Z962,(R Z4560 u103 103),Z962,Z962⟩,⟨Z1860,Z5633,Z1860,Z1860⟩,⟨Z2457,Z6556,Z2457,Z2457⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3642,(R Z7486 u80 80),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1344,Z4997,Z1344,Z1344⟩,⟨Z2032,(R Z5830 u103 103),Z2032,Z2032⟩,⟨(R u113 Z2614 113),Z6742,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z537,Z3825,Z7688,Z537⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R Z5203 u84 84),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨Z2209,Z6134,Z2209,Z2209⟩,⟨(R u60 Z2949 60),Z6881,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4220,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1749,(R Z5388 u84 84),Z1749,Z1749⟩,⟨(R u109 Z2313 109),(R Z6334 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7137,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38078 ok38078)
