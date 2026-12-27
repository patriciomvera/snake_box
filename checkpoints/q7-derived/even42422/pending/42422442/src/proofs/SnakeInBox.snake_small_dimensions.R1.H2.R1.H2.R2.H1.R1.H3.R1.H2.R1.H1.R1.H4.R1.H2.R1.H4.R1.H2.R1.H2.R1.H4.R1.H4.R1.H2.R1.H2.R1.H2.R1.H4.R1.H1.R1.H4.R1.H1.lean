import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s28882 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 62129722695729) (lf 7231862345302922264590) (lf 57349)) (node (lf 972878684850651272) (lf 85771571191824) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953526425) (lf 8855446040869469945872) (lf 12953526425) (lf 12953526425)) (node (lf 119311307530437) (lf 7822338331533634011208) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 11208417415) (lf 16577781975) (lf 129753378816036) (lf 11208417415)) (node (lf 3825508361) (lf 105564056289344) (lf 3825508361) (lf 3825508361)) (node (lf 106115557171377) (lf 8855401009271242670104) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101272277) (lf 11811553307) (lf 15101272277) (lf 15101272277))) (node (node (lf 10671497359) (lf 3277079) (lf 16509829238) (lf 10671497359)) (node (lf 131403519221903) (lf 1008913530592428078) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933166948361) (lf 1080987066341130336) (lf 48933166948361) (lf 48933166948361)) (node (lf 106994141370981130044981282) (lf 8559919828922833928200) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 117108525670533) (lf 3211601) (lf 972874285125926960) (lf 117108525670533)) (node (lf 93091568025198314593222676) (lf 1008923977362178134) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707854109071898083468) (lf 8264961095818015064110) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080992019110461640) (lf 7969876220142187741192) (lf 1080992019110461640) (lf 1080992019110461640)))) (node (node (node (lf 1335431) (lf 1085498367919390896) (lf 135249863294996) (lf 1335431)) (node (lf 105014031999119) (lf 963877532305375248) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548443) (lf 7526983234382605828120) (lf 1548443) (lf 1548443)) (node (lf 9003002017000365523092) (lf 698140414741495816) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 110511187435657) (lf 134155989614776) (lf 108863462883376) (lf 110511187435657)) (node (lf 1417261) (lf 123158389817440) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 864785696924631084) (lf 1613893) (lf 1613893)) (node (lf 1007691) (lf 1048699) (lf 1007691) (lf 1007691))) (node (node (lf 44533509398543) (lf 3326247) (lf 9002839860469435924516) (lf 44533509398543)) (node (lf 26941189365777) (lf 963870386754863158) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912455598217) (lf 7527091324072197799966) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876069) (lf 7305586267904576503816) (lf 1876069) (lf 1876069))) (node (node (lf 84022336846697872777953286) (lf 3359067) (lf 8707755023276515573828) (lf 84022336846697872777953286)) (node (lf 9002857885867424645268) (lf 810733704497758224) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395977) (lf 7084369478396991160372) (lf 53331750395977) (lf 53331750395977)) (node (lf 13429734148748914294828) (lf 9002983960264349253640) (lf 13429734148748914294828) (lf 13429734148748914294828)))) (node (node (node (lf 2483200005) (lf 1675403389523623988) (lf 96767089967126) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 819738699561877528) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058221) (lf 8264925054926368129048) (lf 12685058221) (lf 12685058221)) (node (lf 135804250415255) (lf 828747552983023628) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 42334217707533) (lf 3195139) (lf 12349079608) (lf 42334217707533)) (node (lf 97318390243469) (lf 918821190502998046) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412670170696942895236) (lf 918833290499686452) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101304989) (lf 1071947981182058534) (lf 15101304989) (lf 15101304989))) (node (node (lf 114910844559497) (lf 3359035) (lf 8707908128071660404772) (lf 114910844559497)) (node (lf 7583703057) (lf 963877535526600768) (lf 7583703057) (lf 7583703057)) (node (lf 5167996939) (lf 6641611587432091074604) (lf 5167996939) (lf 5167996939)) (node (lf 15906676901) (lf 9127854088) (lf 15906676901) (lf 15906676901))) (node (node (lf 7895918115861830975622) (lf 3211625) (lf 8707836089169320017990) (lf 7895918115861830975622)) (node (lf 101717107859607) (lf 7527046280379342618640) (lf 101717107859607) (lf 101717107859607)) (node (lf 16174948557) (lf 8855392017465150701620) (lf 16174948557) (lf 16174948557)) (node (lf 1957999) (lf 108861046964236) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1543577607) (lf 1684411689229664342) (lf 7674728322658879438870) (lf 1543577607)) (node (lf 1035923583015338118) (lf 1008913529116033048) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1581247) (lf 8855256894083166552088) (lf 1581247) (lf 1581247)) (node (lf 53332287332425) (lf 747682760227078164) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 7526974222789667537028) (lf 3178765) (lf 129756331606096) (lf 7526974222789667537028)) (node (lf 61026184060967) (lf 900814494413422636) (lf 61026184060967) (lf 61026184060967)) (node (lf 8486466154191170060422) (lf 1008911880117026880) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 12987084341976450662480) (lf 972885282054144068) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 46732801155093) (lf 3162439) (lf 936839990548758566) (lf 46732801155093)) (node (lf 1080969475564863632) (lf 963882476215304259) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 114912724082885) (lf 8265042159511796252716) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257863) (lf 8707610875103090622472) (lf 15638257863) (lf 15638257863))) (node (node (lf 10330573028832560988180) (lf 3228021) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825655861) (lf 7084369458605781860368) (lf 3825655861) (lf 3825655861)) (node (lf 1728595) (lf 8855446061760190873654) (lf 1728595) (lf 1728595)) (node (lf 1958119) (lf 891789700623810572) (lf 1958119) (lf 1958119))))) (node (node (node (node (lf 548871) (lf 111225898279995991998988336) (lf 82473304375316) (lf 548871)) (node (lf 1269907) (lf 810737552788455440) (lf 1269907) (lf 1269907)) (node (lf 499755) (lf 810733705034629144) (lf 499755) (lf 499755)) (node (lf 117112149942421) (lf 8855392028460266979400) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 1122313) (lf 16577896633) (lf 11006902308) (lf 1122313)) (node (lf 7046897713) (lf 109961632350275) (lf 7046897713) (lf 7046897713)) (node (lf 106115624304816) (lf 810734804814692382) (lf 106115624304816) (lf 106115624304816)) (node (lf 14564368537) (lf 13154607172) (lf 14564368537) (lf 14564368537))) (node (node (lf 11745222795) (lf 3490073) (lf 7969741127546529169444) (lf 11745222795)) (node (lf 105015105872015) (lf 878307492533633076) (lf 105015105872015) (lf 105015105872015)) (node (lf 57729796874249) (lf 8264916051025648255006) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876163) (lf 81372987424776) (lf 1876163) (lf 1876163))) (node (node (lf 7822230220957885309074) (lf 3424597) (lf 8707746009480191049784) (lf 7822230220957885309074)) (node (lf 134702322573461) (lf 1080987066810892384) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040730823) (lf 7896071250339426730030) (lf 16040730823) (lf 16040730823)) (node (lf 16040960235) (lf 7674737322161552801800) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 1597579) (lf 7986913395) (lf 8707601874500905631764) (lf 1597579)) (node (lf 104464276209806) (lf 1080953530431176720) (lf 104464276209806) (lf 104464276209806)) (node (lf 1466539) (lf 8855148807692109463576) (lf 1466539) (lf 1466539)) (node (lf 48934106488855) (lf 828747552714588168) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 900803497552822404) (lf 16376496348) (lf 129754184122416) (lf 900803497552822404)) (node (lf 59926403915789) (lf 131954482839664) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681079912863791333380) (lf 1008900885000749100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1810587) (lf 882795697320525860) (lf 1810587) (lf 1810587))) (node (node (lf 44533509398537) (lf 3506477) (lf 8560172045895129923620) (lf 44533509398537)) (node (lf 7583703087) (lf 1080963977066709046) (lf 7583703087) (lf 7583703087)) (node (lf 128107668971721) (lf 7822284265248361283614) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047258149) (lf 91268592222216) (lf 7047258149) (lf 7047258149))) (node (node (lf 100615582834835) (lf 3318163) (lf 8707800059272789360708) (lf 100615582834835)) (node (lf 65424767508519) (lf 918820095554846736) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750395921) (lf 8855256909476329340980) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906726093) (lf 9003074032256896827400) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 10000343173) (lf 16443662517) (lf 118757322850326) (lf 10000343173)) (node (lf 810742502000967812) (lf 878307490654584856) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1548461) (lf 7379508360984463310872) (lf 1548461) (lf 1548461)) (node (lf 1108004270019068102) (lf 1044920335097200652) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 95117487743115) (lf 3293443) (lf 127556503011396) (lf 95117487743115)) (node (lf 130304007577741) (lf 963857187447791646) (lf 130304007577741) (lf 130304007577741)) (node (lf 12027736550504451858498) (lf 1080962877085319220) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1810637) (lf 882802294390292528) (lf 1810637) (lf 1810637))) (node (node (lf 936845489248256136) (lf 3408193) (lf 9003074047650059616292) (lf 936845489248256136)) (node (lf 132503030849709) (lf 1080969474624847936) (lf 132503030849709) (lf 132503030849709)) (node (lf 1925323) (lf 7084360466799689891884) (lf 1925323) (lf 1925323)) (node (lf 1892455) (lf 7231862342004387381256) (lf 1892455) (lf 1892455))) (node (node (lf 7896026205551422750854) (lf 3359083) (lf 1071965571556163654) (lf 7896026205551422750854)) (node (lf 135801968418967) (lf 6641611572038928285712) (lf 135801968418967) (lf 135801968418967)) (node (lf 14027399313) (lf 7379562420672666271798) (lf 14027399313) (lf 14027399313)) (node (lf 1648378493627318318) (lf 130851279847436) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 2617368583) (lf 1684411688424226870) (lf 8707800033984021921814) (lf 2617368583)) (node (lf 3825524773) (lf 86871888125982) (lf 3825524773) (lf 3825524773)) (node (lf 12819226783) (lf 7896071238244798824472) (lf 12819226783) (lf 12819226783)) (node (lf 12691760790363645214744) (lf 1071941933398343700) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 7527046286980976582788) (lf 3162383) (lf 135254426697816) (lf 7527046286980976582788)) (node (lf 91276186993368266130636814) (lf 1008900885470511148) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259987013) (lf 963880281889751112) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709823844560) (lf 1044943975603830854) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 10182981059645284720644) (lf 3293511) (lf 1044926381605847078) (lf 10182981059645284720644)) (node (lf 16308936883) (lf 1008918479804039244) (lf 16308936883) (lf 16308936883)) (node (lf 121510062301381) (lf 8855392013067104190508) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911015) (lf 7969786148149640167432) (lf 16040911015) (lf 16040911015))) (node (node (lf 101715094462613) (lf 3252619) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825655833) (lf 7822284257551779889168) (lf 3825655833) (lf 3825655833)) (node (lf 14295916691) (lf 8265042170506912530496) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 91268994875406) (lf 1974385) (lf 1974385))))) (node (node (node (node (lf 77978150488493595035746308) (lf 132507192107185) (lf 101165002326036) (lf 77978150488493595035746308)) (node (lf 990878240020267148) (lf 878307490117713936) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516139) (lf 918820096091717656) (lf 516139) (lf 516139)) (node (lf 134704738771093) (lf 8855392030659290234956) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 4899151881) (lf 16443580633) (lf 114360350015526) (lf 4899151881)) (node (lf 3154485291) (lf 112163273539660) (lf 3154485291) (lf 3154485291)) (node (lf 565315) (lf 918821195871780894) (lf 565315) (lf 565315)) (node (lf 8265118743802991411352) (lf 13959913552) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 11745353871) (lf 3440927) (lf 6789194542823244169252) (lf 11745353871)) (node (lf 8781505959783715651750) (lf 1008905283517022260) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 110514274869385) (lf 7379481342685233922078) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892547) (lf 7305577260705321746440) (lf 1892547) (lf 1892547))) (node (node (lf 1237015) (lf 3408215) (lf 8707800052675719594040) (lf 1237015)) (node (lf 134702591025301) (lf 7084234350616960499728) (lf 134702591025301) (lf 134702591025301)) (node (lf 16040681615) (lf 7896107279136445759534) (lf 16040681615) (lf 16040681615)) (node (lf 1071986469458493610) (lf 891787501600555016) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 1089541) (lf 16577880275) (lf 7674728321559367811092) (lf 1089541)) (node (lf 1368227) (lf 85772108062744) (lf 1368227) (lf 1368227)) (node (lf 1548349) (lf 7527046284777389129752) (lf 1548349) (lf 1548349)) (node (lf 103366625961301253300994070) (lf 1044920334828765192) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 1006739467) (lf 134156258083004) (lf 11812208688) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 878300893987373086) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 125907840344261) (lf 864786796436258862) (lf 125907840344261) (lf 125907840344261)) (node (lf 120960373571738) (lf 1071946881670430756) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 79724190736521) (lf 3457327) (lf 882795695508586532) (lf 79724190736521)) (node (lf 4362477613) (lf 918839888039215168) (lf 4362477613) (lf 4362477613)) (node (lf 8560262142083443769540) (lf 7527172388865490616350) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564517) (lf 108860778528776) (lf 7852564517) (lf 7852564517))) (node (node (lf 118208171548823) (lf 3473761) (lf 9002983993249698086980) (lf 118208171548823)) (node (lf 93694038668630720082395158) (lf 1080949682140479504) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62127843385361) (lf 8265006135112823734324) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057823917) (lf 78074720927756) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 11074117765) (lf 16443547861) (lf 10067378198) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 918817891968114712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 8264952076524132401176) (lf 4362592303) (lf 4362592303)) (node (lf 1108003719927611542) (lf 747682759824424974) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 112709673787525) (lf 3449251) (lf 13154385988) (lf 112709673787525)) (node (lf 6936768500368374268044) (lf 1008913529518686238) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12027736550504384708614) (lf 954863187030343734) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6510338079) (lf 96767426166832) (lf 6510338079) (lf 6510338079))) (node (node (lf 10134659219) (lf 3522881) (lf 8560081975002093977638) (lf 10134659219)) (node (lf 132504104607917) (lf 954873085252239432) (lf 132504104607917) (lf 132504104607917)) (node (lf 59928820162629) (lf 8264952087519248678956) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274535) (lf 8707601867903835865096) (lf 7047274535) (lf 7047274535))) (node (node (lf 48929945346069) (lf 3309933) (lf 972891877311971408) (lf 48929945346069)) (node (lf 7010591510958326464662) (lf 7895990169053459496976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132505178579145) (lf 8855301946572114755638) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194343) (lf 7969732107153134878732) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 4765048839) (lf 16577880247) (lf 91270471270436) (lf 4765048839)) (node (lf 3288653833) (lf 95668451639342) (lf 3288653833) (lf 3288653833)) (node (lf 70922862534705) (lf 7896107267041817853976) (lf 70922862534705) (lf 70922862534705)) (node (lf 119311441764553) (lf 10067337238) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 9961448974183116652550) (lf 3408145) (lf 135255500439656) (lf 9961448974183116652550)) (node (lf 91277957943850287122137102) (lf 878300895061114926) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535120453641) (lf 963882480913006668) (lf 44535120453641) (lf 44535120453641)) (node (lf 843877) (lf 1044953871208480856) (lf 843877) (lf 843877))) (node (node (lf 99516339626131) (lf 3539273) (lf 828759097049808944) (lf 99516339626131)) (node (lf 1482805) (lf 963886879429279828) (lf 1482805) (lf 1482805)) (node (lf 121509793800333) (lf 6715425586424339398702) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908841) (lf 7305739390291907379208) (lf 1908841) (lf 1908841))) (node (node (lf 119309428007063) (lf 3449251) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362543129) (lf 7822320286348798918672) (lf 4362543129) (lf 4362543129)) (node (lf 1744981) (lf 8265060184905422045248) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 114358739402766) (lf 62129856946225) (lf 62129856946225))))) (node (node (node (node (lf 1335429) (lf 132507057856689) (lf 118757188632596) (lf 1335429)) (node (lf 1302559) (lf 918841536031588368) (lf 1302559) (lf 1302559)) (node (lf 94905178124558540946620442) (lf 6420178589958019465240) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9003002018649834406084) (lf 8855446078252865290324) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 110511187370119) (lf 135256306680024) (lf 135251071254566) (lf 110511187370119)) (node (lf 15772000427) (lf 117658213859395) (lf 15772000427) (lf 15772000427)) (node (lf 1614019) (lf 1080950782457413662) (lf 1614019) (lf 1614019)) (node (lf 778315) (lf 15973179502) (lf 778315) (lf 778315))) (node (node (lf 26939175854093) (lf 3309861) (lf 7231952429390097743908) (lf 26939175854093)) (node (lf 8781505959233624260750) (lf 864791188510081078) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119310502125705) (lf 8264952079822667284510) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925283) (lf 8707529810309797806088) (lf 1925283) (lf 1925283))) (node (node (lf 47830836387863) (lf 3211609) (lf 1098979472739041336) (lf 47830836387863)) (node (lf 9002857885867424759972) (lf 8264825971336519286800) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 130855844003982) (lf 8855392014166615818286) (lf 130855844003982) (lf 130855844003982)) (node (lf 13429734148749317144620) (lf 936823497874341896) (lf 13429734148749317144620) (lf 13429734148749317144620)))) (node (node (node (lf 4630585349) (lf 1675403390463279188) (lf 972858891963138068) (lf 4630585349)) (node (lf 3557138469) (lf 774708756306296856) (lf 3557138469) (lf 3557138469)) (node (lf 12953559221) (lf 7084333434206809341976) (lf 12953559221) (lf 12953559221)) (node (lf 135804250415315) (lf 10403020812) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 11476787339) (lf 1949886) (lf 118759604551736) (lf 11476787339)) (node (lf 95119232770189) (lf 864777994370547742) (lf 95119232770189) (lf 95119232770189)) (node (lf 125907840311429) (lf 1008901984512376878) (lf 125907840311429) (lf 125907840311429)) (node (lf 6241820749) (lf 882796796832153638) (lf 6241820749) (lf 6241820749))) (node (node (lf 114910844559503) (lf 3359031) (lf 8560262117887677497380) (lf 114910844559503)) (node (lf 62126769446957) (lf 954868685058244672) (lf 62126769446957) (lf 62126769446957)) (node (lf 8560262142083443769480) (lf 8855355976573503766558) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241477) (lf 129751499767816) (lf 15638241477) (lf 15638241477))) (node (node (lf 118208171532435) (lf 3195235) (lf 7969930297422576746566) (lf 118208171532435)) (node (lf 93696104730989123407757334) (lf 8264852992934283558928) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12396716465226405969936) (lf 7896107282434980642868) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 15906676941) (lf 91268860657676) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 13221798021) (lf 16443547829) (lf 747680010105831446) (lf 13221798021)) (node (lf 127005875364007) (lf 954870333587488792) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228243487) (lf 7527091320773662916632) (lf 4228243487) (lf 4228243487)) (node (lf 48934106603545) (lf 1044920335231418382) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 95118293049477) (lf 3211529) (lf 129755660517446) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 783720904101576748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 127008023060679) (lf 900825489059938368) (lf 127008023060679) (lf 127008023060679)) (node (lf 106390194929471084095537232) (lf 1044936279022436408) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 14161207443) (lf 3227973) (lf 7969876236634862157862) (lf 14161207443)) (node (lf 1080969475564880044) (lf 1008916280780783688) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100344827939109294114947140) (lf 7896071249239915102252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986798631) (lf 7231871349203642138632) (lf 7986798631) (lf 7986798631))) (node (node (lf 31337759285257) (lf 3285391) (lf 8781695132953935151192) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 7379508356586416799760) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178579089) (lf 8855355989767643299894) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194287) (lf 828739305840508940) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 13355786375) (lf 16577781975) (lf 108862657576996) (lf 13355786375)) (node (lf 7046750217) (lf 100066498150454) (lf 7046750217) (lf 7046750217)) (node (lf 11806492703664705601584) (lf 7896161310237346398232) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 123709622509721) (lf 1044920335768289302) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 9731956875) (lf 3195157) (lf 135255903092846) (lf 9731956875)) (node (lf 97318524477583) (lf 878307492130979886) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933703852101) (lf 1008922875233304660) (lf 48933703852101) (lf 48933703852101)) (node (lf 843843) (lf 1108013062084804712) (lf 843843) (lf 843843))) (node (node (lf 117108525703317) (lf 3457357) (lf 7969930285327948841008) (lf 117108525703317)) (node (lf 64325255864341) (lf 1008922877850550356) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117504253868195217548) (lf 7896017207143898185774) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638257865) (lf 8707691939896383438856) (lf 15638257865) (lf 15638257865))) (node (node (lf 972861642219094152) (lf 3383707) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953526455) (lf 8855355968876922372112) (lf 12953526455) (lf 12953526455)) (node (lf 64327135043605) (lf 8855392024062220468288) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084202577) (lf 9530507278) (lf 70926084202577) (lf 70926084202577)))))) (node (node (node (node (node (lf 90117) (lf 62129722499121) (lf 7305649321597894688782) (lf 90117)) (node (lf 253979) (lf 107212853870608) (lf 253979) (lf 253979)) (node (lf 864792845495992472) (lf 711654513232298008) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 134704738771155) (lf 8855355999663247949896) (lf 134704738771155) (lf 134704738771155))) (node (node (lf 13355901063) (lf 16577650871) (lf 130852890460196) (lf 13355901063)) (node (lf 7046897701) (lf 105563585798208) (lf 7046897701) (lf 7046897701)) (node (lf 869299194305118384) (lf 8855446045267516456984) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709622493337) (lf 11812429872) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 11745239183) (lf 3293463) (lf 6494001601647080685604) (lf 11745239183)) (node (lf 96218744414351) (lf 1080959579020197934) (lf 96218744414351) (lf 96218744414351)) (node (lf 57729259970569) (lf 7084324430306089467934) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 8707493781512778776584) (lf 1892581) (lf 1892581))) (node (node (lf 117110136348821) (lf 3244369) (lf 7674728341350577111096) (lf 117110136348821)) (node (lf 101716973740197) (lf 1080981569252753494) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027415751) (lf 8855256906177794457646) (lf 14027415751) (lf 14027415751)) (node (lf 1925227) (lf 8560172030501967134728) (lf 1925227) (lf 1925227)))) (node (node (node (lf 1597575) (lf 1085498367650955440) (lf 9933160468) (lf 1597575)) (node (lf 855771350710796430) (lf 1008895936393117712) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564851) (lf 7822131139562495524888) (lf 1564851) (lf 1564851)) (node (lf 9003002018649834291348) (lf 10402988040) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 684626317392527492) (lf 1007731) (lf 114361021104176) (lf 684626317392527492)) (node (lf 26941055082509) (lf 131951865233443) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734412161093) (lf 918828892453175340) (lf 46734412161093) (lf 46734412161093)) (node (lf 104576584825608356753915930) (lf 747687708499165220) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 26939175837705) (lf 3391789) (lf 828752499980042276) (lf 26939175837705)) (node (lf 62125695688749) (lf 963877534855512118) (lf 62125695688749) (lf 62125695688749)) (node (lf 128107668906181) (lf 8264961087021922041886) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315726437) (lf 7674521149379438624776) (lf 7315726437) (lf 7315726437))) (node (node (lf 84023517546404981246148614) (lf 3391835) (lf 891820486949388356) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 819740903752515600) (lf 1499191) (lf 1499191)) (node (lf 62127843418185) (lf 7527091336166825705524) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177963) (lf 972852294893371400) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 4630683653) (lf 2007283) (lf 101165136543766) (lf 4630683653)) (node (lf 99517413499013) (lf 878301993096364056) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058205) (lf 8855220865286147522584) (lf 12685058205) (lf 12685058205)) (node (lf 118211661586583) (lf 882790748511567884) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 9887797105876965343236) (lf 3219847) (lf 108864805060676) (lf 9887797105876965343236)) (node (lf 130304007577765) (lf 918841536971112478) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670172895966150788) (lf 954862087518715956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832804045) (lf 828759092217905179) (lf 14832804045) (lf 14832804045))) (node (node (lf 936828446616682632) (lf 3391803) (lf 8781695104366632828964) (lf 936828446616682632)) (node (lf 62126769446929) (lf 1008911880586788928) (lf 62126769446929) (lf 62126769446929)) (node (lf 1679563) (lf 7084333445201925619756) (lf 1679563) (lf 1679563)) (node (lf 16443547845) (lf 6125057697579801018376) (lf 16443547845) (lf 16443547845))) (node (node (lf 7896026205551489900690) (lf 3228009) (lf 972886379753832518) (lf 7896026205551489900690)) (node (lf 135802102669479) (lf 7895981161854204739600) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027432081) (lf 8265105214304626065460) (lf 14027432081) (lf 14027432081)) (node (lf 62129856929839) (lf 114358605185036) (lf 62129856929839) (lf 62129856929839)))) (node (node (node (lf 2617319431) (lf 1684411689229664310) (lf 8560172038198548529174) (lf 2617319431)) (node (lf 1035927981061849222) (lf 1080947480969371672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12819292335) (lf 7379562404179991855128) (lf 12819292335) (lf 12819292335)) (node (lf 53332287332377) (lf 792718756500865044) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 7527046280383705464964) (lf 3195149) (lf 135253889826896) (lf 7527046280383705464964)) (node (lf 61026184060943) (lf 918828892922937388) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646665) (lf 1080969474155085888) (lf 1646665) (lf 1646665)) (node (lf 12987084341976316444752) (lf 1044942876092203076) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 10182981044251920580612) (lf 3211591) (lf 8707836071577133973542) (lf 10182981044251920580612)) (node (lf 3691421747) (lf 963882483530252364) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082829) (lf 8265060173910305767468) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257831) (lf 747672313524437000) (lf 15638257831) (lf 15638257831))) (node (node (lf 10330573028832560988168) (lf 3277173) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772813337) (lf 7896026197850478526480) (lf 31339772813337) (lf 31339772813337)) (node (lf 5839167571) (lf 7527172407557188288576) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 8560262104693537964044) (lf 16040911023) (lf 16040911023))))) (node (node (node (node (lf 155659) (lf 111225898279995991730552880) (lf 7674521155976508391444) (lf 155659)) (node (lf 1269899) (lf 819744752043212816) (lf 1269899) (lf 1269899)) (node (lf 499739) (lf 819740904289386520) (lf 499739) (lf 499739)) (node (lf 121510599237781) (lf 8265105225299742343240) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 1677860873) (lf 16577798361) (lf 96768163708966) (lf 1677860873)) (node (lf 7046832137) (lf 109964250284104) (lf 7046832137) (lf 7046832137)) (node (lf 106115624272048) (lf 819742004069449758) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101272265) (lf 13154345028) (lf 15101272265) (lf 15101272265))) (node (node (lf 96217938911367) (lf 3522841) (lf 8560036937906308562980) (lf 96217938911367)) (node (lf 131404458746023) (lf 954862087988478004) (lf 131404458746023) (lf 131404458746023)) (node (lf 57730333745161) (lf 8855211861385427648542) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876131) (lf 6051198663690790535176) (lf 1876131) (lf 1876131))) (node (node (lf 7822230218758660702340) (lf 3473749) (lf 882806690624864312) (lf 7822230218758660702340)) (node (lf 103916265447589) (lf 702645114417381392) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027382927) (lf 8265006131814288850990) (lf 14027382927) (lf 14027382927)) (node (lf 15906726091) (lf 7969885227341442498568) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 1335443) (lf 16577896691) (lf 9002749779680795328532) (lf 1335443)) (node (lf 303139) (lf 1080943082922860560) (lf 303139) (lf 303139)) (node (lf 1466523) (lf 6641602569237720039448) (lf 1466523) (lf 1466523)) (node (lf 65426915254295) (lf 882790748243132424) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 900803498022609030) (lf 16376496316) (lf 130853695766576) (lf 900803498022609030)) (node (lf 90671650296583557193433100) (lf 783715955963707422) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926681115941660810297348) (lf 1080958479038808108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1728715) (lf 891802896575283236) (lf 1728715) (lf 1728715))) (node (node (lf 10035389090457605750796) (lf 3522861) (lf 8707745998485074772004) (lf 10035389090457605750796)) (node (lf 35737416622097) (lf 1080971125167358006) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311039013001) (lf 7896071241543333707806) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852630117) (lf 96766150443016) (lf 7852630117) (lf 7852630117))) (node (node (lf 118207768879251) (lf 3375457) (lf 936856483223175236) (lf 118207768879251)) (node (lf 65424767508503) (lf 954848892573876240) (lf 65424767508503) (lf 65424767508503)) (node (lf 62127843418129) (lf 7527136372163099492404) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906726061) (lf 1062924287440945160) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 11074084997) (lf 2007269) (lf 127553416003606) (lf 11074084997)) (node (lf 1026919682631049378) (lf 900809545872900120) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1548445) (lf 7527082313574408159256) (lf 1548445) (lf 1548445)) (node (lf 972895731106496662) (lf 1071941932861472780) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 112709673787531) (lf 3318163) (lf 129755526299716) (lf 112709673787531)) (node (lf 103915460010125) (lf 963877533244899358) (lf 103915460010125) (lf 103915460010125)) (node (lf 12027664485213765386246) (lf 864791194482769974) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 14832738461) (lf 891809493645049904) (lf 14832738461) (lf 14832738461))) (node (node (lf 936845489248239752) (lf 3440961) (lf 6789194543922755797030) (lf 936845489248239752)) (node (lf 106114751783057) (lf 918844280247222339) (lf 106114751783057) (lf 106114751783057)) (node (lf 1663115) (lf 7379508371979579588652) (lf 1663115) (lf 1663115)) (node (lf 7449944167) (lf 7305649318299359805448) (lf 7449944167) (lf 7449944167))) (node (node (lf 1253401) (lf 3195245) (lf 1098987169320435782) (lf 1253401)) (node (lf 105015642742935) (lf 6715398548333900709904) (lf 105015642742935) (lf 105015642742935)) (node (lf 16175079633) (lf 7527136373262611120182) (lf 16175079633) (lf 16175079633)) (node (lf 16175194347) (lf 135249326424076) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 4764852231) (lf 13798700558169410289718) (lf 936831194455736342) (lf 4764852231)) (node (lf 2617548809) (lf 107212988186654) (lf 2617548809) (lf 2617548809)) (node (lf 1564847) (lf 8265006119719660945432) (lf 1564847) (lf 1564847)) (node (lf 12691792317210438467608) (lf 81372450611220) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 1171471) (lf 3211535) (lf 14496563288) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 1008900880973979692) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 40136939708425) (lf 1008916278163537992) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101296856) (lf 1071965573368102982) (lf 15101296856) (lf 15101296856))) (node (node (lf 86321931657363) (lf 3342663) (lf 7231952435987167510576) (lf 86321931657363)) (node (lf 12282388627) (lf 1080976071694614604) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323589) (lf 8265105209906579554348) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781959) (lf 8560081958509419560968) (lf 16577781959) (lf 16577781959))) (node (node (lf 119307280507029) (lf 3277175) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362543157) (lf 7896071233846752313360) (lf 4362543157) (lf 4362543157)) (node (lf 16309215443) (lf 8855337980866691924032) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946281) (lf 96766553096206) (lf 62129856946281) (lf 62129856946281))))) (node (node (node (node (lf 1106053) (lf 132507192074449) (lf 107762072190996) (lf 1106053)) (node (lf 990895282651873428) (lf 900809545336029200) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516123) (lf 963856092365504536) (lf 516123) (lf 516123)) (node (lf 134705007206597) (lf 8855401037858544992332) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 79791760533807327459983364) (lf 16443580601) (lf 127554489745446) (lf 79791760533807327459983364)) (node (lf 7181033515) (lf 116559172567124) (lf 7181033515) (lf 7181033515)) (node (lf 581699) (lf 954849992890810398) (lf 581699) (lf 581699)) (node (lf 778333) (lf 14496784472) (lf 778333) (lf 778333))) (node (node (lf 6420178585566483398790) (lf 3473695) (lf 7969786163542802956324) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 1008905279020490804) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107132035271) (lf 8264925058224903012382) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892515) (lf 7674512142180183867400) (lf 1892515) (lf 1892515))) (node (node (lf 17044108140563) (lf 3424599) (lf 936849886153408568) (lf 17044108140563)) (node (lf 103915996881045) (lf 7379382255796850196496) (lf 103915996881045) (lf 103915996881045)) (node (lf 16040648847) (lf 8855337970971087274030) (lf 16040648847) (lf 16040648847)) (node (lf 1941613) (lf 7969930263337716285448) (lf 1941613) (lf 1941613)))) (node (node (node (lf 872488965) (lf 16577880243) (lf 7674737328758622568468) (lf 872488965)) (node (lf 1400995) (lf 107212853936152) (lf 1400995) (lf 1400995)) (node (lf 4362575925) (lf 8264916047727113371672) (lf 4362575925) (lf 4362575925)) (node (lf 103367511432038939215151126) (lf 1071941932593037320) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 9597722763) (lf 2015470) (lf 107764488110136) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 819741998096760862) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 125908377215173) (lf 918829991964803118) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810525) (lf 90170356400164) (lf 1810525) (lf 1810525))) (node (node (lf 97316511015053) (lf 3391797) (lf 7969885242734605287460) (lf 97316511015053)) (node (lf 3288702993) (lf 918839882200670272) (lf 3288702993) (lf 3288702993)) (node (lf 7969930299079227113608) (lf 7896107270340352737310) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6778560549) (lf 114358336749576) (lf 6778560549) (lf 6778560549))) (node (node (lf 100615582834823) (lf 3490145) (lf 972885280242204740) (lf 100615582834823)) (node (lf 93696104730989123407855654) (lf 6420178585559972954128) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62128917192721) (lf 8855301945472603127860) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177933) (lf 666609719254876172) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 13221601413) (lf 16443547829) (lf 7231862349700968775702) (lf 13221601413)) (node (lf 1368103) (lf 918841536568459288) (lf 1368103) (lf 1368103)) (node (lf 4362592287) (lf 8855247886883911794712) (lf 4362592287) (lf 4362592287)) (node (lf 1777753) (lf 792718756098211854) (lf 1777753) (lf 1777753))) (node (node (lf 95118293082253) (lf 3482023) (lf 114362497499206) (lf 95118293082253)) (node (lf 8707709976289488486564) (lf 1080953531370700830) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430052551) (lf 963870386285101110) (lf 14430052551) (lf 14430052551)) (node (lf 6376054815) (lf 882806692436803640) (lf 6376054815) (lf 6376054815))) (node (node (lf 12013707411) (lf 3547567) (lf 792724802472640550) (lf 12013707411)) (node (lf 132503030833297) (lf 963880277192015939) (lf 132503030833297) (lf 132503030833297)) (node (lf 44535388872717) (lf 8855256905078282829868) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986864231) (lf 738665114269679624) (lf 7986864231) (lf 7986864231))) (node (node (lf 31337759301641) (lf 3342701) (lf 8707908152260916215888) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 8264925050528321617936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 114912724066449) (lf 7896107283534492270646) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194343) (lf 8560027917512914272268) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 9597689991) (lf 2023655) (lf 96768029491236) (lf 9597689991)) (node (lf 7046832167) (lf 95667981148206) (lf 7046832167) (lf 7046832167)) (node (lf 11806208975238779568176) (lf 8265042148516679974936) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14564384981) (lf 738675561106538518) (lf 14564384981) (lf 14564384981))) (node (node (lf 9961448981879765196806) (lf 3440913) (lf 15570305128) (lf 9961448981879765196806)) (node (lf 97318524510375) (lf 878301994572759086) (lf 97318524510375) (lf 97318524510375)) (node (lf 57730333745223) (lf 1008918477186793548) (lf 57730333745223) (lf 57730333745223)) (node (lf 876645) (lf 1071975468972752984) (lf 876645) (lf 876645))) (node (node (lf 117108525670547) (lf 3375437) (lf 7969876242132420296752) (lf 117108525670547)) (node (lf 64324987412517) (lf 963886874261880899) (lf 64324987412517) (lf 64324987412517)) (node (lf 130305886822541) (lf 7084360467899201519662) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584161865) (lf 7674674271766769500168) (lf 7584161865) (lf 7584161865))) (node (node (lf 101715094446217) (lf 3187075) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 7896107262643771342864) (lf 101717107974297) (lf 101717107974297)) (node (lf 64327403610181) (lf 8855355995265201438784) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926084202601) (lf 127552879132686) (lf 70926084202601) (lf 70926084202601))))) (node (node (node (node (lf 1597573) (lf 132507057660081) (lf 127553281785876) (lf 1597573)) (node (lf 10551816850382935736334) (lf 954852740864573456) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564861) (lf 6641539518842936737816) (lf 1564861) (lf 1564861)) (node (lf 8117540287063797563540) (lf 8855446079352376918102) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 84122371432581) (lf 135256306679992) (lf 11141120038) (lf 84122371432581)) (node (lf 11745452171) (lf 117660831678550) (lf 11745452171) (lf 11745452171)) (node (lf 1630403) (lf 783720903631814700) (lf 1630403) (lf 1630403)) (node (lf 1007711) (lf 16375832692) (lf 1007711) (lf 1007711))) (node (node (lf 44531361898509) (lf 3326245) (lf 7969822192339821985828) (lf 44531361898509)) (node (lf 1450033) (lf 878307492667850806) (lf 1450033) (lf 1450033)) (node (lf 128106595147913) (lf 8855247890182446678046) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990851) (lf 9002677715489687502856) (lf 1990851) (lf 1990851))) (node (node (lf 47832447000599) (lf 3277145) (lf 7674737355146901635140) (lf 47832447000599)) (node (lf 9002857885867424759956) (lf 711654512695427088) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 130855843971214) (lf 8265105211006091182126) (lf 130855843971214) (lf 130855843971214)) (node (lf 110016382146554406048989228) (lf 8560262102494514708488) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 1409392645) (lf 1675403390463279156) (lf 8707908119275567382548) (lf 1409392645)) (node (lf 6778363941) (lf 878297595049787416) (lf 6778363941) (lf 6778363941)) (node (lf 12953559213) (lf 7379481339386699038744) (lf 12953559213) (lf 12953559213)) (node (lf 119311441748119) (lf 738675560435449868) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 7453250302387237781643) (lf 16510730430) (lf 127555697705016) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 878307491057238046) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412670172896167502018) (lf 1080959578550435886) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101305045) (lf 891803996086911014) (lf 15101305045) (lf 15101305045))) (node (node (lf 97316510998665) (lf 3424567) (lf 8707836070477622345764) (lf 97316510998665)) (node (lf 62125695672337) (lf 954868679756505152) (lf 62125695672337) (lf 62125695672337)) (node (lf 8560262142083443753096) (lf 8855392005370522796062) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241445) (lf 130851011411976) (lf 15638241445) (lf 15638241445))) (node (node (lf 100615985488007) (lf 3260771) (lf 8560226107782356140102) (lf 100615985488007)) (node (lf 101717107957927) (lf 6420241635954756255760) (lf 101717107957927) (lf 101717107957927)) (node (lf 12396716473473078722576) (lf 8265042163909842763828) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 15906676909) (lf 96766418878476) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 7231862348606289805445) (lf 16443416757) (lf 7305739397988488773654) (lf 7231862348606289805445)) (node (lf 127005338427527) (lf 963877532842246168) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953575607) (lf 7822239225953552613400) (lf 12953575607) (lf 12953575607)) (node (lf 53332287348809) (lf 1071941932995690510) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 112710479093893) (lf 3227913) (lf 135253218738246) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 810742501865848876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15503909063) (lf 918839887569453120) (lf 15503909063) (lf 15503909063)) (node (lf 12986944728738600517712) (lf 1071957876786708536) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7748434236364146507923) (lf 3260741) (lf 882796795020214310) (lf 7748434236364146507923)) (node (lf 1080961229026328720) (lf 1080973874818842696) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 100344237589254090412032012) (lf 8265006130714777223212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 6912794663) (lf 7305658325498614562824) (lf 6912794663) (lf 6912794663))) (node (node (lf 48929945329673) (lf 3457393) (lf 1062968267906056280) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 7896017190651223769104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132505178546321) (lf 8265096208204882935862) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194287) (lf 7305793435686459179020) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 10134610055) (lf 16577781943) (lf 114360215797796) (lf 10134610055)) (node (lf 3825606693) (lf 100066027659318) (lf 3825606693) (lf 3825606693)) (node (lf 11806492703664705568816) (lf 8265096191712208519192) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 14564384969) (lf 1071941933532561430) (lf 14564384969) (lf 14564384969))) (node (node (lf 96216999387271) (lf 3227925) (lf 15972958318) (lf 96216999387271)) (node (lf 131403519221927) (lf 918829992434565166) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729796874309) (lf 1080980469271363668) (lf 57729796874309) (lf 57729796874309)) (node (lf 843811) (lf 1108016360619688046) (lf 843811) (lf 843811))) (node (node (lf 99516071190661) (lf 3490125) (lf 936845488106897456) (lf 99516071190661)) (node (lf 64324987297813) (lf 1080980466318344259) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707800064226900869260) (lf 8264952088618760306734) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175145189) (lf 828737106817253384) (lf 16175145189) (lf 16175145189))) (node (node (lf 972878684850667668) (lf 734170311808974864) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12416639129) (lf 8855391997673941401616) (lf 12416639129) (lf 12416639129)) (node (lf 102762974726248130400632900) (lf 8265105220901695832128) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856716849) (lf 6125057700878335901710) (lf 62129856716849) (lf 62129856716849)))))) (node (node (node (node (node (lf 155653) (lf 70926084153425) (lf 8560027918612425900046) (lf 155653)) (node (lf 1286299) (lf 774708755769425936) (lf 1286299) (lf 1286299)) (node (lf 516157) (lf 774704908015599640) (lf 516157) (lf 516157)) (node (lf 119311307530389) (lf 7896161336625625464904) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 13356032135) (lf 16577896681) (lf 134151425392676) (lf 13356032135)) (node (lf 7046733833) (lf 107215269888064) (lf 7046733833) (lf 7046733833)) (node (lf 869299194305118384) (lf 774706007795662878) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14564368585) (lf 11812167728) (lf 14564368585) (lf 14564368585))) (node (node (lf 96217938911371) (lf 3326231) (lf 6789149506826970382372) (lf 96217938911371)) (node (lf 131403384971431) (lf 819754099167117364) (lf 131403384971431) (lf 131403384971431)) (node (lf 57730333810761) (lf 7527046288075924013086) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925349) (lf 630578723212591112) (lf 1925349) (lf 1925349))) (node (node (lf 6641530511650192507012) (lf 3375445) (lf 7969876246530466807864) (lf 6641530511650192507012)) (node (lf 101716973740181) (lf 1080981565829988419) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040730827) (lf 7527136368864564609070) (lf 16040730827) (lf 16040730827)) (node (lf 7449976939) (lf 8707745983091911983112) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1204363) (lf 1085497268139327664) (lf 6493992585651732906004) (lf 1204363)) (node (lf 87421510402190) (lf 1008885487811190800) (lf 87421510402190) (lf 87421510402190)) (node (lf 1564843) (lf 7895918115857467949080) (lf 1564843) (lf 1564843)) (node (lf 1761367) (lf 738675560167014408) (lf 1761367) (lf 1761367))) (node (node (lf 7379382255801213173892) (lf 1007723) (lf 118759067680816) (lf 7379382255801213173892)) (node (lf 59926672416805) (lf 131952335356016) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681115943860034904130) (lf 954857689472204844) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1810643) (lf 792723704772952100) (lf 1810643) (lf 1810643))) (node (node (lf 44531361882121) (lf 3440941) (lf 7305793448880598712356) (lf 44531361882121)) (node (lf 4362477615) (lf 1008906383028650038) (lf 4362477615) (lf 4362477615)) (node (lf 119310502109321) (lf 8855256897381701435422) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852597349) (lf 8559964864919107715080) (lf 7852597349) (lf 7852597349))) (node (node (lf 84023517546408279781031942) (lf 3440987) (lf 7969930296323065118788) (lf 84023517546408279781031942)) (node (lf 31339772796967) (lf 864776900026302480) (lf 31339772796967) (lf 31339772796967)) (node (lf 44535388905489) (lf 7822239241346715402292) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057873101) (lf 8707908112678497615880) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 4630814725) (lf 16443662517) (lf 107762206408726) (lf 4630814725)) (node (lf 125906229502117) (lf 864780748853870616) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548469) (lf 6715425574329711493144) (lf 1548469) (lf 1548469)) (node (lf 135804116164759) (lf 891797947766325260) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 81000834017446539126980612) (lf 3227907) (lf 114362363281476) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 954852741804097566) (lf 103915728511117) (lf 103915728511117)) (node (lf 1630279) (lf 963869286773473332) (lf 1630279) (lf 1630279)) (node (lf 1810645) (lf 828759098861748272) (lf 1810645) (lf 1810645))) (node (node (lf 7674638247921714299016) (lf 3350935) (lf 9076843009546522525732) (lf 7674638247921714299016)) (node (lf 106114751783085) (lf 1008911876090257472) (lf 106114751783085) (lf 106114751783085)) (node (lf 15772262603) (lf 8264925065921484406828) (lf 15772262603) (lf 15772262603)) (node (lf 16443547813) (lf 6493992579054663139336) (lf 16443547813) (lf 16443547813))) (node (node (lf 7896026202252887867526) (lf 3260777) (lf 8707908146763358076998) (lf 7896026202252887867526)) (node (lf 135802102669463) (lf 8264916043329066860560) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101206729) (lf 8855401024664405458996) (lf 15101206729) (lf 15101206729)) (node (lf 62129856897071) (lf 127552744914956) (lf 62129856897071) (lf 62129856897071)))) (node (node (node (lf 4764803079) (lf 1684411689229533238) (lf 8707745990788493377558) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 1080971123154092056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292319) (lf 7527136356769936703512) (lf 12819292319) (lf 12819292319)) (node (lf 53332287234073) (lf 828747553519894548) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 7527046286980976582794) (lf 3244301) (lf 13959692368) (lf 7527046286980976582794)) (node (lf 25841409253391) (lf 918841537910636588) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120453701) (lf 918844285615964232) (lf 44535120453701) (lf 44535120453701)) (node (lf 123709890961617) (lf 1071964473856475204) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 10182981059645284720658) (lf 3227975) (lf 972868787567788070) (lf 10182981059645284720658)) (node (lf 12282405043) (lf 1008918477656555596) (lf 12282405043) (lf 12282405043)) (node (lf 112713566560397) (lf 8855355984270085161004) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577847527) (lf 6789194527430081380360) (lf 16577847527) (lf 16577847527))) (node (node (lf 10330573028832560971784) (lf 3309941) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543159) (lf 8264961079325340647440) (lf 4362543159) (lf 4362543159)) (node (lf 14430150867) (lf 7822320312737077985344) (lf 14430150867) (lf 14430150867)) (node (lf 16040911023) (lf 82472901722126) (lf 16040911023) (lf 16040911023))))) (node (node (node (node (lf 286739) (lf 132507192107241) (lf 90169885884436) (lf 286739)) (node (lf 103914386137229) (lf 878301992559493136) (lf 103914386137229) (lf 103914386137229)) (node (lf 1007677) (lf 864776900563173400) (lf 1007677) (lf 1007677)) (node (lf 134704738771141) (lf 8855401035659521736776) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 40133852274697) (lf 16577798329) (lf 101166210285606) (lf 40133852274697)) (node (lf 7046897673) (lf 112161126056012) (lf 7046897673) (lf 7046897673)) (node (lf 106115490054320) (lf 864778000343236638) (lf 106115490054320) (lf 106115490054320)) (node (lf 15101272217) (lf 13288824902) (lf 15101272217) (lf 15101272217))) (node (node (lf 10671480967) (lf 3359007) (lf 8707610890496253411364) (lf 10671480967)) (node (lf 131403384938639) (lf 954870335466537012) (lf 131403384938639) (lf 131403384938639)) (node (lf 99135164195684672269221896) (lf 6641611579735509680158) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925351) (lf 6789068426640514777096) (lf 1925351) (lf 1925351))) (node (node (lf 7822230220957683957892) (lf 3539285) (lf 7969930289725995352120) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 6420151563962208682000) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040730767) (lf 8855301942174068244526) (lf 16040730767) (lf 16040730767)) (node (lf 15906726059) (lf 8560181037701221892104) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 1597587) (lf 16443662547) (lf 9076536755975767752724) (lf 1597587)) (node (lf 319523) (lf 1080971122617221136) (lf 319523) (lf 319523)) (node (lf 1400987) (lf 7084324427007554584600) (lf 1400987) (lf 1400987)) (node (lf 65426780905495) (lf 891797947497889800) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 900803498022609028) (lf 16376365244) (lf 134152230699056) (lf 900803498022609028)) (node (lf 90673421238059478307651620) (lf 783713201077731358) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 97926681115943859833552900) (lf 810743600907714606) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1728667) (lf 972867689868099620) (lf 1728667) (lf 1728667))) (node (node (lf 10035389090457605750792) (lf 3359023) (lf 8781532974780047196196) (lf 10035389090457605750792)) (node (lf 62126769446959) (lf 900825489529700416) (lf 62126769446959) (lf 62126769446959)) (node (lf 128107132035209) (lf 8265006123018195828766) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315693637) (lf 101164197019656) (lf 7315693637) (lf 7315693637))) (node (node (lf 87421443301511) (lf 3408225) (lf 8560262135479863541828) (lf 87421443301511)) (node (lf 30239992635415) (lf 963856091828633616) (lf 30239992635415) (lf 30239992635415)) (node (lf 62128917192777) (lf 7822284277342989189172) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177957) (lf 1071931486695702536) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 13221568645) (lf 2007253) (lf 129752439291926) (lf 13221568645)) (node (lf 1026915284114751620) (lf 900803493190197272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1564735) (lf 7822230218754297856024) (lf 1564735) (lf 1564735)) (node (lf 1108004270019068054) (lf 10403037198) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 86321394720901) (lf 3326211) (lf 134153572876356) (lf 86321394720901)) (node (lf 130304812884133) (lf 1008895937332641822) (lf 130304812884133) (lf 130304812884133)) (node (lf 12027736542807803314182) (lf 900819991501799478) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1810589) (lf 972874286937866288) (lf 1810589) (lf 1810589))) (node (node (lf 1204243) (lf 3473729) (lf 7674638259462424887334) (lf 1204243)) (node (lf 132503030849681) (lf 918844288233209928) (lf 132503030849681) (lf 132503030849681)) (node (lf 1679437) (lf 7527082324569524437036) (lf 1679437) (lf 1679437)) (node (lf 7986815079) (lf 7969732104954111623176) (lf 7986815079) (lf 7986815079))) (node (node (lf 13745439023113) (lf 3244397) (lf 8560262142076933308496) (lf 13745439023113)) (node (lf 135802505322663) (lf 7084333429808762830864) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101206673) (lf 7896071254737473241142) (lf 15101206673) (lf 15101206673)) (node (lf 16175194347) (lf 9396289548) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 2617434119) (lf 2023667) (lf 972859991474765846) (lf 2617434119)) (node (lf 7046750245) (lf 94568940011564) (lf 7046750245) (lf 7046750245)) (node (lf 1564831) (lf 8855301930079440338968) (lf 1564831) (lf 1564831)) (node (lf 12691792317210304249880) (lf 81372451397652) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 25840603766799) (lf 3244303) (lf 129757942218856) (lf 25840603766799)) (node (lf 91277957880799342247591950) (lf 1080958479508570156) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 48933703852103) (lf 1080973872201597000) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101296848) (lf 1044949473161969744) (lf 15101296848) (lf 15101296848))) (node (node (lf 99516071190675) (lf 3375433) (lf 7305739412282139934768) (lf 99516071190675)) (node (lf 16308953267) (lf 1080976068271767619) (lf 16308953267) (lf 16308953267)) (node (lf 114912724033677) (lf 8855401020266358947884) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781927) (lf 792708309798223880) (lf 16577781927) (lf 16577781927))) (node (node (lf 101715094462601) (lf 3309943) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953542169) (lf 8855301925681393827856) (lf 35737953542169) (lf 35737953542169)) (node (lf 14430134419) (lf 7822338327135587500096) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202605) (lf 101164599672846) (lf 70926084202605) (lf 70926084202605))))) (node (node (node (node (lf 1138821) (lf 132507192074417) (lf 108861583835156) (lf 1138821)) (node (lf 990895282651873420) (lf 900827137522073616) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1007679) (lf 1008892088639291416) (lf 1007679) (lf 1007679)) (node (lf 121510330671253) (lf 8855446073854818779212) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 84122371432583) (lf 16443449529) (lf 129753513033766) (lf 84122371432583)) (node (lf 11745468587) (lf 116558702215235) (lf 11745468587) (lf 11745468587)) (node (lf 614467) (lf 963857192145567774) (lf 614467) (lf 614467)) (node (lf 761939) (lf 15570526312) (lf 761939) (lf 761939))) (node (node (lf 1187857) (lf 3522847) (lf 8560081973902582349860) (lf 1187857)) (node (lf 8781505959783715651726) (lf 1008913530995081268) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912455614601) (lf 8855220868584682405918) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990891) (lf 7969660047360073564168) (lf 1990891) (lf 1990891))) (node (node (lf 47830433718291) (lf 3490135) (lf 972878683172438072) (lf 47830433718291)) (node (lf 134702322458773) (lf 7822104113566684741648) (lf 134702322458773) (lf 134702322458773)) (node (lf 130855844004038) (lf 7822338317239982850094) (lf 130855844004038) (lf 130855844004038)) (node (lf 62129722712141) (lf 8560226073697495678984) (lf 62129722712141) (lf 62129722712141)))) (node (node (node (lf 1409359877) (lf 1108019665060905138) (lf 8560181044298291658772) (lf 1409359877)) (node (lf 1466531) (lf 711652308504789016) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 8855211858086892765208) (lf 4362575917) (lf 4362575917)) (node (lf 103367511432038939215052822) (lf 1098963530357309448) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 11476770955) (lf 16510730430) (lf 108863999754296) (lf 11476770955)) (node (lf 97318390292645) (lf 878301993499017246) (lf 97318390292645) (lf 97318390292645)) (node (lf 117111478853765) (lf 954858788983832622) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510321749) (lf 792724804284579878) (lf 6510321749) (lf 6510321749))) (node (node (lf 97316511015049) (lf 3424565) (lf 8560181053094384680996) (lf 97316511015049)) (node (lf 7583703085) (lf 918841539252813888) (lf 7583703085) (lf 7583703085)) (node (lf 8560226109437932765320) (lf 8855337962174994251806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906709733) (lf 118756383326216) (lf 15906709733) (lf 15906709733))) (node (node (lf 118207768879239) (lf 3514795) (lf 8707908145663846449220) (lf 118207768879239)) (node (lf 93696104730989123407855638) (lf 6715326490739862650896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12396716473473078755400) (lf 7527172400960118521908) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175177901) (lf 6051207673089068548108) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 11074183301) (lf 16443416757) (lf 8560027923010472411158) (lf 11074183301)) (node (lf 3691372583) (lf 954852741401444376) (lf 3691372583) (lf 3691372583)) (node (lf 4228309039) (lf 7084369463003828371480) (lf 4228309039) (lf 4228309039)) (node (lf 53332287348821) (lf 828747553117241358) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 112710479126669) (lf 3547567) (lf 118760544075846) (lf 112710479126669)) (node (lf 8707655931444491223180) (lf 1080950779504255006) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15503794375) (lf 1008906382558887990) (lf 15503794375) (lf 15503794375)) (node (lf 1843297) (lf 936849887965347896) (lf 1843297) (lf 1843297))) (node (node (lf 14161191059) (lf 3178821) (lf 8560118003799113007142) (lf 14161191059)) (node (lf 132504104607889) (lf 963880284506996808) (lf 132504104607889) (lf 132504104607889)) (node (lf 59928820162573) (lf 7527136367765052981292) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927751) (lf 6494001586253917896712) (lf 7449927751) (lf 7449927751))) (node (node (lf 48929945346057) (lf 3162479) (lf 1098992666878574672) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 8855220860888101011472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353741) (lf 8855337975369133785142) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192058031) (lf 9076536751577721241612) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 10134560903) (lf 2023639) (lf 101166076067876) (lf 10134560903)) (node (lf 3825524745) (lf 98966986522676) (lf 3825524745) (lf 3825524745)) (node (lf 96718788228421268288241712) (lf 7896125281440327368728) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 119311441764505) (lf 747682760361295894) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 87420906365067) (lf 3457297) (lf 135255768875116) (lf 87420906365067)) (node (lf 97318524510351) (lf 864786796906020910) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933166964745) (lf 1080976071224852556) (lf 48933166964745) (lf 48933166964745)) (node (lf 942181) (lf 118757658722392) (lf 942181) (lf 942181))) (node (node (lf 86321931657349) (lf 3391821) (lf 882802292578353200) (lf 86321931657349)) (node (lf 31339638464533) (lf 963886881576763476) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960629901) (lf 7527082325669036064814) (lf 130306960629901) (lf 130306960629901)) (node (lf 13282160193960349040712) (lf 7969822176946659196936) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 119307280490633) (lf 3219847) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416639157) (lf 8265042144118633463824) (lf 12416639157) (lf 12416639157)) (node (lf 48933972254741) (lf 7896161332227578953792) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913489) (lf 129751902421006) (lf 62129856913489) (lf 62129856913489))))) (node (node (node (node (lf 1138823) (lf 132506789224625) (lf 129752305074196) (lf 1138823)) (node (lf 10551960982613777399830) (lf 954842291477438480) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548467) (lf 7084261376612771282968) (lf 1548467) (lf 1548467)) (node (lf 9003002018649834406036) (lf 698136016694919176) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 110510650499205) (lf 135256306548920) (lf 101166881374256) (lf 110510650499205)) (node (lf 15772016811) (lf 123156242333792) (lf 15772016811) (lf 15772016811)) (node (lf 1663171) (lf 810742501396086828) (lf 1663171) (lf 1663171)) (node (lf 778267) (lf 16510050422) (lf 778267) (lf 778267))) (node (node (lf 26939175854089) (lf 3211559) (lf 8560118002699601379364) (lf 26939175854089)) (node (lf 3288719405) (lf 954863182198366262) (lf 3288719405) (lf 3288719405)) (node (lf 119311039013061) (lf 7084369466302363254814) (lf 119311039013061) (lf 119311039013061)) (node (lf 1990819) (lf 82472499068936) (lf 1990819) (lf 1990819))) (node (node (lf 47830836371475) (lf 3293529) (lf 7969885260326791331908) (lf 47830836371475)) (node (lf 9002839869819446395028) (lf 774704907478728720) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 130855441318030) (lf 8855401021365870575662) (lf 130855441318030) (lf 130855441318030)) (node (lf 13429734148749316948012) (lf 8707836055084459556872) (lf 13429734148749316948012) (lf 13429734148749316948012)))) (node (node (node (lf 2483134469) (lf 1675403390463148084) (lf 90170020102166) (lf 2483134469)) (node (lf 29140078338053) (lf 810737553325326360) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953559197) (lf 7527055291976643887128) (lf 12953559197) (lf 12953559197)) (node (lf 135804250415303) (lf 792718755963994124) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 1155085) (lf 70926084087873) (lf 134152767569976) (lf 1155085)) (node (lf 130303739125901) (lf 900806791724818462) (lf 130303739125901) (lf 130303739125901)) (node (lf 7822338331541218279556) (lf 864790094971142196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101305037) (lf 972868789379727398) (lf 15101305037) (lf 15101305037))) (node (node (lf 114908697043081) (lf 3473719) (lf 9076770951952484466724) (lf 114908697043081)) (node (lf 4362477585) (lf 954870336271843392) (lf 4362477585) (lf 4362477585)) (node (lf 1663051) (lf 8265105202209998159902) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 134149546344456) (lf 16443613413) (lf 16443613413))) (node (node (lf 118209782210711) (lf 3309923) (lf 8707800060372300988486) (lf 118209782210711)) (node (lf 101717107957911) (lf 6641602564839673528336) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027432137) (lf 7896125296833490157620) (lf 14027432137) (lf 14027432137)) (node (lf 15906480301) (lf 101164465455116) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1105927) (lf 2023543) (lf 7674674279463350894614) (lf 1105927)) (node (lf 819750800901554310) (lf 1008895936929988632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953575599) (lf 7896026202248525037592) (lf 12953575599) (lf 12953575599)) (node (lf 53332287348761) (lf 10403086356) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 112711552966797) (lf 3260681) (lf 13288603718) (lf 112711552966797)) (node (lf 1433647) (lf 819749701120606252) (lf 1433647) (lf 1433647)) (node (lf 14430036103) (lf 954868684588482624) (lf 14430036103) (lf 14430036103)) (node (lf 12987084341976450695256) (lf 891820488761327684) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 1220629) (lf 3293509) (lf 891803994274971686) (lf 1220629)) (node (lf 8855301943827497320592) (lf 954875276826345539) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 100344827939109294114947084) (lf 8855301941074556616748) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927463) (lf 7674593206973476683784) (lf 16040927463) (lf 16040927463))) (node (node (lf 48932092846101) (lf 3482023) (lf 1098997064925085784) (lf 48932092846101)) (node (lf 1515577) (lf 8264952072126085890064) (lf 1515577) (lf 1515577)) (node (lf 132506252353681) (lf 8265105215404137693238) (lf 132506252353681) (lf 132506252353681)) (node (lf 1958123) (lf 7969876222341210996748) (lf 1958123) (lf 1958123)))) (node (node (node (lf 11208351879) (lf 16577650871) (lf 118758262374436) (lf 11208351879)) (node (lf 3288637449) (lf 107214598799414) (lf 3288637449) (lf 3288637449)) (node (lf 11806492703664571351088) (lf 8855392002071987912728) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 119311441666201) (lf 11007123492) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 9731956871) (lf 3277077) (lf 135256305746036) (lf 9731956871)) (node (lf 105015240155279) (lf 963877534318641198) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535120437257) (lf 1008923974744932438) (lf 44535120437257) (lf 44535120437257)) (node (lf 942187) (lf 76974940848136) (lf 942187) (lf 942187))) (node (node (lf 117108257235077) (lf 3539277) (lf 8560262124484747264048) (lf 117108257235077)) (node (lf 93089501971846011145191444) (lf 1080980471888609364) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898132620) (lf 8855247898978539700270) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638241481) (lf 7305793433487435923464) (lf 15638241481) (lf 15638241481))) (node (node (lf 7969822186296669536392) (lf 878285499884830736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526453) (lf 8265105194513416765456) (lf 12953526453) (lf 12953526453)) (node (lf 102762089264516544363790356) (lf 8855401031261475225664) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926084186217) (lf 6493992582353198022670) (lf 70926084186217) (lf 70926084186217)))))) (node (node (node (node (node (lf 90119) (lf 62129454063665) (lf 6789194530728616263694) (lf 90119)) (node (lf 1302683) (lf 783715955024183312) (lf 1302683) (lf 1302683)) (node (lf 499763) (lf 783712107270357016) (lf 499763) (lf 499763)) (node (lf 134704470319301) (lf 8265096218100487585864) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 7305658333200028598407) (lf 16577896665) (lf 135250937036836) (lf 7305658333200028598407)) (node (lf 3825606665) (lf 109962102800456) (lf 3825606665) (lf 3825606665)) (node (lf 106115624304824) (lf 783713207050420254) (lf 106115624304824) (lf 106115624304824)) (node (lf 119311307448473) (lf 12349300792) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 10671480971) (lf 3424537) (lf 7231871364596804927524) (lf 10671480971)) (node (lf 131403384971407) (lf 864790095440904244) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933703852041) (lf 7822194193255813709854) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990885) (lf 78074452492296) (lf 1990885) (lf 1990885))) (node (node (lf 7822122132367603810436) (lf 3391829) (lf 8560172056890246201400) (lf 7822122132367603810436)) (node (lf 99517816152213) (lf 1080981571400237142) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027415695) (lf 7822284274044454305838) (lf 14027415695) (lf 14027415695)) (node (lf 109412288176133265261412394) (lf 882780302345797640) (lf 109412288176133265261412394) (lf 109412288176133265261412394)))) (node (node (node (lf 1335435) (lf 1990771) (lf 7969732111551181389844) (lf 1335435)) (node (lf 104464276209814) (lf 1008913528579162128) (lf 104464276209814) (lf 104464276209814)) (node (lf 1564827) (lf 8264852997332330070040) (lf 1564827) (lf 1564827)) (node (lf 65426915254343) (lf 747682759421771784) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 900799099506311300) (lf 16443613405) (lf 127555160834096) (lf 900799099506311300)) (node (lf 59926672416781) (lf 131951865233475) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926090784102505085681668) (lf 963864888726962220) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1810635) (lf 828752501791981604) (lf 1810635) (lf 1810635))) (node (node (lf 44533509398541) (lf 3457325) (lf 7969876235535350530084) (lf 44533509398541)) (node (lf 3288719377) (lf 1008913531129298998) (lf 3288719377) (lf 3288719377)) (node (lf 128106595131529) (lf 7527136360068471586846) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047258181) (lf 90169080578056) (lf 7047258181) (lf 7047258181))) (node (node (lf 87421443301523) (lf 3539291) (lf 8560226106682844512324) (lf 87421443301523)) (node (lf 31339772698647) (lf 900805697045331984) (lf 31339772698647) (lf 31339772698647)) (node (lf 62128917192781) (lf 8264961099116549947444) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 1044909888931430408) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 9463472261) (lf 16443662549) (lf 108861718052886) (lf 9463472261)) (node (lf 125906229436549) (lf 864774695835664408) (lf 125906229436549) (lf 125906229436549)) (node (lf 12684992669) (lf 7084360455804573614104) (lf 12684992669) (lf 12684992669)) (node (lf 135804116066455) (lf 936833944040112140) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 86321394720907) (lf 3285391) (lf 118760409858116) (lf 86321394720907)) (node (lf 130304812916909) (lf 954849988058832926) (lf 130304812916909) (lf 130304812916909)) (node (lf 56630687899719) (lf 1008905283047260212) (lf 56630687899719) (lf 56630687899719)) (node (lf 14832803997) (lf 828759096714264624) (lf 14832803997) (lf 14832803997))) (node (node (lf 936845489248256140) (lf 3375425) (lf 1044925282094219300) (lf 936845489248256140)) (node (lf 97318524526737) (lf 1008913531800387648) (lf 97318524526737) (lf 97318524526737)) (node (lf 13758980235) (lf 8855220876281263800364) (lf 13758980235) (lf 13758980235)) (node (lf 15369543845) (lf 6789140484234552836104) (lf 15369543845) (lf 15369543845))) (node (node (lf 7896026205551489900678) (lf 3309929) (lf 1062958372301406278) (lf 7896026205551489900678)) (node (lf 135801968418983) (lf 8855211853688846254096) (lf 135801968418983) (lf 135801968418983)) (node (lf 16174948553) (lf 8855446060660679245876) (lf 16174948553) (lf 16174948553)) (node (lf 13503521126143666995246) (lf 129751768203276) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 1543626759) (lf 13798700558169410289718) (lf 8560226081394077073430) (lf 1543626759)) (node (lf 3288653861) (lf 89620802142238) (lf 3288653861) (lf 3288653861)) (node (lf 1564855) (lf 7822284261949826400280) (lf 1564855) (lf 1564855)) (node (lf 12691792317210438565960) (lf 1044920335634071572) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 7527046286980775231620) (lf 3293453) (lf 127557845188696) (lf 7527046286980775231620)) (node (lf 61026049777679) (lf 963864884029186092) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166964805) (lf 954873082634993736) (lf 48933166964805) (lf 48933166964805)) (node (lf 123709823844560) (lf 972886381565771846) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 83418980840614172431630340) (lf 3260743) (lf 8707908129171172032550) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 1008918473160097859) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871693) (lf 8265096202707324796972) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911047) (lf 7674638242969750470664) (lf 16040911047) (lf 16040911047))) (node (node (lf 84122774184073) (lf 3211639) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558553) (lf 8855256889685120040976) (lf 35737953558553) (lf 35737953558553)) (node (lf 16309199059) (lf 7896107289032050409536) (lf 16309199059) (lf 16309199059)) (node (lf 1958063) (lf 90169483231246) (lf 1958063) (lf 1958063))))) (node (node (node (node (lf 548883) (lf 132507192107217) (lf 96766955749396) (lf 548883)) (node (lf 846763051944411276) (lf 864780748316999696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516147) (lf 900805697582202904) (lf 516147) (lf 516147)) (node (lf 119311307415701) (lf 8265096220299510841420) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 4899086345) (lf 16577667257) (lf 107763280150566) (lf 4899086345)) (node (lf 1400875) (lf 112160655638595) (lf 1400875) (lf 1400875)) (node (lf 1597507) (lf 900806797362266142) (lf 1597507) (lf 1597507)) (node (lf 14564270233) (lf 13288562758) (lf 14564270233) (lf 14564270233))) (node (node (lf 11745222791) (lf 3408159) (lf 747687706687225892) (lf 11745222791)) (node (lf 7010555477762724118670) (lf 963877534721294388) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595147973) (lf 7084333437505344225310) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990887) (lf 7231790284410349322248) (lf 1990887) (lf 1990887))) (node (node (lf 7822230220957885309060) (lf 3359063) (lf 8560226100085774745656) (lf 7822230220957885309060)) (node (lf 134702591025317) (lf 6641512492847125954576) (lf 134702591025317) (lf 134702591025317)) (node (lf 13624729743) (lf 7527172397661583638574) (lf 13624729743) (lf 13624729743)) (node (lf 16040943787) (lf 8707754990291166740488) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 7158066364012550996100) (lf 16443662515) (lf 7674674278363839266836) (lf 7158066364012550996100)) (node (lf 1351843) (lf 89620667891736) (lf 1351843) (lf 1351843)) (node (lf 855787295240175770) (lf 7379472332187444281368) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 103367511432038939215151174) (lf 972862740790706184) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 1138699) (lf 15839494332) (lf 135251742343216) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 878297595452440606) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 117111747322053) (lf 819750800162471982) (lf 117111747322053) (lf 117111747322053)) (node (lf 1663131) (lf 1044925283906158628) (lf 1663131) (lf 1663131))) (node (node (lf 10035389090457605734408) (lf 3440943) (lf 9076680879959936892964) (lf 10035389090457605734408)) (node (lf 62125695688721) (lf 900825483422752832) (lf 62125695688721) (lf 62125695688721)) (node (lf 128107668906121) (lf 8855301933377975222302) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852564549) (lf 107761266884616) (lf 7852564549) (lf 7852564549))) (node (node (lf 100615985504407) (lf 3440993) (lf 8707836088069808390212) (lf 100615985504407)) (node (lf 65424633159703) (lf 1008892088102420496) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750363153) (lf 7896071253637961613364) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057823949) (lf 1098953084459974664) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 10000375941) (lf 2007221) (lf 135249997512726) (lf 10000375941)) (node (lf 1026919682161262724) (lf 918823944382414872) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592311) (lf 7896017195049270280216) (lf 4362592311) (lf 4362592311)) (node (lf 1108004270018969750) (lf 738675560569667598) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 95117487743109) (lf 3350935) (lf 135253084520516) (lf 95117487743109)) (node (lf 130303739076749) (lf 1008893184392585246) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821732469624815622) (lf 918834390011314230) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510338135) (lf 1044931880975925296) (lf 6510338135) (lf 6510338135))) (node (node (lf 1543675923) (lf 3506497) (lf 7969786164642314584102) (lf 1543675923)) (node (lf 106114751766673) (lf 954873083104755784) (lf 106114751766673) (lf 106114751766673)) (node (lf 42336231399437) (lf 7822230229749414133804) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274567) (lf 8560027915313891016712) (lf 7047274567) (lf 7047274567))) (node (node (lf 31337759301653) (lf 3260781) (lf 8707836094666878156880) (lf 31337759301653)) (node (lf 135801968320663) (lf 7379481334988652527632) (lf 135801968320663) (lf 135801968320663)) (node (lf 16174948497) (lf 8265006136212335362102) (lf 16174948497) (lf 16174948497)) (node (lf 132507192090799) (lf 7231862344203410636812) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 4764917767) (lf 16577880279) (lf 8707908120375079010326) (lf 4764917767)) (node (lf 3825606695) (lf 94568469520428) (lf 3825606695) (lf 3825606695)) (node (lf 1581121) (lf 7527172385566955733016) (lf 1581121) (lf 1581121)) (node (lf 123709622509781) (lf 10403102742) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 9961376916589078724614) (lf 3375377) (lf 130857453863016) (lf 9961376916589078724614)) (node (lf 91277957943850287122169870) (lf 1080971124496269356) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729796874311) (lf 954875281658249292) (lf 57729796874311) (lf 57729796874311)) (node (lf 15101264080) (lf 114359612211280) (lf 15101264080) (lf 15101264080))) (node (node (lf 117108257235091) (lf 3424585) (lf 8560118009296671146032) (lf 117108257235091)) (node (lf 8929043885775664726162) (lf 1080976073842098252) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323533) (lf 8855446056262632734764) (lf 130306155323533) (lf 130306155323533)) (node (lf 15503777959) (lf 7231952413996934955016) (lf 15503777959) (lf 15503777959))) (node (node (lf 119307280507017) (lf 3342711) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825639449) (lf 7527172381168909221904) (lf 3825639449) (lf 3825639449)) (node (lf 8929188018558074372242) (lf 7896125303430559924288) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946257) (lf 108861181181966) (lf 62129856946257) (lf 62129856946257))))) (node (node (node (node (lf 1204357) (lf 132507057856721) (lf 114359142055956) (lf 1204357)) (node (lf 8117414155484147122316) (lf 918813493921603600) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 417835) (lf 1080949682677350424) (lf 417835) (lf 417835)) (node (lf 134704470204565) (lf 8855401042256591503444) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 110510650499207) (lf 15638143161) (lf 130853024677926) (lf 110510650499207)) (node (lf 11611234443) (lf 116561320050772) (lf 11611234443) (lf 11611234443)) (node (lf 680003) (lf 1008893188419354654) (lf 680003) (lf 680003)) (node (lf 1007709) (lf 15838961772) (lf 1007709) (lf 1007709))) (node (node (lf 9346855575561) (lf 3260709) (lf 792723702961012772) (lf 9346855575561)) (node (lf 8781505959783715618958) (lf 864791194952532022) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107668906183) (lf 7084360459103108497438) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925315) (lf 8559955857719852957704) (lf 1925315) (lf 1925315))) (node (node (lf 30238650343447) (lf 3539287) (lf 1062950675720011832) (lf 30238650343447)) (node (lf 6936804533563976614036) (lf 7895891089861657165840) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 114362766901390) (lf 8265096203806836424750) (lf 114362766901390) (lf 114362766901390)) (node (lf 62129722466349) (lf 8707800026287440527368) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 2483101701) (lf 2007157) (lf 8560226080294565445652) (lf 2483101701)) (node (lf 1351717) (lf 878288798956634136) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 6641611576436974796824) (lf 4094074925) (lf 4094074925)) (node (lf 119311441748167) (lf 1107970729612066824) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 13624254603) (lf 2015422) (lf 114361557975096) (lf 13624254603)) (node (lf 130304007577771) (lf 864780749256523806) (lf 130304007577771) (lf 130304007577771)) (node (lf 117111747289221) (lf 963865988238589998) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510321741) (lf 828753601303609382) (lf 6510321741) (lf 6510321741))) (node (node (lf 114908697059465) (lf 3473717) (lf 891802894763343908) (lf 114908697059465)) (node (lf 35737416605713) (lf 954868679756480547) (lf 35737416605713) (lf 35737416605713)) (node (lf 8560262138234951729288) (lf 7896125284738862252062) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443580645) (lf 127552476479496) (lf 16443580645) (lf 16443580645))) (node (node (lf 118209782161559) (lf 3539297) (lf 1062957272789778500) (lf 118209782161559)) (node (lf 93696104703966975552176150) (lf 7084261372214724771856) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12396644407632368042000) (lf 7822320306140008218676) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507057627309) (lf 90169349013516) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 13221666949) (lf 16443547861) (lf 8781388851895389683734) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 954846689523949592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309023) (lf 7379517368183718068248) (lf 4228309023) (lf 4228309023)) (node (lf 48934106603593) (lf 882790748645785614) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 112711552868493) (lf 3178761) (lf 127556637229126) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 1080971123556745246) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13490512007) (lf 1080963976596946998) (lf 13490512007) (lf 13490512007)) (node (lf 70925010280529) (lf 972878684984377400) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 12013723795) (lf 3195205) (lf 828753599491670054) (lf 12013723795)) (node (lf 864788446912544912) (lf 1008916278633300040) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 59928551661581) (lf 7822284272944942678060) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986798663) (lf 6789149491433807593480) (lf 7986798663) (lf 7986798663))) (node (node (lf 48932092846103) (lf 3244399) (lf 8707908156658962727000) (lf 48932092846103)) (node (lf 9076626847213796245654) (lf 7084360451406527102992) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085556881) (lf 7896125297933001785398) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974511) (lf 7969786150348663422988) (lf 1974511) (lf 1974511)))) (node (node (node (lf 11208302727) (lf 2023607) (lf 107763145932836) (lf 11208302727)) (node (lf 7046897703) (lf 98966516031540) (lf 7046897703) (lf 7046897703)) (node (lf 11806492703664705601592) (lf 8855355973274968883224) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101272279) (lf 792718756635082774) (lf 15101272279) (lf 15101272279))) (node (node (lf 96216999387275) (lf 3522833) (lf 15838740588) (lf 96216999387275)) (node (lf 105015240155303) (lf 864786790463569966) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729259986953) (lf 963886878959517780) (lf 57729259986953) (lf 57729259986953)) (node (lf 942183) (lf 1071984265065775208) (lf 942183) (lf 942183))) (node (node (lf 99516339658901) (lf 3440973) (lf 891809491833110576) (lf 99516339658901)) (node (lf 64325255864357) (lf 1008922871206674499) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132676) (lf 7822230230848925761582) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145191) (lf 8560117987306438590472) (lf 16175145191) (lf 16175145191))) (node (node (lf 119309428007049) (lf 3416479) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719513) (lf 8855337954478412857360) (lf 106115288719513) (lf 106115288719513)) (node (lf 64327403610133) (lf 8265096213702441074752) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856913457) (lf 135249460641806) (lf 62129856913457) (lf 62129856913457))))) (node (node (node (node (lf 1204359) (lf 1085498367919587536) (lf 134150351650836) (lf 1204359)) (node (lf 10551960982613777399822) (lf 963849490866397200) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548459) (lf 7379409281792660979736) (lf 1548459) (lf 1548459)) (node (lf 9002984002601856041108) (lf 698139315229851656) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 110511187370117) (lf 1108019664322756792) (lf 107763951239216) (lf 110511187370117)) (node (lf 8633859947400709554314) (lf 123155772080195) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728707) (lf 819749700650844204) (lf 1728707) (lf 1728707)) (node (lf 680011) (lf 1269888) (lf 680011) (lf 680011))) (node (node (lf 44531361898505) (lf 3227943) (lf 8707691955289546227748) (lf 44531361898505)) (node (lf 35737416622125) (lf 954870335600754742) (lf 35737416622125) (lf 35737416622125)) (node (lf 128107132035269) (lf 7379517371482252951582) (lf 128107132035269) (lf 128107132035269)) (node (lf 8929278100447367282850) (lf 7231799291609604079624) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 47832447049751) (lf 3342681) (lf 8560181070686570725444) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 783712106733486096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1712209) (lf 8855446057362144362542) (lf 1712209) (lf 1712209)) (node (lf 13429720636300764741676) (lf 8781623031379431981064) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 4630618117) (lf 13724904574675183108148) (lf 91269531746326) (lf 4630618117)) (node (lf 55528894341157) (lf 878300893584719896) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581245) (lf 7895990173451506008088) (lf 1581245) (lf 1581245)) (node (lf 119311441649815) (lf 792710508485935116) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 42334217674763) (lf 3162371) (lf 135252279214136) (lf 42334217674763)) (node (lf 103915728511141) (lf 900806791725080606) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412634141899923931268) (lf 900818891990171700) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843421) (lf 1044926383417786406) (lf 1843421) (lf 1843421))) (node (node (lf 114910844559501) (lf 3506487) (lf 972867688056160292) (lf 114910844559501)) (node (lf 7583834161) (lf 963875879145463872) (lf 7583834161) (lf 7583834161)) (node (lf 7181279307) (lf 8855446048566051340318) (lf 7181279307) (lf 7181279307)) (node (lf 15906676933) (lf 135249057988616) (lf 15906676933) (lf 15906676933))) (node (node (lf 6715326495144419672198) (lf 3178857) (lf 936857582734803014) (lf 6715326495144419672198)) (node (lf 105015777091751) (lf 7084324422609508073488) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101206733) (lf 8855355988668131672116) (lf 15101206733) (lf 15101206733)) (node (lf 8855504637150434525356) (lf 107761535320076) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 1006706695) (lf 65427854778423) (lf 828744803398647830) (lf 1006706695)) (node (lf 1035927981531652258) (lf 1008889885857701912) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953575583) (lf 8264961083723387158552) (lf 12953575583) (lf 12953575583)) (node (lf 48934106505241) (lf 738675560972320788) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 6346382602072256233604) (lf 3326217) (lf 127557308317776) (lf 6346382602072256233604)) (node (lf 26941189316623) (lf 864785697394393132) (lf 26941189316623) (lf 26941189316623)) (node (lf 15503777927) (lf 963875883843240000) (lf 15503777927) (lf 15503777927)) (node (lf 12987084341976450695248) (lf 972885277557686299) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 46730922074131) (lf 3342661) (lf 7969930279830390702118) (lf 46730922074131)) (node (lf 1080969475564880016) (lf 954875284275494988) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 100344827939107644646129676) (lf 7896107278036934131756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577798375) (lf 7969741112153366380552) (lf 16577798375) (lf 16577798375))) (node (node (lf 48932092846089) (lf 3195253) (lf 1099008060041363564) (lf 48932092846089)) (node (lf 35737953558581) (lf 8855247882485865283600) (lf 35737953558581) (lf 35737953558581)) (node (lf 8855446076609772716176) (lf 8855401025763917086774) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16040943791) (lf 7969885229540465754124) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 13355835527) (lf 16577880279) (lf 127554355527716) (lf 13355835527)) (node (lf 7046832165) (lf 105563585773603) (lf 7046832165) (lf 7046832165)) (node (lf 106115691389105) (lf 8265105198911463276568) (lf 106115691389105) (lf 106115691389105)) (node (lf 14564384921) (lf 11141341222) (lf 14564384921) (lf 14564384921))) (node (node (lf 96217938927759) (lf 3162391) (lf 16375611508) (lf 96217938927759)) (node (lf 131404458762415) (lf 1008901984982138926) (lf 131404458762415) (lf 131404458762415)) (node (lf 57730333745221) (lf 1080981568782991446) (lf 57730333745221) (lf 57730333745221)) (node (lf 942147) (lf 7969624018563054534664) (lf 942147) (lf 942147))) (node (node (lf 117110136316053) (lf 3178833) (lf 8707836077074692112432) (lf 117110136316053)) (node (lf 93091568025198314593337364) (lf 1008923970718318659) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854107422429315212) (lf 7084369475098456277038) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175145161) (lf 7674728314962298044424) (lf 16175145161) (lf 16175145161))) (node (node (lf 972878684850667656) (lf 89620667826192) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416622745) (lf 8855401004873196158992) (lf 12416622745) (lf 12416622745)) (node (lf 102762974726248130400632852) (lf 8855446067257749012544) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 6789140487533087719438) (lf 62129722695761) (lf 62129722695761)))))))
set_option maxRecDepth 524288 in
private def p28882 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7ea311c1e70151187e30f86a50c45255e2fa80430cd226644ce89f51352255c4f684ab0dea219a98cc8710e3d267e0a785f5034619a44828945133d130624c84c0a62f133498ac0f111da2592989c6c704214c463558648a5fb255c4fa807125f94c3e02185f5029e12ac0d1895511ff27cc47f45718932014c2b8530d8a861662985c7850f354b3e3b0849b0a2e4b3a984c2f924914c1e3888713005d15c62b984be8acb15c42b286b085eb1d5426642b785ea0adc05c829ea60b1afc1d0530390da1c7a1e6c06525d90f1e1e383cd085d4c06287878090d71d5c24992d50c5a25a443589a913d9257611882629197232c4ae52ffa5ee1c7a946d28d01254bf64b19298a5df4bbc04952fb8f121efa97cc3c304c54bc624c92f0a5ef15243c8528da51a255a434c20d0319219643486f710c94bd601c92dea5e3015c97852f38ec64932978c52309814bbe46f894512d64a62976c4930eae189c26752eb85f64922974c1f701554b9e23682268c1b004c01187430c1a1302972c60f030d4b8e90d8962a5c30b242b980e2a5bf124439785f309554a1e24d8511250d19d633a92dd8bca193296dc5f509554b5e248806f09d218b496a92d703454b663a1860d251147be24c91eea5af24044b352d58eae18b426752d383de01d405443d98ed601e427043d787ae108c1ec52d1808e04c494e48ed93d223b238dc71b0e1e4b3e31f84e0a59b004c0e0490193b22402965c52f01550e862e686e8873b0e8420e839ca593134c3245219810a4862963c5cb0dd94b163eb88b2a44f11ac91352c388ce22da0e3c0470146007407141c3838e007c0e1524b90ee492a960d2c1258641fc14090baa5870a141469074a5833cdc79682831e4d4afe7848f3d06f63c9a95ec22f00a2092295dc4530da2499295cc3ef07c20fac62a52b78a86165a95ad2b5203242e40e79048a56b4ad480881d720114ad60ee81d120854ace0a88184a5631bac29586eca55f106c45c492793ba249a495c95312554ab614882ee8c13182435852ab8166037a114c421083608a2954c107005d4a9e23183d0a54b05440e052a3818233ca950c15103154a7e0598112a53b02cc0715203840e480c358493b93e224ea088c46902210856102821493bf27d44ef429784660a5c017529b80421c7a94cc75b099b124c2665297892601c426749e393b2278a94ac1ef24a94a4e02b8186a52308c43b4871e8c77056431d85eea51f1da403b8260a51b27d446c496192c227cc46b498993e22622945c1130b2d4a2624c8525250f013426052138456484c12044a9892212a2264c49309914a164f98960a5074a0c942909304ce41fa942c27f04e641c2941d073214e09b484552818d521abc2bc527f80ea029293ec07324f701e42cb5279810a165a93bc4910e4e13ec25452758a8615e2939c82d0d613fc6939812702323fc2939cfb102423f0a42dc85b115949c60a8818681d311b445c40e581ca0054074526f8b5204aa932d2650db949b644188b6a4d7080c22b8197043949a62309252908f215c423871ea4cf1b7c932c47924c726cc4da894e844f081c113526188c222dc3b2843f0d7e22bc3c4818ea4bf1b1442688b0a4bb118445c525b8c6649664688910a4af1b24457448d8a921f7445c84250f21063e45688af10561cf438f41898312005c0c7448b845e012c3a2838f049d02b6246841b091502ae05680130155495603a80aa9187015c25e48c18022230c4604563816e158c071525390da22da483c9f1120d494623588baa49f1ce425d524d84620f04131524b88ce22d2309c6070c261ac2924c2310ec60982923c6c30af9491642a889e9337126c289876109c1231e463899b0cd1490e24c822f00b200ba920c5e50d6148fe36186b091f327d447c49d593e62752465c8cb13c9190e2c186430d61396e72d86b0a47b1d1c02c84bea47726a44ae5239903a0d7a48dc6250cd1233e467891a8177082c05d523785ee0bcc2175235818232aa919c9d9133548ae35e85430b7e15e246ac9150dbe23544db490da4562432132c2650ed21db445d52318eda098a917c23104c948b60a881bea45727e44d55229830205cc017416f82de05f401742138d8e084a088c207022208a290bc205242d489e3f388b8a44b08c43b78264a44710f4244522192b223964f488e4a43f10fc2445215840a485290ec16712b623f64ec88fc939b27a44e6521b93ea255a90cc76f04c526564d5898f93f2263a491c9f71245264e4da899491a323444c949db840a276a90bc6cb242b10f410a521392ba26a448c457f8d9215fa908c95713ea266206ec6cb01b9276e36689daa41f255c4fa89c0979f0d0c1968bce93b7112c10a48d391a6276a906c233046a10ba905c29505ad482622487bd1161481e1369086a3e3113c8f8520591a623d4095520382b2089a499c9f71265480624e849f0d6147fe2f18632a3fb0e0c8fc51fb86ca47e614a8441085d47de0ae81e0a3eb110c0bb847ca3e708541088443031547c61b183b4a3df1d0c260495191aa2542498c9dd126124b64fc892ca3db054401751eb840e08a28f4c5e50c39479e101834308a611e410f91e5928e478e4fc890c81bb081406e84470429084e1028179042511f6102821288f711f4202847a8dc7080c368845304391b8637186930dc147861f3844f08f5) (q (ReplayFast.packedGroup 6 0x259c19f8901265640929ced391273a07cc83d93812006026c5f98095028e166c9d192d520e14e8e83c84932532258c9d0c069045a40347db903d029e00ec05888c0a73b41ec9c0939120064e5c03b939d273f4b6c0a3539d81362fce5f9939ba0f24e6683e862920794e5e8389395a0ea09dc83f53938c2e47ba9c8c079270a1384381804d261a12fa9c7c84d0c394d8e03c89f8a0070134801873909821a249b1538d8eba166a9b1d36300f24d8483d5363a006013439c84c10d12400c9b1907aa7171ce49c4c9bb0b35400e83d900300f24d92801d07b20064d922a3c54701754e1e75586b0a007013404d907b09c20f6438184c1200607dc9bf50038d1207ec30b889e9fa7154c25446f18de212a204dc09b270d37a639a880d0f01026e80180751fa627e46f48049008e013404d907aa00701d47e989f91bd2013400b907b224a07bc8f95001a006139480048bf917e25529c3c0751bd2005c8f9409b83de026c9b893819fce046c7db537197e647ec9b689f70c362fd45f8865520f93f4e6f4801700ea47cc03a81ed26e241d248fc91f04ad3f3e7e984fb1f9d44a628284f9225137a66f4807527014e163b384e0a00b40142779002a707401427d9000a20f442c27d9106a70302a40f69074a6ff41fc282907ca6fb201c3fd9142a6f70f3c83853738aa649da6f4c3dd00ea41ec05492d303ce41f49b889f90b3647ec9b0936d13ee4dcc4dd9073211202b436b84711bd14dce806907d07ba1ce439b90770c360e7484285f506f236da9b8d07f26e6166c9b892d526f30a248395377807623029bac6d721114dce8f8907f26e309dc838536f82a247ca9b6c6ab0b2d4da68f89365a0fe13bc83c536393f24d8683e84ed20f14d6e063802ea6871b0410853338d7a1bb2997c499005e152c2cb530fa61e4454137910aa61f09dc1449102a5b7166c96ac2fb22671da41305125a24a44cc2729126a24b13e42769124a4c311b48f551f38382071423291eaa3e31dbc27049f98ec213824fbd1fb0dd127d60e8930e93e748049a1499f83a2267a4f8c08126c927ae10291f293d3148c999486b80de21aa132c23104c9277624c936893b301f49b149c9808e4d824dec07326b526ee3ae9338936b1fc499749b389264b524d4d26124b9086e101821a843f080c10f424184560902252c4910949129e24884a6895b124425649a787be47c210ec2030439095e1168256899f124c26744d1892613424a9c4ff25b524564a989149217254c48548f792a623da4bdc9b5136525164da897a921326d448448cd928a233246fc94511bd23264d488c892d326a44b449039352240a473c9a911cd25e64ee897891eb277447a496f93e225ba49ac9f1126923164fb88c4883327dc20c497593ee25d23c3c9f90f0d250e4fc8942927327e449c49a593b227aa4c1c9e91305238e4fa88e2917f27cc45f478793921e1a380c9bd0e01268e4dd87008d47269c35149a1934a1a8a4a1c9a10d4523164d186a28833250c20c4011918a004245fc8bf002123264648010919b23340085313840a4c4a17ac06b05e94dae36086e88e37020c38d52cb83ee4b2a1ecc49b07b10f3627a83cca51f08c4947463b893e18ea94cc0712531230e24c88c2a49f1264927415b8412056a14fc233053d0986118826084bf08c412f420f840a083a108c2050421085e102821684a308bc128424f845e093a125c22f04950936117824c84bb08c412e44bd893212f2261c4990985138624d84e086df08d41b745ef893e17ba124c22f0491089610382248447081c11144bf893212fa25dc49909750f3e04083ce93cf1dac4f352f381024bca15bc233056d4c2603e9308a4db119c9365225810a489291ec499247948263649208a6d315b425f5367885210941e953658462070c07f825ca4ab04d492a5363826a029a9b0c13b014503d607a802e85b701dc11882f904c10b5616a841f05b54d7e3538598a6bb4b7c908866ca6b704d405153598fd61dd29abc13525d14b6e02192daa6ab146424d863d07b147ee35385968ae31cfc2b8430b88c647ea182c1570389098e03b8231251e1da4182830b04c54d4e4d686daa6a301dc97c4921928a2482131c263269f0eec21752d78a8615f2918c14f25ad0f3e11883cf24614d364608962a6971aac328534985ba03c21e1c23107861db412f53478a8616529a2c23104c609841dd9236a5f308c497c498793ee261a96dc4910e4e4b6a99ec49326794d0e93986b102b217ba30ac2c906c1182630a86088957124425542b78f1a0ada9a0c74f099948661189218a67f0424017533d8c52133a90cc3c124314be63b692f8a6771f9c928532b829e07440d152cf83e64caa4f7c083259d181630286b093cf126c041864709c126e6361861c920b002c078400d8ea61e1443389e713de27d44a289b9120a1c0400681a2a67320543c049cb93ea272a99bc5430d614cd6975859aa667013439c92890d1202a2998c72f0bf220fa474c9f311d1275e4f489d6a65f0a9c396855726154cb60fa932b809202a2978c73925e14ca608180aaa5e3183c978494193f2250420c532788c21222992c14f03a217d40218166a6474c5417a531fa63e024a990c7350f1220343df46f18de2133298fc8df128a25ac265c4930995255e24881dd12ad4c762488956a63708c490c499d8cfe) (ReplayFast.packedGroup 6 0x7c03a903d27364dd4335866703ae07442f885f320ea40340c58391210916de83d800b09c64a644b28983183e1d245f985b70a9a154c2a88fb72102071e16481c68e93138c297907d2532259c91981cb18e2079c81e86290e9131c69ba866d0cd617cc2fa8627205622148164c1f8a4e41da526c00b00d2058e28d907880d301a40b1800b20f6307c83884e31f9e41e494c9285137e41fc83b8727149a1dd260fc52520f901a60348fe697b34bb43138e0a80d341c400581630ca614c47e7939500d241fa48fc6bf115101a648f800b09c641ec034804d022a4e040519079003a4a649709285210226fc1de4069a0f6002c271891f00d201343298bf320f24a644b28967130648cc2dd85b70ffe15349cd908117b2199a5f9d37520f501a603a89c9270241e4249929912c62594476806881df17c4261873f0e8640a42fb914880d301a41168fb7016203bc10c81c1254a05349bb900c97b31cfc2f884c2923f002c0f6891e957b1c943ba491f8396194c271907b20f24e6c94c896724661d269ba866a877b1c8c3ff877482c7058c8384195877a07120b1c00b0a324e5483e800b00f2138c83d819502c627249c0907f1f6e026c2a9895913064dd42db43bb872218620b1c1ed03e641fc0e5903d201a010c4a985f5029e256c47e8162832b002c288907683274a1494c40f3a01a41d40ee907c8017002c03b83bb015602a402391f1273d026e01f937280173f9c838800b0776026c3a480f3207a4a644b589210eb601ac0ca8225034a0e8c0c949018e5e12aa0cacc71032a067c0c9c25705be41ca005c00b26c641e2079d07101360eec3a4800b26c641e4035907b015604ec08a929912c6259490d88ed01e6064c11281a5117f21dc96141a5834a34cc0cb8dd2834b066c0cc8d1e832731c43168629210e222c83e40f39f6a02c407882e720ae26ec390873920a600fc7e9400b9fce4a0c838809b07761d240c980ab022a22fc09d9079123e019c94c896512ce23b44809397157a03bc079800b016209540d28fd10c5a223c7ea4abd8e9241ec94c8965130641fc0cc8fb70b3629342dc8e0d0aaa20448404a4d900a422248fcc710c5a18a49cb9087111e41f245fc09b207906561128c1e83271d241dd809b20f601e49c280ab01520454018804d008e0124112903d00ce247c0c98d33157e065455e80b11f6d064e033907f20e2064c0cc8fb720ee08b45a980b1117d247e0338a4d20e23edc84193a101620b9c47580f08e930eec83d8749123e3fec03b91f117e6400248fc74917b20eec83d891f112e1d2483d83bb123e4d8c80087391ffe09bc9c48ffc923f40149c1807917e51d261dd874900ee47c448f80770152011c0559335028d247e3a4807726d241ea008c01101e11d2648f8bd9112e1d22812c04d1b231ce425f4749a0ea247c3a490711b2241ec9c59390a00704848394fcf8ea21d6c89a491fa0f64d943a4c3bb013641ec03c83d913f24e1427087492006019c05480ab009a011c08a91071f9e02c481282e7204e03c41d788ed123d409e8a284fb225d40968a184fb2259400e82a8bf3809a02a25ecd07b26c201e44fc937e87770eec0fb81f52732400c5ec809b17e641e4448839d207a4034842902506f241d2812cdb90c5a222c8434bf383ee011c9ce932b02764de2401c43d08f90eee7f383bb2732400c5ec809b17e6025409d90250ec6098483c903d20fa41ec314859b0fb638343c0907310061cd4840502597b2026c801939917e604ec1dd902503e641e481e907d0c5247ec8948e05112640342fb9084a04b41c483a8d9184de41ca1ddcfe71b22026c801939900ee2fcc5ec813b26f24d440f98231008e072c2cd936d0ed24a3c4ae87db07460eec1fb903d02b6019c9979079204a409c89c913d2462449a9bcd07526f241fa6c8cd911fcd382e4b392330cd536469cc900317b2026c5f9813b25052fce83d859b13ee08945f993a301da4e6c6c88e0b0fb616cc70653a3a73634ca9cec1f7272d4e6603c91f113f22f649cc813b20fe41c41399072a73301e49b8c047014d400e83d900326e24e4483d532b80ee029a987cbe7033e2ffa894d36d1126187288ed30f223a4414139911097b33edc83d8bd9225207dc9cc939d20ee4cac2a981f520ee47ec9b692751122403431090850bf23802995cfb720f62f6489481f727324e7483b8553265522fe45f9372a65741ec9c0859b23f649d49958beea73b01e44fc91f1272d2af60778abd00214e669b89391a0f2139483b537180f227e483b84fb20fd00464768010a0ab415427d9052a2533f9c83d937126c62f64894809b23f64db49ce87370c3241f483c9077210a4e642f98e0497e317d45f85371a6e207cc83d938127462f64894809b0b364cac5f9537197b24e8c83d93812252026c2cd93712722051c9d3c2fb251d4e964c18958a7472f6404d807923e24e440f99396a72340f483e806720fe403483b8fb720e2254c0a7803b092202c411688bea253449403c89f92252449c27d913897b33f9c80193910e724d8c9d181f503ee4b6483d93810b3626ec0a38bd8a7474e4439c9003273b41ec9c093630136166c4dd814717e54e468019391273a07d40fb92d90b3641ec9c08bd9265702540a392d5272d2f661ce8bd920ea40341bc90849fa33ed43148fd0a04b18a42658de71c1a))) (q (q (ReplayFast.packedGroup 6 0x23d448952a583ce4a929b1c73b26c3012c1265351a69a146c0db80a8a69b146c9b153018e724c022c0c15103d6013c2c051ed80f647b299ec8130f0124062fc8900861b01f41864869809e21a40c6920d26b54cd601a85011f9d49fe3a3927ea29301548a4482f905e0dba434c04f10d14cbe3a380591c194ace130830b12b94936040924c872701541c98249088e4aca98cc0550e8a0e5412752e180a612f296dc74700b2130a3c7c78f053d4b0e35881550bdd44be17c912ea51f0e3c127527f80b2130293bc6370d6148e630788c293bb1ce428f89dca46301647da522180ae4e4a4eec05313b9484639c9078a41f163c35851498e7645161c6824ea2871ccc2544fd38e663f4a89ec81d0a3e1e022a2c5450f2144d63b08780a2670d941ea512f82720d6a0c9c19311ad44b60429344a25304fc40e8360a20f02047da5085a0fa4d14381824f049a0e0c15a9237085e0efc12e507d857e0e2c12450798a1e12fa82bc76f04c1415615a842ea0a70bf423f9238a07b00cc08b902d80be0bd4815c96101250b2e1c582caa05301dc054502783de49fa806c443041d4016297804b25a5400e3a2824ea0030d9423183d49fff06a414b4ffd80ea07b40544ffb809601dc7da4fd58e7609327e8c6c325ad3f3e2fa84aa85970b2c12444cf8c5213b42674fb58ec61cec706c95d04c2093c185824c9c1720743c04dd38e8e0932699d3a70b35347e160824c983f07445f9c8650c52231e4638966949b053c058803b14992f6603a81ed01452936249934d10c927de0258248938b23344b584d0938701dc051497f87ae075c1d38c5c90cf01e428d80a68c17013429380a68b0318440c5417782ee110c365847c8af715ec353858081eb054407a92a4861b0c3489946058c161812432c06f26791d36421871e8de320a496f8867134a256a001c0031fcd16d601f85530b69185e36e88c5135916d62dc898112fe486c94286f0829b01ac17a82e3262903be3b6826080d30a7438f400b8d561662001c00300d641ec0348077001603bc0a6935109c641f4843852f0a4a07dc3ab907f20ee13343938963250a486c4df809b0eea3edc40389c920e50bce3578596841b4b8c17a414d81de000c035907b00d2002c03b84e320ea41f4297852520fe41dc3a78727099a0a249429073137e4b54526877481e7185c26140ef8006131403480770016138c32980ef094214c43b1895d07460534079935105e6421a0a6c003098a01a483d807725b6400a079c00b00d2000c262907b00ee194c07784a10a621d8c4ae826100d608c4271907526ea03cc84383cf041a40f405081d7029903ce83a865317b2072c0eb80f326de40f2179c06b25da189c4b389a510c905362cd89f70fbe29840a6420d8b3627dc3ef8a27029b1df498c40ef81de002c83b852720fd03be329800300d641ec262806900ee002c27187710e9e14c4266804d12ca259c9428983246626fc1de820d26a2053408a9381014642048438573039607cc31380ef0cd1053683d800b09c60bcc034807720f6201c0a683c7898a166a106c74f00d6133494289bf077a259c919804d0ca601dc106811520064e0405190810ae60b2407281cb0e7e130c0bc85f103f619a41e78627210d0836106828920e908363a7806b099a25944c1820d0fea0bce9ba85ba841b01dc841814da5aa41ca001c003078e41e2001c003183e41e2001d07920f60834403812100d2002c271851105e6000c2dd898313860a2483b87270eea1d3483a9351210d000e288876f00ee4c6c13084630746126c4038121063608c473e907700061f6c144907524324d4413183f9207a421c31584491ada0cc46fe40038e4e0b742718d3321060c54023874b05361dd401789c1137e053490d88e911fe254c806936f207a019c07880030956198c68f42f380d2083498d828907f641d2106c00b041a0bcc83c43c780160bce28c907c841b01a403b800b09c641ec5f9811520064e0473e907925aa272428d85110ede4c6c84181cb20fe41dc13083a30e961fd439382dd05e61dd44e089bf1386271490d89d5130648cc4a987c7201a1e140f39081207a0b240338dd30b6a19ac2a6862b01ca421c10683c69ba716a439389c1137e486c47f9277094a001468fc65503452fce839800b17e6347c0348077139241ec005806900ee4b54699c4e320f2144484190771f6e1fd42dbc09b0aa616da5f9c06900ee4b545f9859b183f307c0054d1fa0f2307e28d907e97e7002c034807725aa2fcc60f806709c641e4288908320ee40f43a5872703ce40344a98c71a41e1dd260fd07b001601a403b92d517e6027c05080770462138c83c849b0a221dbc841907704c21d2c39382dd0eea27044df89c3243623a44c1809b12a603c42dc8fb7201a02bc2a6802f02d603825f9d07b149b1fd4841416388be1222034cfe720e241ec034900302c6002c2718a4d0a5e149c839907720fa01ac94c82df12ca23b4078800312c6486c96f826f20ea224c8424a4d949a09cc83f4a4d80d241ca3a4c72d016200fc15380c5244212a20b1c00b02c601a4941466d8aa249da333d2770b6f4e942dc406980d23f9a253c66d2422129a034d07100d22934005852f20fa41ec00584e32532259c9198c1f0e92258c471851b0a5e199c2db813b1f6e02c401f85530185199e9c080471392) (ReplayFast.packedGroup 6 0x522c2bc842d0842109c168946520ae0c5471d8e4302062f02721cee304fe3aa25afc02f09361652333c2a11302199c7214981809650e2333c23129162d7c33384fb1c920a8c75746678462522c5af820904162604722849b005e00c471d81270546154c757937d0ccd38ee71d827f1c912fb6357946705be10b4213876304c2257418a8bed0b29390e72382a320f52d7e5af8e4297db109c215934d0a364ca41fd81b728fd001e2a98006969b39f413d8e8685bf519c7418e51169a0b7ca3294330e6a511c9a6851b282a1e0216fc2df17da5222722c6af0d521ab472282a3270d52262c98e8c85bf10842168b4d05a2519c7418e5129120b7ca1986af08421aa439a9321250252342cb5489884e10b4187820514e25222a46d3e1250d5226a339489291708241058499009a00baa44ce83085a10845a682d11ca21abc354857928664c842cc4bed898a2d34741946528663944210842d169a0b44a3386a926424a04026852727c24f2a5afc2a31d512d36748820b0412490c35786a90af208bca33804b005e2fb47418e3904160824117804b005e490c74486a90d5a154c2728b4d1cfe09cc1378e951d0e14bc8a4861b1d2639742fa8b5e97db126c7464981898a51922dcc209041651bc9218bec800f139401f85b90b6a260400388e30189395e7728e57061a3ae273dd2f31cf5521e39a849b0f124a4421586ad263621c4a42c8431069520e118947ca903109c45c547f90fa0f52a3ec73508561ab43c4871f1126223441a547b8e3e51e642188aca8ef0a1c76c4bed806600e472148c78bea231a5eacbd5178e2efc1918bec978f0c7c1968bc697ab2eec5ea8339179951d6210842b26ea50e402a839aa8e7224c4565471a8e213d42758ee0a8e33b742808ee6a8df00dc0198e3a872b01541ca5467a8ce51ac74a546d910e22b298bc0b1262d51ae21388b708421aa4a34c8851159519e741828b1c454bee39f92faa8cb1abc2ca414d816204640a6546380d64c5a97dc56b25f55186104820500aa061aa2fc789252151761368ea4a8b7194c10486a90d5a082c76483bb1cc6186c2fa81d114b2295401743bb8412081435486ad030e0eec0c254598e7e512aa2bc7891171515610482070c7e0702a29c24305a15146032806300c23b2c75a92191ced513e14682851d8a4514752544d8e7e1474a25c56b097d4c1e104820b260d51263ae8594a88f1abc3ae87610b29511610484270856081c0e081c903e20f4a5e0c1270aa62f02a21c3f512b951060588119018950fe1028ca28e93155c3a4543d93a248ec254543ba87601640268e24a87738ac0258ea8a8631b44a104ec18416081ca18463d8c7a0f52728c4210d5222ba16fce5105c60b7c7604e518d5e1aa43568e5105c2396aa1cc209041609341178709005d50de2298476a86b50cc293943504ce09f471354359d4609c47125433a86609fc1398ea2a8673abc1338ebea86304dc089485b8d8a111442d48c78c4e231c976542f8ede50b6042932e8f5f0e3c12547a58f4a1ebc38f542b8e7e1cf430c514188961b348a088af108650a24a5c93b1295505e4ed804f28110e561ca9416a8531eb43d1871e9093212442c871ea84f06c411341bb88ca06ec1115425825623dc4db54238e86488426080db042d508610f82b3921a1b72157c2b308120aba9a5d34b0b39507e2e0930ca34f469c7ca84eb23754bee40792faa83b1b1c42691408c7318e4358541b8cee1ba22ffc5e30cb217faa04c6cd2811503e21a831f281d50663669141889622b2886cf51228209e488653dd8d9a4f72a0bc74504a147d636691f4862f21d445b4313862e1094189531382f24c4aa0ac8752589504e43a933aa8230c74a07c291056150363ec846b1171502e06a89daa813112c23e54078896276c2b79256a58f1afc96354058eda097aa01c79327f9056e2f6815aa77b10fc35f93bd115950062008486a7d310049f453ff8d7e4ff621f88aea7f701f412e53f988c2121a05dc54b01754fde3a0824ca7eb49dc2ce53f382aa4fc641885eea7df1b049d853ed87fa121a999c741049517562ea93328db3157434c86d8a7d7170c0a353e9887a121a9f3c7450e8222c29f2c0d5242d4f8e44a86eaa7c3213445653df85220c8c15853dd889622ba9edc5430aed4f56491893327a9084e2258212a7b302f44ed53d78fb2492a9eac2b1082e0dfa9e9c84f11594f3639e92fa8f63152c9e647a78f621e9c38f53d18d821baa067c5cb0ddd032606780c8a79f0a541a381030fce11ac18a447587d60cfc23a40c9819200ba9e6c0f901754f2e39f84c0a79311249e3c6bf11594f160bf861ca78724ec48853c18ed2097a3edc7db06214efe1359150a77b11842438889116d4eee230843b09124ee64ed86cd059222ba9c5c43b068a4e2a9dbc0d313b54ed626d871e876709541d953b3880202b29d8c5cd0dd94ebe34693ad8d7e1baa9d5c6bf27210e8632983a0a75305fc1cd53a580fa00ba9d1c6c127431a34375539f8b9a4e7635f86eca7371b0496353998f6a22ba9cbc89511594e5622d83f9090d4e4e34c855c8307060c23e53918cee1baa1a5c34b2717117424453838d82200a9c0c68126ff1aec37553798e8a092a9bbc0d304294dd639d824aa6e71b0490a536f8d8208529b4c45b07ee121a937c0c101da0c8410f926f26cb)) (q (ReplayFast.packedGroup 6 0x171c357804d0d52011c02480130b6e0b7c2bc8eb485bf0504055852b0a2a0f6212cc8190e6a1efa04ec8190e6a44d2001c05d0026011c2db804900960134354809d0156000c12c835127164ac413080ab1cfa0b7c2978bc084b302ac2718013008e16dc024804b009a171c1af82dd1c72096416f85190a5e14ac7468e9528723a44037874f1c9a046c98b42df9cba3a2435486ad0c360f6474985150bea07447488b9518fa16cc63d42599cba3a2473e84210d5210ac35682df0e7a0e7c3108e9b06f617e43458c4d03a23a4a001c09d00ba0124023804b009a004c00185c704b1000e055820b040e4e2c0898a190a2a146c82b84d900052866103820b022616dc0558a190a560bca50cc0ab0d5e28647308e5f0a5a512250cc2070416044c35793a70b390966055805d0026011c2db825906bd0f6635681910c961aa430d8e8d18f23a4a12cc05d0092012c02680130322109c215877907b22864201825907b52866210842b0bb7213c1cf43d98ed64be444785da813b017400980470b6e050404e8135069e0d1c1a983d914320644213842b1112213c20183db0ede0bca1ecc05d0092012c026801303221084213842b04c238ec16f873d073e100c76a83db10fa0f642edce5f1cc10b7e00c801b08421aa4a3d405d83221abc21086a900ba394c16f89bd1d5602a44e480a31d5a171c75d85790bb61efc1a39473260e09845e08e7c8bb7082410585da9d771ab4293852529161444325823100072f040014eb588421aa43df873d11593ab6104820b0e2e1c640174eab80f20b7c4de805d05e52f0673f826d1d290b7e02e8ead1d56394c02e81910d5a02a405182df02622f04754851b0a5e192c1dd8e610006099ca2d8ecc97831abc104820b04622f02755ce5300ba3ab4054948b04623aaa756c6af24f93aa6a198ea89d57149ca1a8ea99d9e517475a4e5380ba1abc3a08eb9049a0b3c93e85b680bb017409e81410b6e01dc21086a928e64df263cce5d18f23a2202ec5d303221aa435680ab0146138c295852d0a2a017403980770c960eec30d8e611cbe1d0475c824d059e394c7718e671dd231e47784e53845a1d441398e531c7a3b347658a4d1cc5397e35686a90c3606443258e5f1d523aac63c8ead04da3bc2755cee904da3aaa754cea904da3b8a72fce6704da397a75cc2c327ed398635686a90c3606443258ebd1d763ae47308c798c5217d40e88c78a51f1d1494754658e76382aa26c42d0842081410580e101ca0144169544b89d61332a23c6af26124bac2ce5371827a4dc2a21c209041608c4042802ea87f4b542cc54398d5e082c103811306021652764c6850a71203617c807d25aa1abca1f45c78d5e20342e38ec9103650e417c943fa4f61652a1ccec90b8e2064a1c8135270e388aa1cc5c71d9220641058207270e3a5473f8e2300e6044c1a4898104da39f29c3ce9504f239fa764c5c7101a3b22972d1e508ed3b262db807f0d5e16542db807d00e6388c40b8ec0901f3b3c27b8eca8b8f2034407881b102e171c97285cf0b6e004c9c38e231d923a529c3c5d300f202ac0fb86669d93140c285828b1d92513476652e5885a109c18a8e831c9a38e474c8e9504e6053473f927b1d193b86281850b1dc149ee04290569ca3249c4a6480f9ca22036972880d101e20442db86af24f6388c93c8ec0a4f71abc93d537d9d063a541398e7ea5cb204440685b700fa01cc7608e229dbb082410292e49dab109c2158403111e0f6a760cec11d6a0a2c75f4ec184e209e47674e578d521bb2728c6af0b31391e01080230eba51f22a7c54f128539164d586da9c871e243b4842708561cd4a41929110e20f5271dc7350f012fb643a864896bf16dc7418e390232048c72680731c45286621086a91159199e50c866709d213fc7734a199dba3b8c2798ee08ccf286477445db8e121c2c01745d38e7e0134290944a8b6f16dc74185d3045e08c4a1945d3a8ce174c02586671c8a3a0a2e9c66728ce3a0c104820b005e0a2413f82730ba6028c38485da8ba7199c741820b041200bc13982890e124c1c16f94671ca210b42108b5f0ba60b441278e87288639fa5afc27304fe0a2405485dba60e39f473f8e87049e0fcc4ae45d38e2e1c242ed85d30f7d28662738ef08ccf3a542dbc2df28ce3944357842d084e1cd440b852d0f021d743b1876106223b042ce42df9ca20b7c33385b714322fb47764a19a8ce0b7c2db86670ed23a0c728895d14321d04025824f05120fd476a4a198b6e2d7c74145b7a8ce0b7c118948b1c76391c2db84ef09f63b722dbce471c760b7c333876904c20b747418e39024e1f04a3382312916094c2db8edd1cae1d3c03593168b6f082c10482df046216dc0178e830cce0c3471c81270d5e1aa4a33948b0af2154c0a38a188b6f3a0c71d88071ca20b7ca3382312916199c5f68e39024e16dc7214e479d0638ec16f946704620824105849b005e012c722c27f1cf9390e0258e429c77394416f86af0d52519c118948b0af2199c5f6830d1d0638e421682090842082c771855305e6126c017804b05a23abc151943e97db0c3435794870b2d2f06017849b0b2d199e5f6946705be08c474182090416199c7769465093600bc0258b5f84fe41ea333d46705be08c435782090416199c0258b5e8ccf3a0ca3382df17da199c35786a90462) (ReplayFast.packedGroup 6 0x7a47108081079e4b240fed2eb288e1abc4cd859883d300c43b181390d5e07a498d825f05f616720f4c1910842109c354842b28d20f52018c0030a2e38bc21386a908561ab471381e91c4200c470f81d1046e38a463c83d103fa09a41d38eb9079a50ec30d85f518b508de7108e1f1c5e0744713842708561ab4446864d07b638dc1d7862b03f23172018c00303d2388471385171c5e109c21586ad077631e4446864d07b638dc3ac83af0c5600c43338e47117500c6001888d1c6e145c717803100ae38ac11b86f083d3000c71383a903d231e41ddc0551d7107a600185171c5e0824103888d229207a471b8e250eb216e41d185c71c560eec11b80450026070431286f191261bc471a45c78412081402b83f5030916e63568207245a070c04186488753000c21086a907520f34a398c78879b016475c43a98006387c28b8e2f1c5608dc1e6889318f23ae400988851c52389c10484270856081c1e98e3703920ea43ac862512ad0f3611b80030a2e38bc70f85f5008638d439792df12b6278c1e6888d1c6e20a441c43cd800610842158c7907360f161619374846f000c28b8e2f09c6139c04e8e2c83473a5c28b80030412081c2dc81a3046e1d0475c82c300aa1ebc009803104960dc41e69387287638c47178e1f1c6a1c9c27f8fcf0bea256c47e923313c64c949988e21105238dc1e281bf0392072c48d43cd9d2e068c2dc8eb90026109c97c92d51175068e0d18e568273203403e81388347000c46589810346004c03e8e4f079a045408b82df1c910f3628b85b90006232c4cf8e5f13023bc40d180851dd218a427a8eaf006e0754030931e8347145c2dc80031196267c72f89811d5e00dc77881d500c21ab497c8ef90c9a171c0d188d70126138c27a91f11dd1068e31581d500c24a1447488ff079a3ba493d931b05ba0be41d18e4f120a068a2e3c0031196260410281150b8e393c08b811f1c923bb4164856f01c9267e10486ad040e02041e783c1243219240e441398272171a4c0c2851cf916e600185b9133e26045e0499f9c52267c71845b98006286428b8eb90586015402880130062016496a85b9103644bc7118003143231ec63e805f169a3bc476c8e491dc614040ef80b1022e024c81688d71dd223a49a4927a969b017c770828d1cca39047698ed703b6254c08b928c8b73286400992d51699145e0018421085616e45ca85170e823ae4161805504960e6c4488a19101a394a50cca191c62389c13b8e289ca71abc2dc85171d72004ca1f4c7d9db60a3477b4c7b9cb20a3472a4517972a16e400186af18f2203463d8e29133e145c7184c7b8b72000c5ca8c79101a1abc63d8517178131ee2dc8003172a31e440686af1302145e3a985170b2d31e663d8e251c4e09a47144b958b72000c5ca889718f12e5621086a90e822e5263cc6af11962034a1f86af24f2232a16fc20504160b7a5cac2c30f5e22b25a6c6af101a1662590c0571db9232e5ca8b211c6116e65a685c91ca6395c5a6813f18f21d0475c82c300aa16e444b889128e916e612583710416082492185b91d123a5472e8279051a140c73f8e8725f21ebc74e8e9b10522404465933098f3395c63c8c7d1cad394e72b80131d72394a63ec89718f9393e72c82851c9d397e73c82851ce5395e0018e22969b000c711881b1ca61d0475c82c300aa092c1b083fd084210ac1cd88911d0e0a3474a4a1994322d32729cc79112e14a463ec75318f731ec14082751d4531ee75b826b1d4d31e673e82851d292f0676c82851d4d26061468980972b2e5475f826b1d5d2e5613c82851d452d3676c82791d6d2c86713826d1c49286614682751d7d267e141828d1c49260671882811d5d1d4e40c87631c75171e105820705f2044a1ecc1e701450b7e16480de80bb1d04167824c800726042e3800300ea0824103881905be08c41e78763274e522c74e895d1c763a6474487530746138c297851b00ba3a4c74681c1254a189c0e5931d1cb9000e2e3898107b2000c4cf82df85be39fa4cfc351009208242108205084e1aa421586ad046201dc3b1948b12ba0f54442888b073218640c643d98006109c21585c71cde0b7c73f823100ee1d8ca45895d07aa260440c8e3b1116146c0fd83d893030b7c73f807700063a0c2db898116990b7e0018e8704de09a416f46678412082c5908b23005d171e0018e871d2a0a0c14482df9cfa0d4474140038d5a000c0e581f303ee07b416f85c704624be4a45864d1432267c8f886671cde3a347498e5d1d123a7403788c6933f08c4a4581ed03ee07cc104820b09c6027c983802f12ba126c1d18e6f1d1a39740378e891d2618a44cf4a198ec61fe61fd895c8b8f13642e342df80e601dc03c82df0b8f4df45e083511cf90b7e35785c680071abc00182df143201cc03b807900ea39d473b82730ff1286616f80030412081c2db804701524c1c4c08a191cde07040df83c500b92866754924d1ce639dc13f8e7893030b3c4c047f99cf2171e723859c89b31084354947285bf0d440018209040e39bc03a81c1037e0f141e08e7d05be2f021a8c04b1d710b7e356805d013a225c324405d8d5a146c29786488007017400980470b6e000c3c48049009a0b7c2e386af0d5215e471c8e891d22395c2a98e9908421aa44568e9f0ff2385436b88951d25000e02e80470006)))) (q (q (q (ReplayFast.packedGroup 6 0x213c22288ad0d4a38ac1ff87bb0f563b765508a9d081e22cc44d83690eba1c7a76dc29d25ed3b66074846d23d616348724e519ca2503a76bc4d30a653b56900818e9bb70d7484e4d979b2e09546ed426588da0992769c42505b107c63eb88b882d31ecc92b416583e2089a002c169000a0592429c299085d0916220824510a60e621d6c20323c624b41d689409d9f01cc0534ecd888210bc1cb8243052d3b2e90289129d8b04349544ec188b2087a087c10f267d3afe104836723f13af6121817b0739395e07684591cad3aee94f801325393ade36392009d6b02041304eb1a3ca11e2757c1c5044d0996132807d23d51f5633d87d49d5b0e6c1cc9461085d3aae63f819f184d377611392030389348e62f8ddd0332348a754c68f11410da61b488349d4f0e641cd805504993a9643a92509d470d9c0174e9f888247e490683690e3d0eb617483ad04353a6e86f907b04da424274ccfe91fce09b47f9453b80a614ea034d20d00d210ba74ac32b066e3512749c0511fa93a4610a847d009e4a72746c255064e422a744cff11f76428c08d8fea9cff126424d85309cfb0a6438f4e7ba3ca11ca73cc4410706415273bc053098539d636590e50ade0852739c0eb0322088a734c6cb042a15bc8514e679e56399484547e3881e1f8c45a4e6580ee0972731c2950882000c8fe82d09cc30d748584e5f86860cdc6b744af895e1a1c30f48bb88da22ea72dc7e30e3d2d7e3638b5e9cb321dc9624e578da6087a72ac7c101d1394e232842e9a3f014468f41838886060a727c19f0da60872725c17f0c3d135e26b859a9c930fc423d487b90e221ec38f47cd8f9a1f4c38f4e47852a0b4a3eac4d30c9d1f3e3e787d50e3d390e22c926e8b6b13942da45c78082171a1d7c52d075d39063b7912c9c7b01ac99149e98e8627a271bc45f120923ae36788ea8b731d2c2dc43cf98fa0f3a5e3c32b178d38d621f94008e9304643a44e3388924ee2718c7392279133e03784ce9c5b00f47e948a580863f3a0cac15703291e1e45287869c571114463480d8d7a20322dec0790b7938a602291429c4f020ca2a4e25887e4fe2710c7612601387e28092f49203010c4804e1d80ea4a926e9c44726ed060e36381828597014416543b988be47aa171c7f10eaa0b8c3c287c687131d041dc41538712054a079c74301e531f624d944298f701646e94c798a4e409262ec08523e1316e22f942697831adc2d386de972b0854a0b80e296bf11f410a80b3245106060c082168f4b21c443d87a4969b150c2df8598943310d419b847293d312ec365942293670354989499f90ee0f52373c6bd0b7e1b9a4cdd25b043926061f2847a92af1b4c0cc821c923719743704905869e122247fc10123d523ae32a91fe91d311b445b48cb90aa4f120d7c1af08ca0f42463c84f1155230621f845f280121ae3eb80e8905f0c4418a80b32749203e3f08873116520362a185bf0af91f6643a889c8f9321d445947af8d7a16fc37646ad8d5a1662304c0570c124f2a3c1c6cb04291bee3de92568de31f7438f46af8b824b5a356d29f00fe1652333c46b0fb222d2207c87326050e9620b844f08e60e9417443b980a20b3c12843b78772103c1db45c78bee0dec0b3415382a620ba2dec51526e10b363a082cd049903ce02b80f28b731c8c9ac451780ee27a226cd34d0a361ce494383bb20490f3e39c850f20f2021426089f907771b0c2a19240875f1d8c99585d90f010ea603a815103ce071216fc0770eda4cba11bc0830c7e51120fec5bd256d07a603d81c88347008c94d41398a3e516202ecba102c22e2a019c7270951000e74b800328d6395c760805d006216dc042946b1cae017401885b71d8201f4019405d80ba3b3c1428ea480bb0a2c13e8eae8067395c357859d0f1251ac21586ad1d821da402e924d02720a2c13e8ee91cb239e4757849300ca04743a080310b6e39240118013006602c4948824f049a0e341c782a11cce20d40e6814f07860b7407888eb11da238c460896511b6510437d944b0126153477184e3247904e6a35805d101e39dc7658ecf28a20a143a78ea5099a1d04018896b0b6e2d7c71e88df002600cc049944f039a398a02ec05d051a0a2c762405da8ee3b3a018c05100b9000e74b8003034600c409c84d918f104e621086a9115a1cd4161884f049500c635781390ea60eec01882df03f900c61dd823700622174446888503d23ae4161801328e907f611b83bb1dd6000c28b875303fa3bcc35781390d521ab472d84e300620ea4a378eb1075e0a040ea8e7b1db50eee3b192d505f6008c0408e4304bd0ebe02f8e4b1df6045c81592ec87531cd43b1875309c604e435786a90d5a3ae41618055079a004c12592eb12ba0fd472d8ef31dd63bec7348ee51db6017c0ef88c6846f1f043a981390d5e08dc16fc5130b3108de09c823683fb081410582c903fa04fc29980530ae6039a11bc6af0f8216720fec20505920b7c07280530ade14ca0f4ceb11df60a044468eda80631cd4001842b0d5a00c411881390ea61d8c70e84e303d2223497988931c6e388441a806703fa0e8c98d895d04be38b40118e4705ba1d5c4d9871f1c6625943c189d70f9107f600181e9111a38dc01888931c6a20a49798e210a2e1ab4326875309c604e40fe808510d638b20f4c0310ea6000c09c85170d5a) (ReplayFast.packedGroup 6 0x36c2420c0270032038212dc25b21750b3e22282cf090d00f6913803c907b11149f646f590821bd441e4ef1886a0ab2771c013030d15d693885749dc30e6c02a83989d9b007400980e29d7f245c4554ea7808e4caa74fc44f08e5397e2698ef09cb7397c6ad833b1bfd34f60cd81971a790a6e9b2821a81770a6c05d4311846608c4188478f8a9249023a2d3c3076115d61cb874504990e163ef8e5a807b00f41c281151d4e3a7c1ae857513b63eec3c787f38d921e822bac03d0fe604542ba4e9f9d4e111401e87f3070a045474f8169059e1e3c1ab8fba9d4f111401e811508c23a9c2444ebd8d864902639cc731d5b3cdc794826d1e4d3a9e0f8835a9d3f1114167816901c91abe36487b30d5d3a0e072878f1f7515d64278445059e38ac456857501c91e3e9518ca8859f0b3ca0c40b981721e3a728ce511b2d399e366820527ba3a343c480e89cc71b2492b87a91d19394e2f686b09b2f10d423c4d8b9222241c0f04b698b32166c2a493b4837b11940de4b6596ca2da40174745872e1d141cd4d4581060712530c3651ca51fce76e87f293371b4c32c913c922f0e643a08ea68fe700f442784451c4a33843f9811519c232e4654832115422a7445588ad0d92039467980c11f763ef41ae88191dc21e8c3d6887b1135231e33991e890b34b5c2bb885380a64aaa41dc5511c511f9636185768fc711840f84483850645421cfcff3014d0e1619383331a890c2e71990b0859f0e44a0442b98bc6090e369899a807b493408a803d04860b3c3c987b506be000c15c838508d647e215cc115249a090c01e82b9059e1ed41af879300060b0c42787ab0f7611041cf823508462a843f18e9e85731104a04839105710b3e22088c6848b1b2496b4243848a00f492682cf0f6a0af442790ad0f7a1eec3c9844106e211ac731885b04850af619e82bc859f091414a803d08820b4c1c788aa857b0d046ff4245a49a4a4471587bd109e42b43dd803d08820dc41fa885b101e097c8458ecd04860af41228d96857b1094119925320550916220928d05a249f484f424385420af4167928d20e6427c39880450482245c4f1883b108220a42f990af111e42920d6c1ad0449043e0879115277e3daa087cf4504f20a14881403da49a090c185810f048a110442792051156110415c8ebf217a3a1c15083710f761eac16182c9073a41d47de8731007a090448b89e31076210441485f1217e061c00d80491d3e1d7c96042b98d9a276c16488b0848b0ae477182448573213c14a844106ca118c1cc8ead0586497a122cc6b048a47f2087c243021e0c2a122c4410571043e2358ebf109e3af492687f316862d1c14a844110b222ac8ff87ab059210ac74f810f04890c2e121924d022a1e741af425b84da4232122c0bb0fca00bc12d831884871104121824505730c2c35480030f26213c4584245822a090c12282b9090649344298ee3067a4272429cc6b20aa373a241c295215601cc03b830e857349343f991f519c109162358243a49a11049488e670906427474187f314c2362c9068365109e10bc429824507320e6c94d887b04860ae492f83d513b649c294dc441085e0aec1cc4e8d91d203a43b28ed49ccf4934948909d08ce362e6c587f31dc5362e9488d8b1b9e399c7465291867a0c9c6c5524d87fa4932853cf6d22a609ac88b4f5588820e0c8534f459e8a09b47aa528d89864b6c02982d0a4fb0e3c1c690ad0bf2403a93cc01b005a061a937c45f090d496e45c88b70fba21ea42cc44110b21eec455524d815a11042439205884647fe220884f1c560b0c1cc51fd87d2373a8f8cec50449135626a859a908b17ac437884506d1450e3d392fea27b178c4cd50ab888234b485551358cfe193a897c4e91f1144b62c9864ea157514c05150a7857610ba7ffc22700f647aa772c0a31a5a01241074ecd96023a345934d2d808e028a3b6c4d30b29120e76684410906362c5a38115064e42747418e6706ca10bc77283d50eda098403e81bb1fd603b46964ee5a13a399c1b2808104c21d8c8538283051a41cc79582431ffe3b92733c25304be399c3b1828d214d3b3622084831d9a362a83cc04701493b362208483168e04541938e8d213a3a0c8458dcf04ea0d941e88f2b00ea3b940d48ecc9dd73bac7b1505784aa378282ac08b07d23cb2815c80f0de222e2812d025050209d483850259e5209a47934ff38efe424a772c44100ea3b940514ff1a2ae3d8c140910e834f089c0d391ea9dcb090c7724fe981024b52766c441085e3b340bd82969fcf4f04a0288b49fa701dc4ae4fcf90ee23a27d3c5f3231529861f88a609df719648ff41bd90fa06f41ea4ef9832e0ed277bc191044d3bce040934a9de34db43254eeda80a489412e80810c9d3bae7a9826d1f4d3ba622783e708ed3b9602483969dc70fc41f28c5e98e7022c0478c729dc330541f38cd486cf0d9c1cc4edd909e50623d0c44527a51e763da8e2a8de71e84379879c9d2b1024239480590aa05fc1ce47f3a44e47d43f941a7834e3b123f9c445109e0ffc08a8e2b115a1b247708e951dba0d7485887f326422284853868f0bbe340440290a28fe73a5485883ff109e111471588ad0d923b8c0bd88b92156108c1cc8d010fe63f548534ee3873a0e6c3a0842328ae1efa76ec84f088a22b43528e2b07fe1eb43d18edc9dc3)) (q (ReplayFast.packedGroup 6 0xa6638f829922853d7e7c08f5f1f354aae38184e0a4e31aac353861ca22b04441ab43998846106c1cc50bd8dc2498c23d4025804a005c071500782aa061a7aec26704fa3d72169c22f05a5400e36688b09fe71a1c29c4fed8d6e2ea2530c20714c10b4e11982d29ebf13a47c54ded8d6e1ad46f64d958d6e1ad46ca4f29a47a12ec461874307393a8e7518c670cba37d2751c6630caa31a273bc6b70d6a33ba6e7d113229e09ac7b445778d9215da6e1c7ad0f66130a6d3cda71ebe099c7a64da784fa09c488440d181a200ba6cfc74126c12f2e5e58e4f17a1096e12d90749b37005400981129b031cfc25d4d7b8e7e39da6b7c11d02323bf22dbd44d0b6d34f67f690b702363ef268cc0791a27012c0534c73921a0872159c6d105660872600c0c119212f961ee81fe97bb138438785ee920b09a48394833920a20ca5e9d1e324d5110e2218205179b4834751842e906720cc6a183331799241619e8904978b2f4c19e8bc497a72ecc1928bb6978b0c9c687478381aa1e0a5dfd17f1fae0aa48894bbb8da2114c5dcc6df127b243410f492f8da2114ca104905864a0cc45dd462f8d9e18ba419c327063a2efa378c6c71ba50ede352883485cb116410182e48767150c06b85c3248d0ca6236883285db1b1485e428f901e0a3c3d4848c82030404930428f8e9a47a420d88b68447489c11182ed05d60a3c6a842eb88c20baa147d2271af649743e08461116e22fc6d38317068a346422c8255051e24bc49d885d1b86067c88a83b685db49743ee87e108c222dc1768205087a483469e42eda44e088c1a28461117e0bb445b83171c6a217479481c31a46344c19483b32086120482043b38386348c902818926024022176d2271b3e497411183451a7e116423088b710ba1f0445f8de11fe60f841b183b3127a24c41478d6f05d710ec482428f863a1bc2111c1a318022f4c1948bdd08c222dc42e925d0f8222fc5f283e106c6115412a83b3127a24c417582ed051e0a440758bc50876088c5dc8363262e0c5c5fe4223840e2b341114941a8324f349ee48ff8e7a1efa378c29105d51866354940300050ec626d8650868b117c47f42e5a3c624e44a0821b05ca0ec20d1c03d1b0211ac233880f04be366c08a835f068a081436694191086480442581a31112224c45987dd0e3e0af6117928283470d14a0c884b040a1b34900884327ba203c6cd8d8108ce373c08a846b06be0af480186f10f56068c38f8619200d1bc66cd8d8108ce373c08a846b06be0af4407825f22960d149ee94191096081436688430836400c97c911118e609ac8b78f65110a38ec28d88b30de207f499051fd86c610626c0c345089636026d8c2391b6136061a28205241a22e46c088b6a0af1cd439e889a9b3711841a2843d040a483445b925d1b031f743f08d3d840a415a689cd7b1a26360498e8d9a9a4734f469150578d9a3b52755c45725552bfe25f861e8347495c0d1871e8de3495c40788b324021bc2566c157085d186656680ed15fd07a630c81e89a7b34f475550039cce0d127f9d0571b3d399e23682050896483473343c988da3f3c18b81c482af0f240ab4e838ffa3e5a1b7c44f1fe50d161b782bd068a489c40788bf04be4c0c8454e5b9f763cac08b8fea98e709b413c91111eca012c801824f0e8222aa593c1ed044d0dbe1a2836f08c247f230cc025003e044a0d1c1a30052044a1a2c115068a489c1af43db846a00ac01081c107b50d1623088b706de0d142308e5b07f20f746398317087600f442e886d0c322c0408a8b2724ae40aa593d02b24e22bfa580c7bb15a3212c455461995a22c545808b271702116430c4c7388c20c5c1b783450876045410388e901d23f3c1328e5b111e223420092611ffe089c2c68593038a065400b842f01460ad429c8c729cb70dbc21d93f886df0dbc72d8115007a0d8445f8dcf1d064274364913d0496489c407825f250622344498f45916e398e20d88ac9067081c9068e628c330d8c7a2436f88c210fc24481150c31055e0ab883306dd4c761b1931788ae3d1230cd22706b50606362861881b31b1c22380d90301058e7198162a60f117c11353039972095466a530199f2305297fc2391add4be69bc933311554bde21f9204a5eb10cc1bf52ed85920d7296ec86f0bd619220d6cec5035a00ba958c1610bfd4aae488893b1df1106614884370831058e21e81629df30d8c1f18ef8a5530054012818aa54b5024a0b818a86e7248c20c837305594a8e2249478a53f0f7c73d529ba3ca3daa948c449085d4a360f782269fe70f7c7f9527da14616349305271a41a2b340768e4ca4af009c0108112910711b4103920d110622ba8ffc87523fd3a361f183b491071eac7464675910619d21bec15d06f9493628a80a48df7112437d4cf982c233e2902c6c527c147fe33992dca3fb10ec2444e83822a3a0a8f4c40f227b1b2489e515181ca3eea89ec7b9109622a23a6c6c924ae22b43d487b90e9944561ee8e2490b31b243d9854310b10c1e4268306a17b213445450bba3ca393a855c94714310c1e34488a081730c1c05c42f18e76093a176c2f108220bb282ac1b70ce93fce4d3894b08e5214642888a09ed7113c23b4e4f88ae393a7a2c19f0da60ed49e1821c9e533ca46d383ef18bd3ca61f483e118a1373e7948da707d6373a794c3e107ca) (ReplayFast.packedGroup 6 0x1e04409881d102e3554446934d0b1621bc18985cf0b061c7c3c88425083e1214419915304d2445a077c6fd0ebe138c3c0881d1aaa222c16f83ce813b1bf43af84e30f02222c077809d05ae20744428d5502720f3e1e788cb2646273c280916504e246024e7d15b04de45d2465d1a30a02470a1e7c6fd0ebe1e0440e8d551f223db413793231ec50b5e16b8f871f4613e47cc42d785ae141c28091aa85af46cc27e91d0813b222c3af88850dfa35540778139013a3e8c8e183cf04ea459204ec4e30dfa222c3af88851aaa03bc09c809d0a0e0b5c37e84bf0ebe1e046aa85c1050e45ea16bc75f1aaa38c48df83cf04ea458204ec6fd098212fc361875f1aaa3e441e78f6305ae38c404e92d71aca21c61348f5285af0f3c7b18d5504de3db209cc4e30f021fa416f8499098212fc2f8854d10e213b427a8faf1f32277409c8e3110263c147d58f6d1f5a0a9c39587850f36273c4f1827b1ea608bc178824d06e2110441f82d7104e39f2438cfa309e217048e842df85be3e8c27591b285bf139c27a8f8681df222c07782df21d61f3e27390d08f6f1edc8d984e523a11ede26284ed1a991e96898913e8d5709a413d8f5b229d0b7e077888b0d5643742de82de8d5703bc37e875f09c61e04442888b1a96468c8e191cb1fc21cbc27c85f3007e35346ad8817102645dc8e391c9136a155c90989d085bf43ac86884f921c903be37e875f09c61e046aa84c1097e1b0c16f80ef0d5617643db93630f9e4b5c40c827b0f491ede3db83b28d571bf425f84c10ebe1e046aa8867265602ac8ae86ab26c609a43e746ab9aaa1b0c3af888b0f6e09a413787cf22ee0bc471886aa81df138c16f80ee8f4b45dc76884d881df277437e84bf09321d7c3c08d550f4a04ec06b80ef26c61f3c13d826922a51f3e75984d9226d1e96433932b22ba09a413791371aca45da16fc2df0f4a13b44ee90e48f4b222c87542df89c61bf425f84c10d861d7c3c08d5511160b7c46587a510324b5a3d2c88b1aaa0b7c6d8918081df08c403b8fd301de21c43d287cf104136c677a826f04f645947fd913e9197356c1d7918104de459216fc4e309da36c437e8eef0ebe1e046aa8db720f60b7c8b088cb1b6a09bc8bd4db784d209ec8b0917b00ee4cac1a680ee9b6b131409a938891971bf425f84c10d861d7c3c08d55111602ac137826922f641ec40c82f10d5715f435588ca9b631bf425f875f0b821e026b2c2c118f5358e0ea86290cd135861608e929ab714b47054d578eb64a5a6aac88d2181353e2ab803f287a26d26a6d1ab09ce46fa6a5c875269920e683a908d04d63cb23cfc04504811c861548f388dfb1bf46b291df0e721cd43bd873b0efa2234442888b27ba38ac1768b01227a22a435f87210f3e20e46a58cc707d636da6a5c33f0b5a22f433091b723a2460489f91db055244a42ef81411dfd20e666183eb0472447c8918797117a383a3cfc79f1ace353c45e83eb21811e7e3cf8d631a9a22f433083eb23291e7e19f84a30f3e0fac6a888bd0cc246ca3cfc4a30f3e45aa390c7211a92355c6ad8d550cc2128c8d8918506ee449a390ccdd066a1c843cb8dab1be208e433091130f3f489c1ac47218e42128c6d58df10472198489d4721a35e44ac3308db08dfb477c39a877d0dfa4f7466c46fd91162214446877d0e761dec39a87391aca352c39083eb0dfa1e7c6da8239160222a435f8d608f3f222c442888d0e421df439d877b0e6a1ce46b28d4b0dfa0bb445486bf1c0d1bf61f5833f0daa22f48ca91992316465c89191711b82011411c84ab12b2256c4e689e310721bf43cf854d0b4e155c8c98fd9027e177a6dbc2391b69352e6a588bd1c56247c6dd4db5a24244642f9911a9a9738ac1768b01227a36dc6a58db50f2e46da6b2d1df0e721cd43bd873b0efa2234442888b1ac937fe8e189e7263641b41d391649b833e9c8cc4d698336269a6b2d3dd1c560bb4580913d11521afc6b28dff1be636cc6ae8deb1bf2128c11c8661224d35966768d6507d60f9443b8da89acb35946b4933f25fe19846e04d69a24244642f98cfa9acb461488d9349047235a42518d64a69337042518dbea5ff4bfc6e3533f84724bfc3308d68a3bf1cd444293029eb74574273915a9eb33dbc2738f709e973d6c2738f589e933d242738f4a97f349bc056843b06b52fde8ef8bf70b422fe28efc5af0b52380a8dbd1b723bd484e91d84aca3ab484c2564bef8b5a16cc5f75193a0f647541bb9192a65f0504056532398ba21f498d53178be64d728edd13f05024652771c01f1dc546de8ed85f3236d44c689b84e722614c0e21f88aaa603065c22b82b28b8b171437452f98672365a8f4c36507e64ea28a6c2ed11d21ea48f44fed93fe280c1478fec9db710fc0b44ea78f660bb242bc7a90a891ee63dc8857116138de03e924896031124580482f82763a9a084c43b1c6d02ee08480ba8fbf1f7c76d442d885a000c3c9842105ad0c46188882e9bcb10dc9ea4a4d80d6293207ac07b01e927d624889f498cf33c432a8cee98c7319c6f2866318c5319e332866118cd450e43e86489cb718fc72d45778a8615da7cdc68f0cfe1382402c3ff10093d9e32d866116e93c1e7b3826b22992f2e229895697672f2c5d94ec181da3b0272dc08309c135ee63986de9adf396c6b78f0702463ec22b9c5731af5))) (q (q (ReplayFast.packedGroup 6 0x1fe6330818116791f3e16a84ff104111c616a818d09c6126c011801b09321edc05381410ff217743e788cf09ce42d423890a0919f42cc238909e8bbb138c0c68023259e006c7fe80a705aa1c44384849b09321e04449888d0bba187c3278b809043126c86b47cf85aa126c24c87cf21b91fe63f8849b08d213fc86b47f18932139c27990c88f6f0b543db849b09ce13e486947b78936126416a90c509da430a2bfc4a316790b5627187110e12006c16a824f049a15fc3ce87808aff1264863857f09d2439a2bfc49b21a90b5624d90d50036008c271818d014e12642bf82d513a605048be84e922e50b562bf801b0046138c0c680a70e221c2424e84990f021fc43db84e30e121c443c0801b00460634053849926e2050449085d905aa3f5c8b98aef22fd1fc627187090e221e042bf801b0046063405387f126e205044908bbe8fe3063424e84990f6f1edc09a88150b311ede8bc84e522e515fe27187110e1215fc3db89210ff11ede24c90e709d2431a2bfc31b00460634271849d09321fc44e9937105aa1edc52c91ad23ae3f8c2ab857f15c91ede24d8499104213a43db82a7235d208689c82a523ad1fc63f884e30e1226643fcc01b0046063427180a90e22126c24c87f909ca44945b1826707f625748ac47f98e22008c83d826704f6457c3fc918c8fe31fc4467831b10412d8e893827b2309233e27187f10036008c467818c95df155c57247f18932296418d818d09c61c4438480230f02274c3f8937105a92966274827f224d1fc689c91d723b20a943f88aee93a7274c8d284e92399274e27784e52359233e2e780a690272c6c45e8b2a8f3f065c0cd8aca831b38bc0c684f51cfd1e6697b8a5888d3126c24c90c2831b2d8c3f48d7b0e1200b400d8499030211a47c08b75102e207440993dd1c563e747b48f9f049e063439687851e9a3c54152879913a6233c3cf827b06f63dd44498fa088d311a424d84991d66139c2798f8288d34eb40c08b8116c635ec38887090936008c00d8499093e205c715824f1e921924234888d12ba3d641348f4a830321340c04d7b9c0e382a120c04504812dd624d84991ebd2d8e7178b631da24eb424d84e709fe3e34442884d1dde2e025b1d3ad16c61894717818117012d8e7688ef51af606045f68b7509462d8c36492008303126424f81809deb1c2438884e309363b4427384ff0f023e325c0cf671702195c5bc4eef8936127c3244ed189323cba759cf7d09fe3e3273fc499093614048614e2f8936126486390d509d63cd2705c49b0932382c7c08f8b09ca3e4a705c49b0932382c27884fd2339382e24d8499234a13ac8dc4d7b89361264a388e2e8c5b126c24c877f0d1e028429b448f8da2115c6bd44698936127c8a1409d88d247aa006c49b21ba382c27187110e12123c011801b09d6139c87290eb1e8202744488897220243fc860872f1052266449080a701524b4c87d90f7026e072c8288ff900ce0eac316800c9c0f381c24d84991cfd3a4e281912e9cff39fc7be84ed1efd39fe27c84e71f11381e2808e06955f2bcc5578e4f062e2bf25f6c49b093e2fb273ec9790ab1383e3eb85949c1712648684e078936126428384f5233537fe2e88e7e9be31dfc05344ad8bf212b229dc0470a75026e04d84fb18e10efe1df934e9b8304f46964dbb8e061c343df4db780ee4b3a43cc5f912020de490e462b8e5a21e2313c627208e18ac86d46278c52189c8274db59b6a404c2f9901e9b6b17dc2fa90cc9b631a2430f40d7a47a035c63d483b89ca4bf441d4da58a4e1ce44dd4d55808a12aa3efc6bf0fbd31f602c8c7d285d26e64ef89b89a9b07dc05444a5894a486c4e083bc87b301d41ec4d4b8a2a050468c45b580d6046c2da49f1878227c2689c06b268121e601f8878800327044df921b250a000262dc1d717e526564ca86da96d34bf448049df80aa45124e7c141015526663ae933c9243205c3c0479b8f0a1fac3cd48cb9242095a31ed31b0c7a317243cc557095121c643c86488fdf077433444a58e5617cc2a884a48fbf10fc45647b78f6e13a42798fdc8f6f3f6c27f8fde8f4b01dc68947318dca49da000c4e50aa21cb4266800109511bde3f7878505521e6a355cead050a09e4838462398ba160c92042e588a610cc1b1847305ca251a204c451065a11e420482ee8a8b114c3689266890b111435f93d2879f118445b4313832e49ac1f18d8a85bf150c91f42418e664752020c0410e62090216bcbf30c521bdc334883f13be2662077c0750092188a04ec4e30dfa22143af888b0f02027400d8013003203bc02b804d05be4c8c130895d05ae21ec40b8813053a15143c89271249d0b7e6aa809d01de0134446805902710b5e16b82df238613c48e842df89ea141c8df42d79f463e642768f9082733fc413a887081df027400c801b0dfa1d7c27187811aaa2234442888b01de0b5c024804b02724d34991886f10fa1f3414c8b690e3e0b7c09a881901561f7c6cd8c5b06ad0b7e1ce861f0f6e0b7c4e784e309f2477481c913f1bfe0ddc2fc8da485bf45ec13d907a82731edc8df91a309f2470a077c09d0dfa1d7c27187811aaa222c40e80ef009604e499187a504f60b7a09cc09d01de011c37e875f09c61e0440e881700960b5444580190036355409c86ab0f490b7e8c0917709ce45d209cc6fd0ebe) (ReplayFast.packedGroup 6 0x9b48b744099dba4a921cdce7b17950b562a985511f8d060622992f8803750643089408801b006c0c0800c837f114423c41818d7e1c5a016cecb043d00a621e9394803711a4006c00d0035008e1a1812c801b00342368317001a3f3c006846d030200b40118eae801b06042ce802d004600a42bf800d117e06fc24f82d510422aa216ac5dd05aa292445e839a85ab1774368859d093612742d7891323c624c44a389ab05aa165c2ca80eb02061f0434a86511636204c2048af28d2b2c2457888bd081119461f1865110422a12328c8bd08663daa2eec59d15ae28dc55a8ab115762b2c1f18433117a1b3c7b5894f12f62f045358b7915850e6e5218a3f14b60f7c219929b1c9d00360c0857f0b3a00b4011800d07ea06fc24f839b0bba3b7454245dd8046060401681bf093e1a542ce85dd117a3b7455445dd8046060401681bf20a10e6e5328a49146e290c52d88bd067e42ec4c0400d830200342118edd10b649e41cd449f8936127c43a8650801b0c5c91388b700461c440c0802d0382267c9178181005a008c0e0899f0afe00a42ce849b093a3b7442d87a124f22d44364800d0b92165c075870914ca294c2d385dc8e134ad44458695207e410c13b904a8d2b1e7c5918199156917765328a49146e22f45dd45afa4d616bc2298b1a8aff15fc4108a6a8aff0f3c42e9227117e118418b81810bba15fc22b8b808bbb296c5218e4f033e244446888eb0f3115fe36883cf10ba118418b85af122224ec468883d0afe066447585dd25ee2c322eecef914fa2c7c1028eb68aff2c8c77c8b0e85ab167c2e485c305aa1b6c2bf865d16a916be935895716450b563598a91040a4802014c1810e121b443db85dd0052118492e88bf079e0c5c2c6885d05aa11642d789fd141a288493581970cba090c8f186951c890b5601483cf10ba489c2308317117e1edc38486d103020b5451d8afd15e6478c32e819908ae26ac36d8695048516be3db86d101da116410f91e31356008c01681bf093639347f78fe524021acc36d862914b61e7c59140298f6e16bc3848181005a008c0148a11149222fc91381bf1636044c57c819701da3f922d7c1810b3a00b43fc85af15511fe60c087f9005a16bc50147f9917a1c2422983430ff211ec23c8431030200b490285af24f228cc5a8902303ba073c15947f983021c240168947129e478c4bd86e30dc2194c5f685af0ff11c26016818114d616be76e849988962d8a0c0c59d10422aa449e818085ab118445f9227155d060641082d503022a5c4108b6515362084542865505aa22f487542d58b3a0b542d787090b5e0b54080868f0d122d9449e800d8b3a00b40118499117e07245458a590b5a003440988bd15762d0459e8a2d166929660168023039212645c38b7d15ae2dbc5958a2d833e128c822400d893200348684717a402109c210946d116d1c2638b870914b1285623093e8927b118471a45af85aa502c080868f0b5e24f42d68a8a927b167455445af8d122d4416a865316ca126c24e85c30b2a165c3f380eb0b5e1b3c36d89ab23c629ac727821f08b228522d7cacb15fa1b4422c893d0db50b56347868916ca167436a85af05aa17742ef8b7916a22a6c3678653145a1b6a5a8c6b5152d28b64d591e316a2393c51688bf1419177624d8023093a00a42ee4b5196f229aa516c9ab23c628b472b88bf156928b65168877244e2bca516d33b142b22fc57942d58d1e4984074858d1c1616742d7846d251a381c5b28b550d9e1a245a882d50d66194c113819111d221744ca88ea8b5f285451685af16b528562d985ad14292fbe5fb85a717dd381e24d84991c0e469c2748e0f89ee3dfa705c88b11d1381e24d849923363a4c8dd4dff87ce410a5b2c67f17d9243632e890d17951676a06849b00461274014859c88ef498c23b459d8fae16745b2886b022535ee236831696cb173c5b24bbf84d641ea5c0c45915e50c4e0b08312921b243436d4b79840a1b2c9004b65893612747074a918d6e2a425b1d20525492d6642a86891c951e0e3c18a59a76e296258ac7b527b92a863d993dc92bb05a45b2401b80362a82316c4490f6a22aa0c6c4492731006ea048edd031a006c225802d240a062a0c6c18d162a3b74550418d92ba2d8c0c68b590c5a1dfc6ff8aa100521b342258b75a7ba2d963da8b9496c72d8c4268b7906e22574384802d0046006c24c80290d1e22544488b591542112c9ee81690f6a2d9412884a3219241dc14190b296c75064550495d9542257438b8709276e276c06a8a58968f1ed49fe4aef8f6a391a572c45f10790d561aa932694b31efc9ee4a279126187a4e9c46d284d0e6e42784450735267e1b28467133d25760d18a26904308143669200801b126c86e800d09d243ca3fcca331536066453547f19e8209ac84d47cfa04a20e23dbc49b00461274014859f0bbb489c945447183221b8a234d3d108d2063454544698d7e171216ac49d093e081c358418d89320b5423484e709e643243db801b09c6008c0c687cf014a050423885dd01591f3e23887b7031a1c4438487cf1ab64eca3e7c2d50fe211a22bfc65b0cca296a238d3ad08e215fc16a44698f6e11c416a87cf08d216fc2bfc7f9168d11a63e7846908e22cd40c0857e8f9f1f3c0c687b70bba1c243888d5b09c6008c00d932f276602923e7c7cf08d1)) (q (ReplayFast.packedGroup 6 0x12049064b1f846208bc00c802101463ab41b0881524952c3608a83f7244e0d5a584c0bd0227276c0894acb822a08c400c8021046a08bc56581af907206bc0514acb88ca081c08a920d09024452545c115074628dc54586298462422c117907304624a0c00c802104d63cac5ec92cb014e028c433860b2082429427181f32142427c0368629201e1ccc4fa4a8b846208cc19e832706822b7c56c8aed08ba1f6a51bc231045e241683a908d04ce4272180ca6d066603042bd8301151915ee118822f120a422a180c115003200841178231204a029c05e8a3720e209dc83f88670c1614b4180857a946f0064010822f04624094053826905060aa4849909510ce14b4180c81915964d1a089c0bd022a08c400c8021045e009c83a908d04b620e413388670c16029c84e90b30a5a34f485b81130aa60c049a38a8c94330d8c746487390e621b451682ec93530f7c98e47918f4622e420d8425115e1a9c3c84935926a3c8c82e81d9201524d649a8f1303a640ba49ac1cf039a3dca0fec4d303f9249622f8fff260e0ee4103843f27fe487c24382b7032921fe972821c90af114c1958eb11d810a7614e88568ecf198c368847b24c62a2a1cac5c325ad035606a89da85d31adc2d4854482c7066432e82b281ab03546928b2908da4984113800d2811035605e83951bc2058c6e886d1161203545f3832b01da3b0448988f5126204ac17485a90ece354a06acb0902c6374422980bd040a2ca406980d51aa6112c21a831f0d9a50249ee94190f2636ec39e87a1240a210ca0788ff1b52248c3c5894908e60fb43cc8c610d6205ac2f74395a7a21a3463093ef17ce1a2c6ea808d02c6374434084852832505c6d492a5112a0fb400f80a51e590e062308316859f197436e416382c6378459489a882c7506441b93dd0f261b3421e940913b6057405e816317ce4f941a593b71b76360c6a983950f4236a412f843704725044492893507020f74056813b2049058e0b18d2513b602f4a04815d0da2506441b93dd0f2610f42308e25277612241678b0d07ba354c18d8da91bca243a3f2c18f116d058e43f8111022a117c21e848902c60d6a23ec43d0d824dbc3f2847c931347ac7ff8a3691031b3c545487f868a2f9a356c88110fe1c7a174c29108b20bbc3e082e904320a8408a82dd1ba20d744c4821f0da237847f58fbb1b364a742a185bf0d59262621a890f23c6248c4a382ab04d228623f2d307001a0ee23b3c0dd1bb1179e36487b9040e0b7c2f385430b324adc3f287670c0e22c23f2c5430b324adc3b387e48bff17fc4c489568c97134c325479990ea210c3f088b2862b0a5418a8347061e482c3cc82d0963716340744b0f89461562586cec11613489c6c148ff8d9a4f74a0c876511fd2bf62298d8b04392be635f88b7031e22e24cdc199133526264c489108fc31f843ee871e95e70f047324af18346288a565c75d0e6a2a6c6ad851b15e22bcc0108af91596483257cd43905e52bce3c4871f24d20d7c1b0830123f61d92578c2ff08c20d7a56bc8ad0d5222dc906840e95970b1c21f836095874db4964487d90fa06dc89a4abb8e9e1c9c2748774895700fc2554ab584ee4dea059c2a701890036059804f00192ac68f5841b04292abe222884f1d7d2aa635f844b08fa4dbca0b91eb044e02cc006476588924a8c58088af0f561c7a0c7c765115e1e240c74a9b8eba37a254bc7330bea35523b3c7890ece1c7a548d0e31fee047c79f4a8b8d6a1b72542c46d2405036e2df936b040a150c35e868b0cee1a3406d86b123d64adc112815908ca351253ec5e30d9e18c22ebc6bd0bae1bb20d9c1a90366032a535c6d118e61b6a532c5490fba1662490c73512410bee3b482fb077e097a52dc0530ae6130c3a188b0801b00348f64a59801a453214cc00d0531294e0068bcc88870034221428f801a0a3a0d6c00d0359292600691f08e9b00343a64385801a0e123e6c00d0f99290e006902a834f00340d34a3f801a496a51dc00d1d8901a60068068946f00345af4311801a0c42207c00d081d1e9e00687a690f7003443d416f801a05ba519c00d228128b60069428909300344244a21801a48a2434c00d10d1032600680c881eb003407a4297801a0a5a423c00d108d26a600689a8831f00340c7471f801a1c7a017c00d005d185640c86149423150c91e4137826e3b3a506c04d00f214442709287077612fa501c0551f6908860408221079648b24fec04b049d267e02684bc93031fd404d497787be3daa410c347014d204e03b932c8ff304ec974457d8832252209ec13d20f1036e00685bf0a861b0410286b10afa036c762860982aa480c20d847c8afb1b04102857d0af218249a147f1868616cc93347b78c3210ba157c0b11c79034611c82ae8197003406580d0819b0034066935a8f3f410c79681cd20211c4675187108f3300343a0945e8e2f005c96647119bee37ec32c8c6a8e130fac198847a87e70fcc8004475886611d234ac3371b2d19464c489768c2316cc1a190bc8bbb217447545af8b661b8218ac295068e0c520b2c16524dd167684c90f905ce3fda247c197091d1656775826b050a45a2241c7f1211106560ca842e88d34474234827b04fe099c8aa446988d209a4241457f8e5a353a24fc4ef0a123df224ed07b1eba3c1a24dd105222209c47a34469a296) (ReplayFast.packedGroup 6 0x8d411781872046176c221434981c208c4117909b2112099c85842ff846208bc24d826704fa3d5a0e4c23121350386070871d0392112c54041c981c21c7417e8a8081c303840e48b83062e106c17e8aa4839303740808ad3117e2ca49138b03046200840158625033e072412a903e81c322f407082ff011e2a7219ec453253e393a17fc41b153a0bf606e87190e161e0a070d39f01b9037e03489fe81bb01a44ff8a8b00d228a450781c1144622f4047846b140e0cb406f406980d2023c236811501c20704013806913b62a1c17e8af1017a023c38e846b05fe037451b8a2e85ff045438e806913b62a1c047846b004e0bf4976925703822bc422586cd172a12047348feb0b660cf217ec44b0d9a2572070c2fd00d2070438e80e11686276c05e808f169216cc236846b14a90386034940902ba023c22681c101c200f4588843305fe11e44a48933283220dc199846716490cce1ef836325e90bfe07081c106860bfc5c440e180d2023c070832b06860bfc2358b0285ff0c6c034844b0e3a0ccc169c7b505a5038607082fd80d22a84034844b0d9a04540138b748227481c84c40e180d2023c225871d022a42c454680df05fa0bfc52540dfa1620c2c1ae4069a44e1c74540811301be01a445e8aa480d301a45388a67022a495c0768ff880d3206c38e8a810226037c55288bd14e2114408a80e108621124222847906ba01a45368a7512923a0474291fd14f1044e08a81c115e2037e11783490226037c1fb85d081bf0d241178113022a006401380df0d5d0f6e118823307b5174611781150032009c06f8fb704623ee4010826b04da3bf46f88fc482271124089434990d6045400c80270692045492b871d003200845558ab706ae0fdc7448d6f0ba2029a55bc233045e11243da82d89557045492b8fb1156e08bc7db92571f6208c47dc8aab178a0b9c1368fbb1f9220547e24ab781da29c255ac231045e3edc7dc826d1f892a4e76d843f0d9a2d1c5ca4a8d93b6045438c870b150e0c2c73a87be951711840474a87a7ba0d82517ca55117a2b4c581832b145d295657a8ab716920cbc517445b96721984596433d88b62b4a0bbc177160e0f945824333867a0ccc56f46ab89a62b0a168c6010c75038600c802706360b4424086ab01c1293e18c835c838312140e042d1846608bc18d871d090211241684a4b8b3e4c3451bc5a90b662daa517c72101da3b2a50dc231045e425c841826d21dd1f6e0f681f70c990f6e23587da87a70f6c1fd83d2854f44b445d42a5911e221c1ce4245854e3f1c1228fb7054a3eea420c6d124d520e618f84729037081c236920c888728bc2218a9284231b3410844819036120450283391451206e5078b4906762b7a3dec231045e0c7412a823922051c863688ec08e3b11841198235087e1eda377cf6504d6452a365c37b16151aae3de844905a518a6449857a8c2b1a34373457b8d563ab4849826b20fd120619b834315d9116e51480ed160507069cf81c08887058453a43f98da6066457e41c1a75a1a04345802b0d1a4a9454393ad0d1a00ac34092a50d16006401080a503821c4c33b84e10e1613040c58a2f045e29d40b083f9202a13ac80943f99e223c3c78584e91e2e225c4488f0d06ee3c6a0e0d3ad0d0200ac33b80190d1a062c34586bf004208bc52a8b0b169e0704562892516720fb49d880a51436023495f88951e5907065b88a55004200ac35f8219033207049d88b4f14aa006401080a51436023478e43f794da030454643618032009c1a4c0df0df62102180c7190e16481417684490f7d05de1f083eb162d044e1a48aee811f08d41198205089610ba034c115011e01a408983a307f22b7c19e8629161a28e40458b1e822708c400c8021045e009c18080df01c61b2c0bb825b107228dc08991290c1618549ed41778032009c06f80e3046200841179025022634b456f817707d62b6a089c205022501a6034808f022a006401383330602037c102839f02260d821cfc57b146d0d8600c802701be038c3658231004208d4117835706c2118c95383d3073e41d48128ab5014e41fc2e8860b10324f6a1cfc3610032009c06f8231004208bc11c83f7204a09a4141839e87ef08c400c8233004208bc013825b1072110c89489c903de42dc37790c121721b5c5884301846208bc7db8fb904d23ef2034c08f022a1c4c38582310032008411783a300d23edc7dc8e39066618a4136826b16460d847e28efd10ce182c6ad88191f823efc7e1883b1f8d01a608a8019004e037c22581150032009c06f83f9040a1c4c385871d046a0e8c199862906ae118c03442a7848a420415190a8848b0aa41539072835f22f40c0408f817a023c4ed83008227116c21e920c811f04541d18a8b0666023c3148a36811f2a2c08a8113011e08c400c8021046a08bc0d74113951602f4089808f818202f408a8231045e023c1fb8361048a1c840928481103a206c35590ed055241fa240c231045e2efc8484245822a006401080a7048a276c54642458ba21ecc122408f8182045400c80210146023c22d84811496022c711920c949702f45179217149d023e08a80190042028c0608231045e0d843908125011e022c5258a4f0ba21dfc74d4721846208bc7568f2710321c82545c115003200845458acb16122c340518a390116388c58f8b2388b6))))) (q (q (q (ReplayFast.packedGroup 6 0x35c7fb807f00e61d1c02c860721fa1c9444f8ffd049e02a4827837103960b5a090c07f023e421c3a3803b21e23a74506876f016501fe03f8f3e823f00ec13f90f081af00ec87880d7023309fc84340d78e8e0164075831b007643c474e807f1e7e046403b8c7d1c1a436c3b4806b21f2035c2719341029a25947e589d700620b8c87a40d7a47a1e9406b93ea823300ec87880b384e6426203fc03b051643c201dce9d023e42bc01d90db09b23cfc53c8e9d09b23cfc04283bb023100ee08f90af00fe3fdc810812121c6277428f8fcb007602cc63c923d1e7e046613e9086816727747e580b10232147c39c854d0ad643d405988e113aa266417190f8824301fc7fb806b023e42bc39c90210b3e04840d9875d078e05240268c79098215342f881932132099c84393630f6a1e0454d82a106e221543f490f521fa1bd437989cd13c1064e63c804d03250526810811f215e01fc7fb806b02420f1c79f84f104e242640a488970a2f0a1c85f414980fe047c2cf81491e7e42bc7fb812120423a7487481db04fa2e4c84381f900b2441a1e3c4c51d3a138c29385231e7e43a401a827103b6426404988d7250a132c313808125e648c485f827b210d06ce03f859f078d064e28b932b028e4cac03b876304623f4c05483fb036607ea08fc07f0e723a740c985230b76047c79f84d92711047e810807f032616ec8718ff7006a047c40e90db09e24e342918739112e1e0485f881514da236e81690f8903b3a743b08897217e09d41409099285a421a2ddc897217e16ec79f8e310ec61d5613a90988b77148c39c92890d12273a0c9c07f1fee1ce48108e9d21d2064c79f84d9009a149c63c89bb21b643e4249806b0eaa13d44ee83af02823f2c84c80a7007602c41168075209e189c0a789c489eb3a7426c87390a4e4e220c9d0e900fe408401a81db032610767fb8739083a20744ee851f133238847e590f921b613d481e441d9fee017c04490e31522141c04988db1306107486d8e210fd216ec395c6d72201107602f809311ae4a1494c902d21324bac87c4193a04243a40ed803500fe3fdc02f80890326413c041808121b6426427a841d15224bba20ec73913ba147c4cc8fcb207a43e20c9d02121d2076c01a807f011206440fc90e9010e421c0a1816784d642620a1cff700be02243b180851c62436c3138a9109ea4c7a043c013011243a47fb8d611f96045c0b380870c9e189c3b18b971c62050a0b3cd611d721d8428792111c6249fc508924680ff40840c9801300f601cc03f807d209e3cfc86d9099039a053c01a8a67210e09c48578fd505e2059c8748a2909ea2a1c4b08d5682cf004c17883711faa0a8475c90f50a46183493f923d083a43f488085f10a9a43e439587ed02ce4c2c4e688fa832729d4843819321d2148c93f923d0c023a7416f489d9a9a42fa0c9ce9d14ea421c1dd90db2462426402c9021113a3cfc01a81db09ea29f48578fd505e2064c543cd611f96018c74e8275012642fc08a81251cf2414c87143bb80b2143c4fc9211077649fa53eca75210e227479f8e9d246229e61389098913b194c02c852701521ed493f83ff10aa227253aca67213229e498490af14ea09f479f804d014d29d698490af0a4e29d253cc1031c6d29d613e8f3e947f28fc85f4a6784ce42bc3058a6694db077c0ec90e925e24082305c073026a182a533c26b1e7d295644b90be9497140451fc89721d128de44890fc93870a3479f479ba74e43e43a590bf0506421c1a890f50fd61e6c29285190a56433c86d90e30003000455d479b8506421c1a890f509c64e9c87c87850a42359463d85b921c63f2c15089c10aaa272c3cd4785a1d21dc427190cf0f0a436c298874f02821f1c84c93a721f2270c85f8283210e0d4487a85b9138226fc90d928512a6219481083d9209d270e9d390f90e9e270c024902112a62554942886505ea413c7fb82f915e5270e4e18bd9039607cc8278bf30bea40824fbc077009642123e3c74f04da09dc84390bf00960d442458bd921ea43f482785f310ca2fcc4b181d124364084315838d1f960b044fb478589c61454871878521321d441368277210e42fc1a8848b21ea129487e478580f21c9c9d3927b21f20b743fa874b01361dd47e589c1137e272490d89d512a61f1c810878503e643d485f8031145f0a0c8434a2980f601fc31348518dfa21424fec44b200515a625f84c10ad215844dcc6010d61071600b8013038925760259028883b1d7439d933886db122c4dc431588c610741b5836d01920c523c1c31f0f050bfe18d82fe9107195453e44ad808612b23cdc7230f3521ee27d8e928ceb06dc33a481b8da2390a1ecc04907b120160478aa88fcb14bc40947cd89de344a3dcc6c90f7101061bd804081ab035466b47b58e7627f21b9c43706e50eb622a83ac880f3ffc6ee43a5880e0e923c1c4511ca10a663e6829886df10cc1b745c38892220a257c467147d0bce34484ae8197170c1dd82f30416082426e80cb005e12dc94046af887e118434ac7e524b917462298694853b4cec3f3829d10f512be426844b02f2497c257861f0ae20842240c85d079d11de4028c7b16b110c623b86dc87a708d411883d285a7112416943f787b62b62170c231213608bc84482e105ce42c47fc813504d63d0217ec0a1240a0bf407080190056) (q (ReplayFast.packedGroup 6 0x1bc265896324364b7c078c89321f902be01d9149210e438c02cc037219e13f402292f3209e225c880889321d21b5c87e81d5262d00ee3b190bf00763cfc0788ff7015e438c5488059006e433c27e805f007249ec75a90db209e074c98f40af815e00ec79f90bf0ec60a04143908728ca42ba078c03b1e7e42fc02c8e36815f00ec79f90bf015e436c02c927a815f138c01b90cf00763cfc01c90bf0ec6131403280af1c6e492475a825f1fee413c0dd81d301e22a4498f40f18a5207fc3278c3f184a03b42e48b96815f00ec79f8087a17e016674e8281050e421c85780551faa0bc417b838723f100ee11880770092492416e803b01de05441ec84e30a3600bc08a80f721b602bc7fb806b262a132a01dc07724920b743b18fd308c63a747fd90870fca43a402490bf0462413c80083d503ae0dac01780af0076138c296851b21c6436c03780591fee4c2403fc27b215d016601b90cf0996258c4b28967243623b49198e2901e216a4335403b809208c403b87631fa60dac01784292492118c74e8ffb210e1f948748037219e4cac05480f7062a00ec86d934d20aa21a43d8403b898a139c3278db90472357a01bce9d0076015c01b8f3f010e436c02c90f10e724bc42938c7921d2488487e807f21321d8c7fd83af1b6e01dc1308fd3210e438c85f80a901de0fcc43e837709da189c6dc407f8076016487892f121d200dc79f8527010e436c12980710eb603bc827862700fe42bc3058da509ea16744e781f309a242fc4b583a7119501fe01d805921e2099c843914904de42fa02cc0371e7e01642908087023e01fc843827f215e059c699909882cf01fc903411f80fe421c01b8f3f00b209fc857803b00ae01cc13681352132028c0f9879a80ff00ec03f931921f901fe02c84e3010e436c3a780371e7e1494874807f209e21944b489c70a42438c55e83bd100e43d41e690ae80ff1d1c01b8f3f00b2138c04390db0e9e00ec02b8e9d02a201d40f39243015e01fc84c80a3049a093c1c98115052e0e1c21783cb044239947fb82dd28c501fe01d827700fe42fa043c0371e7e3a7426c851100b243c201bc03b023e43c401b9087229242fc74e8057010e413c8838754810f00ec08f90f125e243a401b9087229242fc0ef80891d3a06440ff82752132280c03e808702870a1c857403782ce00ec08f90f125e243a414090bf006e4bcc82781d504fa42bc98481430839047e0bf803b023e016415f851d21d209e484c81b321b61d3c2718747045a277c96d8081217e17c462d904e857f047c13c9099036601643b88089007614e4142860f25b6421a08fc059007612c4142908713be047a116c22d051642ba116c03b00ae3a741468285217e421484341b39d3a50bc0bfc285210d02ce14592d5215d016601d8059217e01fc843828504da3cfc6db909880ff1d1c4ef40598076015c146828304ee3cfc843909912ba1d1c93f817f049d00ee01d90f100fe42bc0598059217e06cc146828304ee3cfc8439099009a4b644ae874724fe09341278077057e20848f48e648367016485f80b3007643c429289c28293180416f40d78e9e052486d4059816601fc857803b21e2408474e80d7213206cc79f822d006a421c02c874720fa50bc8428d1f049a436c03e80811f960ad427b8ff7209e0bec08b81cd11b508b606b9099016606cc79f803b050a43c20d9c04d0a4a07dc81440d7807643c4903805900fe42bc75c8747049a02cc01d90f104f23cfc292928925d20ecc91e40b3807643c474e80b31e7e035c86d81b3210e50bc13c9098836700ec87880b303270a1479f41498ea21d2c84c90f9010a4b5206bc0b31e7e00ec87880d7023f0a3485f40d7807643c43a7902121d202cc79f850b00fe42bc74e8285210e016494790fd0bee307c13c904f2132020484240b3a1d202cc84380d721b600ec878874f023e1ca403f90af050642fc0a48969138e1dd41369099274e43e43fa85b921c6174c87a4149807643c43a7804d00fe42bc432904f1ffa2f6429081350243438c3e68ff681af02cc843803b21e201fc857804d0a22035c0908283217d048603c80a7026a02a41369099274e317400587da823f013403f90af007643c427184f30a0a436c87180d780f2050405340b3a1d201fc857803b21e202cc279850521b6352c87140b3a1d201fc85780b321b6352c288811e816701fc857835121ea1d1c68f8fcb0166013412682a1007643c406b90e30ffe1d3c39187751382272c379411f80fe42bc1a887471a3e49fc7e8923c81af00ec878874f0e8e01fc8578d1f1f9601348108521028204dc3d280a71fee426403a822d149a413a059c54d0aaa48f429090e280ff00ec878811f210e01fc09090db0e9e02cc31280d721d213cc0a4852121c6201c0d984c8829300ec06b807f023e421c3a3805924fe48f40a4836d0325035e06b8ff700fe01cc08f908700b200ec17190f0816700ec878811f210e016403f80d71fee01cc05982e38a4a0b5e144889c836725a44e38abd21fa122c16b40b3807643c403f81b30a42438c403812121b643a4279874f01ae3fdc08f908700b20b8c24590fd0e4a1dd44df9285099e413c5ec81ed13e202ca171d0f105af0a2485f41b3823e421c93f923d0d8605249c74193a48a093a0a4c11f210e49fc2f8812121b600ec87890e909e6) (ReplayFast.packedGroup 6 0x436c0208007213200dc867848b00d9011e0028f3f008a436c0208007213200dc86780472292122c0369020808f011c02f8653000a3cfc02290db26c608bc0208007213200dc86790bf00fe18943278d5712c6259c90d9233010e408498c815107b243f4064872f0be6024e2558fca810f17d43f7407f800a3cfc296806100c64082036cb6921f9018e85f81dd21c6001c84c806304de42ba031c037219e17d402180051e7e01046b0835105aa1cac2534061a17e001c84c80051e7e011486d875b26c61ed42208041006e433c98c90fd0be6316c82783a91c3a4d9c530405f800a3cfc329804521b61ed41b88041000e426401b90cf00ea026482786270c9e4a644b188f9264a40848a4897f217d011e39d8781000a3cfc3da879d26c501163da93630e7608bc9a687610a361e0442282988083001479f8037219e138c02090e909f2139c87190db0ec20114843873b1a32173c3c04045800a3cfc01b90cf008243a427390db09f2438c2de8fcb09c61d8449090f50aae001c84c8267055242bc0a08d5b10ce1cdc02490fd1b6a40841bd82408083138c0028f3f0082421c025804521b601e43b08f9b015101160039099112e42fc0028f3f0082421c802904f074e01b49b182a100961cec2718037219e13943ad90e3133204dc87c859d04ae24744e5826f215e35841a88fcb220243d42ab872d0fda4c2a020c897007742fc00382692131001601b90cf008242fc525803b000a42ba01dc00714f100160039099008242fc002914904d6421a002c0072132011401b90cf000a43d43969021266a2554942806304d6421c6b08fcb0072076c4af88df0126045c7fb81250076438a002c045008242fc0039099006e433c1358271210e42bc8a483c520420dc41c785f503b643f4480895b11fa0012022ca3f0083001c3aa403b8b164a6486d4007800e3cfc022908700c201148438041000e3cfc01d902125e602bc44b8893209e256c87490fd029e23f42e34045808a001c79f8e9d008e42bc091811d1f963fdc028807d1f69011e02280071e7e4c246b08ff7022e3f2a022c0450082001c79f8037219e00ec81080430ec6011c9848ff700be01fc46c88dd243648cc05790bf0502421ca3284e30a52144c87490db0bea358c816904f1fd243e203fc037219e024c271850128ca43a40b3908680c30a0485f40478082001c79f8037219e00ec8108043215e01847fb805f008e257c46f8093050e140451f4047808e42ba030c0450082001c79f8037219e00ec81080430b16436c27580650126236490d8047800e3cfc0578516808b001c79f90e3008e011485f81430076408401b90cf000e3cfc87184fd008e011485f8281210e010402193091ac23fdc7e5805f0162154c04988d911c6030a023d0e31e7e04a45489309215d01160038f3f25e6413c0308037219e13f4020803b2042010c04988d9243624040784041800e3cfc01d902103b2073485f92f3209d001e01b90cf0076408402187631d3a3fec03b8fd3210e492416e80451f96001c7fb80b10082438c2a9811b008e42bc9d390f900fe031415490f50ea6138c28d82af21b501fe2a9873311ce23944e889590dee38b487a84e30ea5011e7fb8fcb21c600dc867855306360a8ca20814711ca09ec4ac90bf1c5a4b2c27c90e8808300dc86780430a5a248487a85570552011c85794410082239c86d89d10b1226d487c40478a5a00dc86789cf1ab60fec39b90bf21fa0dd42fc824080830aa401b90cf0aae010c3a4944109ce239c87489191122010487e4007808a3f2c01b90cf1d3a3fec843873300ee49243b18fd300764084984830d215e43e400390e30a5a162c49090db21ea155c2bf89b509ce2744874923b112212b487e4007854600dc86781270ff6001c86d934d0a364ca482a8103008e43a40fb827b217d011e27c8bf0808b00dc8678e9d1ff6421c399807724921d8c7e98463074600ec810804700b20114984830d060604c418888672656028c86d84e30a5e06a4874904f00de01fa02cc52d26e101167fb804700ee1d8c7e9803b21c6011402c90db269a146c05483fb133901668278067006e433c74e8ffb210e1ccc3b18fd3074601dc01d9021098a139403f90e90a5e353402c80a880ff189c4fa40599d3a3fec843803b204242fc0fd8059146d01160238037219e3a747fd90870e661d8c7e980770076408497990bf26a2436c272807f03de43a402288a480ff272403f4059806e433c2728901008b255413d9285215e0bd49d390f880771d8c118803b0c4a011479f87e500ee3f4c024934d21d24924231862703ce0f6470e80f523d5011602290e3006e433c74e8089007213f4043904f00c20164843914914064c6485f807d21fa074c548872f0126236490d84a90aa2154c87a80311f95016602290e30502016485f40878ec6021a022c03b0ec6011479f811f0a52144c07b90e8823f011479f8763023e43a40b39087229251940a190be82cf0a0452a411f808a3cfc01d862518ba1d8c07bc627010f4bcc0438eb4808b00ec31287e50a5a4d3487480ef0c4d00ee01d804501ee3cfc2968db681ef00dc86792f3209e02bc4ad9233112e224c87490fd0a0207542f98668815f00dc8678897112643a470f90fc808b00dc867803b2292421c02292f3209e02bc79f87e51b6e43a4271851b21b6))) (q (q (ReplayFast.packedGroup 6 0x43a400a90af0022352c0894015800a43c401b90cf0002140c79f84e921b601e427f90e909c6010a003c5890a6d0006003800521e200dc00090f5003a43e400a8f3f00621fdc3fa90af21c614ac3c240158066426400290f11d3a0a2c1468285215e42fc00a90868063000487a80332132001c00290f1006e433c03b8031210e09fc14190af217e1e1428c852b03ee436c87189c91f9638b42da89551fee4a1417c934115e601bc8274031800243d4019909900ee001c00e90f9000a43c474e835100621d040258d9f215e3f2c1278e0d059a0aec144876f217e436c7aa83bf029a39941848ff680670014878827904da09cc79f908706a242ba00ec00521e200748578033213209e41368f3f06a2421a019c01d215e00148788e9d006600549d38193210d007600290f11d3a0a2c139827f05123cfc84c9087217e012c1668262800300148788037219e0074857828b04e609fc14488011e7e426484390bf00023f2c3a4857f1fee0c3487c4001891643f403b8007000a43c401b90cf1d3a0b2c13190f90e96000486d85150a3201048714001800a43c43a58007006e433c00090e30a56370487481cb03da17cc5f9904e80030014878874b006e0004867401d800e00dc867800521e21c9c00e909904f209b413b8f3f210e42fc3c2804b091607dc28c852b137a43f486d90e31fee1ffc2a887cd0b6a258c7e5921b05824af4256838d204100760038037219e001487887270066007401d9087050a3cfc3c28077274e07dc4e4852b21f23f2c87187eb013500760038033006e433c00290f10e4e3a7400e92d521f21d2c3f5908500a23f2c638862a8067001487890bf0f36270a00ec00521e200dc8678e9d003a004c03e8077010a3fdc79f90db051a42fc83e803305820ad47e582fb008e18aa019d07d049209341c187030e0a48dc12f829f077d001e01b90cf000a43c43938e9d000e3cfc01c828b051a09e414290af217e4264843803b007e438c00a90f5008a1dd44e0921b006618ac2a68fcb00a20b0409f8ecd2109011674e800521e20a2c857828d217e09e484c8285210e005487a87fd220100563a082c31d72092c00a801307160e0c9a292370e1a0a7c1df825c807f00148788285210e09e484c828b215e00fc3fa87ff21f243d405980131d7100fe02290db000a43c414590af007600dc86780390e4e026c55d8fcb138200fc90d866d21e9011600290f1051a42fc14590af00760a148438279213200dc86787271d3a021472080b3059643e44c08fca807f001487882850062421a01dc00501ae43c2003c03b21b6001c84c800521e200dc8678045210e09fc14190af217e4e9c41790f91f96016487481f726ae273c01f4059800e426400290f1008a421c14190bf1b6e408413f90af274e43e401d90db0e9e00dc867895312aa4a1443282f5209e3fdc0f69254808b00ec86d8007213201dc00290f1006e012c02290af05120b5c85f90e909163ff46db86270c3e36d43278e04808b1e94025800521e200dc86793a7105e27640a090f91f9600fe7fb90e30fea16d201dc007213201dc00290f1007642bc01f804384fe0b5c0259086807f00ec85790e9007e001c84c8c5d0c4a01dc1188037219e001487887271d3a4c6c93d83a308c602a405381b720aa0fcc081904f0c9a3fdc03385ed13ea00bc8108869017500fe00290f10096046201dc00721323174312876f00ee08c401b90cf000a43c4393882f05b64c6c93d8ff7074602ec00890e90076408401f804b210e0a0c85f9219209e019c4fa403f80ee08c4814802f036e0dac0ad403b809203bc01781550c990046417927b01760bdc16e931b0ede0b6c7fb8c5d00ee08c400290f1102618fc810904f029e019c00890bf0c7a0dac017804b145d00464178fcb016200dc867803f09223a744fb92e9210e04541158010800f00148788037219e1d440039087009609dc13990bf215e122c1a890fd21ea00ec86d80791a9602a487181f700831294874403b806e433c0039087000a43c413990af06a243d401d8fcb0c562554942804b04ee42fc7fe904f0ea2219487492e926ae0504090403b800e421c00290f104ee42fc13990af006e433c01d87f90276436c3e390e8807700148788d19027609cc8574007800a09b48784005806e433c0039099000a3cfc0208043210e099c8578045204200ec0f98059259e02ac4e780790276438c86d8fcb25324b8c7164059800e4264021908704ce42bc0028f3f008a408401d81f3008200dc867852d0a36438c86d929912c620ec90d90f51c5238b42a68fcb0276071a01dc0430076421a022c0072132010c843804504d242fa022c0410086421c01b90cf112e43a454b895b13c617d444990fd06f61bd2021c04521d2225c0214047841a43e2021c0051e7e01148749005209e011c810814f006e433c0218041217e073c43c8a36808f001479f804521d24014827852f26c601040039099229207d485f83d701560e9c62b83f104de37241a790ae808b001479f804521b64d8c1178041000e426401b90cf0ca6011c81091492632018487e86250c9e1cbc2f98d5700ea05441ec89630192486c0494047806e433c2fa80470eba43e40039099000a3cfc02290db0eb6012c0208c1f209e01d402f80630a5a04dc02c80a71fee16747e58115055d017e0028f3f008a) (ReplayFast.packedGroup 6 0x81430486b082271e4c9ee40e788c210fc36480e681ef16fc95b40f5a02203c665f8c0f02c2339a077c73d00331e2c013401580320052073c0190d29038600c86ae81bf006414e40cb8032032a006c0190019037600c85e681b700643f040d780321ab2066c019031d032600c8764818b006447f40c380321e6205dc01915f102ce00c8872816300644c440af8032036a054c01908f9029e00c80cc8137006452c409980320a62049c019051d023e00c81ac810f0064524408580321d3203fc019070901f600c8a4280ef00640d34075803212ba037c019147501a600c8ed480c70064207406180321e9a025c01902dd011600c8a32806f0064516403380322122017c019144100ae00c8846804f006438f4021805e006600c803706910066013803705a61c741188019004208d411780450152012c01581f703de11a444583d702ee2412015c045006e0b4c38e806103822d0c0158021004e0064054803308b61c2c2608b3915be08d40258b0704722cb40348a0f046208bc8899109224e09bc251911b00de2cc2019c70b00322134753868915fd00ae034871d00c2283c01380190056018c0508033030a50740c54063806e0b4c38e806115be009c1188019004208d411780a9259e03bc0258b07047201d418e8af5254e05dc83a4061806e0184169806300eb00dc1cf4061806e0b4c03180270e1608c400c8235045e01840f981f70096502406f80a100de12fc9419073214a403c84f88930bea42b430f86ca80df1b243d985d9104a224c454406180c2009a031c33100f901860108019015201163bf803704620af2019c019005608d41178edd00c1009e01b82d30e3a01a4118822f008a009c50789fb00ea0fc4087803303821dfc44b8a231426199403b4027808a00dc169871d038201bc0318b43148a01fc013831d15ea021476e8a80810b100c231808f150101fe01b871d046a2abc01983ef160d018e01b82d3008a07040378231045e0cc4087877f00c6009c52e8b5701223caa031c037046a2abc01983f107d628f2013c22f046200dc08790a705a601140e0806f0032009c4498897283201dc36b849d0bb2205c073806280ef00dc118822f1b9d01be01b871d046208bc56f8ae900fa28e408783f10efe00cc5708897012219947b44045806e0b4c118807700de0f6c0228ad915ba0954845406f806e0b4c034823500de0f6c022804b140e282c3de8a0880df08bc118803700ee043c03f806f010a205c0314085806e01fc037814a80ff08bc118803700ee043ca0c8893073d01be00c822f046200dc03b810f0efe1c2c03784c105a6009c07386c90f6617649ed4077806e0b4c0e0807d066201dc01b82d30e3a08c411a822f1686012c5838239010a09bc138827305fe01fc7a74085846208bc7a1828705160bfc885807f912e1dfc22d8da680ef00dc169821300ee01f601b871d15be0c941fb40778e3a0cc454040758e3a283c1988a0480df00dc1698019004e3a9ca0e80e680db21d445d4063806e08bc1224061888a216c0c385da808b119c022405fa21a017c8b3826b1f49017e142826d1ec1016612a905880970ffc5574045a4da21dc7e783d2807310cc19e4037808a00dc01c80191b86011e0f8803b8836481201cc039006f011401b85cf0fae07c4962881f083622144554039807200dc01d85cf01c100ee01b803b06a6011201dc037007604ec118822f008a20642bd404581c200e201dc0370e321c2c022813500761efc12c87e9069a2044118822f1d322ad450d8e9b0096154c0238ae2809708c41179077211e09b48644047846208bc57d82e720e2424c847823b0e96026a022c03b0e3208c411782590af500ee3649274807300dc118822f00b200ec01c813b058a0b24022805f112622aa01dc047006e1c4c3858231045e05042e48781008900e6118822f090600e42a18037008e1c4c385813500961e04293851b23f615e201cc05900720b1c02387130e1608c4117804b0f0200ec241405f8272455c891826b1ef500ee17e8036807308c41178039007631e402f403980b200e4117823305b2110401d8037008e08c4117813500c2017e02f908880c31c4c385801900561e04050851b0a5e06148fd936d2046186c2214059808e00dc38c87130e160064015803b028204d409d804b0f02028428d852723f649d43df89db060238ac0c384432045012e025805880bf43cc136909a80b308bc8444047806e016402f813b008e4f7202fc9db00b300dc1a6805914e1012e02581c880b300dc118822f21364224170826d21f62054879404b84da43ca023c231045e2064022c5951dd6443c13c914680871f5ca0f40418d16171201fc63b0d6100ee118822f090500e6119822f088e0b6201bc03b007208c400c8021045e00dc05187ce807703740348027152627fa01cc233046a00e421f847f0f6d00e601f80dd04620064010822f0072028c01d857b06ae2234333403f80565024a0c83910072126201dc361156d00e606f8231045e5024a0c81f30c5100de0348a0f00d208c400c8021045e1f3c06e80a701be47d450483eb0efe096a019c231045e126c17f86ee802b211c00a40318bca19cc26d8870803b4a0c44687ce802b1b1c51088c680231b244584005a78250144594001806e433c00290f10002138c27484fb0a0613fc86d90e31e7e)) (q (ReplayFast.packedGroup 6 0x2cc0948a25010e084c0d6408780462d9c24880c7281205d40bc816b01e6056c1018edf159e07ac043415b82d605d401181a90da62b3c0379260818f1b34248849512e626140ad80c70365056e0118491092e05740bc85fd16ed04a603a8167025250243678491092e124c0ae817502f205ac0d680f316ba17f44c2898f0c6206442488497092a021c5608203030504a603a8167016604a43678491092a16a435b815b13b504a650b818f281205740bc8a1d27b204a20c7c5a7145605be4078044818f008c05e80c1042e111c57540b380ea084c03a8167031e06b4059940913b6057405e8491092e12542fe898b12f2031c0d98ac0818f50244ed80c7282e05ba0d6c023036e2ddc35c8b668353125c24a81a91285063e0b3818f035a06de35a86b716b906b60b381ad12e626142488497092a276ca0480bd02ba17f45ae81b38226157a0d6c6d30406125c24a894301e606a62488e8a831f1b4c10180230922125c24a8b7716ce502407986b902ba17f44c281839d16250a07bc497092603da0b3c44b101e021203ac02300ea297c51881670d6a507452b41678896008c52f8493092e059c42e862f1322261c2489419106e17ec9028a5682cf008c52f86cf092e124c7338a35116e119c07b8a408137125c24a82030c2d01d604d819900ea29a40cd8a7b08ca3bda091c497092a1b7409189ab081a102c4a14075813601d40cc819b032250745638b1d08ca089a06fc0df05bd048e24b84950862104c20a8616819f0e941da409b824601d404d80cf283a02ca06fc5e900dd02ce7338ac68137033c54a86cf0926125c31888d1135e4bdc5418a6901661b7435b809b151d02ce45e88e901662a9a067c493092e1b3c3188997121624541018167043a393c20a80cf0d661adc06f8a8301ce2a3a06fc0df024b2cec0738b5c81bf087422c844d024a2c6457b8b3308961ee406f4125900610f40ae81e107ba121a091c07500462a7c5bb86c703062c4c0c78acf02ce1b4c0928b451322265c401890b02ba06a40918a2483531b1c401815d242a02f421e84610046060c58986f115d63894a0c88af09120f7441b8793063637920c7c46d089602c2079c44b0d9a296c108805701e6130c39f89fc82b702f42ad897526a505360ae8210825f04045004075825e01d40118a9f0d6a1b3c0978a690922125c24988e910ba18bc4c888d1130e26bc2fe86db02c229dc2228329151e169c09fc86b154d01d609f86b50d9e124424b849328324f7473388370e7a17ec4c2898f0c62066c03a8ab2827f008c7338ace825f008c24b84950406059c3698199024a265c4688915043a10544d086b50d722a7c5a28b67087a05a49f281a3144904a62488497092a04ba011d3bd004604a49d78a468253008c5418023025205dc55c4129829a4eac0118b3f027e2cbc32b8128829b008c9de8b3b0d024ef4011937f1675050e3608803040a49742c28604825f1ae42ad86510bf9046622a819701da056a067c49709260532057d4072739008e9d780230bae02bc0678a8e81ef067c72792590c6102be06780af28162942057c6c107421b042e6941b019e02bca058b6102ce2b02057c6c10b9a04643744023819e008c057939b151d02be2ea8023a75a4ebc067802301262942011c653035a04fc0118abf02ce19dc5a940238366194c0d680af06864ebc09f85b1011a06a4097896d12e202f48f188f7004603ac0a185bf245603dc0c78f328287033c560867708a6050a0d6c0af03660d0c9d780cf027e024c5a58a510b6202340d68653035204bc4b880bd11ee2a3c01186c101d62ac20d6c0cf14a204fc5a581ad0cbe35ec5b041ad819e294409f81ad169506ce06787af142d052e2368076815f033c5b68615019e2db4531814b15aa02bc553414b819e2db437386530cee059c5c240cf82964f44067415b853604b2067c15b019e2a9a0d6c1150922124c0468f35218e063c86a40cf819e052e963814b02b62a9a0a5d39b0d8219dc329815b170a22fc3468a6302ce2b54074846d0296161420341a98922124c046850c82331b04340868d2832276ca049417090a16040c5814b044a161c08c41a7897a12ec00992aa8327276c0128408825f02342488493025e14344b788f2831f013403c80a482b7056c0c3d3dd28321cf43608205283a203c4218185818603bc35885ef02aa50220b3c6d3024a49645e5415ba75a056c3468a3082b7059c500815b02ff0cb419c8a73279e29ba0adc15b275a1afc3d088bf0cee29dc53d80391531059e0ad813f1512168c9d686530922124c046850d12e223dc913802301da29ca0adc15b02cd05de236880482df05ac047416794d2112c36087e908de04fc248815127ba2ab41968215275a4fbc2b892ed22ea0474467415ba4c22c6c9ce415188d602ea0a7c3650379053608f89910c61052e36086ec828f112c05d414394a2255c5b0413f8d7e010209dc203092e12543518915043904e643a92c8826f12442498a99026a1794773919d0c921ac4259854901ad04d62698a9882632dec55389b316d904a63698125132e245422580bb089a255a093c4670175049624b8493033218c2091c08b07de079200ac0310d8e081433985e50c92137492085490a960052090c95123c1047e24a84971189047635f8895111e3d12053c16b014d046e2b58d808233) (ReplayFast.packedGroup 6 0x26dc4918951036706bc20892f8836305840f041af81821e5c15841ad906205642f741a98d6e33c20d0c35f2161063e0d18086824304844db41858f761eac013418388da056a0bfc327068236720bac1751b120d0c6ce417586560cbc6fe416f852203b422883df075a42aa0b4c0e5028e3eea08cc11902d105ae2008bf8828f33c40608ca6819f033c10d885d1226478c4598931128e1f040a340cf88a60f9c0cb821b122624448f189311276251c0674167907e278c0b3414d829a1302004c009119905a6004870082cf00244d1411980122322020c32f0b56046404680411bcd04ae076812b11de23c48f1897527263b020a3ce9505dd01862cf8060828711849f64137a7061b04102925d079e1bb49e8858502864fcc358412988c2487a043c12917a2021c09b8bc282532eb40b3846b028d021e0948beb117e2f8c0b48bdb07be0d8c2198bad089e0c7c2398949124624cc219941927ba20dc3c9837f010e503a0b4c48502cf2eb40968bfd00ea2fac45e816f17fd0596755926a82b72c0403e414d802e17ba09fc45f087e24940b293ac82770cb42289266825b04b409bcbad026b1b3409741318d7e04be40780c880c34b143eb886d101e018404c877b103d04b65d68bc302522fac9ee8793244e2f449ec8782825301d45d641258e72036a091c743097501f6929807c823f030c1db80da81ef22b4352813881e71e847158445109e1a943d687a315ae018c211883511661f4401b4069817a1e4c1ca40479cc607c201dc875007622da011c8b92902106c03486b10f1622ba00cc7cb0f21002602380090046006454f4087817a0532023c0230012507454f40098196002435b8093151d002600480f30196011c54a8655010d011e06592f7150622f40238aa681e7032c0928a990d9e03dc5348123154e047c2d986df136223d446980cb01e6044453940f38196002432d8a890caa2a542d980f3065e03a43e0880b0ee24984075858d0b2604b40448ff2824b032c07b8a6901e6002432981b110ea0a9c11240f78196048c553811f0b661b4436f89ab23c61c8453987e701ed047e06580f30012194c08f8a8308c20e0420083cf24d22a6403e865510a22a5208fc0cb1402048c553817f019628040808a690da2080c0918aa70926049454c8129023e10347478545026a16b4544412988a61b440658123154e243c4d6821f17821b7c0758a8f0b5a07f45444125819603cc500810114d2114c36882030012194c24b84950cb62a240508ea1118a04ec4a4819117ca11ea091c0cb0012505454c8655008e2a5207bc0cb00123a9454c8655152a1b1497b87a1150603a4928924b14ee29a442e89a914f503ce06580090ca628c433286630cba2a2454a8a990bca04e2065d41d0031021622587c9010a01143c480c4818f112c06589e9018e084200cc6cd040a50649ee880f1086212c0c240158896497c36382050bca00540189241285621bc00c40cb80ae48849e589fc818f15cc4fe400d8772117c4ed9409001a089a03ac6cd01c1002603a8009283220dc2259205018e008c24884971cce032c0598b7f16e62d8456486b50bf61bec0b4898d15ce2e144a881ae8197112c90280c70046049407b80cb0d6a06b40738b44819750649ee873d0186506441b84970922112c90281250bf6261c4d68e6700462dfc07980ca81ef031c0598b8515422d82059d41901664f72079d41927ba1cf42d980c3167e2d849f28a1e81972b2436886da818f112c0118491092e12542a6816f27ba50649028793106e06b40598b7f16e62e142fd85a71cfa262a059c73d0185026e3e887c880eb01d400480879532026c0118a9f117a021a03ac009153201d404dc381150501d60048a9900ea021ea0a8aa680eb01d4534845300462a7c36880091532021c37089ab136e478c4a8821f01d6026c5008ec1282629ca04dc07514d2008c54f818114de114c368800915324f3c539832d08f2103404d86b70d6a2a3c0658a94810f01d453480091532008c54f85a70b5a2a3c54481fd01d624bc35986b5152a19c409b407580122a6424992e711d2190432391c28013021c0048a8308c238d403a40098046021c54f86cf016603dc53d8467001222f40f88aa68013021c0118a9f0d9e02cc07b8a7b0012119c229849709260acc36e8123032226ac1ee898f0c5e217489983eb14ed02ce0438a690046021c54f80b3117a04fa059c0870012008c54f86cf092e124c36e89ab131e18bc007c85d11d100260118087153e1b3c24b84930012003c54180b3032218c44cb89150dc604bc53440b3810e008c54f84970926031c317899712a202cc9738a688167021c00780b31505031e043800f150600245008023153e1ad454a86b70d6601d442e8129026222f4344884d0922124c902841b1152226445a91b323861d742878e3a801f021c0074009810e008c54f86b5152a002497b8a82801f008c54f86b525ee2a52004c023010e2a7c0948aa7117a008c0438a9f0926125c079898f0c5e1b3c3188129154e031c4db8951016601d40e586ff001e002437c86110756068448189ed10c504a60438023153e1ad454a86b71d4e2a3a079c023010e2a7c35a8a950d6e2a3c4d580c71d4e2a9a063c8bd0b5d02ce0438023153e1ad454a86b7151e114c753884d154e482445e92f914dd021e03a802302ce)))) (q (q (q (ReplayFast.packedGroup 6 0x16213ec461069e488a0c7c01904f6197421d86b705d6063c47492f70312017481c8887038e1eac455427b85d6021a06cc6b71782036436e4269991a09dc65842179a2e09dc6b941a188ce056a0c7cb9b04ee2e7a017c6c701a6111c1a9802e82e710fc9ca4145810e03dc0d040fd9a56123c6e640d1886e0cd41f7823901a20ab405e841704d1034619a80d081b34bdc0c740458b9e01143bb87d31045025e68b92b11a5100be06c821702e6025c01782970f61025e07e8097028909de22c816284eb16b4370427387da0f9c6d1425999de198c12c427184720ab20d8c3e3036109be21a8433177900c61f181e0805700c4015426d8bd65212126c0e504990066a09801884d7169c370426986fa0842133cc9d0302332212bc435190908fe3688cc9047e095c67d425b8da2096a131c7970b4e098c49493de84c71adc4bd89450db100661c0801884c31adc36886db04bf26ac8f1926b195d097621f835484b7198c189425999820c4c667422f8b4208ba12bc31301a9094e97b8e7684a3198c35a9300849b092c7e6420fa542083a125c0c1190909162e48e5e84631b844d888d3193203bc642422b8846245a0f3c0e503ce3f320f5c843004d00ce019836883cf2e7c0608c9a835f33d42d68ce48033505400c416f867606ba0a1c8bd0c2104e61258055822a0152095c2311dd9049632a888081ef047c09540d78872050a062c72f095902ce1ef82e48147114c43f403b8da6243200cc0a30076006445e806b8186506467a4019814600ec00c859f10ea047c3e480c3062e35ec211841b00d6079c90288ab0166036c6c0932120ae434487983dd09f6380c2d68d8f1a6238041968766816731bc2d68c76814700642d385a101465054061941919d9028e00c859f00d5026e22884531a2901ae269867b25ba21d409c87d526221aac2f6876d024a01ec3ee81eb0456008407c80a2801300244b5403ba82a006418b841b00d637cc2d0803b1bd501ae18b841b0b5a169c6f1803b818619ec07b401980d600ec45e80191af649b418b841b089a48146ca80b3049a031404d804501ae198c65a40d794d6065c65740c59b32198c06b40b39886026c0228c06807700646bd8d851872343c35b926d1afe115c0cb8a6b0cc600ec6c3401980d635ec00c88bd01660314a0a83170836481443a926d08a205bc06b86530cca198c70480c3048a4b220b7c6b70d6a384206bca6b032e0352062d4150f92203c3ee80c5182d02ce0599415062e106c902926d08a2349469d83e702de252408f80d71a1505be4998c9928323b7441b816f1a35035e21a8838816730a404d80451805006600c8251062e106c9028ded08b202cc18b841b240a49b406b86a5115a030e42580c281af035c5358197199500666bd8c8d28324f744258843010a006408f8dba84a302cc606424f8d6e32ca126d4151a2901ae31288750f920004872858d0b123fe486e806b0eae13444b389a510c2209c41480db109643fa0fdc3251c91062e228831f1b2d03be3cb824c81af194c09c8c62802b00543669409282e4f74a0c87a103164a8439e88430bda07ec2a480ef01ae0ec2126c3231011092e1258d8d0676350a125c32f06423572120cd430182361202ac343178e0cdc6a3405184a2015402882108007000c120842c846349ec1e183c10c9d06ae0d582308493115c53542458d4a22b2120c793289906e6362924080df089c0dc806e847f305c3318cfa847b4b8c714423b83a63c2211ac7070e1e1e02119d22527f64f0412e94051de508c633e864a8033026c00c8026845f1994535411f90ea0c5c3e484231602047c097422d9b1a1c84697422b8a62013429c4221830a38aa10ec5b30b5233d20dfc32b037d086e18d9264842b1ad466e417f8b5205fa106c6c50a92152c015804b0c3907ee1048e5280bb01745d5412589a61db476b81250a7107de3688bb883eb0cac1a18c4283df16cc2d48df2829f0fd40a741eda34e21ec707919a83d71de43be802683cf17ac41a41e58b522eea0efc43312ed06ae0da81aa83bb16cc6df41d780f2493200ac673002901ce052902700e608920d5c1ab004105fe36888d50e4104ae580804108c201f2087c041142a1b34020810f1db62d1c0c9402d805a1a4c095410f840a50240208edd25ee4a940aa86cd27fa485408780250ace1ac2087c041087e4e54366921527fa3b741c4940925ee0704a0c808727160b2405688931dca05fc12e810e8383007c009818a831f32043318e1682eb214c9ed4041831e4b1c02087af031d05be0b0833282d311249024041a44e032c0b48041031e1214043817501961afc45f812f06ba03940a38e3f192a32dc0e08cc5194e05bc6694169831e021c0ba86bf0b860d740b44041a44e0102093c01f09c10106043818f1b12075c66f86bf1bfa37bc695844b024e37349d1804118d1075e66f8177031f063c0e4c7d703e24b144078791083621b4031803715a1071e580806281332c043168843101e02620c9d41d0325068607281471f99063e0d0818e838310cc6624119847a08fc08c41a18196068466f81b7917a33fa0d0c0cb19fe032c04381bd03420d0c04981b6837b032c66f41a1834206ee235815a836f329c0d98cf08343021c0ba81a0836710d42d986b701821e5c0db8bc10d3215744be8951125606ca0dbc435135a) (ReplayFast.packedGroup 6 0x3de667812119dd020609680f70102051c0728fb2811322fc00480190112399c03288e910ba33c40a0ccc1199e336c0cd81df1296269a044c8bf001200640e1813908961b3403a920502821974044906d272e417c1398d271b9637b498041419bae36f41f18dd71a6e36f46f781970da210cc0514139917e00640e1800919e204ce044905081b30964648408983360664690403b99820584677402fa44e32ca004c0cb005e03640e488bd001211b4474885d00761b3c0448fcf10b6016406a83e7089e066c67d8cab1df610d44cb8951066211ca090c19b1df5022632e86cf11d2217423686b71f9e332406a83ed0336269c49f897b1326242436d86351df6078c2cf85a1098a33ec0448ced00fa1bf4764403b805e006406c81c9036d002601780d9039222f464c80d9039200bc45e801919fe00ec090885b0d6e1b3c32e88bf244e026c0e185a104062f2c0cc8911122a39c448388d11546035467d83e70bc6266c44186a310be0022090c03b0b4222fc0e18c990cba06648248ced0d0a08fa01dc6b700763262084c3ed086611ca07fc43508a220e206cc0311cce0364018801901fe04242d386b711d221746508cdf1f9e1e5c367865d19961b6c0cd89ab135a26bc4c78975120e3bec3198cdd0d3e178442d86c5109a156465e84a107c647dc310410981b2072467140ff830600c206cc0190062036422f815a80cb042406c4031839200c403a9419106e112c35b801901fe34bc69585a70d9e197436d8edd240a26b468b80651a5103fe0e4803100ea4f74a0c873d0f26112c36682050d6e006436880ff0f7e1e343c587890242169c099865d03321b6c53589ab135a11344c78975116a10bc42e86330d3e157405e82112496054a099c44b1dba48149258daf1bea096c6e641219bfa19740cc88b911661ac4226885d0bc2090a07fc135006100262a080088063072400c8031191a1adc67185a719be19740cc8a6b08b2489c65840318d6e00640188c990b4e3254367865d25ee22fc36d8c93191626ac2f1819b131e120431940318d6e00c432e819901fe169c5358459117e489c13040ff80624bdc45f80d508ae33ec240899a8063006467f85a725ee22fc36886b700621b6c3318cf680cb261c958403588724e52004c1e103c600d40af806500121332069c22b1c5500be065802e81a31b3c16740b1886a011e2d383390a8900de22586cd0fae011c2e788af258a20ac01b875f0ed6208c2cd813313b5025e09c8bd4805f00bc35b8019012e072491388bf016210d406886cf0cba1b744db895103163ba465740d1886a1adc6698cff196e3ba42d38339129a15144698c951caa03ba058cca71956326c64f86cf0cba0cb409086dc81330cb46554097805e1adc00c80990d9e197436e89ab23c62f2c04b815b244e11b4643409988de026436a8041279e05a445f815b08da32dc67f81c3065a169c82890b121ca05042e48f410d22075487540978d6e197436786dd136e25440fd402f805e025c2d48ed8812f00bc08a809701a202c40c98c8c816303440178115012e1adc058865d0b521b3c36d89ad124626ac8f18e5702c610442268405244e350c0b781f1045903460dd802f012e1adc08a80b101a2034c6978d0f065e0c2c64640d38d6e00bc08a80b102c611340ad40d1962a034a04bc6b7022a02c432e85a90d9e1b6c4d591e3012e034403a824c81a3045472b8075244e079a058c019021e051204bc11501ee197421d80fe805f006401780d10162025c73386b70d9e197436e89ab131e11147e78ccb0336481447485dd19b902c60178edd016103f645f8cca81a3035c017c0fd1cce00ba04bc101010d00be01780fd00ea1adc06886cf0cba1b744d689870392112c00c920528324f7441b884b0f7e1e2492581c3012e19740b18199089a41b444388b481a300bc07e8075003236bc6958d590da207246fe8797178226b4491893301a103fe23083cf090e223c87540fd805e1adc00c80fd010e03945d286cf0cba1b744d589ad130e4bdc0c4805d175639b47d98e6b0bc6153c2fe40fd820202c206cc46d1ffe4b9c9308207087e497471280b9032902c600c80b10d6e337c069d22704d102c601786b7003211843f180b10d9e197436e922711721f0445f80d304ee32642d3823081a7097c64340b1917e03643688c94810333140b08cf6806326ac8f18c951082334a017c02f1dba068401780d7174a00c4030c46d00b311044278e2b16021eac56b403180324f3c0e186b70062016435b80fd0b4e37f2018c1c30d6e00c402cc18f03364142018c6b700c203f2017c1a10d6e006402c8081088e00bc367865d0dba26bc483803117c22f5c0cd930103622edc5f4846d016100c607f93cf01a61adc367865d0dba26bc483821704220574018818f9afe09dc68e4031833600c2017c081010e373407f8d2b08ae00ba07fc0d3088e4b9c37881c5041d00be6e686b70daa34ac07e9301032e08bc2cf85a70e22379c0178dfc81031adc5d28cdf031e197414a846b068e332c9808c8d040e03fc112830f01020c14948418f8d6e337c367865d04d21b744d58939131e332c0cd816911d2217477d8dad143211546584059a716016206cc0d91356478c669926b192901660d08019031e09ec13e86b71cce197436786dd1356478c23081c3176609dc5da8fe70336)) (q (ReplayFast.packedGroup 6 0x53c0368cb6829f19fc3ec414ba3ea003a036c06d02be32d206dc6b50fe100c621a8544801f024c007846f01b630dc03080311ae9003e06d8d73001e043e45e81c91af9003e06d8c37001e32b455080db186e003c0308d0d1ae6114c6be810f1af22f2c0b191e30d6a251c6bb8181109a48246a0410f81b632b406d8c3700c23434225920524da35dc1288d7081b7035c06d8153187222f40798c4281b7054476e8c06817310d419c86b5257501c664d8339197501b664d818119750186080806d021e01844358e6702d632f2037c5a903b901b60308e671812399c00480e700c2043c7338cbc80c3018423683ff088a213c03e88ab0e82052c1ce40618202035c0309261020e11b47ff92e710d6081c1ae809700da03a445f80b9038a1114529406da4c211b43128019029e01b4422887500de153413280db0b26163400084b9048e422c85090a3213e41cc3ac807109a2139411e410f8202043a0b4c66104e9026618f809882bf057c4a7415b86ba025c858410f8242043c237815b0fd20d7404b816d02d2399c5d04169917a1fa436a844523ea0ca40b485a7175105b6237815b0fd2025c1ae810f117a05b47338c9d0366024c660416d8b6622f43f486d502d30ffc222884f01d20ca4715917b26423aa42ef415b82b6043c0b4886b17bd05a68fa80f31761056e087815b02d221ac6be4169a3ea03cc65d415b821e056c4358e671991057e4bd812482b70cac23791f50f421b2407280f306ba32ac67a80c11f75052e0bd814a821f04840ad87e908de057c08788bd1cc1057e0ad88bd01121b240af81690f422f220b4c15b117a022437d832d117a1fa42378e6082bf05a40ad815f1cce32b20b4c15b117a022437d845102b616cc45e846f02be35ec020891b136e254497c8e671939057e45e815082b7056c4358c53109e506460b415b9cce024c0044153909e1e84a0c86c9001105463f98088828f114c1cd4143840e11b407488e924c2050c973414586c60954727819f0e89050e05c8acc8283299403192c481ef406480481d51e11034e02b84be819b3e748eb827922c5030e35480cd290100ce090803280471f5c0114033839200ca042c3fd087e20f442780d2806703dc04280331dba3382042c0330196088c6704033819600cc0498cf280d33bc403482aa804f44f49028689109a0bb420d92530f52018c01388b50eba2262019c0c31a02030c0198e671a7d00ce061846f0a9a00cc229844b0a9a3b7490293dd2832371c70c8dbb010a20dc35c81610bfe386a061c0c31952030c225846f0a9a00cc76e8e67240a50644a08d511a12359c41b87c902c2114c35c85ff1ad504e62d18b0e826f251c34d8bd28187040423788bf026e504c43a87c9062e108c20d826d0186036c45587350e8208cc1ac9282826f11bc2a6803303960ce40e18d232082489c2378358819b033445b405188961b349f3805082270ccc148831f126e249c08982b08047173c962800b26be166c3b58022806700cc0658ce0806704840194133841a1662019c10100660052098c2ed240a0c1c20d9321117104be0b6817b004100ce45f80cb006604b618b88750f92030c33f841b11324c84455412196021124407815b025e108c07d848d03d622aa07dc6a50f56061445381c7106900ce64b8d0119fa33549138cb9065a00e4663880f0f4238ac35280fb195208843d5886d006503ee72791e3128e10d407d411f8a7e1f0c3ca82930f0d02de3609390816b300c0cf8c0a804b4dcc3ef93ff0e7a1afc21f8b951b761efc05a80b70e2a1e240124065917e0192054c6bf015103fe1f283eb188903ee228832507ca11ca016c45107be0d8c2be80fe802b0724016801501ef035c1114015805a00540d18b98802b04040168c6b190600546198c27244e047c40788bf025e31040e18d2318be1a941968e7101663144427822110da0da200ac02d184e00b46418339117e317c60a80151dba31fc01c8c50817703ec3f385c909ad00b69de802c81534e4409f4025817602a49c19373040a4fbc35893d10c0a009475d93f50bdd02ee102845d069612242438ecd1d224d1418c402d826200b46368c17117e31842428c53186a112c0bb93dd02a230a46dd80851886320418f8038805b489c07b8c65187230b41918797181a112c73380bb183a11349f78b910b56030401640f7a44e03dc6188c3d090a312c45f8c5907be03fc4a391e3182222fc62c817727ba30846dd80851c9e31d207bc0f7030e301207bd227067204849cf835d01ee4542090d41927ba212c3df87891166221c9d6410f821e30e40fa8b8c821f0cb41978b9081ef2e2c0608c0481c30f3c92e82050d8204dc9e886ed0b0a18e2016c0ed005901960748d7b0d8211b49308591080d0026044800900ca03660e48cdb117a33d2032c009003201943f180d911d2038497b885d0d6633c45d486cf0cba3f3c10e899501ed036621f8461001200646788c910d9e20f497b939504b10196004801900ca4bdc45f8cf10d9e035c06c4089801e3b740408009003204e404480410cba043c5d48cdb07ce050c4358cf4821f0024068c8bf199d022608081388103035c007c8bf00120064044800f021e399c0e18132801f022445f8009003204e40408041001e0502040c009011222fc00c825325ee0f3c0c4885d01021b3c06889ab131e) (ReplayFast.packedGroup 6 0x9e0a98fcc8047024c003800b00a23fb41378b9b173a2ea402381c91761002e01180270b9e1f5c9af800b0d1205043bd942b103d009e013804319c5016e902841b00f9010e0138043244e024c3688051197a32846588cdb086e0c8c1488797178226b449182708087009c0038c8c804f008c021805b244e009c3298051197632ac664806d0522062c21a8949124601a467a86b70a8a168467680a119fe00e445f80d480d310d4361823900d1009e02d80230da201440428c9d00ee2f040138ca2810b1b440c08947129e478c4bd86e317820644013808523fe33c2042ce4f01a1016e0118007244e32640138051000e32242198071190a324464385a702761a6c34e86cf005a325433a8c8a80870214043805b0406014402186970d6e093c6608ca3005a0342043c0850046014402d80870d6e33d466080770dc2167c0d786870fce02ec00584d50265021e02d80438da21b744db8951008501c635b8c9080b7014400380711911010e02d8042810b009c011407788a626dc4a884748087014413340238046010c66e80770caa010c049812d19bd01de0499227008608540038051191a1b4436e89ad124632f46508ce319b632c421b879706460a4413840438046010a033c3df0145012e0c5800e8087010c03380931cee0214219804b194632ac2d3833f0a89012e73b808500b61b4403b86df0b3e021c67d80f90caa012c67f40879cee1b4436f81811782251c63381af23c611c4122408580a2332466080b1193901de4db89510e11010e01180670086001c64986550cc2325464785c9009721d435540438086001c0258071800e3264648807104d5010e0218007010a324c32a866100ed0216003804b000e324c64c807102d2049403bcc8f03fa3252033c0230ca6024c73b800700ee323436886dd1362234c4d689231356080c0288cdb197a328453f8cdd19c610dc3cb85a7244e32c4191829108b2098c08f80ef055a0acca1880bf0f821f14033808519b219f42e48cdf0b32178c0ce853d0c2e228c08c40858f2e261c4ba813909461a7c35083730bf501de01180931cee194c03b805b0ca6001c02540778ca6001c025800719263264038812502d2325433e8c8e80e3001c4db895103be22fc645405b88a61b4421983eb0861012e0288cc91986327405c8c88800f021c435808508da040403880070b3e2fbc343804b02f24984989807725a2014c29d8a270401012e042810101ca01c40038bef00a211b4930810d020e012c3438077013e016a03ec84d05da01f439f8db0800f01c408080850daa04441ae8097000d016e25a861f26f2016a003c68908da04c407488e905da45ec593888d25f6001c2ef4087a5ee01c2042c0710a861b0c103884d0d6202142f480df00ee023c043841b01b9021e8f5841b084a497c2b78546810b05f425b8db080e3399c038808713a604440388101010a32943678bab066e32d40c5894f12f621ac67d80950366024c633408791823372038c9d3010e01c44608ca080e32304088808700e204040208cb1024a26ac496898f08da3f3c66580e911d211543e0885d01f639cc4754087820211bc0208125136e2544038922700c210cc0ef81bf1f9e32ba038c46d0202021c09289ab131e02645d28227032201c204cc101010e04944db895100a22e840ef88bf17450216460804080e31204475406d813201c202cc89b264222ca028c0fd01ae0144042837102960ffc91380310d9e01840368edd00b21b74329816a80b326dc4a8818b191901461b8922700da021403080d71a06114401886cf088a48140798edd1a0e014432a8058810b052c8fa808501fb1acc3d0408586e2489c018806d010a058c07e865302960ffc0b5c84f088a1fcc71588a1264222e421183991dc23f5207ec4590d9e0acc36e819f136e25440c580fc82c70dc4913803102c6195442d8ca482c70dc4913803100da1164159819f117e327a0afce4f23ca062a04ac6e10dba16cc04a41538496300468240a3833e028a0a8cc230caa30920a5c371244e02d209ac6b7182104ae0e7823a816b035c0e480b4821f30747278c54816b00c431280611dba1fcc45f8009038602d48288c17117a3032018c0d7006103ee19092ac806303cc01840db811231d202cc25724c900c6018805901b63b7467f4059917a036c087403181b600c43f9805923ea33fa02cc089190100c606d800f00c21fcc07d8edd021e0cb409583ff00b206a46788ca70b4e00c2095c0891825043e76e8cde81f703ec8fa8c9481f7022461240f999f6198467640db8fe600641ff884f029d029e0448c688143179426985c9014214cc25a81ab0a9603e42cb40958d6a33ea028c051065a0c7c68540519a5e0c8c681400f80da003c028893d1ae50146028806d021d01460368cad026a01b404a8d7900a235cc0308d0d001e10fc97b8d77024a26ac8f18e4f26d235c204ac06d00a20e046b9405180da32b40368d41086a0184686800f00a2036c5e4940b042650244ed8d771b2a029c04a80fb1af2195419892ba81f719fc0da81ff0256120a06dc43500c201b468684530da2003c19b82e91aea2a841798d7d01b635da036c0d7001e01b4031c3ff00b3213c3d080591c562c0421187ab01f6018c44d875d116501b642d800f00c2052c643806d01e632c445e8cba80db03cc658884f07fe))) (q (q (ReplayFast.packedGroup 6 0x1e3c01540198ada4b82007c005031a068a004c0050345001e41685ee800b07240028023244e001c002812102b5001e913800500121f8c002800700861bec01340078032003c03080e70242001402880071856312c60d881b171d0066230804b087e0dc400c8005005a01d401780e7000a24f46088c03180e011c5c5402f800a0022011c093004500b60738042803323a4712812925ce49840a1815711124a4415b93028013039c01140058392002401c8019117a00147338edd1a35001601c802f0fe638ac427814b00c60ffc02c886d000a01840749261264201fc085810511421d0409782a4800b0014016802f109e006445e81c902960ffc0a7804100c622fc42d87f3008900be00c88bd0392002401c80551a35006691380368013489c0e4802f006201c42d485b3043200b401c80050196024c45f8121003200240378c7708ee01a402040718b6600b401c81ef0fe636ca018c02f0dae0724016800500e21fcc0a58bef00c6489c347835d012e4292017c1c9043200b40028093005e052c1ff8031117a22fc76e885b109e018c0a78041008b489c03440318062072410c802d244e0112017c1c9007200bc45e806781963322017c1c9005a00e40188093043201146d581bb005e3522018c1c9005a001403887a1117e216c42786b302960ffc0a7804100ce22f40184071805a00e40028bdf117a2f5a017c039103600ba033cbfb17ce4c3c32a824880ab03a43f38060803b0f7c00e4039a44e00b40e48005006e019c01c80e9012604841ae805500e216a493e40719cce00b406c403980ce00dc45e802d039200140658093117e048400c80e506ba01540208fbb02a648d401c8dd880cf00dc45e81c9000a016e0658bb0806f00b40e48005006e0114074805b0b6604841ae809724f9016e01681c9006e01147338ce2808b00140658093117e048400c80e5191a0d7404b80411f7609040768feb03d241040cf8cca806f00b4002803181962e92016c121244e00140e48027887e0d6c993401d88663a7a002c093003a0e04002802700ea00246094027927a007600e8019812604840968018803b07240028027003a22f46e292270059009e00281c9003a22f467f92270d9a50646e98d9d106e22fc6b680271bbd00760de8005a44e22fc00e8031019601140028037188900160228005003a032c97b8037001e11540188081189a067c32a848105710116002801d0196016c0228caf25ee321c65a825b180d011600280cb003a00c497b818900b6389402286250386322c6688c0b033205848044045800a10fc00e80cb0c4a070c022865d0012066c3649397209101160228c0280b70d14002401d927a00160658005003a22f460680378126002200ec0050392032c03380311976332460b8451086600241f686fb00da04240a38947193224e47e788e901aa21746b44005806e22f40e480cb0202024c45f812100d20bb4902805b0262106c0be81f3116e0b341ac8005003901a604d80d519f63264036819f0caa00e415c8cc910ba38ac42783ff00b100de45f806701961b3c6588ccb0202024c6468cdb006e1adc2d386db0caa337442d80451979019e0e480cb19c501161f08459028900de4d591e31c9e332a013c43313b6502405e815d0225008e011807d0032009c03a8c13004601f403a8037008a009c0338c1718221b440138bc11356478c7278c0a80cf05cc011403784ba008e013807d0046011410c807718ca1b440e48c6d178226ac8f188bf021d008e913807d029601143688019004e019c61f8c4f00e210cc35b80370046320201bc0371825019e03e814b008a009c090806700d2312c6298c2b0d6e02c2034c433004e032c0344067824201f40a58045004e3964033800f1856057c6224067808a1b442198067004e01f401b8e5918150116022807500fa021c1a2804580fa04040138045244e3062022c07d0296009c0808c1b183a10cc00c8c250d9e308435b808f020201f40138019184a308435b814b1836307421984510d9e0214a0e804502a2086a042c0850111023e0118c28811301f4043c02718050216913886b004e01f40408c0d00fa009c219806980d200646088c13180e305c36780238b4e008a040c03100c2306a03ec121000d01de00c80a680e3006406d4069801204d2025c4210185010e0e5808080630dc405a402d86e200c2013c1cb011100260e58008804722f409d400b8a3a15a2003c93d0196008c0058007191a009c0168ba50086489c66d8cb1008f1adc0bf40438b822162016c023004e2e940038c8d0da2328400580eb19c60cec2d9809319b60304a128bc0804f0724011809319b6338c2d38007191a1adc00580eb020632c422c81f68047002c075800700a2024c01180270da2114c021821f23c6251c0238b9d19461adc0f2402781ca009c5cd4023801603ac01686d108a6087c8f189470206008c21983eb286d00b60e48007190a10d40498c9100e20144644800b1932169c0818c87027622fc34d869d005a322a023c4350ba2062ca1b8ba1173e0f7c9eb8ba28087114c10f91e3128e099c219847900862e748f38caa80870cdc19c8bb0804701440258c9c8017008c0058ba51942024c0728cdb01823f32017d227001d008e003800b012603940118027005e328c35b817f244e326a017c6d1086a0cdc42b82e9005d) (ReplayFast.packedGroup 6 0x13e06e80e2806f37e401b8038803b013c00e400d801a0072024c049003900a6014801c82074f1c00e4095812a0072031c063003904069ce801c805f00bc00e40ff923e007207ec7df003903ee398801c81f32d3400e40f78dce007207ad3c9003903ce374801c81e319bc00e40ef8d060072076c681003903ae33c801c81d319dc00e40e78d760072072c5bf0039038e375801c81c31b9400e40df8d82007206ec6bf0039036e35e801c81b31a3400e40d78166475a069c80d0039032e345801c8173172c00e408f8dda0072021c043011d01ae05c806b019500964fc80131b21003e08a81c9001e00260128008801f1b3421e88ad001e38cc9f180ac80d701ac05c805a8197032c5d440699e5a225c79a403380664e0c0b8806880870fc4021409f813e034a06ad16d1eca02c48b740b9817202ec01c404fa6e64f4402785cd0b7e158c07186052551034e8d491bd01463e5a04fc0d3013e02a47c240d3a34202dc7c740d1812e017492791d6819f3c5c0538f108183405c80d80971e1102be06080af016e02d47bb40c1a3063dcc05e918e815f3dbc04b9186810b437c04280a90c7e435a038d067016e418a036cf9d0152470201dc03b2321018679c90cb0146436202ec0b7016646ba01dcf79016e462200dc0cf1e6500160e58189007636044cf84bb0e06001402e801b039201c200dc06b00363a0c7cc401b8036073405880610ffa41ac8e88e5b237d01868e791bd1cb641a202ec005133e4b846c0924f007601140604005933e493c0368f3709761d0c0e5800500ba360437288a880bb01b44cf92e11b02072c00285cd0b96017403880af0b12162c03087eb1e7502be4cf8f35015e3cc2036c1cb000a01b42e6805c818303047d2401b83b6006c04c80b32062493c81b408ba4e6226a013c1c90116009c0044043811e4ae402140cfa1be02f486240a1819e3cbc79b80a11e6103269aa80c8819f033c86480a321ad033e05880bd2185032662e83d6818719fc0d340c19f2a1554780401b8a02006a05fc773003502f6281801a8177169400d40b98b62006a05bc4fd003502d627d801a8167141c00d40b189ee006a057c4f3003502a6278801a814f13bc00d40a589da006a051c4eb00350286274801a813f139400d409b898e006a04cc50b0035025e284801a8123141400d408d8c8a06b2016c485005901263609343009227aa03ec73901a50076013801d00650026004803280531a0437292c2801b003405b8029038501b6046801a804b1ebc012402b83f201b2003d20f0056180c003406b8b46006a016c0270059019691e927f0ac23af2022c091003500f629a806b003500b60168032806f128c00d4033819600f200dc01b0089007600487e90131006e01b8033003a006c9cd8dea806f0384019c0990037006c3f4803680374fbc36086eb0036505c4ed940928324f74242868d112a22441c481c1014a4b0200ec07d273e01f49d6807d0066121445f809b00ca489c5e787e908de1a3408e801d07ce04846ed401d88a200cc9138bcf0fd211bc00a8c490df600741ef836306ba30bc4a48ec31d8e1062032d22700fa01949d78c3a80cb489c0328d1108da01f4402804480cb01f410c88bf275a047433b809e8067011491380330392364a019c07d015e01f49d1809700ca00540e48032813f072c04d81c3034a37fa04bc07d0b9a4e7403e408b8f5e005203ec1c9006f009c004803680db01f400a404b8f3e04ac02c404387d23682002c04b000a010a019c8bf013634d4019805a808b011435f8485197e4e0404b8ba700da323c05493a10dd63364607818907da03d444a891f27924ccc055808b257d01b602286bf27024e840364097a73e0112036cc0f008a1afc9c88ce9090a32fc673809700da336204bc045090a062460786bf272205cc09f80968137032c666407ba5ce01ec93040998392009c004805a812f070c07881a52011025635e9336808f0304023408f81fe4ae4623408988363b4a035c06b03da21ec24f4087a09a021c79c40559c4e0152043c1cd2039021682581cd203502061f883e91b9501fe2e6802680fb03dc03e81cd03b6412203ecf3503a23c7203bd305004d01ae0f6806b09fa13947c6406b9f0613c48cf4011a79612f48f78010807300e403593bd1be501ae0358e1319ea01dc00a803900fa34e4242941d00ce01b4708407d82ee00e203bd3af007101c6033816119f501be9cf802680db196403e4047808e4ef40378cab194201dc5ce834300e230140368c85008e35ec45f8ca711d2327c42e819b06de020203bc06d02023212036c06d180a01c69d7804680db01b4650806f070201dc653406d80de011c45f8071193e329ca098c9b00da01fc040c485193901fe0cb801d026e02ca03ec3ed02c20fe203bc04700e24ef46504071808e22fc64f84570da62f2c8f18947090a32740b2810910ba4cec036406fa58e011a034c7df090a21349d192a480c716fc35e81751019018679c8fc7022e3fd202cc79f1e3a076480440559cba388c0e68e6e80a3160c3584005800a33e200ac0050029012e0028c14808f00146544045800a33aa021c005198d00f60028bae8073001470a4037800a2fd2011c023118d00ce1f3819708a60cac07680ce80630fc41f48be0805f1afc064402d800a00f2015c58f24ed009e00280328047)) (q (ReplayFast.packedGroup 6 0x44007800b0019004600a807f0082066c0cc8079019201242c58225191500360478009000a000406c801500960034007ce8703a6388a004c0cb01b2000401289ef0035001600080d9002a032c07480ed000a4d344fc8009001e081477180588013032c074800118ba222c1eb89f9269a036400a800701da037c0708ee300de1e7c0048934801f0014047800b8002032c074934d01b200540258583017208d401440058002036400a80050196002c02d804b1cde003607080e901da160c028802902aa4fc4045400b819600040748079270a4d544594001800200140658101001e0284448800c8003004406c80cb000a0054080800f0142224400380e900fe010401981d91e7a3cc4797809b0172222c000882906f24cc44f2923b018a17e439780d9002a224406580ed07e2002c59b803700461e540b3401181960014080800f0142194c85990b5014601a2007c0d9019601fc055400d81b203b401694190311002e39a878101ea36ea004c081017600c2002c009019603a406c80ed000a002c006800f01ca00544cf804a801f038438b84c1097a1c1c2b0803e801b00140708009019603a4076800d08ca089c8f5800f0022158402e40118b0e00e2007c0cb01da00ea006c005019603b401d80d90196001403f800f0012002c07680190422046c006927f000e03a40088027038a089c025808900c60052013c00501c2032c06c80ed097a158454292e700f60f22008d1eb044a08a404e8423011207142ba883306ae010c06a400f809a01ca002c005019603b40634005819603b40028045249d001606c80cb01da003c026805701260012007c0cb01da024c25e40098012108410380cb01da03a406c800f0e2e0042007c421084e10ac1ea88870205003606580e901b23174006842b084e389c1e88008801b03a407680cb034e003400993cb01dd003607480ed0196069c06d84e1270a1c3c38180f9029a483a004c0cb01da49fc06c8b21084210ac1cb800700863a1a003c0cb01d203b4015800901fa069c06d860d23de4e1400b80f90c32001a004c03500de0074006800f0196016c056806f003a003400780d9004e032c07680fd005a224405781cf03a6002449a8f0f016a3c5a004c1c9031238cc004402b80de0074007802b006a00f2015c02b006b224407e402b819603b493f806f003a003400780d9004e011c910807503124a4c21c8366803b032c06c80aa801b0364065800d00de02aa006c0d9001a003c06580ed039200740378189005500ce809901501463c22007c43f001e03a406c8487272a117c0e1401d81d2036457280350385003e03f80d9019602ac06c8027015a01fc0258053040a003c0198e330039014e07680d9004e012c0168188804b389c012404780a6011c49a81cd03b202a482d404780a6011c49a81cf1e4a029c7904053819e014c81a80a9206d001600a8f29000a0302015c093002a01ac0158f3280bb1ac44f9808d1135014e0678109012e40ca00dc8bf01d2014c00d80ed01b2071425e93cb01a5014e00d80ed00a64b8426087070c7603a42b2820700b9006e0379295007a18fc076871b0c7631744f38237012a0724035801a80bb03640e1405b820a01c405e809720c1011e7b98f71014e3dda022c0db011d00ae80b81d9216d008e011802b008a02a4870402380464362022c04501b600ac0474045804600ac04f80451f1e3e5c052806d01da493a022c02b004601147c78f97014e3e92022c045012e02a48e24045a3a602c48de402b80463ce402280468017038491c80570c1e15b42b0800b0d621c1c015815501d617ba023d0d9016243b2022c04500460182022c2ed00771ce407284ba80730384358810705a21c1c25d402b80ae05544f59006804b0384041810d00a2072c0714023804603742c492af115d008e79c8023016e4382011ce97004603dc07285770a86036c0a4927701dd008e74b80230b06432c0238025037203ec927802b1131009691e805a8047008c02291a900ba00e48da89ef20ca036400a81d3112e00ea011c04500723a5c01180250372230c92791d30166034404280c2804b3a5c0d3802501ce474c35880b30c02475a011d23d0046016e62e802500bd008e35380450072136c0118e5b01e248e4061924f2076073483740239d2e008c06b91d28047493c03e8022808b00e474b8f851f4a1ce402284bb097e039c00989f9248203c42c180f2808b1ce474b80d3012a014c260860101ed00e674b80451f0a01947ce80911f2e00e47d480e5008f048c2c18612805703942c189e70372230c015403980ca3e740488f9701ca01947ce80911f2e1dc474b923d0072039c311805e807348f47a880651f3a02447cb80770ee23a5c00c84bd118612ec78180131e321c0c1bd80b9017e017c02d803900ce4acc806804680cb019431f80992472021c061409980ca18dc74b809480cb1dc474b810f18ba48f402f4045a196011404c87710222019462e80cc80cb026404b8111239e3a5c03282852275044674b80c3022218dc04a41119d2e030c087c14901df034c04a805309821c1c38181270bdd030e00a80ef01850436070871b0b060394358801501de18ea067c0cf1e25042e03792e8821302c40538f12820f039c4dc405580aa0052082cf231e3e02d4792404983ae04f400b804881c705642c5864323e5) (ReplayFast.packedGroup 3 0x9e0404000889501ea000c05c80050b12162c06580e918ba038403f8001112a4e5c07e841b083e293a001c0b901ca00140008895019603a4001801f09c203d46dd80fe8007032c070800501da0364074800102160394001800700a22f7426f802f01da03a406580e1000a000c07280d90002042c00380510bde1c5438380b9112a1efc07f40078416081410480551dc60082001c0b90b06039403f801700262f7427086b10e061c342db80030f7d001603f80ed0196000444b801d0142225408d80fe8003024c06e8009000a000406c8015000e032c07480ed011e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28882 : (runProg 6 (evenMask 217) (s28882,get4 s28882 0) p28882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h63 h80 h103 h124 h126 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u127 (R u126 (R u124 Z3291 124) 126) 127)
  have good : Claims4 f s28882 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2853,Z7085,(R u1 Z3 1)⟩,⟨(R Z617 u80 80),(R Z3979 u14 14),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u124 Z1458 124),Z4894,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2164,Z5754,Z2164,Z2164⟩⟩,⟨⟨(R u65 Z128 65),(R u127 Z3042 127),(R (R Z7406 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u20 Z1003 20),(R Z4146 u14 14),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1643,Z5043,Z1643,Z1643⟩,⟨(R u124 Z2280 124),(R (R Z6301 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R u103 Z335 103),Z3427,(R (R (R Z7488 u16 16) u80 80) u128 128),(R u103 Z335 103)⟩,⟨Z1184,Z4404,Z1184,Z1184⟩,⟨Z1833,(R Z5183 u14 14),Z1833,Z1833⟩,⟨(R u49 Z2505 49),Z6725,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z503,Z3690,(R Z7672 u128 128),Z503⟩,⟨Z1333,Z4676,Z1333,Z1333⟩,⟨Z1976,Z5527,Z1976,Z1976⟩,⟨(R Z2677 u84 84),Z6841,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z2890 u128 128),(R (R Z7200 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z767,Z4028,Z767,Z767⟩,⟨(R u93 Z1487 93),Z4928,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2187,Z5966,Z2187,Z2187⟩⟩,⟨⟨Z185,(R (R u124 Z3104 124) u128 128),(R (R Z7425 u16 16) u80 80),Z185⟩,⟨Z1095,(R Z4172 u14 14),Z1095,Z1095⟩,⟨Z1712,(R Z5091 u14 14),Z1712,Z1712⟩,⟨(R u45 Z2309 45),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z363,Z3506,Z7519,Z363⟩,⟨Z1204,Z4490,Z1204,Z1204⟩,⟨Z1857,Z5249,Z1857,Z1857⟩,⟨Z2522,Z6770,Z2522,Z2522⟩⟩,⟨⟨Z533,Z3733,Z7736,Z533⟩,⟨Z1359,(R Z4755 u14 14),Z1359,Z1359⟩,⟨Z2041,Z5587,Z2041,Z2041⟩,⟨(R Z2760 u62 62),Z6866,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z2972 u60 60) u62 62),(R (R Z7295 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z908,Z4075,Z908,Z908⟩,⟨(R u93 Z1531 93),Z4974,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2225,Z6058,Z2225,Z2225⟩⟩,⟨⟨Z263,Z3319,(R (R (R Z7443 u16 16) u80 80) u128 128),Z263⟩,⟨Z1133,Z4219,Z1133,Z1133⟩,⟨Z1762,(R Z5118 u14 14),Z1762,Z1762⟩,⟨(R u109 Z2359 109),Z6434,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z398,Z3589,Z7552,Z398⟩,⟨(R u20 Z1220 20),Z4532,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u45 Z1880 45),Z5418,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2555 113),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z560,Z3794,Z7777,Z560⟩,⟨Z1394,Z4804,Z1394,Z1394⟩,⟨(R u103 Z2059 103),Z5634,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2787,(R (R Z6937 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3020 u60 60) u63 63),Z7354,(R u1 Z90 1)⟩,⟨(R Z985 u84 84),Z4104,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z4998,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2253,Z6182,Z2253,Z2253⟩⟩,⟨⟨Z295,Z3372,(R (R Z7463 u16 16) u80 80),Z295⟩,⟨Z1155,Z4330,Z1155,Z1155⟩,⟨Z1815,(R Z5143 u14 14),Z1815,Z1815⟩,⟨(R Z2460 u16 16),Z6542,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z475,Z3642,(R Z7611 u128 128),Z475⟩,⟨(R Z1253 u84 84),Z4599,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z1951,Z5468,Z1951,Z1951⟩,⟨(R u113 Z2604 113),Z6813,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3845,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u20 Z1415 20),Z4838,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2083,Z5698,Z2083,Z2083⟩,⟨(R u127 (R u103 Z2830 103) 127),(R Z7008 u128 128),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2864,(R (R Z7173 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z3998,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1470 29),(R Z4908 u14 14),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2171,Z5770,Z2171,Z2171⟩⟩,⟨⟨Z141,(R u124 Z3082 124),(R (R (R Z7410 u16 16) u80 80) u128 128),Z141⟩,⟨(R u20 Z1007 20),(R Z4151 u14 14),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5060 u14 14),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u124 Z2284 124),(R (R Z6310 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R u103 Z342 103),Z3437,Z7494,(R u103 Z342 103)⟩,⟨Z1191,Z4428,Z1191,Z1191⟩,⟨Z1837,Z5217,Z1837,Z1837⟩,⟨(R u113 Z2509 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z508,Z3710,Z7692,Z508⟩,⟨Z1343,Z4694,Z1343,Z1343⟩,⟨(R u103 Z2009 103),Z5536,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2708 113),Z6848,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u49 Z2895 49),Z7210,(R u65 Z30 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4034,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1493 93),Z4933,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2198,Z5986,Z2198,Z2198⟩⟩,⟨⟨(R Z191 u84 84),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z7429 u16 16) u80 80),(R Z191 u84 84)⟩,⟨Z1114,(R Z4176 u14 14),Z1114,Z1114⟩,⟨Z1735,(R Z5097 u14 14),Z1735,Z1735⟩,⟨(R u109 Z2317 109),Z6362,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z372,Z3533,Z7525,Z372⟩,⟨(R u20 Z1208 20),Z4498,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1861,Z5261,Z1861,Z1861⟩,⟨(R u49 Z2526 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z541,Z3756,Z7743,Z541⟩,⟨Z1369,(R Z4759 u14 14),Z1369,Z1369⟩,⟨Z2045,Z5594,Z2045,Z2045⟩,⟨(R u126 Z2768 126),Z6875,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 Z2979 126),(R (R Z7300 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z930 u84 84),Z4080,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4981,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2236 u111 111),Z6078,(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z276,Z3325,(R (R Z7447 u16 16) u80 80),Z276⟩,⟨Z1137,Z4231,Z1137,Z1137⟩,⟨(R Z1786 u39 39),(R Z5123 u14 14),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6454,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z404 u80 80),Z3615,Z7558,(R Z404 u80 80)⟩,⟨Z1231,Z4538,Z1231,Z1231⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5432,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2575,Z6796,Z2575,Z2575⟩⟩,⟨⟨Z564,Z3801,(R Z7793 u128 128),Z564⟩,⟨Z1402,Z4813,Z1402,Z1402⟩,⟨(R u103 Z2063 103),Z5653,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R Z6942 u16 16) u80 80),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3024 u60 60) u63 63),Z7372,(R u1 Z100 1)⟩,⟨(R u20 Z991 20),(R Z4123 u14 14),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1593 93),Z5006,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2266 u60 60),Z6218,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z299,Z3382,(R (R Z7472 u16 16) u80 80),Z299⟩,⟨Z1169,Z4350,Z1169,Z1169⟩,⟨Z1821,(R Z5151 u14 14),Z1821,Z1821⟩,⟨(R (R Z2483 u80 80) u111 111),Z6578,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R Z485 u14 14),Z3649,(R Z7622 u128 128),(R Z485 u14 14)⟩,⟨(R u93 Z1287 93),Z4604,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1961,Z5490,Z1961,Z1961⟩,⟨(R u113 Z2614 113),Z6822,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z594,Z3854,Z594,Z594⟩,⟨(R u20 Z1421 20),Z4852,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2116 109),Z5712,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2840,(R (R Z7069 u16 16) u80 80),Z2840,Z2840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2870,(R (R Z7191 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z719 u80 80),Z4008,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1474 29),(R Z4912 u14 14),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2178,Z5798,Z2178,Z2178⟩⟩,⟨⟨(R u20 Z161 20),(R u124 Z3092 124),(R (R Z7415 u16 16) u80 80),(R u20 Z161 20)⟩,⟨(R u29 Z1044 29),(R Z4156 u14 14),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5064 u14 14),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2290,(R (R Z6318 u16 16) u80 80),Z2290,Z2290⟩⟩,⟨⟨(R u103 Z346 103),Z3463,Z7501,(R u103 Z346 103)⟩,⟨Z1196,Z4450,Z1196,Z1196⟩,⟨Z1848,Z5225,Z1848,Z1848⟩,⟨(R u113 Z2513 113),Z6755,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z512,Z3718,Z7707,Z512⟩,⟨Z1349,Z4740,Z1349,Z1349⟩,⟨(R u103 Z2019 103),Z5545,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2731 u125 125),(R Z6855 u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨Z35,(R u113 Z2933 113),Z7249,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4051 u14 14),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,Z4957,Z1500,Z1500⟩,⟨Z2211,Z6006,Z2211,Z2211⟩⟩,⟨⟨(R u1 Z195 1),(R u126 (R Z3209 u125 125) 126),(R (R (R Z7433 u16 16) u80 80) u128 128),(R u1 Z195 1)⟩,⟨Z1119,Z4204,Z1119,Z1119⟩,⟨Z1750,(R Z5104 u14 14),Z1750,Z1750⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6386,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z380,Z3540,(R Z7530 u128 128),Z380⟩,⟨(R u20 Z1212 20),Z4518,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1865,Z5268,Z1865,Z1865⟩,⟨(R u49 Z2531 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z545,Z3761,Z7751,Z545⟩,⟨Z1381,(R Z4764 u14 14),Z1381,Z1381⟩,⟨Z2049,Z5603,Z2049,Z2049⟩,⟨Z2773,(R (R Z6886 u16 16) u80 80),Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z2986 124),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u65 Z67 65)⟩,⟨Z934,Z4087,Z934,Z934⟩,⟨(R u29 Z1555 29),Z4986,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2241 u111 111),Z6118,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z286,Z3333,(R (R (R Z7452 u16 16) u80 80) u128 128),Z286⟩,⟨Z1142,Z4236,Z1142,Z1142⟩,⟨(R Z1791 u39 39),(R Z5131 u14 14),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u45 Z2386 45),(R Z6490 u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3619,Z7572,(R u65 Z434 65)⟩,⟨Z1242,Z4564,Z1242,Z1242⟩,⟨Z1936,Z5438,Z1936,Z1936⟩,⟨(R u49 Z2579 49),Z6801,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z569,Z3816,(R Z7802 u128 128),Z569⟩,⟨Z1407,Z4820,Z1407,Z1407⟩,⟨Z2068,Z5659,Z2068,Z2068⟩,⟨(R u127 Z2818 127),Z6952,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 Z3029 124),(R (R Z7398 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u20 Z995 20),(R Z4134 u14 14),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1624,Z5015,Z1624,Z1624⟩,⟨Z2270,(R (R Z6235 u16 16) u80 80),Z2270,Z2270⟩⟩,⟨⟨(R Z323 u39 39),Z3393,(R (R Z7477 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1173,Z4372,Z1173,Z1173⟩,⟨Z1825,(R Z5159 u14 14),Z1825,Z1825⟩,⟨(R u49 Z2490 49),Z6630,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z491,Z3660,(R Z7642 u128 128),Z491⟩,⟨Z1307,Z4650,Z1307,Z1307⟩,⟨Z1968,Z5509,Z1968,Z1968⟩,⟨Z2628,Z6830,Z2628,Z2628⟩⟩,⟨⟨Z601,Z3861,Z601,Z601⟩,⟨(R u20 Z1430 20),Z4861,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2136,Z5720,Z2136,Z2136⟩,⟨Z2844,(R (R Z7074 u16 16) u80 80),Z2844,Z2844⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2879,(R (R Z7195 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z724,Z4016,Z724,Z724⟩,⟨(R u29 Z1483 29),Z4923,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2183,Z5843,Z2183,Z2183⟩⟩,⟨⟨Z176,(R (R u124 Z3099 124) u128 128),(R (R Z7421 u16 16) u80 80),Z176⟩,⟨(R u93 Z1077 93),(R Z4167 u14 14),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5069 u14 14),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2303 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z356,Z3495,Z7512,Z356⟩,⟨Z1200,Z4471,Z1200,Z1200⟩,⟨Z1853,Z5242,Z1853,Z1853⟩,⟨(R u113 Z2517 113),Z6759,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z519,Z3726,(R Z7731 u128 128),Z519⟩,⟨Z1355,Z4746,Z1355,Z1355⟩,⟨(R (R u103 Z2027 103) u111 111),Z5568,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R Z2756 u62 62),(R Z6862 u128 128),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z2967 u60 60) u62 62),(R Z7277 u128 128),(R u1 Z39 1)⟩,⟨(R u20 Z894 20),Z4062,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1527 93),Z4968,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2218,(R (R Z6042 u16 16) u80 80),Z2218,Z2218⟩⟩,⟨⟨(R u65 Z232 65),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R Z7437 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1127,Z4211,Z1127,Z1127⟩,⟨Z1757,(R Z5110 u14 14),Z1757,Z1757⟩,⟨(R u45 Z2334 45),Z6410,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z389,Z3572,Z7546,Z389⟩,⟨Z1216,Z4526,Z1216,Z1216⟩,⟨Z1869,Z5281,Z1869,Z1869⟩,⟨(R u113 Z2551 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z551,Z3767,Z7769,Z551⟩,⟨Z1385,Z4779,Z1385,Z1385⟩,⟨(R Z2053 u39 39),Z5611,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u126 Z2777 126),(R (R Z6933 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 Z2990 126),(R Z7331 u128 128),(R u65 Z71 65)⟩,⟨Z980,Z4096,Z980,Z980⟩,⟨(R u29 Z1567 29),Z4993,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2246,Z6146,Z2246,Z2246⟩⟩,⟨⟨Z290,Z3352,(R (R Z7456 u16 16) u80 80),Z290⟩,⟨Z1146,Z4314,Z1146,Z1146⟩,⟨Z1799,(R Z5138 u14 14),Z1799,Z1799⟩,⟨Z2456,Z6510,Z2456,Z2456⟩⟩,⟨⟨(R u65 Z447 65),Z3635,Z7590,(R u65 Z447 65)⟩,⟨(R Z1249 u84 84),Z4572,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1945,Z5458,Z1945,Z1945⟩,⟨(R u49 Z2590 49),Z6808,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z579,Z3823,Z7819,Z579⟩,⟨Z1411,Z4828,Z1411,Z1411⟩,⟨Z2072,Z5676,Z2072,Z2072⟩,⟨(R u127 Z2822 127),(R Z6991 u128 128),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 Z3033 124),(R (R Z7402 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u20 Z999 20),(R Z4142 u14 14),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1630 u16 16),Z5036,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2275,Z6270,Z2275,Z2275⟩⟩,⟨⟨(R u103 Z330 103),Z3413,(R (R Z7484 u16 16) u80 80),(R u103 Z330 103)⟩,⟨Z1180,Z4380,Z1180,Z1180⟩,⟨Z1829,(R Z5173 u14 14),Z1829,Z1829⟩,⟨(R u49 Z2497 49),Z6666,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z498,Z3675,Z7660,Z498⟩,⟨Z1323,Z4656,Z1323,Z1323⟩,⟨Z1972,Z5515,Z1972,Z1972⟩,⟨(R u124 Z2662 124),Z6834,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z613 u80 80),Z3881,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u124 Z1446 124),Z4872,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2156,Z5734,Z2156,Z2156⟩,⟨Z2848,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2848,Z2848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2856,Z7086,(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z3980 u14 14),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1460 u84 84),(R Z4904 u14 14),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2165,Z5757,Z2165,Z2165⟩⟩,⟨⟨(R u65 Z129 65),(R u127 Z3044 127),(R (R Z7407 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u20 Z1004 20),(R Z4147 u14 14),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1653 u80 80),Z5047,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2281,(R (R Z6302 u16 16) u80 80),Z2281,Z2281⟩⟩,⟨⟨(R u103 Z336 103),Z3428,Z7489,(R u103 Z336 103)⟩,⟨Z1186,Z4406,Z1186,Z1186⟩,⟨Z1834,Z5211,Z1834,Z1834⟩,⟨(R u113 Z2506 113),Z6726,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z504,Z3691,Z7689,Z504⟩,⟨Z1335,Z4678,Z1335,Z1335⟩,⟨(R u103 Z2004 103),Z5528,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2681,Z6842,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z2891 u128 128),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u65 Z27 65)⟩,⟨(R Z771 u80 80),Z4030,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1489 93),Z4930,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2188,(R (R Z5970 u16 16) u80 80),Z2188,Z2188⟩⟩,⟨⟨(R Z188 u84 84),(R u45 (R u29 Z3124 29) 45),(R (R Z7426 u16 16) u80 80),(R Z188 u84 84)⟩,⟨Z1107,(R Z4173 u14 14),Z1107,Z1107⟩,⟨Z1723,(R Z5093 u14 14),Z1723,Z1723⟩,⟨(R u45 Z2312 45),Z6350,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z365,Z3528,(R Z7521 u128 128),Z365⟩,⟨Z1205,Z4492,Z1205,Z1205⟩,⟨Z1858,Z5253,Z1858,Z1858⟩,⟨(R u49 Z2523 49),Z6771,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z536,Z3735,(R Z7740 u128 128),Z536⟩,⟨Z1360,(R Z4756 u14 14),Z1360,Z1360⟩,⟨Z2042,Z5589,Z2042,Z2042⟩,⟨(R u126 Z2762 126),(R Z6868 u128 128),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 (R u124 Z2973 124) 126),(R (R Z7296 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z926,Z4076,Z926,Z926⟩,⟨(R u93 Z1532 93),Z4975,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2230,Z6062,Z2230,Z2230⟩⟩,⟨⟨(R Z269 u14 14),Z3320,(R (R Z7444 u16 16) u80 80),(R Z269 u14 14)⟩,⟨Z1134,Z4220,Z1134,Z1134⟩,⟨Z1763,(R Z5120 u14 14),Z1763,Z1763⟩,⟨(R u109 Z2360 109),Z6449,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z401 u80 80),Z3591,Z7553,(R Z401 u80 80)⟩,⟨Z1221,Z4534,Z1221,Z1221⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5420,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2556 113),Z6793,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z561,Z3795,(R Z7781 u128 128),Z561⟩,⟨Z1395,Z4807,Z1395,Z1395⟩,⟨(R u103 Z2060 103),Z5638,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2791,(R (R Z6938 u16 16) u80 80),Z2791,Z2791⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3021 u60 60) u63 63),Z7356,(R u1 Z91 1)⟩,⟨(R Z986 u84 84),Z4107,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1590 93),Z5002,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2255,Z6186,Z2255,Z2255⟩⟩,⟨⟨Z296,Z3373,(R (R Z7466 u16 16) u80 80),Z296⟩,⟨Z1158,Z4334,Z1158,Z1158⟩,⟨Z1818,(R Z5144 u14 14),Z1818,Z1818⟩,⟨(R Z2461 u16 16),Z6546,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R Z481 u14 14),Z3644,Z7613,(R Z481 u14 14)⟩,⟨(R u29 Z1255 29),Z4600,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1954,Z5476,Z1954,Z1954⟩,⟨(R u113 Z2605 113),(R Z6817 u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3847,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1416,Z4843,Z1416,Z1416⟩,⟨(R u45 Z2084 45),Z5708,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z2831 127),Z7016,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2865,Z7180,(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4002,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1471 29),(R Z4909 u14 14),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2175,Z5774,Z2175,Z2175⟩⟩,⟨⟨(R u20 Z158 20),(R u124 Z3086 124),(R (R Z7411 u16 16) u80 80),(R u20 Z158 20)⟩,⟨(R u20 Z1008 20),(R Z4152 u14 14),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5061 u14 14),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u124 Z2285 124),(R (R Z6311 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z343,Z3439,Z7495,Z343⟩,⟨Z1192,Z4442,Z1192,Z1192⟩,⟨Z1838,Z5218,Z1838,Z1838⟩,⟨(R u113 Z2510 113),Z6750,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z509,Z3712,(R Z7696 u128 128),Z509⟩,⟨Z1344,(R Z4733 u14 14),Z1344,Z1344⟩,⟨(R u103 Z2010 103),Z5537,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2713 113),Z6849,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u113 Z2921 113),Z7212,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4035,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1494 93),Z4953,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2199,Z5990,Z2199,Z2199⟩⟩,⟨⟨(R Z192 u84 84),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z7430 u16 16) u80 80),(R Z192 u84 84)⟩,⟨Z1116,Z4198,Z1116,Z1116⟩,⟨Z1736,(R Z5098 u14 14),Z1736,Z1736⟩,⟨(R u109 Z2322 109),Z6366,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z377 u16 16),Z3534,Z7526,(R Z377 u16 16)⟩,⟨Z1209,Z4500,Z1209,Z1209⟩,⟨Z1862,Z5262,Z1862,Z1862⟩,⟨(R u49 Z2527 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z542,Z3758,(R Z7747 u128 128),Z542⟩,⟨Z1370,(R Z4761 u14 14),Z1370,Z1370⟩,⟨Z2046,Z5599,Z2046,Z2046⟩,⟨(R u126 Z2769 126),(R Z6877 u128 128),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 (R u124 Z2983 124) 126),(R (R Z7301 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z931 u84 84),Z4082,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z4982,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2237 u111 111),Z6086,(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z277,Z3326,(R (R Z7448 u16 16) u80 80),Z277⟩,⟨Z1138,Z4232,Z1138,Z1138⟩,⟨(R Z1787 u39 39),(R Z5127 u14 14),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u109 Z2364 109),Z6458,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z405 u80 80),Z3616,Z7567,(R Z405 u80 80)⟩,⟨Z1235,Z4555,Z1235,Z1235⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5433,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2576 49),Z6797,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z565,Z3811,(R Z7795 u128 128),Z565⟩,⟨Z1403,Z4814,Z1403,Z1403⟩,⟨(R u103 Z2064 103),Z5654,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u127 Z2815 127),(R (R Z6944 u16 16) u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3025 u63 63),(R Z7376 u128 128),(R u1 Z101 1)⟩,⟨(R u20 Z992 20),(R Z4124 u14 14),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5007,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R Z2267 u60 60),(R Z6229 u128 128),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z300,Z3384,(R (R (R Z7473 u16 16) u80 80) u128 128),Z300⟩,⟨Z1170,Z4351,Z1170,Z1170⟩,⟨Z1822,(R Z5152 u14 14),Z1822,Z1822⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),Z6586,(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩⟩,⟨⟨Z486,Z3651,Z7633,Z486⟩,⟨(R u93 Z1292 93),Z4606,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1962,Z5494,Z1962,Z1962⟩,⟨(R u113 Z2615 113),Z6823,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z595,Z3855,Z595,Z595⟩,⟨(R u20 Z1424 20),Z4853,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2121 109),Z5713,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2841,(R (R Z7070 u16 16) u80 80),Z2841,Z2841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2872,(R (R Z7192 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z720 u80 80),Z4010,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1475 29),(R Z4915 u14 14),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2179,Z5803,Z2179,Z2179⟩⟩,⟨⟨Z163,(R u124 Z3093 124),(R (R Z7417 u16 16) u80 80),Z163⟩,⟨(R u29 Z1057 29),(R Z4162 u14 14),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5066 u14 14),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2297 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z347,Z3464,Z7505,Z347⟩,⟨Z1197,Z4451,Z1197,Z1197⟩,⟨Z1850,Z5230,Z1850,Z1850⟩,⟨(R u113 Z2514 113),Z6756,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z513,Z3719,(R Z7711 u128 128),Z513⟩,⟨Z1350,Z4741,Z1350,Z1350⟩,⟨(R u103 Z2022 103),Z5547,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2734,Z6856,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u113 Z2934 113),Z7257,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4052 u14 14),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),Z4961,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2212,Z6014,Z2212,Z2212⟩⟩,⟨⟨(R u65 Z221 65),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R Z7434 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1121,Z4207,Z1121,Z1121⟩,⟨Z1752,(R Z5106 u14 14),Z1752,Z1752⟩,⟨Z2329,(R Z6398 u128 128),Z2329,Z2329⟩⟩,⟨⟨Z382,Z3564,Z7532,Z382⟩,⟨(R u20 Z1213 20),Z4519,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1866,Z5271,Z1866,Z1866⟩,⟨(R u49 Z2532 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z546,Z3762,(R Z7753 u128 128),Z546⟩,⟨Z1382,Z4770,Z1382,Z1382⟩,⟨Z2050,Z5604,Z2050,Z2050⟩,⟨(R u126 Z2774 126),(R Z6916 u128 128),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z2987 124),Z7310,(R u65 Z68 65)⟩,⟨Z936,Z4088,Z936,Z936⟩,⟨(R u29 Z1556 29),Z4987,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2242,Z6122,Z2242,Z2242⟩⟩,⟨⟨Z287,Z3335,(R (R Z7453 u16 16) u80 80),Z287⟩,⟨Z1143,Z4238,Z1143,Z1143⟩,⟨(R u103 Z1796 103),(R Z5132 u14 14),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u45 Z2395 45),Z6494,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3620,(R Z7577 u128 128),(R u65 Z440 65)⟩,⟨Z1243,Z4567,Z1243,Z1243⟩,⟨Z1937,Z5450,Z1937,Z1937⟩,⟨(R u49 Z2586 49),(R Z6805 u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z573,Z3817,Z7803,Z573⟩,⟨Z1408,Z4821,Z1408,Z1408⟩,⟨Z2069,Z5666,Z2069,Z2069⟩,⟨(R u103 Z2819 103),Z6953,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 (R u124 Z3030 124) 127),(R (R Z7399 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u20 Z996 20),(R Z4135 u14 14),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1627 u16 16),Z5016,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u124 Z2271 124),Z6238,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨(R Z325 u39 39),Z3394,(R (R (R Z7478 u16 16) u80 80) u128 128),(R Z325 u39 39)⟩,⟨Z1175,Z4376,Z1175,Z1175⟩,⟨Z1826,(R Z5160 u14 14),Z1826,Z1826⟩,⟨(R u49 Z2491 49),Z6638,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z492,Z3671,Z7645,Z492⟩,⟨Z1316,Z4651,Z1316,Z1316⟩,⟨Z1969,Z5510,Z1969,Z1969⟩,⟨(R u20 Z2647 20),Z6831,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z605,Z3866,Z605,Z605⟩,⟨Z1442,Z4862,Z1442,Z1442⟩,⟨Z2150,Z5721,Z2150,Z2150⟩,⟨Z2845,(R (R Z7076 u16 16) u80 80),Z2845,Z2845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2882,(R (R Z7196 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z745 u16 16),Z4022,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1484 93),Z4924,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2184,Z5853,Z2184,Z2184⟩⟩,⟨⟨Z178,(R (R u124 Z3100 124) u128 128),(R (R (R Z7422 u16 16) u80 80) u128 128),Z178⟩,⟨(R u93 Z1082 93),(R Z4168 u14 14),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5088 u14 14),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2304 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z357,Z3496,Z7515,Z357⟩,⟨Z1201,Z4472,Z1201,Z1201⟩,⟨Z1854,Z5243,Z1854,Z1854⟩,⟨(R u113 Z2518 113),Z6761,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z522,Z3729,Z7733,Z522⟩,⟨Z1356,(R Z4751 u14 14),Z1356,Z1356⟩,⟨(R (R u103 Z2028 103) u111 111),Z5572,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2757,Z6863,Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z2968 u60 60) u62 62),Z7278,(R u1 Z40 1)⟩,⟨(R u20 Z896 20),Z4068,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u93 Z1528 93),Z4969,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2219,Z6046,Z2219,Z2219⟩⟩,⟨⟨Z244,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7438 u16 16) u80 80),Z244⟩,⟨Z1128,Z4212,Z1128,Z1128⟩,⟨Z1759,(R Z5111 u14 14),Z1759,Z1759⟩,⟨(R u109 Z2356 109),Z6414,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z391,Z3575,Z7547,Z391⟩,⟨Z1217,Z4527,Z1217,Z1217⟩,⟨Z1870,Z5294,Z1870,Z1870⟩,⟨(R u113 Z2552 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z555,Z3771,Z7770,Z555⟩,⟨Z1388,Z4799,Z1388,Z1388⟩,⟨(R Z2055 u39 39),Z5612,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u126 Z2778 126),(R (R Z6934 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨Z87,(R u126 Z2991 126),Z7344,Z87⟩,⟨Z981,Z4100,Z981,Z981⟩,⟨(R u93 Z1580 93),Z4995,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2247,Z6154,Z2247,Z2247⟩⟩,⟨⟨Z291,Z3353,(R (R Z7459 u16 16) u80 80),Z291⟩,⟨Z1147,Z4318,Z1147,Z1147⟩,⟨(R u103 Z1808 103),(R Z5139 u14 14),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2457 u16 16),Z6518,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z455,Z3637,(R Z7596 u128 128),Z455⟩,⟨(R Z1250 u84 84),Z4576,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z1946,Z5459,Z1946,Z1946⟩,⟨(R u49 Z2591 49),Z6809,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z580,Z3829,(R Z7826 u128 128),Z580⟩,⟨Z1412,Z4832,Z1412,Z1412⟩,⟨Z2075,Z5688,Z2075,Z2075⟩,⟨(R u103 Z2823 103),Z6992,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3034 124),(R (R Z7403 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u20 Z1000 20),(R Z4143 u14 14),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1631 u16 16),Z5037,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u124 Z2276 124),Z6278,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z332,Z3415,(R (R (R Z7485 u16 16) u80 80) u128 128),Z332⟩,⟨Z1181,Z4386,Z1181,Z1181⟩,⟨Z1830,(R Z5174 u14 14),Z1830,Z1830⟩,⟨(R u49 Z2498 49),Z6694,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z499,Z3677,(R Z7666 u128 128),Z499⟩,⟨Z1327,Z4659,Z1327,Z1327⟩,⟨Z1973,Z5516,Z1973,Z1973⟩,⟨(R u124 Z2665 124),(R Z6838 u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z614 u80 80),Z3974,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u124 Z1449 124),Z4885,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2157,Z5738,Z2157,Z2157⟩,⟨Z2850,Z7082,Z2850,Z2850⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2857,Z7089,(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z3990,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1468 29),(R Z4906 u14 14),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2166,Z5768,Z2166,Z2166⟩⟩,⟨⟨(R u65 Z130 65),(R u124 Z3080 124),(R (R Z7408 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u20 Z1005 20),(R Z4148 u14 14),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1654 u128 128),(R Z5058 u14 14),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u124 Z2282 124),(R (R Z6303 u16 16) u80 80),(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨Z340,Z3430,Z7490,Z340⟩,⟨Z1187,Z4422,Z1187,Z1187⟩,⟨Z1835,Z5213,Z1835,Z1835⟩,⟨(R u113 Z2507 113),(R Z6730 u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z506,Z3707,Z7690,Z506⟩,⟨Z1336,Z4679,Z1336,Z1336⟩,⟨(R u103 Z2006 103),Z5533,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u49 Z2682 49),Z6843,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z2892 u128 128),Z7203,(R u65 Z28 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4031,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1490 93),Z4931,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2189,Z5974,Z2189,Z2189⟩⟩,⟨⟨Z189,(R u45 (R u29 Z3125 29) 45),(R (R Z7427 u16 16) u80 80),Z189⟩,⟨Z1108,(R Z4174 u14 14),Z1108,Z1108⟩,⟨Z1733,(R Z5095 u14 14),Z1733,Z1733⟩,⟨(R u109 Z2314 109),Z6354,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z366,Z3530,Z7522,Z366⟩,⟨(R u20 Z1206 20),Z4494,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1859,Z5254,Z1859,Z1859⟩,⟨(R u49 Z2524 49),Z6773,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z538,Z3737,Z7741,Z538⟩,⟨Z1362,(R Z4757 u14 14),Z1362,Z1362⟩,⟨Z2043,Z5591,Z2043,Z2043⟩,⟨Z2763,Z6869,Z2763,Z2763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z2976 124),(R (R Z7297 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z927,Z4078,Z927,Z927⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4979,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2231,Z6066,Z2231,Z2231⟩⟩,⟨⟨Z270,Z3321,(R (R Z7445 u16 16) u80 80),Z270⟩,⟨Z1135,Z4226,Z1135,Z1135⟩,⟨Z1765,(R Z5121 u14 14),Z1765,Z1765⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6450,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z402,Z3613,Z7555,Z402⟩,⟨Z1229,Z4535,Z1229,Z1229⟩,⟨(R u109 Z1905 109),Z5426,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2557 113),Z6794,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z562,Z3797,Z7782,Z562⟩,⟨Z1396,Z4808,Z1396,Z1396⟩,⟨(R u103 Z2061 103),Z5639,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2794,(R (R Z6940 u16 16) u80 80),Z2794,Z2794⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3022 u60 60) u63 63),Z7357,(R u1 Z92 1)⟩,⟨Z988,Z4108,Z988,Z988⟩,⟨(R u93 Z1591 93),Z5003,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2260,Z6190,Z2260,Z2260⟩⟩,⟨⟨Z297,Z3375,(R (R (R Z7467 u16 16) u80 80) u128 128),Z297⟩,⟨Z1160,Z4336,Z1160,Z1160⟩,⟨Z1819,(R Z5148 u14 14),Z1819,Z1819⟩,⟨Z2472,Z6554,Z2472,Z2472⟩⟩,⟨⟨(R Z482 u14 14),Z3645,(R Z7617 u128 128),(R Z482 u14 14)⟩,⟨(R u93 Z1281 93),Z4602,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1957,Z5477,Z1957,Z1957⟩,⟨(R u113 Z2612 113),Z6818,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z591 u16 16),Z3848,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u20 Z1418 20),Z4844,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2110 109),Z5710,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2832 103),(R (R Z7053 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2867,(R (R Z7188 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z714,Z4004,Z714,Z714⟩,⟨(R u29 Z1472 29),(R Z4910 u14 14),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2176,Z5775,Z2176,Z2176⟩⟩,⟨⟨Z159,(R u124 Z3087 124),(R (R Z7412 u16 16) u80 80),Z159⟩,⟨(R u20 Z1009 20),(R Z4154 u14 14),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5062 u14 14),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u124 Z2287 124),(R (R Z6314 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R u103 Z344 103),Z3460,Z7496,(R u103 Z344 103)⟩,⟨Z1193,Z4444,Z1193,Z1193⟩,⟨Z1840,Z5222,Z1840,Z1840⟩,⟨(R u113 Z2511 113),Z6753,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z510,Z3715,Z7705,Z510⟩,⟨Z1347,Z4737,Z1347,Z1347⟩,⟨(R u103 Z2013 103),Z5538,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2714 113),Z6850,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u113 Z2927 113),Z7213,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4036,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1496 93),Z4955,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2209,Z5994,Z2209,Z2209⟩⟩,⟨⟨(R Z193 u84 84),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R Z7431 u16 16) u80 80),(R Z193 u84 84)⟩,⟨Z1117,Z4199,Z1117,Z1117⟩,⟨Z1737,(R Z5102 u14 14),Z1737,Z1737⟩,⟨(R u109 Z2324 109),Z6374,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z378 u16 16),Z3536,Z7527,(R Z378 u16 16)⟩,⟨Z1210,Z4514,Z1210,Z1210⟩,⟨Z1863,Z5263,Z1863,Z1863⟩,⟨(R u49 Z2528 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z543,Z3759,Z7748,Z543⟩,⟨Z1374,(R Z4762 u14 14),Z1374,Z1374⟩,⟨Z2047,Z5601,Z2047,Z2047⟩,⟨(R u126 Z2771 126),(R Z6880 u128 128),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u126 (R u124 Z2984 124) 126),(R (R Z7302 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z932 u84 84),Z4083,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1553,Z4984,Z1553,Z1553⟩,⟨(R Z2238 u111 111),(R (R Z6110 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z284,Z3327,(R (R Z7450 u16 16) u80 80),Z284⟩,⟨Z1139,Z4234,Z1139,Z1139⟩,⟨(R Z1788 u39 39),(R Z5128 u14 14),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6466,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z406,Z3617,Z7570,Z406⟩,⟨Z1237,Z4556,Z1237,Z1237⟩,⟨Z1924,Z5434,Z1924,Z1924⟩,⟨(R u49 Z2577 49),Z6799,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z567,Z3813,Z7797,Z567⟩,⟨Z1404,Z4815,Z1404,Z1404⟩,⟨(R u103 Z2065 103),Z5657,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u103 Z2816 103),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u127 (R u124 Z3026 124) 127),(R Z7382 u128 128),(R u1 Z102 1)⟩,⟨(R u20 Z993 20),(R Z4130 u14 14),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5008,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R Z2268 u60 60),(R Z6231 u128 128),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z308,Z3385,(R (R Z7474 u16 16) u80 80),Z308⟩,⟨Z1171,Z4354,Z1171,Z1171⟩,⟨Z1823,(R Z5153 u14 14),Z1823,Z1823⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),Z6606,(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩⟩,⟨⟨Z488,Z3652,Z7634,Z488⟩,⟨(R u93 Z1293 93),Z4607,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1963,Z5495,Z1963,Z1963⟩,⟨(R u113 Z2616 113),(R Z6828 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z599,Z3856,Z599,Z599⟩,⟨Z1425,Z4855,Z1425,Z1425⟩,⟨(R u109 Z2122 109),Z5718,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2842,(R (R Z7071 u16 16) u80 80),Z2842,Z2842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2873,(R (R Z7193 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z721 u80 80),Z4012,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1476 29),(R Z4916 u14 14),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2180,Z5807,Z2180,Z2180⟩⟩,⟨⟨Z172,(R u124 Z3094 124),(R (R Z7418 u16 16) u80 80),Z172⟩,⟨(R u93 Z1070 93),(R Z4163 u14 14),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5067 u14 14),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2298 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z353,Z3467,Z7506,Z353⟩,⟨Z1198,Z4452,Z1198,Z1198⟩,⟨Z1851,Z5231,Z1851,Z1851⟩,⟨(R u113 Z2515 113),Z6757,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z516,Z3722,(R Z7717 u128 128),Z516⟩,⟨Z1353,Z4744,Z1353,Z1353⟩,⟨(R (R u103 Z2024 103) u111 111),Z5552,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2737,Z6857,Z2737,Z2737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2942 u125 125),Z7259,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4055,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),Z4962,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2214,Z6018,Z2214,Z2214⟩⟩,⟨⟨(R u65 Z226 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7435 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1122,Z4208,Z1122,Z1122⟩,⟨Z1753,(R Z5108 u14 14),Z1753,Z1753⟩,⟨(R u45 Z2330 45),Z6402,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z385,Z3566,Z7533,Z385⟩,⟨(R u20 Z1214 20),Z4520,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1867,Z5273,Z1867,Z1867⟩,⟨(R u113 Z2549 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z547,Z3763,Z7754,Z547⟩,⟨Z1383,Z4772,Z1383,Z1383⟩,⟨(R Z2051 u39 39),Z5608,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u126 Z2775 126),Z6918,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z2988 124),Z7314,(R u65 Z69 65)⟩,⟨(R u20 Z941 20),Z4094,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1564 29),Z4991,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2243,Z6126,Z2243,Z2243⟩⟩,⟨⟨Z288,Z3339,(R (R Z7454 u16 16) u80 80),Z288⟩,⟨Z1144,Z4239,Z1144,Z1144⟩,⟨(R u103 Z1797 103),(R Z5133 u14 14),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2435,Z6502,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z441 65),Z3632,Z7582,(R u65 Z441 65)⟩,⟨Z1247,Z4568,Z1247,Z1247⟩,⟨Z1940,Z5455,Z1940,Z1940⟩,⟨(R u49 Z2587 49),Z6806,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z574,Z3818,(R Z7816 u128 128),Z574⟩,⟨Z1409,Z4822,Z1409,Z1409⟩,⟨Z2070,Z5668,Z2070,Z2070⟩,⟨Z2820,Z6957,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 (R u124 Z3031 124) 127),(R (R Z7400 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u20 Z997 20),(R Z4138 u14 14),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1628,Z5023,Z1628,Z1628⟩,⟨Z2272,Z6242,Z2272,Z2272⟩⟩,⟨⟨Z328,Z3395,(R (R Z7481 u16 16) u80 80),Z328⟩,⟨Z1177,Z4378,Z1177,Z1177⟩,⟨Z1827,(R Z5161 u14 14),Z1827,Z1827⟩,⟨(R u49 Z2492 49),(R Z6650 u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z496,Z3672,(R Z7651 u128 128),Z496⟩,⟨Z1321,Z4652,Z1321,Z1321⟩,⟨Z1970,Z5512,Z1970,Z1970⟩,⟨(R Z2649 u60 60),Z6832,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z606,Z3868,Z606,Z606⟩,⟨(R u124 Z1443 124),Z4863,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2151,Z5732,Z2151,Z2151⟩,⟨Z2846,(R (R Z7077 u16 16) u80 80),Z2846,Z2846⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2885,(R (R Z7197 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z747 u16 16),Z4023,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1485 93),Z4926,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2185,Z5958,Z2185,Z2185⟩⟩,⟨⟨Z180,(R (R u124 Z3101 124) u128 128),(R (R Z7423 u16 16) u80 80),Z180⟩,⟨(R u93 Z1083 93),(R Z4170 u14 14),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5089 u14 14),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2305 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z359,Z3500,Z7516,Z359⟩,⟨(R u20 Z1202 20),Z4487,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1855,Z5247,Z1855,Z1855⟩,⟨(R u113 Z2519 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z525,Z3730,Z7734,Z525⟩,⟨Z1357,(R Z4753 u14 14),Z1357,Z1357⟩,⟨(R (R u103 Z2029 103) u111 111),Z5573,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R Z2758 u62 62),Z6864,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z2969 u60 60) u62 62),(R (R Z7293 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z900,Z4070,Z900,Z900⟩,⟨(R u93 Z1529 93),Z4970,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2223,Z6054,Z2223,Z2223⟩⟩,⟨⟨Z247,Z3284,(R (R Z7441 u16 16) u80 80),Z247⟩,⟨Z1131,Z4213,Z1131,Z1131⟩,⟨Z1760,(R Z5116 u14 14),Z1760,Z1760⟩,⟨(R u109 Z2357 109),Z6422,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z392,Z3577,Z7550,Z392⟩,⟨(R u20 Z1218 20),Z4528,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1871,Z5298,Z1871,Z1871⟩,⟨(R u113 Z2553 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z557,Z3773,Z7771,Z557⟩,⟨Z1389,Z4800,Z1389,Z1389⟩,⟨(R u103 Z2057 103),Z5619,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u126 Z2780 126),(R (R Z6935 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨Z88,Z2999,Z7345,Z88⟩,⟨(R Z983 u84 84),Z4102,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1581 93),Z4996,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2249,(R (R Z6174 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨Z293,Z3355,(R (R (R Z7460 u16 16) u80 80) u128 128),Z293⟩,⟨Z1148,Z4322,Z1148,Z1148⟩,⟨(R u103 Z1809 103),(R Z5141 u14 14),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2458 u16 16),Z6534,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z459,Z3639,(R Z7604 u128 128),Z459⟩,⟨Z1251,Z4595,Z1251,Z1251⟩,⟨Z1948,Z5460,Z1948,Z1948⟩,⟨(R u113 Z2602 113),Z6810,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z581,Z3830,(R Z7831 u128 128),Z581⟩,⟨Z1413,Z4833,Z1413,Z1413⟩,⟨Z2076,Z5693,Z2076,Z2076⟩,⟨(R u127 (R u103 Z2827 103) 127),Z6994,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 Z3035 124),(R (R Z7404 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u20 Z1001 20),(R Z4144 u14 14),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1632 u16 16),Z5038,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2277,(R (R Z6294 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨(R u103 Z333 103),Z3417,(R (R Z7486 u16 16) u80 80),(R u103 Z333 103)⟩,⟨Z1182,Z4400,Z1182,Z1182⟩,⟨Z1831,(R Z5178 u14 14),Z1831,Z1831⟩,⟨(R u49 Z2499 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z500,Z3679,Z7667,Z500⟩,⟨Z1328,Z4660,Z1328,Z1328⟩,⟨Z1974,Z5517,Z1974,Z1974⟩,⟨(R u124 Z2668 124),Z6839,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z615,Z3976,Z615,Z615⟩,⟨(R u124 Z1452 124),Z4889,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2158,Z5739,Z2158,Z2158⟩,⟨Z2851,Z7083,Z2851,Z2851⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2859,Z7107,(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z3994,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1469 29),(R Z4907 u14 14),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2170,Z5769,Z2170,Z2170⟩⟩,⟨⟨Z139,(R u124 Z3081 124),(R (R Z7409 u16 16) u80 80),Z139⟩,⟨(R u20 Z1006 20),(R Z4150 u14 14),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5059 u14 14),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2283,(R (R Z6306 u16 16) u80 80),Z2283,Z2283⟩⟩,⟨⟨(R u103 Z341 103),Z3434,Z7491,(R u103 Z341 103)⟩,⟨Z1190,Z4426,Z1190,Z1190⟩,⟨Z1836,Z5215,Z1836,Z1836⟩,⟨(R u113 Z2508 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z507,Z3708,Z7691,Z507⟩,⟨Z1341,Z4680,Z1341,Z1341⟩,⟨(R u103 Z2007 103),Z5535,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2705,(R Z6847 u128 128),Z2705,Z2705⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2893,Z7208,(R u65 Z29 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4032,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1491 93),Z4932,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2197,Z5978,Z2197,Z2197⟩⟩,⟨⟨(R Z190 u84 84),(R u126 Z3201 126),(R (R Z7428 u16 16) u80 80),(R Z190 u84 84)⟩,⟨Z1111,(R Z4175 u14 14),Z1111,Z1111⟩,⟨Z1734,(R Z5096 u14 14),Z1734,Z1734⟩,⟨(R u109 Z2315 109),Z6358,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z369,Z3531,Z7524,Z369⟩,⟨(R u20 Z1207 20),Z4496,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1860,Z5259,Z1860,Z1860⟩,⟨(R u49 Z2525 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z539,Z3741,Z7742,Z539⟩,⟨Z1368,(R Z4758 u14 14),Z1368,Z1368⟩,⟨Z2044,Z5593,Z2044,Z2044⟩,⟨Z2764,(R Z6873 u128 128),Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u126 Z2978 126),(R (R Z7298 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z929,Z4079,Z929,Z929⟩,⟨(R u93 Z1534 93),Z4980,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2235,Z6070,Z2235,Z2235⟩⟩,⟨⟨Z275,Z3324,(R (R Z7446 u16 16) u80 80),Z275⟩,⟨Z1136,Z4227,Z1136,Z1136⟩,⟨Z1773,(R Z5122 u14 14),Z1773,Z1773⟩,⟨(R u109 Z2362 109),Z6451,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z403 u80 80),Z3614,(R Z7556 u128 128),(R Z403 u80 80)⟩,⟨Z1230,Z4536,Z1230,Z1230⟩,⟨(R u109 Z1906 109),Z5427,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2558 113),Z6795,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z563,Z3799,(R Z7790 u128 128),Z563⟩,⟨Z1401,Z4809,Z1401,Z1401⟩,⟨(R u103 Z2062 103),Z5643,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2810 u39 39),(R (R Z6941 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3023 u60 60),Z7371,(R u1 Z99 1)⟩,⟨(R u20 Z990 20),(R Z4122 u14 14),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5005,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R Z2263 u60 60),Z6210,(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z298,Z3378,(R (R Z7468 u16 16) u80 80),Z298⟩,⟨Z1167,Z4347,Z1167,Z1167⟩,⟨Z1820,(R Z5150 u14 14),Z1820,Z1820⟩,⟨(R (R Z2482 u111 111) u128 128),Z6574,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨Z483,Z3647,Z7618,Z483⟩,⟨(R u93 Z1286 93),Z4603,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1960,Z5489,Z1960,Z1960⟩,⟨(R u113 Z2613 113),Z6821,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z593,Z3852,Z593,Z593⟩,⟨Z1419,Z4845,Z1419,Z1419⟩,⟨(R u109 Z2115 109),Z5711,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z7068 u16 16) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2869,(R (R Z7190 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z718 u80 80),Z4006,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1473 29),(R Z4911 u14 14),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2177,Z5797,Z2177,Z2177⟩⟩,⟨⟨(R u20 Z160 20),(R u124 Z3088 124),(R (R Z7413 u16 16) u80 80),(R u20 Z160 20)⟩,⟨Z1042,(R Z4155 u14 14),Z1042,Z1042⟩,⟨Z1659,(R Z5063 u14 14),Z1659,Z1659⟩,⟨(R u124 Z2288 124),(R (R Z6315 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨(R u103 Z345 103),Z3462,(R Z7500 u128 128),(R u103 Z345 103)⟩,⟨Z1195,Z4448,Z1195,Z1195⟩,⟨Z1847,Z5224,Z1847,Z1847⟩,⟨(R u113 Z2512 113),Z6754,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z511,Z3716,Z7706,Z511⟩,⟨Z1348,Z4738,Z1348,Z1348⟩,⟨(R u103 Z2016 103),Z5542,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2720 113),Z6851,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u113 Z2928 113),Z7240,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4050 u14 14),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),Z4956,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2210,Z6002,Z2210,Z2210⟩⟩,⟨⟨Z194,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R Z7432 u16 16) u80 80),Z194⟩,⟨Z1118,Z4200,Z1118,Z1118⟩,⟨Z1749,(R Z5103 u14 14),Z1749,Z1749⟩,⟨(R u109 Z2326 109),Z6378,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z379 u16 16),Z3539,Z7529,(R Z379 u16 16)⟩,⟨Z1211,Z4515,Z1211,Z1211⟩,⟨Z1864,Z5264,Z1864,Z1864⟩,⟨(R u49 Z2530 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z544,Z3760,Z7749,Z544⟩,⟨Z1380,(R Z4763 u14 14),Z1380,Z1380⟩,⟨Z2048,Z5602,Z2048,Z2048⟩,⟨Z2772,(R Z6882 u128 128),Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u126 (R u124 Z2985 124) 126),(R (R Z7305 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z933 u84 84),Z4086,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1554 29),Z4985,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2240 u111 111),Z6114,(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z285,Z3328,(R (R Z7451 u16 16) u80 80),Z285⟩,⟨Z1140,Z4235,Z1140,Z1140⟩,⟨Z1789,(R Z5129 u14 14),Z1789,Z1789⟩,⟨(R u45 Z2383 45),Z6470,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3618,Z7571,(R u1 Z408 1)⟩,⟨Z1241,Z4562,Z1241,Z1241⟩,⟨Z1931,Z5436,Z1931,Z1931⟩,⟨(R u49 Z2578 49),Z6800,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z568,Z3814,Z7798,Z568⟩,⟨Z1406,Z4816,Z1406,Z1406⟩,⟨(R u103 Z2066 103),Z5658,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2817,Z6949,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u124 Z3028 124),Z7383,(R u1 Z103 1)⟩,⟨(R u20 Z994 20),(R Z4131 u14 14),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1606,Z5012,Z1606,Z1606⟩,⟨Z2269,(R (R Z6234 u16 16) u80 80),Z2269,Z2269⟩⟩,⟨⟨(R Z322 u39 39),Z3392,(R (R Z7475 u16 16) u80 80),(R Z322 u39 39)⟩,⟨Z1172,Z4356,Z1172,Z1172⟩,⟨Z1824,(R Z5158 u14 14),Z1824,Z1824⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z6626 u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩⟩,⟨⟨Z489,Z3654,Z7637,Z489⟩,⟨Z1304,Z4608,Z1304,Z1304⟩,⟨Z1966,Z5499,Z1966,Z1966⟩,⟨(R u113 Z2617 113),Z6829,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z600,Z3857,Z600,Z600⟩,⟨(R u20 Z1427 20),Z4859,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2133,Z5719,Z2133,Z2133⟩,⟨Z2843,(R (R Z7073 u16 16) u80 80),Z2843,Z2843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2878,(R (R Z7194 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z722,Z4015,Z722,Z722⟩,⟨(R u29 Z1477 29),(R Z4917 u14 14),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2182,Z5839,Z2182,Z2182⟩⟩,⟨⟨Z174,(R u124 Z3098 124),(R (R Z7419 u16 16) u80 80),Z174⟩,⟨(R u93 Z1076 93),(R Z4164 u14 14),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5068 u14 14),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2300 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z354,Z3493,(R Z7511 u128 128),Z354⟩,⟨Z1199,Z4470,Z1199,Z1199⟩,⟨Z1852,Z5236,Z1852,Z1852⟩,⟨(R u113 Z2516 113),Z6758,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z518,Z3724,(R Z7726 u128 128),Z518⟩,⟨Z1354,Z4745,Z1354,Z1354⟩,⟨(R (R u103 Z2025 103) u111 111),Z5567,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2750,Z6858,Z2750,Z2750⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2946,Z7266,(R u1 Z38 1)⟩,⟨Z883,Z4056,Z883,Z883⟩,⟨(R u29 Z1505 29),Z4966,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2217,Z6022,Z2217,Z2217⟩⟩,⟨⟨(R u65 Z227 65),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R Z7436 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1125,Z4210,Z1125,Z1125⟩,⟨Z1756,(R Z5109 u14 14),Z1756,Z1756⟩,⟨(R u45 Z2331 45),Z6406,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z386,Z3568,(R Z7538 u128 128),Z386⟩,⟨Z1215,Z4525,Z1215,Z1215⟩,⟨Z1868,Z5279,Z1868,Z1868⟩,⟨(R u113 Z2550 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z548,Z3764,(R Z7762 u128 128),Z548⟩,⟨Z1384,Z4773,Z1384,Z1384⟩,⟨(R Z2052 u39 39),Z5610,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2776,(R (R Z6932 u16 16) u80 80),Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z2989 126),Z7316,(R u65 Z70 65)⟩,⟨Z962,Z4095,Z962,Z962⟩,⟨(R u29 Z1565 29),Z4992,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2244,Z6130,Z2244,Z2244⟩⟩,⟨⟨Z289,Z3351,(R (R Z7455 u16 16) u80 80),Z289⟩,⟨Z1145,Z4240,Z1145,Z1145⟩,⟨(R u103 Z1798 103),(R Z5134 u14 14),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2452,Z6506,Z2452,Z2452⟩⟩,⟨⟨(R u65 Z446 65),Z3633,(R Z7587 u128 128),(R u65 Z446 65)⟩,⟨(R Z1248 u84 84),Z4570,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1943,Z5457,Z1943,Z1943⟩,⟨(R u49 Z2589 49),Z6807,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z575,Z3821,Z7818,Z575⟩,⟨Z1410,Z4827,Z1410,Z1410⟩,⟨Z2071,Z5674,Z2071,Z2071⟩,⟨(R u127 (R u103 Z2821 103) 127),Z6975,(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 (R u124 Z3032 124) 127),(R (R Z7401 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u20 Z998 20),(R Z4139 u14 14),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1629 u16 16),Z5025,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u124 Z2274 124),Z6246,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z329,Z3399,(R (R (R Z7482 u16 16) u80 80) u128 128),Z329⟩,⟨Z1179,Z4379,Z1179,Z1179⟩,⟨Z1828,(R Z5172 u14 14),Z1828,Z1828⟩,⟨(R u49 Z2496 49),Z6658,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z497,Z3674,(R Z7659 u128 128),Z497⟩,⟨Z1322,Z4655,Z1322,Z1322⟩,⟨Z1971,Z5514,Z1971,Z1971⟩,⟨(R u124 Z2659 124),Z6833,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z611,Z3875,Z611,Z611⟩,⟨Z1445,Z4864,Z1445,Z1445⟩,⟨Z2152,Z5733,Z2152,Z2152⟩,⟨Z2847,(R (R Z7080 u16 16) u80 80),Z2847,Z2847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2887 u128 128),(R (R Z7199 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z748 u16 16),Z4027,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1486 93),Z4927,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2186,Z5962,Z2186,Z2186⟩⟩,⟨⟨Z182,(R u124 Z3102 124),(R (R Z7424 u16 16) u80 80),Z182⟩,⟨Z1091,(R Z4171 u14 14),Z1091,Z1091⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5090 u14 14),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2306 45),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z360,Z3501,Z7517,Z360⟩,⟨Z1203,Z4488,Z1203,Z1203⟩,⟨Z1856,Z5248,Z1856,Z1856⟩,⟨(R u113 Z2521 113),Z6769,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z531,Z3732,Z7735,Z531⟩,⟨Z1358,(R Z4754 u14 14),Z1358,Z1358⟩,⟨Z2030,Z5577,Z2030,Z2030⟩,⟨(R Z2759 u62 62),Z6865,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z2970 u60 60),(R (R Z7294 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z901,Z4072,Z901,Z901⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4973,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2224,Z6055,Z2224,Z2224⟩⟩,⟨⟨Z257,Z3317,(R (R Z7442 u16 16) u80 80),Z257⟩,⟨Z1132,Z4215,Z1132,Z1132⟩,⟨Z1761,(R Z5117 u14 14),Z1761,Z1761⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6426,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z395,Z3578,(R Z7551 u128 128),Z395⟩,⟨(R u20 Z1219 20),Z4531,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u45 Z1879 45),Z5303,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2554 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z559,Z3793,(R Z7775 u128 128),Z559⟩,⟨Z1391,Z4802,Z1391,Z1391⟩,⟨(R u103 Z2058 103),Z5621,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2783,(R (R Z6936 u16 16) u80 80),Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3019,(R Z7352 u128 128),(R u1 Z89 1)⟩,⟨(R Z984 u84 84),Z4103,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1582 93),Z4997,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2251,Z6178,Z2251,Z2251⟩⟩,⟨⟨Z294,Z3359,(R (R Z7462 u16 16) u80 80),Z294⟩,⟨Z1154,Z4326,Z1154,Z1154⟩,⟨(R u103 Z1810 103),(R Z5142 u14 14),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2459 u16 16),Z6541,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z463,Z3641,Z7605,Z463⟩,⟨(R Z1252 u84 84),Z4596,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z1949,Z5467,Z1949,Z1949⟩,⟨(R u113 Z2603 113),Z6811,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z585,Z3843,(R Z7847 u128 128),Z585⟩,⟨Z1414,Z4834,Z1414,Z1414⟩,⟨Z2082,Z5694,Z2082,Z2082⟩,⟨(R u103 Z2829 103),Z7002,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3037 127),(R (R Z7405 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u20 Z1002 20),(R Z4145 u14 14),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1637,Z5042,Z1637,Z1637⟩,⟨(R u124 Z2278 124),(R (R Z6298 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z334,Z3422,(R (R (R Z7487 u16 16) u80 80) u128 128),Z334⟩,⟨Z1183,Z4402,Z1183,Z1183⟩,⟨Z1832,(R Z5179 u14 14),Z1832,Z1832⟩,⟨(R u49 Z2502 49),Z6724,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z501,Z3689,Z7668,Z501⟩,⟨Z1330,Z4675,Z1330,Z1330⟩,⟨Z1975,Z5521,Z1975,Z1975⟩,⟨(R u124 Z2671 124),Z6840,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z616 u80 80),(R Z3978 u14 14),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u124 Z1455 124),Z4890,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2159,Z5743,Z2159,Z2159⟩,⟨Z2852,Z7084,Z2852,Z2852⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28882 ok28882)
