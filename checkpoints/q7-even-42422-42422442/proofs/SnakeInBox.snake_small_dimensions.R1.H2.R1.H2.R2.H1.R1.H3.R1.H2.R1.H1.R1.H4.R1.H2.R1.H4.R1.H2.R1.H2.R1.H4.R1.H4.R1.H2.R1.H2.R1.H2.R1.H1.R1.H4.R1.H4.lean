import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s26578 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3391835) (lf 8781695123058330501190) (lf 90119)) (node (lf 319523) (lf 7895918115857467949080) (lf 319523) (lf 319523)) (node (lf 12684992669) (lf 954858784957300782) (lf 12684992669) (lf 12684992669)) (node (lf 15369543845) (lf 1130531061630828592) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740205143286557491204) (lf 10939990040) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90673421184014633310388236) (lf 9298122867041077215256) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12027736542807803314182) (lf 954868681635692608) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129856913457) (lf 6493992579054663139336) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29138736029715) (lf 954857684640227372) (lf 29138736029715) (lf 29138736029715)) (node (lf 7717969971) (lf 954848888547278876) (lf 7717969971) (lf 7717969971)) (node (lf 9003002018649834406036) (lf 698136016694919176) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 115457101795695841518534718) (lf 7969669061156398088212) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 31337759301641) (lf 13087146060) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515577) (lf 7896161313535881281566) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 747682760227078164) (lf 2056395) (lf 2056395)) (node (lf 3277089) (lf 8781442903887011250214) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3211631) (lf 9076870070726705397868) (lf 1597579)) (node (lf 1026915284114751620) (lf 7084333434206809341976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575599) (lf 864790092018352180) (lf 12953575599) (lf 12953575599)) (node (lf 16040911015) (lf 891820488761327684) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797112474035109892) (lf 85768349966364) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8707655931444491223180) (lf 7895918118056491204636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 139650862661696) (lf 1663051) (lf 1663051)) (node (lf 13724936101522781798484) (lf 8560081958509419560968) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 99516339658901) (lf 954870335063883822) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 10469900316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 1130512367248523272) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926889525313) (lf 6494001593950499291158) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 119309428007063) (lf 1144031961552699427) (lf 119309428007063) (lf 119309428007063)) (node (lf 105565532897460) (lf 9372080983420424912926) (lf 105565532897460) (lf 105565532897460)) (node (lf 138553297895580) (lf 747682760361295894) (lf 138553297895580) (lf 138553297895580)) (node (lf 3424565) (lf 9003074048749571244070) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 7046750245) (lf 7896026202248525037592) (lf 7046750245) (lf 7046750245)) (node (lf 106115557171377) (lf 138550545711156) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906726059) (lf 1107993270875504708) (lf 15906726059) (lf 15906726059))) (node (node (lf 1215997190170861574) (lf 864777994370547742) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 97318524477583) (lf 7822203199355556839452) (lf 97318524477583) (lf 97318524477583)) (node (lf 1630351) (lf 7516979276) (lf 1630351) (lf 1630351)) (node (lf 140204310323415) (lf 8560262102494514708488) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 30238650327059) (lf 864791188510081078) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002839869819446395028) (lf 783713203023888414) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332425) (lf 747682759690207244) (lf 53332287332425) (lf 53332287332425)) (node (lf 3416479) (lf 6789149506826970382372) (lf 3416479) (lf 3416479))) (node (node (lf 1269907) (lf 138549404860528) (lf 1269907) (lf 1269907)) (node (lf 1548459) (lf 9371810775139363586092) (lf 1548459) (lf 1548459)) (node (lf 8657838169) (lf 828752501791981604) (lf 8657838169) (lf 8657838169)) (node (lf 3506497) (lf 8707908134668730171440) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764917767) (lf 878287699444989976) (lf 4764917767) (lf 4764917767)) (node (lf 7046897673) (lf 1134990677303164952) (lf 7046897673) (lf 7046897673)) (node (lf 1630403) (lf 1135007169977778230) (lf 1630403) (lf 1630403)) (node (lf 138554371817644) (lf 1099005862830047336) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 11879440521) (lf 10603749406) (lf 11879440521) (lf 11879440521)) (node (lf 7583703087) (lf 7896026204447548293148) (lf 7583703087) (lf 7583703087)) (node (lf 102762974726248130400632900) (lf 14362083414) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926889558125) (lf 8560262104693537964044) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 100615985488007) (lf 12886237248) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669491) (lf 864777994974527518) (lf 135802102669491) (lf 135802102669491)) (node (lf 778315) (lf 1130500273023090702) (lf 778315) (lf 778315)) (node (lf 3244303) (lf 7969876235535350530084) (lf 3244303) (lf 3244303))) (node (node (lf 999903581552459918) (lf 6715317487938654404632) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575917) (lf 810743596881182766) (lf 4362575917) (lf 4362575917)) (node (lf 1990851) (lf 1130512369261789222) (lf 1990851) (lf 1990851)) (node (lf 3391821) (lf 9445795916415010439224) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 9445795924111591833670) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 7084324427007554584600) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 95665028595758) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 1107982275759226928) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 711654507528044572) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292621) (lf 1143997876692320280) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035945575395639430) (lf 963875879816708160) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13577380161132188991536) (lf 8707601867903835865096) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 29139004465157) (lf 94568939651116) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388627) (lf 1144000075715411996) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 698140414741495816) (lf 1761367) (lf 1761367)) (node (lf 9445881521099734106302) (lf 9445561709443177447444) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5972893717) (lf 139646433067075) (lf 5972893717) (lf 5972893717)) (node (lf 4362543159) (lf 9371900839435329765406) (lf 4362543159) (lf 4362543159)) (node (lf 6510321749) (lf 882790749048438804) (lf 6510321749) (lf 6510321749)) (node (lf 3326247) (lf 8560118003799113007142) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 3408241) (lf 9445831974898843418734) (lf 1089541)) (node (lf 3691372583) (lf 7895990173451506008088) (lf 3691372583) (lf 3691372583)) (node (lf 12819292319) (lf 12080185396) (lf 12819292319) (lf 12819292319)) (node (lf 1908841) (lf 972885282054144068) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049483) (lf 10940022812) (lf 95118293049483) (lf 95118293049483)) (node (lf 1433647) (lf 9297870667660967264284) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 14227767368) (lf 15772246155) (lf 15772246155)) (node (lf 134705544077493) (lf 8560117987306438590472) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136316053) (lf 13087653934) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740181) (lf 139648446742556) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 1044920334828765192) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249059068) (lf 7305793441184017317910) (lf 17249059068) (lf 17249059068))) (node (node (lf 119309428007049) (lf 786499) (lf 119309428007049) (lf 119309428007049)) (node (lf 105565532881048) (lf 7084360466799689891884) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510338079) (lf 1130512368188047382) (lf 6510338079) (lf 6510338079)) (node (lf 3424567) (lf 8560118009296671146032) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (node (lf 3825524745) (lf 9297978751853001097240) (lf 3825524745) (lf 3825524745)) (node (lf 869299194305118384) (lf 7896071254737473241142) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 62129722712141) (lf 972886381565771846) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11745222791) (lf 954849988058832926) (lf 11745222791) (lf 11745222791)) (node (lf 131404458746023) (lf 95667980976156) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071978770662473870) (lf 917580) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1144050111280365750) (lf 9003056017858387312648) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 84023517546408279848181766) (lf 100062001127478) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65424767508519) (lf 7084360459103108497438) (lf 65424767508519) (lf 65424767508519)) (node (lf 12691760790363645214744) (lf 1130512367516958732) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3547567) (lf 9445480653445977653284) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663780156267462668) (lf 16912449603) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 94565516804140) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 1044925283906158628) (lf 1892581) (lf 1892581)) (node (lf 3195205) (lf 9445795912016963928112) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 774702703288090648) (lf 11208302727) (lf 11208302727)) (node (lf 11745468587) (lf 83570400526360) (lf 11745468587) (lf 11745468587)) (node (lf 46734412161093) (lf 139650191573046) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129856929839) (lf 1153049058358591592) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1155209) (lf 1144003926154002462) (lf 1155209) (lf 1155209)) (node (lf 62126769446957) (lf 864776895462899740) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726246480931749908) (lf 139652339056726) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 114852675792889672121417788) (lf 6493992582353198022670) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7895918115861830975622) (lf 1135014321366990912) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669479) (lf 864777997390446622) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 1130511268139532302) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 8560262117887677497380) (lf 3277077) (lf 3277077))) (node (node (lf 6509813789) (lf 7822122132363240767512) (lf 6509813789) (lf 6509813789)) (node (lf 4094074909) (lf 819750796135940142) (lf 4094074909) (lf 4094074909)) (node (lf 7315693637) (lf 1130531060959739942) (lf 7315693637) (lf 7315693637)) (node (lf 3375445) (lf 7969885260326791331908) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 9076861052532334362712) (lf 1335429)) (node (lf 3557138469) (lf 7895981166252251250712) (lf 3557138469) (lf 3557138469)) (node (lf 8523358271) (lf 11677859886) (lf 8523358271) (lf 8523358271)) (node (lf 7986798663) (lf 1130511270958104632) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 878297595318222876) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 138548666662936) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745223) (lf 9371909865326282195008) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577880275) (lf 6789149491433807593480) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980840616371656237060) (lf 13087637548) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339638579237) (lf 963856088607408156) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426780905495) (lf 1130494775062216712) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105473) (lf 8560262109091584475156) (lf 2105473) (lf 2105473))) (node (node (lf 5972893705) (lf 116555749425219) (lf 5972893705) (lf 5972893705)) (node (lf 35737953542169) (lf 86868935573534) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241820749) (lf 1044920335634071572) (lf 6241820749) (lf 6241820749)) (node (lf 3457325) (lf 7969876236634862157862) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3539313) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 9371729699350954491928) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 17114325151) (lf 954862083492184116) (lf 17114325151) (lf 17114325151)) (node (lf 15638249700) (lf 1130531062973005892) (lf 15638249700) (lf 15638249700))) (node (node (lf 95118293049477) (lf 1144003926019784732) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026049777679) (lf 7895981168451274506268) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124496039062568972) (lf 917576) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1103514964915290292) (lf 7305793433487435923464) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6641530511650192507012) (lf 878307492533633076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447589) (lf 774706002426953758) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 1130534357481406472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249042624) (lf 8707836062781040951318) (lf 17249042624) (lf 17249042624))) (node (node (lf 972878684850667656) (lf 138551552344160) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1007677) (lf 9297969755648862617644) (lf 1007677) (lf 1007677)) (node (lf 1827031) (lf 1062934734277804054) (lf 1827031) (lf 1827031)) (node (lf 3440955) (lf 7969876242132420296752) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 3288637449) (lf 7822284261949826400280) (lf 3288637449) (lf 3288637449)) (node (lf 1153027620231119024) (lf 9371810780636921724982) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 68727060930605) (lf 1062958374113345606) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1433743) (lf 89620801650718) (lf 1433743) (lf 1433743)) (node (lf 8781505959783715651726) (lf 810733701276532764) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309215443) (lf 963886874932985940) (lf 16309215443) (lf 16309215443)) (node (lf 1024123) (lf 9445840926023005159432) (lf 1024123) (lf 1024123))) (node (node (lf 87421443301511) (lf 107215269232704) (lf 87421443301511) (lf 87421443301511)) (node (lf 93694038668630720082395158) (lf 810734800788160542) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311374647448) (lf 1062934733606715404) (lf 119311374647448) (lf 119311374647448)) (node (lf 3326217) (lf 8707655926492527198244) (lf 3326217) (lf 3326217))) (node (node (lf 990895282651873420) (lf 17047249022) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466523) (lf 116559775957036) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 1153059504323035172) (lf 1876131) (lf 1876131)) (node (lf 3342661) (lf 7305793459875714990136) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355835527) (lf 864780748853870616) (lf 13355835527) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 7896161310237346398232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115941660810297348) (lf 963875879145537600) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114718443) (lf 1130538762238869612) (lf 17114718443) (lf 17114718443))) (node (node (lf 1204243) (lf 810742495423397932) (lf 1204243) (lf 1204243)) (node (lf 12953460911) (lf 864776897878818844) (lf 12953460911) (lf 12953460911)) (node (lf 134705007239381) (lf 16912449632) (lf 134705007239381) (lf 134705007239381)) (node (lf 9445872513900345131196) (lf 8560181040999756775438) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7896026205551422750854) (lf 1144021520621748288) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968418967) (lf 86867861635102) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810587) (lf 1044920335231418382) (lf 1810587) (lf 1810587)) (node (lf 3522841) (lf 9003074047650059616292) (lf 3522841) (lf 3522841))) (node (node (lf 4362313753) (lf 85772107743256) (lf 4362313753) (lf 4362313753)) (node (lf 8389107741) (lf 7896071250339426730030) (lf 8389107741) (lf 8389107741)) (node (lf 16443580645) (lf 828759098861748272) (lf 16443580645) (lf 16443580645)) (node (lf 3539285) (lf 8707836088069808390212) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335431) (lf 3228003) (lf 9003074085033454960744) (lf 1335431)) (node (lf 125906229502117) (lf 9297933715856727310360) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 864790089602433076) (lf 4228243487) (lf 4228243487)) (node (lf 15638257863) (lf 1130522266074546232) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957888523) (lf 878307490923020316) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304812884133) (lf 6420178592157042720796) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933166948361) (lf 1144019866924875840) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007157) (lf 9445480638052814864392) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626131) (lf 1144021519279570988) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864357) (lf 85769423945756) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748167) (lf 1130504670667014152) (lf 119311441748167) (lf 119311441748167)) (node (lf 70927023743073) (lf 9445795896623801139220) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 84122774184073) (lf 1144030862041055299) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 10604118046) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389369885) (lf 1098963531162615828) (lf 8389369885) (lf 8389369885)) (node (lf 3440943) (lf 8560262118987189125158) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 9371756720948718764056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 96718788228421268288241712) (lf 12080382004) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1908964) (lf 1130534361507938372) (lf 1908964) (lf 1908964))) (node (node (lf 25840603750407) (lf 783715955963707422) (lf 25840603750407) (lf 25840603750407)) (node (lf 91277957943850287122169870) (lf 6715398554930970476572) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663175) (lf 116555749425228) (lf 1663175) (lf 1663175)) (node (lf 65427854778423) (lf 7969885227341442498568) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 94568603549726) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603545) (lf 1130538755527983112) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260675) (lf 9003056025554968707094) (lf 3260675) (lf 3260675))) (node (node (lf 253979) (lf 139651063988320) (lf 253979) (lf 253979)) (node (lf 417835) (lf 7822284272944942678060) (lf 417835) (lf 417835)) (node (lf 1826975) (lf 747687706351681572) (lf 1826975) (lf 1826975)) (node (lf 3350935) (lf 8560262124484747264048) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3473791) (lf 4764803079) (lf 4764803079)) (node (lf 7046733833) (lf 105563317338136) (lf 7046733833) (lf 7046733833)) (node (lf 581699) (lf 954863183003811894) (lf 581699) (lf 581699)) (node (lf 139104127590573) (lf 1062977065811017832) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745222791) (lf 86868935335966) (lf 11745222791) (lf 11745222791)) (node (lf 3288719405) (lf 7084369465202851627036) (lf 3288719405) (lf 3288719405)) (node (lf 64327403610181) (lf 14227996756) (lf 64327403610181) (lf 64327403610181)) (node (lf 2089211) (lf 9445561705045130936332) (lf 2089211) (lf 2089211))) (node (node (lf 118207768879239) (lf 105559559266368) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407757334) (lf 7084369466302363254814) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761939) (lf 698139315632504846) (lf 761939) (lf 761939)) (node (lf 3260685) (lf 8707691955289546227748) (lf 3260685) (lf 3260685))) (node (node (lf 34636696838159) (lf 5829873772398985314328) (lf 34636696838159) (lf 34636696838159)) (node (lf 2056347) (lf 1135001672419639340) (lf 2056347) (lf 2056347)) (node (lf 1892515) (lf 828753601303609382) (lf 1892515) (lf 1892515)) (node (lf 3260743) (lf 8707908139066776682552) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7305658333200028598407) (lf 107212584878104) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416781) (lf 9371900836136794882072) (lf 59926672416781) (lf 59926672416781)) (node (lf 1026937276495052932) (lf 1135012667535753280) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114718383) (lf 6789068426640514777096) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013707411) (lf 878307491996762156) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 963856087936204828) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 17046683760) (lf 134704738771093) (lf 134704738771093)) (node (lf 2089087) (lf 9003056021156922195982) (lf 2089087) (lf 2089087))) (node (node (lf 48929945346069) (lf 116553870311459) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925142) (lf 86867861667870) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 1098963530759962638) (lf 1826971) (lf 1826971)) (node (lf 3473693) (lf 6789194543922755797030) (lf 3473693) (lf 3473693))) (node (node (lf 1297071879068287000) (lf 6420178589958019465240) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 16980123837) (lf 95663954657326) (lf 16980123837) (lf 16980123837)) (node (lf 15906676933) (lf 1130512369932877872) (lf 15906676933) (lf 15906676933)) (node (lf 3490135) (lf 9076861041537218084932) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155659) (lf 3440987) (lf 9003056051943247773766) (lf 155659)) (node (lf 352291) (lf 711652310450946072) (lf 352291) (lf 352291)) (node (lf 16980091053) (lf 116559910174766) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 1062946279485440048) (lf 1892455) (lf 1892455))) (node (node (lf 10268778631) (lf 10201096216) (lf 10268778631) (lf 10268778631)) (node (lf 90673421238059478307651596) (lf 9371909843336049639448) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821732469624815622) (lf 116561118134336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 111225898279995991999184944) (lf 6789140484234552836104) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 29139004465171) (lf 963864884028997667) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282405043) (lf 963856087936237596) (lf 12282405043) (lf 12282405043)) (node (lf 9002984002601856041108) (lf 1130481580922486792) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304358953199) (lf 8707655917696434176020) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 48929945346057) (lf 622659) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558581) (lf 954849989938020382) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 792718756500865044) (lf 1663131) (lf 1663131)) (node (lf 3309861) (lf 9002803832771928522790) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3244399) (lf 9445804952201567518828) (lf 1335443)) (node (lf 1026919682161262724) (lf 783709902878392344) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575583) (lf 105565196386356) (lf 12953575583) (lf 12953575583)) (node (lf 16577781959) (lf 891820486613844036) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797121270128132100) (lf 107212853477404) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707709976289488486540) (lf 711654509474201628) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7181279307) (lf 9372081002112122585152) (lf 7181279307) (lf 7181279307)) (node (lf 13724904574675183108148) (lf 8707655911099364409352) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108525703317) (lf 95668451147822) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025196665124454420) (lf 1134992876326748188) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415255) (lf 972852292208517128) (lf 135804250415255) (lf 135804250415255)) (node (lf 70926889394241) (lf 8707610882799672016918) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 101715094446217) (lf 10939662432) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992472) (lf 783720899605282860) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826911) (lf 792718756635082774) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 9076861025044543668262) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (node (lf 3825606695) (lf 819738701508034584) (lf 3825606695) (lf 3825606695)) (node (lf 141300197728441) (lf 139650057355316) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943787) (lf 1130538759554515012) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 878307491057238046) (lf 10671480971) (lf 10671480971)) (node (lf 131403519221927) (lf 7895990175650529263644) (lf 131403519221927) (lf 131403519221927)) (node (lf 1958111) (lf 786508) (lf 1958111) (lf 1958111)) (node (lf 140204310323383) (lf 9445705818034183798792) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 47832447049751) (lf 100060658950198) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 783713204097630238) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332377) (lf 792718755963994124) (lf 53332287332377) (lf 53332287332377)) (node (lf 3449251) (lf 7969741127546529169444) (lf 3449251) (lf 3449251))) (node (node (lf 1269899) (lf 138551552344176) (lf 1269899) (lf 1269899)) (node (lf 1548443) (lf 11543314476) (lf 1548443) (lf 1548443)) (node (lf 12987084341976450695256) (lf 882795697320525860) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3522881) (lf 9003056039848619868208) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 734173610880778264) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 1143997876692123672) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 1144014369366736950) (lf 1663171) (lf 1663171)) (node (lf 1135037413930598572) (lf 1130537662458789992) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1171593) (lf 13087522846) (lf 1171593) (lf 1171593)) (node (lf 62126769446959) (lf 819740900531290140) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762089264516544363790356) (lf 1135024762163822678) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 114852675792889672658419804) (lf 9445777877827245113356) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 118208171532423) (lf 12885450816) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015777091751) (lf 7822284265248361283614) (lf 105015777091751) (lf 105015777091751)) (node (lf 778267) (lf 828747553117241358) (lf 778267) (lf 778267)) (node (lf 3260687) (lf 8560172045895129923620) (lf 3260687) (lf 3260687))) (node (node (lf 8191210140077751713934) (lf 7084252369413516525592) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575901) (lf 98967723868206) (lf 4362575901) (lf 4362575901)) (node (lf 1990819) (lf 972868789379727398) (lf 1990819) (lf 1990819)) (node (lf 3440973) (lf 9445804923614265196600) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 8707908156658962727000) (lf 1106053)) (node (lf 1400995) (lf 774702703623634968) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 11677728814) (lf 4362592311) (lf 4362592311)) (node (lf 7047274535) (lf 1107982273611743280) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 878288799225069596) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125901) (lf 10201464856) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166964805) (lf 963875880890449984) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986913395) (lf 8781388844198808289288) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801187861) (lf 94565516730412) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308920467) (lf 7896161312436369653788) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254343) (lf 1130485978969063432) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445881521099733975230) (lf 7305793440084505690132) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 48929945329673) (lf 139651063988300) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558553) (lf 117658348077086) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321741) (lf 891797948303196180) (lf 6510321741) (lf 6510321741)) (node (lf 3375405) (lf 8707691956389057855526) (lf 3375405) (lf 3375405)))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 6912598055) (lf 783709904489005080) (lf 6912598055) (lf 6912598055)) (node (lf 17114325175) (lf 954862082686812212) (lf 17114325175) (lf 17114325175)) (node (lf 7047274569) (lf 972885279906660420) (lf 7047274569) (lf 7047274569))) (node (node (lf 10537246853) (lf 10469531676) (lf 10537246853) (lf 10537246853)) (node (lf 26941189316623) (lf 9371657643955939688476) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 14362001480) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135041812513980628) (lf 8707691939896383438856) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 99516339626117) (lf 1135014320159031342) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025331) (lf 9372080982320913285148) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571222) (lf 1130531058946473992) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304291885248) (lf 8560172038198548529174) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 828746454143238280) (lf 1597536) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499763) (lf 7822230229749414133804) (lf 499763) (lf 499763)) (node (lf 8523604055) (lf 972862741730230294) (lf 8523604055) (lf 8523604055)) (node (lf 3473719) (lf 8707691961886615994416) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 13221666949) (lf 13221666949)) (node (lf 7046897703) (lf 9371765728147973521432) (lf 7046897703) (lf 7046897703)) (node (lf 9445602264933595545776) (lf 864791190456238134) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 62129722712109) (lf 1130522267014070342) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1171591) (lf 963857187447529502) (lf 1171591) (lf 1171591)) (node (lf 7010555477762724118670) (lf 810733699665920028) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 138546787516492) (lf 5839167571) (lf 5839167571)) (node (lf 1144050111280234678) (lf 9445777875628221857800) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 87421443301523) (lf 12215148598) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508503) (lf 810734799445983262) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441764505) (lf 972862741059141644) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178761) (lf 6789194542823244169252) (lf 3178761) (lf 3178761))) (node (node (lf 846763051944411276) (lf 16913031292) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564827) (lf 11543347244) (lf 1564827) (lf 1564827)) (node (lf 1925349) (lf 1130531060825522212) (lf 1925349) (lf 1925349)) (node (lf 3227973) (lf 9445804919216218685488) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 878296495538143256) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 10201169944) (lf 11611234443) (lf 11611234443)) (node (lf 55531042086981) (lf 105559559307328) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856897071) (lf 1153059508886437992) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1450125) (lf 1144021518340046878) (lf 1450125) (lf 1450125)) (node (lf 7583834161) (lf 7822284264148849655836) (lf 7583834161) (lf 7583834161)) (node (lf 102762974726248130400518164) (lf 917600) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 114852565098911132447113276) (lf 8560081961807954444302) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7896026205551489900690) (lf 1144019866924613667) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802102669463) (lf 105563719991326) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 891797947900542990) (lf 1810643) (lf 1810643)) (node (lf 3162391) (lf 9445705833427346587684) (lf 3162391) (lf 3162391))) (node (node (lf 4362330137) (lf 7895909108658213191704) (lf 4362330137) (lf 4362330137)) (node (lf 8389107765) (lf 819750797209681966) (lf 8389107765) (lf 8389107765)) (node (lf 7852564549) (lf 1062940781927301158) (lf 7852564549) (lf 7852564549)) (node (lf 3391829) (lf 8560181070686570725444) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 9445795934007196483672) (lf 1597573)) (node (lf 6778363941) (lf 774702705234247704) (lf 6778363941) (lf 6778363941)) (node (lf 4228309039) (lf 138550143057966) (lf 4228309039) (lf 4228309039)) (node (lf 6912794663) (lf 891813891691561016) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 819740898585133084) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511117) (lf 139648178307096) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166964745) (lf 105560633245760) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577880243) (lf 7969741112153366380552) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657363) (lf 1135001675037114412) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864371) (lf 963856089681149980) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151174) (lf 792718755695558664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 70927023841393) (lf 8707908119275567382548) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 5973155865) (lf 14227767363) (lf 5973155865) (lf 5973155865)) (node (lf 3825639449) (lf 10603986974) (lf 3825639449) (lf 3825639449)) (node (lf 8389369941) (lf 1130531059751780372) (lf 8389369941) (lf 8389369941)) (node (lf 3506477) (lf 8560172046994641551398) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409392645) (lf 3277173) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652258) (lf 810731502253277208) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1581121) (lf 116560312827956) (lf 1581121) (lf 1581121)) (node (lf 15638249700) (lf 1062957274601717828) (lf 15638249700) (lf 15638249700))) (node (node (lf 774704907278172292) (lf 1144021518205829148) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 91276186993368266130636814) (lf 774704904257503260) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249124504285601153036) (lf 16912449608) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1135041811574325428) (lf 7969876220142187741192) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7822122132367603810436) (lf 98961147322420) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447573) (lf 7822194193255813709854) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 1098963530357309448) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 9076770944255903072278) (lf 3162371) (lf 3162371))) (node (node (lf 972878684850651272) (lf 139646433230883) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516147) (lf 7084369473998944649260) (lf 516147) (lf 516147)) (node (lf 17114587351) (lf 1098963531296833558) (lf 17114587351) (lf 17114587351)) (node (lf 3473723) (lf 8560172052492199690288) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 7046832165) (lf 7896071238244798824472) (lf 7046832165) (lf 7046832165)) (node (lf 1153027620096901296) (lf 12214403126) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 62129722466349) (lf 1044953871208480856) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480971) (lf 86867861594142) (lf 10671480971) (lf 10671480971)) (node (lf 8781505959783715618958) (lf 810733702350274588) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 117661971955796) (lf 14430134419) (lf 14430134419)) (node (lf 1040507) (lf 6125057699778824273932) (lf 1040507) (lf 1040507))) (node (node (lf 100615985504407) (lf 954868679756505152) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855654) (lf 810734801861902366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564376728) (lf 1071941932861472780) (lf 14564376728) (lf 14564376728)) (node (lf 3178765) (lf 9002803831672416895012) (lf 3178765) (lf 3178765))) (node (node (lf 8117414155484147122316) (lf 1144052854756982908) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056371) (lf 963864884700430380) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 792724804284579878) (lf 1925351) (lf 1925351)) (node (lf 3162439) (lf 8560172056890246201400) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208417415) (lf 864774695835664408) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 954846691403137048) (lf 1417261) (lf 1417261)) (node (lf 125358554259650) (lf 105559559340096) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040943791) (lf 1153051255569743899) (lf 16040943791) (lf 16040943791))) (node (node (lf 1543675923) (lf 819749701120606252) (lf 1543675923) (lf 1543675923)) (node (lf 12953460909) (lf 105563585773596) (lf 12953460909) (lf 12953460909)) (node (lf 121510599237781) (lf 17046683744) (lf 121510599237781) (lf 121510599237781)) (node (lf 9445872513900345000124) (lf 8560262105793049591822) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1253401) (lf 589891) (lf 1253401) (lf 1253401)) (node (lf 135801968320663) (lf 10603790366) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 1130531059349127182) (lf 1827027) (lf 1827027)) (node (lf 3375389) (lf 9076861023945032040484) (lf 3375389) (lf 3375389))) (node (node (lf 6509797401) (lf 9297861658262689251352) (lf 6509797401) (lf 6509797401)) (node (lf 12953559221) (lf 864786792409727022) (lf 12953559221) (lf 12953559221)) (node (lf 15638241477) (lf 882802294390292528) (lf 15638241477) (lf 15638241477)) (node (lf 3359063) (lf 8781695121958818873412) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 9076861061328427384936) (lf 1597575)) (node (lf 125906229436549) (lf 9371720692151699734552) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341871) (lf 7822284277342989189172) (lf 8523341871) (lf 8523341871)) (node (lf 15638257831) (lf 1044936279022436408) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957888517) (lf 107212853313564) (lf 24740957888517) (lf 24740957888517)) (node (lf 130303739076749) (lf 6641539521041959993372) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 12885819456) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727329415253) (lf 6789194527430081380360) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117108525670547) (lf 819750800632234030) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987297813) (lf 10469769244) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881991) (lf 882790748243132424) (lf 122610110881991) (lf 122610110881991)) (node (lf 70927023743041) (lf 6125057705276382412822) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 101715094462613) (lf 14362001475) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 1134993975838375966) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353237) (lf 1107970730417373204) (lf 16980353237) (lf 16980353237)) (node (lf 3457327) (lf 9445705834526858215462) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9463472261) (lf 3277175) (lf 9463472261) (lf 9463472261)) (node (lf 3288653861) (lf 7084369463003828371480) (lf 3288653861) (lf 3288653861)) (node (lf 106115691389105) (lf 1135006070466150452) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449976939) (lf 1098986069003108379) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448981879698046982) (lf 878297595452440606) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 91277957943850287122137102) (lf 7084333436405832597532) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1958091) (lf 14227767372) (lf 1958091) (lf 1958091)) (node (lf 13798700558169410289718) (lf 8560181037701221892104) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 30238650343447) (lf 12080144436) (lf 30238650343447) (lf 30238650343447)) (node (lf 6936804533563976614036) (lf 9297933719155262193694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348809) (lf 1153059502443986952) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293443) (lf 9076861016248450646038) (lf 3293443) (lf 3293443))) (node (node (lf 221203) (lf 1335408) (lf 221203) (lf 221203)) (node (lf 94905178124558540946620442) (lf 7896071249239915102252) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587295) (lf 1130494776941264932) (lf 17114587295) (lf 17114587295)) (node (lf 3375425) (lf 8707836077074692112432) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1543626759) (lf 3506559) (lf 1543626759) (lf 1543626759)) (node (lf 3825606665) (lf 9298023787849274884120) (lf 3825606665) (lf 3825606665)) (node (lf 614467) (lf 963870382258569270) (lf 614467) (lf 614467)) (node (lf 138554371817700) (lf 1130533264412213352) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11745353871) (lf 107212987826206) (lf 11745353871) (lf 11745353871)) (node (lf 35737416622125) (lf 819740898920677404) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972254741) (lf 138552693194836) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056435) (lf 7305793435686459179020) (lf 2056435) (lf 2056435))) (node (node (lf 118209782161559) (lf 107215269396544) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730988573316399126) (lf 819741998700740638) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761931) (lf 738675560569667598) (lf 761931) (lf 761931)) (node (lf 3293453) (lf 8781478931584518651940) (lf 3293453) (lf 3293453))) (node (node (lf 855771350710796430) (lf 6346382606463792283672) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9224227824150015983770) (lf 1144008871808598060) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990891) (lf 882796796832153638) (lf 1990891) (lf 1990891)) (node (lf 3342663) (lf 8781695115361749106744) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 954846689523949592) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 963853889584152600) (lf 59926403915789) (lf 59926403915789)) (node (lf 1026937276495052932) (lf 1144019866924712000) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1144045712696983726) (lf 7969660047360073564168) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013723795) (lf 107213927022636) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 85768350007324) (lf 3557187603) (lf 3557187603)) (node (lf 134704470204565) (lf 139654889193596) (lf 134704470204565) (lf 134704470204565)) (node (lf 115457138711704186634747966) (lf 9445777878926756741134) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1677910025) (lf 116553870311491) (lf 1677910025) (lf 1677910025)) (node (lf 9076626847213796245654) (lf 86868935409694) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 1130538755930636302) (lf 1728715) (lf 1728715)) (node (lf 3490077) (lf 7969786164642314584102) (lf 3490077) (lf 3490077))) (node (node (lf 1297089471254331416) (lf 6641539518842936737816) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12685058221) (lf 11677532206) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 972874286937866288) (lf 15906676901) (lf 15906676901)) (node (lf 3539287) (lf 9445795923012080205892) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 286731) (lf 3473755) (lf 9445777909713082318918) (lf 286731)) (node (lf 417827) (lf 86871619387416) (lf 417827) (lf 417827)) (node (lf 16980091037) (lf 963865984212058158) (lf 16980091037) (lf 16980091037)) (node (lf 7449944167) (lf 1130534360165761072) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268778629) (lf 13087473688) (lf 10268778629) (lf 10268778629)) (node (lf 90673421238059478307602444) (lf 10201333784) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430036103) (lf 9298113881832055013440) (lf 14430036103) (lf 14430036103)) (node (lf 13577380161132323242032) (lf 7969732104954111623176) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 29139004497941) (lf 963864884029186092) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 85768350040092) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 698139315229851656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304358953183) (lf 9445525680646158417940) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1677893641) (lf 138546787221571) (lf 1677893641) (lf 1677893641)) (node (lf 3825655861) (lf 116558836432926) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956932425629850) (lf 828747553519894548) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211559) (lf 9076590809066900946982) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3285391) (lf 9076897092324469669996) (lf 1597587)) (node (lf 8412526040113556504708) (lf 783709903146827800) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 9298023803242437673012) (lf 17114341567) (lf 17114341567)) (node (lf 16577781927) (lf 1130512371275055172) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537246859) (lf 89620667564060) (lf 10537246859) (lf 10537246859)) (node (lf 8707709974640019669132) (lf 711654510547943452) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5167996939) (lf 622664) (lf 5167996939) (lf 5167996939)) (node (lf 134706483601589) (lf 9445525674049088651272) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516071190661) (lf 95663954616366) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593222676) (lf 1144000075715706908) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116066455) (lf 972862740790706184) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926084087873) (lf 7969786155846221561878) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 119307280490633) (lf 13087146080) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717040857240) (lf 783720900679024684) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510338135) (lf 882790749182656534) (lf 6510338135) (lf 6510338135)) (node (lf 3522869) (lf 9445795906519405789222) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (node (lf 3288653833) (lf 819738702581776408) (lf 3288653833) (lf 3288653833)) (node (lf 141300197728433) (lf 864791189114060854) (lf 141300197728433) (lf 141300197728433)) (node (lf 15772246187) (lf 1153029265336860699) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171595) (lf 86866519416862) (lf 1171595) (lf 1171595)) (node (lf 131403384971431) (lf 783712103512260636) (lf 131403384971431) (lf 131403384971431)) (node (lf 1958031) (lf 138546787385420) (lf 1958031) (lf 1958031)) (node (lf 140204310192311) (lf 8707908112678497615880) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84023517438318590189256710) (lf 954863182198366262) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424645268) (lf 95668115193886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972287513) (lf 882790748511567884) (lf 48933972287513) (lf 48933972287513)) (node (lf 3482023) (lf 8560036937906308562980) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 139651063988336) (lf 1286173) (lf 1286173)) (node (lf 2056381) (lf 963864884029259820) (lf 2056381) (lf 2056381)) (node (lf 843811) (lf 891802896575283236) (lf 843811) (lf 843811)) (node (lf 3547567) (lf 9445777897618454413360) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 711652308504789016) (lf 9597689991) (lf 9597689991)) (node (lf 3154485291) (lf 954846689524023320) (lf 3154485291) (lf 3154485291)) (node (lf 1728707) (lf 12214730806) (lf 1728707) (lf 1728707)) (node (lf 138554371768492) (lf 1108013062084804712) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 1450127) (lf 1134993975838007326) (lf 1450127) (lf 1450127)) (node (lf 4362477613) (lf 100066027552796) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726248130400632852) (lf 14362214486) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 114852675792889672658419772) (lf 9076861010750892507148) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 118209782210711) (lf 13087801408) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091735) (lf 7896071241543333707806) (lf 105015777091735) (lf 105015777091735)) (node (lf 680011) (lf 882790748645785614) (lf 680011) (lf 680011)) (node (lf 3391763) (lf 7969885242734605287460) (lf 3391763) (lf 3391763))) (node (node (lf 2080612377) (lf 702645109585575960) (lf 2080612377) (lf 2080612377)) (node (lf 8389140541) (lf 7084369475098456277038) (lf 8389140541) (lf 8389140541)) (node (lf 8929278100447367282850) (lf 1130522264866586662) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457357) (lf 9445831945212029468728) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 9003056061838852423768) (lf 1138821)) (node (lf 1466531) (lf 774702703892070424) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 1135002771931267118) (lf 4362592303) (lf 4362592303)) (node (lf 7986864231) (lf 1153059505128341552) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476770955) (lf 878296495806578716) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511141) (lf 1134990677303492632) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259987013) (lf 117660629778496) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577896691) (lf 9445471630853560107016) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980732527781374738436) (lf 107213927350316) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8929043885775664726162) (lf 116558702215196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106488855) (lf 738675560167014408) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445881521099197104318) (lf 8560172037099036901396) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 48932092846101) (lf 963886874261880867) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825655833) (lf 9298122870339612098590) (lf 3825655833) (lf 3825655833)) (node (lf 8389402717) (lf 1130512368053829652) (lf 8389402717) (lf 8389402717)) (node (lf 3391789) (lf 8781478932684030279718) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 95667712540696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 98962489573428) (lf 12819226783) (lf 12819226783)) (node (lf 7584161865) (lf 1130522266879852612) (lf 7584161865) (lf 7584161865))) (node (node (lf 11610988677) (lf 13087506460) (lf 11610988677) (lf 11610988677)) (node (lf 61026184060967) (lf 774704902915325980) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285601153092) (lf 7516979272) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1135041812513980596) (lf 8781478916191355863048) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117108525670533) (lf 819754099167117364) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322573477) (lf 6420241643651337650206) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076770979996205891734) (lf 1062934733338279944) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304291885248) (lf 8560181045397803286550) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 972861642219094152) (lf 138549404860512) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499755) (lf 810742497369554988) (lf 499755) (lf 499755)) (node (lf 6376054815) (lf 1044920335768289302) (lf 6376054815) (lf 6376054815)) (node (lf 3359035) (lf 9445561724836340236336) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (node (lf 7046750217) (lf 864774696171208728) (lf 7046750217) (lf 7046750217)) (node (lf 1153027620231151800) (lf 105565330604086) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 62129722662957) (lf 1044943975603830854) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11745353871) (lf 963857187447791646) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715651750) (lf 7822230220953321111580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 16912449612) (lf 14430150867) (lf 14430150867)) (node (lf 1112522164304265398) (lf 9076861008551869251592) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615582834835) (lf 1135007169977540662) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633258023) (lf 7822230222052832739358) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564376788) (lf 1044920335097200652) (lf 14564376788) (lf 14564376788)) (node (lf 3211529) (lf 7969786163542802956324) (lf 3211529) (lf 3211529))) (node (node (lf 990878240020267148) (lf 17046986878) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056383) (lf 954857685445673004) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 1062939682415673380) (lf 1990885) (lf 1990885)) (node (lf 3260741) (lf 9445831940813982957616) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10134610055) (lf 878297595049787416) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 1134990677303197720) (lf 15772000427) (lf 15772000427)) (node (lf 46734412128261) (lf 12885491776) (lf 46734412128261) (lf 46734412128261)) (node (lf 69826572574767) (lf 1071986464089030764) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1450121) (lf 783720904101576748) (lf 1450121) (lf 1450121)) (node (lf 106114751783085) (lf 7896071240443822080028) (lf 106114751783085) (lf 106114751783085)) (node (lf 134704738771155) (lf 138546787516512) (lf 134704738771155) (lf 134704738771155)) (node (lf 141304224719085) (lf 7305793436785970806798) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7896026202252887867526) (lf 1144019869408149568) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 9298023791147809767454) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 1130512367651176462) (lf 1810635) (lf 1810635)) (node (lf 3211543) (lf 8707908128071660404772) (lf 3211543) (lf 3211543))) (node (node (lf 6509813785) (lf 702645111196188696) (lf 6509813785) (lf 6509813785)) (node (lf 4094009373) (lf 100067235512366) (lf 4094009373) (lf 4094009373)) (node (lf 6778560549) (lf 1071947981182058534) (lf 6778560549) (lf 6778560549)) (node (lf 3424597) (lf 9445624786226239815748) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 9445831962804215513176) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 774702706307989528) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 819754094670823476) (lf 4228309023) (lf 4228309023)) (node (lf 16040927463) (lf 1130512370469748792) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 864780749122306076) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 9372080980121890029592) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 12885688384) (lf 57729259986953) (lf 57729259986953)) (node (lf 16309182643) (lf 8560036922513145774088) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516071190675) (lf 1135014320024813612) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987412517) (lf 117658213859356) (lf 64324987412517) (lf 64324987412517)) (node (lf 103366625961301253300994070) (lf 1130500272620437512) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 70927023841377) (lf 9445777882225291624468) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 48932092846089) (lf 14228676692) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543129) (lf 1134993975838244894) (lf 4362543129) (lf 4362543129)) (node (lf 6241820701) (lf 1062934734143586324) (lf 6241820701) (lf 6241820701)) (node (lf 3359023) (lf 7969885243834116915238) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483134469) (lf 3309941) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 810731503327019032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4362543153) (lf 117659824472116) (lf 4362543153) (lf 4362543153)) (node (lf 15638249700) (lf 1130533261996294212) (lf 15638249700) (lf 15638249700))) (node (node (lf 1171471) (lf 774706001822973982) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 94568469331996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939107644646129676) (lf 17046683720) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023543) (lf 8560172030501967134728) (lf 2023543) (lf 2023543))) (node (node (lf 7822230218758660702340) (lf 954862082686738484) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 774706003769131038) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 1130537656016338952) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 9445705825730765193238) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 139648916504672) (lf 1269787) (lf 1269787)) (node (lf 516139) (lf 819749696624312364) (lf 516139) (lf 516139)) (node (lf 14967038111) (lf 1107970730551590934) (lf 14967038111) (lf 14967038111)) (node (lf 3506491) (lf 7969885249331675054128) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1543577607) (lf 3408255) (lf 1543577607) (lf 1543577607)) (node (lf 3825508361) (lf 864774697781821464) (lf 3825508361) (lf 3825508361)) (node (lf 1597507) (lf 100062001201206) (lf 1597507) (lf 1597507)) (node (lf 68726792429613) (lf 1130531064315183192) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11745222795) (lf 107212987695134) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 98966515908636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 116555749523540) (lf 16309182611) (lf 16309182611)) (node (lf 1007723) (lf 6494001588452941152268) (lf 1007723) (lf 1007723))) (node (node (lf 118208171548823) (lf 954870336271843392) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 98966650126366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564360344) (lf 1098963530625744908) (lf 14564360344) (lf 14564360344)) (node (lf 3195149) (lf 9445525689442251440164) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 1144052852273938499) (lf 1302559) (lf 1302559)) (node (lf 1400987) (lf 94565516967980) (lf 1400987) (lf 1400987)) (node (lf 1990887) (lf 792724802137096230) (lf 1990887) (lf 1990887)) (node (lf 3211591) (lf 8560181064089500958776) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355901063) (lf 878307490654584856) (lf 13355901063) (lf 13355901063)) (node (lf 26941055082509) (lf 116558433779736) (lf 26941055082509) (lf 26941055082509)) (node (lf 116561454579844) (lf 105560633081920) (lf 116561454579844) (lf 116561454579844)) (node (lf 17114718439) (lf 1153059509154873452) (lf 17114718439) (lf 17114718439))) (node (node (lf 82814444134824463330082835) (lf 819749694678155308) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105564995961004) (lf 9298023790048298139676) (lf 105564995961004) (lf 105564995961004)) (node (lf 134704738771141) (lf 1144052852273938528) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445872513899808129212) (lf 9076770939857856561166) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1677910037) (lf 1597512) (lf 1677910037) (lf 1677910037)) (node (lf 7010591510958326464662) (lf 954849988058906654) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 1062934733740933134) (lf 1827019) (lf 1827019)) (node (lf 3391773) (lf 9445795905419894161444) (lf 3391773) (lf 3391773))) (node (node (lf 6510092317) (lf 9371648634557661675544) (lf 6510092317) (lf 6510092317)) (node (lf 12953559213) (lf 105564793733166) (lf 12953559213) (lf 12953559213)) (node (lf 15638241445) (lf 1130511270421233712) (lf 15638241445) (lf 15638241445)) (node (lf 3408215) (lf 9003056050843736145988) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 9445795942803289505896) (lf 1204363)) (node (lf 810742502000967812) (lf 6641611576436974796824) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8523341855) (lf 7896071253637961613364) (lf 8523341855) (lf 8523341855)) (node (lf 16577847527) (lf 1130531062167699512) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217805837) (lf 963856087935901724) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 7084261378811794538524) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745161) (lf 1144019866925006912) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727329300565) (lf 7231916385199915925512) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 117110136283283) (lf 864786796906020910) (lf 117110136283283) (lf 117110136283283)) (node (lf 93089501971846011145191444) (lf 1134992876326617116) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110881943) (lf 1130511267736879112) (lf 122610110881943) (lf 122610110881943)) (node (lf 70927023611969) (lf 6493992586751244533782) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 101715094462601) (lf 14362894422) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 138549069316126) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832803997) (lf 1153002877057458196) (lf 14832803997) (lf 14832803997)) (node (lf 3375413) (lf 8707908129171172032550) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 3825524773) (lf 819738699897421848) (lf 3825524773) (lf 3825524773)) (node (lf 141300197744825) (lf 1144013269855109172) (lf 141300197744825) (lf 141300197744825)) (node (lf 109412288176133265261412394) (lf 1098986071620747332) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1215997189164187654) (lf 810734798842003486) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 97318524510375) (lf 783712101901647900) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663119) (lf 1135023662652096588) (lf 1663119) (lf 1663119)) (node (lf 140204310421719) (lf 8707754990291166740488) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 47830836387863) (lf 13087703092) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759972) (lf 6715398556030482104350) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 698139315498287116) (lf 53332287348761) (lf 53332287348761)) (node (lf 3318163) (lf 9445795897723312766998) (lf 3318163) (lf 3318163))) (node (node (lf 1286299) (lf 917571) (lf 1286299) (lf 1286299)) (node (lf 1564861) (lf 864785692898099244) (lf 1564861) (lf 1564861)) (node (lf 6510338137) (lf 792723704772952100) (lf 6510338137) (lf 6510338137)) (node (lf 3408193) (lf 9002983982254581809200) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (node (lf 7046897713) (lf 9371810764144247308312) (lf 7046897713) (lf 7046897713)) (node (lf 680003) (lf 100063075106870) (lf 680003) (lf 680003)) (node (lf 1135037413930598572) (lf 1071984265065775208) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9597722761) (lf 10603487262) (lf 9597722761) (lf 9597722761)) (node (lf 62125695688749) (lf 819740899189112860) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327403610133) (lf 139652204838996) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056427) (lf 8560172032700990390284) (lf 2056427) (lf 2056427))) (node (node (lf 100615985488019) (lf 105564055928896) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957927) (lf 819742000042917918) (lf 101717107957927) (lf 101717107957927)) (node (lf 761883) (lf 747682759824424974) (lf 761883) (lf 761883)) (node (lf 3162383) (lf 9445561718239270469668) (lf 3162383) (lf 3162383))) (node (node (lf 999886538786652302) (lf 6420169582758764707864) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548349) (lf 11543642156) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 1130511269750145062) (lf 1925315) (lf 1925315)) (node (lf 3457353) (lf 9445777902016500924472) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4899020807) (lf 89620398997528) (lf 4899020807) (lf 4899020807)) (node (lf 90671650296583557193433100) (lf 963853890657894424) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1630279) (lf 7896161332227578953792) (lf 1630279) (lf 1630279)) (node (lf 62129856946281) (lf 7969669054559328321544) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7748434236364146507923) (lf 94568939356204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7717953587) (lf 10469572636) (lf 7717953587) (lf 7717953587)) (node (lf 9003002018649834406084) (lf 698134917183275016) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 115457138711704186634616894) (lf 9076861011850404134926) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3825410071) (lf 6443073603) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651826838) (lf 10603823134) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 698140415546802196) (lf 2056403) (lf 2056403)) (node (lf 3522845) (lf 8560081975002093977638) (lf 3522845) (lf 3522845))) (node (node (lf 1297089473536049176) (lf 7084261376612771282968) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12685058205) (lf 95663954690094) (lf 12685058205) (lf 12685058205)) (node (lf 16443547845) (lf 1130522265537675312) (lf 16443547845) (lf 16443547845)) (node (lf 3277145) (lf 9445831951809099235396) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 286739) (lf 3318163) (lf 9076861042636729712710) (lf 286739)) (node (lf 1351843) (lf 6715389545532692463640) (lf 1351843) (lf 1351843)) (node (lf 9298023808193998979228) (lf 9371909855430677545006) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7986815079) (lf 1098975076504469552) (lf 7986815079) (lf 7986815079))) (node (node (lf 83572078723204) (lf 1135014318682636312) (lf 83572078723204) (lf 83572078723204)) (node (lf 97318390292645) (lf 1134990677303361560) (lf 97318390292645) (lf 97318390292645)) (node (lf 15503777927) (lf 9371900858127027437632) (lf 15503777927) (lf 15503777927)) (node (lf 13577380161132323209264) (lf 8560027915313891016712) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 46732801155093) (lf 94564442988588) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308936883) (lf 10469605404) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834291348) (lf 1130484879457419272) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141304358887647) (lf 7969822183543728963604) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3825410069) (lf 138551552344140) (lf 3825410069) (lf 3825410069)) (node (lf 31339772813337) (lf 9298113863140357341214) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810525) (lf 882786895388696596) (lf 1810525) (lf 1810525)) (node (lf 3227943) (lf 9445525690541763067942) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 9445831973799331790956) (lf 7158066364012550996100)) (node (lf 1368103) (lf 7822203197156533583896) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 9371810779537410097204) (lf 12819292335) (lf 12819292335)) (node (lf 15503777959) (lf 972885277557686299) (lf 15503777959) (lf 15503777959))) (node (node (lf 11610988683) (lf 107212853608476) (lf 11610988683) (lf 11610988683)) (node (lf 8707709976289488437388) (lf 86871887822876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663115) (lf 116555749425224) (lf 1663115) (lf 1663115)) (node (lf 139104664330421) (lf 7969822176946659196936) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117108257235077) (lf 11678277678) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973740197) (lf 138548935098396) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 1130522262853320712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304359002305) (lf 8560081966206000955414) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 119309428007061) (lf 1335392) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532897432) (lf 95669054717996) (lf 105565532897432) (lf 105565532897432)) (node (lf 8523620447) (lf 1130511268676403222) (lf 8523620447) (lf 8523620447)) (node (lf 3359031) (lf 9445804913718660546598) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 7046832167) (lf 100065759117336) (lf 7046832167) (lf 7046832167)) (node (lf 141300197695665) (lf 7822284278442500816950) (lf 141300197695665) (lf 141300197695665)) (node (lf 1941613) (lf 972886377069330459) (lf 1941613) (lf 1941613))) (node (node (lf 10671480967) (lf 107212987531294) (lf 10671480967) (lf 10671480967)) (node (lf 131403384971407) (lf 783712104586002460) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040648847) (lf 139646433230924) (lf 16040648847) (lf 16040648847)) (node (lf 1144050111280365782) (lf 8781695088973470040072) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 84023517546404981246148614) (lf 100066497658934) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 9371729702649489375262) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 891797947766325260) (lf 53332287234073) (lf 53332287234073)) (node (lf 3514795) (lf 8707610890496253411364) (lf 3514795) (lf 3514795))) (node (node (lf 1946329101) (lf 16912769148) (lf 1946329101) (lf 1946329101)) (node (lf 1564851) (lf 94564443062316) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 972867689868099620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178821) (lf 9076861030542101807152) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 878288798956634136) (lf 10134560903) (lf 10134560903)) (node (lf 7181033515) (lf 963853888912982040) (lf 7181033515) (lf 7181033515)) (node (lf 1613893) (lf 138550679928886) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 1130538761970434152) (lf 1957999) (lf 1957999))) (node (node (lf 11879424137) (lf 1135014319085289502) (lf 11879424137) (lf 11879424137)) (node (lf 7583703085) (lf 864776895194464284) (lf 7583703085) (lf 7583703085)) (node (lf 102762974708232082422267924) (lf 138552827412566) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 114852675792889672658288700) (lf 9445795892225754628108) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6715326495144419672198) (lf 1135012667535679552) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 864777996316704798) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608356753915930) (lf 882783600545136654) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178773) (lf 8560181053094384680996) (lf 3178773) (lf 3178773))) (node (node (lf 4362330141) (lf 702645109854011416) (lf 4362330141) (lf 4362330141)) (node (lf 4094074925) (lf 7896026214343152943150) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 1044926383417786406) (lf 7047258181) (lf 7047258181)) (node (lf 3490125) (lf 9445840952411284226104) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 9445777919608686968920) (lf 1204357)) (node (lf 1351717) (lf 7822194189957278826520) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 1144009971320225838) (lf 4362592287) (lf 4362592287)) (node (lf 7449927751) (lf 882806692436803640) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624254603) (lf 783715955829489692) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 1143997876692451352) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 9298122889031309770816) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443662515) (lf 6494001586253917896712) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840614172431630340) (lf 11544059948) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 9371900838335818137628) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 747682759421771784) (lf 65426915254295) (lf 65426915254295)) (node (lf 9408965512754617893054) (lf 8560181044298291658772) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3825410057) (lf 116554675683395) (lf 3825410057) (lf 3825410057)) (node (lf 4362543157) (lf 9371909846634584522782) (lf 4362543157) (lf 4362543157)) (node (lf 6510321693) (lf 972862741596012564) (lf 6510321693) (lf 6510321693)) (node (lf 3440941) (lf 9445561719338782097446) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360903) (lf 9297942723055982067736) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325167) (lf 12080218164) (lf 17114325167) (lf 17114325167)) (node (lf 15638249700) (lf 1044942876092203076) (lf 15638249700) (lf 15638249700))) (node (node (lf 11611119757) (lf 1135014318951071772) (lf 11611119757) (lf 11611119757)) (node (lf 61026184060943) (lf 7822194192156302082076) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249052438445024641036) (lf 786504) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1135041812513849524) (lf 9445561702846107680776) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117110136348821) (lf 864790088998453300) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322573461) (lf 6641602572536254922782) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061472918) (lf 1130533257969762312) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249059008) (lf 8560262110191096102934) (lf 17249059008) (lf 17249059008))) (node (node (lf 972878684850667668) (lf 138546787385411) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499739) (lf 98967589650476) (lf 499739) (lf 499739)) (node (lf 8523603999) (lf 1130531059885998102) (lf 8523603999) (lf 8523603999)) (node (lf 3391803) (lf 7305793455477668479024) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3825606693) (lf 864774696439644184) (lf 3825606693) (lf 3825606693)) (node (lf 1153027620231151792) (lf 9298023804341949300790) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 68727060930637) (lf 1130531063107223622) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1302671) (lf 963877533244899358) (lf 1302671) (lf 1302671)) (node (lf 8781442908838841073806) (lf 7896017197248293535772) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14295916691) (lf 17046683724) (lf 14295916691) (lf 14295916691)) (node (lf 1144050110474928310) (lf 9445795890026731372552) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 118207768879251) (lf 105558217089088) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 7896017198347805163550) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311374647448) (lf 1130531059214909452) (lf 119311374647448) (lf 119311374647448)) (node (lf 3260681) (lf 8560081973902582349860) (lf 3260681) (lf 3260681))) (node (node (lf 990895282651873428) (lf 17046683715) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466539) (lf 954857686519414828) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 1071946881670430756) (lf 1876163) (lf 1876163)) (node (lf 3293509) (lf 9445840948013237714992) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 810731500307120152) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 1143997876692156440) (lf 11745452171) (lf 11745452171)) (node (lf 97926681079912863791333380) (lf 954868679756578880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13503521126143666995246) (lf 1108015261108060268) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 96766553849992) (lf 878297596391964716) (lf 96766553849992) (lf 96766553849992)) (node (lf 11879702701) (lf 864776896805077020) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530389) (lf 139646433362016) (lf 119311307530389) (lf 119311307530389)) (node (lf 141304224653533) (lf 8560172033800502018062) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7896026205551489900678) (lf 1144019866924638272) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968418983) (lf 9371810767442782191646) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056413) (lf 972862741193359374) (lf 2056413) (lf 2056413)) (node (lf 3277079) (lf 9445777891021384646692) (lf 3277079) (lf 3277079))) (node (node (lf 6510092319) (lf 702645112269930520) (lf 6510092319) (lf 6510092319)) (node (lf 8389107757) (lf 7822284274044454305838) (lf 8389107757) (lf 8389107757)) (node (lf 15906709733) (lf 1098969578946330662) (lf 15906709733) (lf 15906709733)) (node (lf 3473749) (lf 8560262135479863541828) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 9445840970003470270552) (lf 1204359)) (node (lf 99517413499013) (lf 94568200896536) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341879) (lf 100067638165556) (lf 8523341879) (lf 8523341879)) (node (lf 16577798375) (lf 972878684984377400) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 864776894858919964) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 6346391615862070296604) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745221) (lf 1135012667535917120) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224480056519836713138) (lf 8707610875103090622472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235091) (lf 1144008871808360492) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987412501) (lf 9371909845535072895004) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151126) (lf 828747552714588168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70927023841345) (lf 9076861015148939018260) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 84628054252196339615170568) (lf 1135023662652096579) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115288719541) (lf 1144001175227203614) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369933) (lf 1071941933398343700) (lf 8389369933) (lf 8389369933)) (node (lf 3408175) (lf 8560181054193896308774) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630618117) (lf 3228023) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 98966247473176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 70922862534705) (lf 98963563479092) (lf 70922862534705) (lf 70922862534705)) (node (lf 1908966) (lf 1071964473856475204) (lf 1908966) (lf 1908966))) (node (node (lf 25840603750411) (lf 878296495940796446) (lf 25840603750411) (lf 25840603750411)) (node (lf 91277957880799342247591950) (lf 9297933718055750565916) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12249124504285601103884) (lf 116554675683404) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 69826975031351) (lf 9445615746041636225032) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7822230220957683957892) (lf 98962489499700) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702591025317) (lf 774706004842872862) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106603593) (lf 1107970729612066824) (lf 48934106603593) (lf 48934106603593)) (node (lf 3219847) (lf 8707908120375079010326) (lf 3219847) (lf 3219847))) (node (node (lf 237595) (lf 139646433230915) (lf 237595) (lf 237595)) (node (lf 516123) (lf 100067101294636) (lf 516123) (lf 516123)) (node (lf 2089183) (lf 747687708499165220) (lf 2089183) (lf 2089183)) (node (lf 3522875) (lf 8560181059691454447664) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617319431) (lf 3441023) (lf 2617319431) (lf 2617319431)) (node (lf 7046897701) (lf 864774698855563288) (lf 7046897701) (lf 7046897701)) (node (lf 565315) (lf 12214435894) (lf 565315) (lf 565315)) (node (lf 68726792233005) (lf 1098997066737025112) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671480967) (lf 89620801781790) (lf 10671480967) (lf 10671480967)) (node (lf 1450033) (lf 9297969746852769595420) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 14227865684) (lf 1744981) (lf 1744981)) (node (lf 2072827) (lf 9445525676248111906828) (lf 2072827) (lf 2072827))) (node (node (lf 100615582834823) (lf 105564055797824) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104703966975552176150) (lf 9297969747952281223198) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778333) (lf 1107970729880502284) (lf 778333) (lf 778333)) (node (lf 3244301) (lf 8560118002699601379364) (lf 3244301) (lf 3244301))) (node (node (lf 2080563215) (lf 1144052856904466556) (lf 2080563215) (lf 2080563215)) (node (lf 2056363) (lf 11543511084) (lf 2056363) (lf 2056363)) (node (lf 1892547) (lf 1130500274633703462) (lf 1892547) (lf 1892547)) (node (lf 3227975) (lf 8560262128882793775160) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13356032135) (lf 83567984533528) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416805) (lf 9298113859841822457880) (lf 59926672416805) (lf 59926672416805)) (node (lf 125357547602052) (lf 12885524544) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911023) (lf 5534689829625983565832) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 864785690951942188) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 9371810766343270563868) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 16912449648) (lf 119311307415701) (lf 119311307415701)) (node (lf 9335178535360133824700) (lf 8707908115977032499214) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 13745439023113) (lf 139651063988296) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 963857187447865374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 1130534357884059662) (lf 2056415) (lf 2056415)) (node (lf 3440925) (lf 9445831934216913190948) (lf 3440925) (lf 3440925))) (node (node (lf 6510092313) (lf 6346391613663047041048) (lf 6510092313) (lf 6510092313)) (node (lf 12953559197) (lf 9371810776238875213870) (lf 12953559197) (lf 12953559197)) (node (lf 16443613413) (lf 891809493645049904) (lf 16443613413) (lf 16443613413)) (node (lf 3424599) (lf 9445777908613570691140) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335435) (lf 3359083) (lf 9445840978799563292776) (lf 1335435)) (node (lf 1026919682631049378) (lf 6715398552731947221016) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575607) (lf 864790090944610356) (lf 12953575607) (lf 12953575607)) (node (lf 16040911047) (lf 1071957876786708536) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887652997285959254020) (lf 89620667432988) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8707709976289488486564) (lf 711654508132024348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12101532535098123534404) (lf 138551351017536) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 68727329169461) (lf 7305703361494888349704) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86321931657349) (lf 107214061273134) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593337380) (lf 1144000075715575836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 891797947497889800) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926889525345) (lf 8560027923010472411158) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 119307280507017) (lf 1135024762163740739) (lf 119307280507017) (lf 119307280507017)) (node (lf 864792845495992472) (lf 139648580960286) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353181) (lf 738675561106538518) (lf 16980353181) (lf 16980353181)) (node (lf 3391797) (lf 9445777892120896274470) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 2617548809) (lf 819738700165857304) (lf 2617548809) (lf 2617548809)) (node (lf 141300197744817) (lf 12080513076) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040960235) (lf 1130537660042870852) (lf 16040960235) (lf 16040960235))) (node (node (lf 1215997190170861578) (lf 864780749256523806) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 105015240155303) (lf 783712102170083356) (lf 105015240155303) (lf 105015240155303)) (node (lf 1958087) (lf 14362001484) (lf 1958087) (lf 1958087)) (node (lf 140204310421687) (lf 9445624753240890982408) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47832447000599) (lf 1144013269854871604) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759956) (lf 783713201681711134) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106505241) (lf 738675560435449868) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326211) (lf 6494001601647080685604) (lf 3326211) (lf 3326211))) (node (node (lf 1302683) (lf 1597552) (lf 1302683) (lf 1302683)) (node (lf 1548467) (lf 105564659515436) (lf 1548467) (lf 1548467)) (node (lf 8657838173) (lf 1130500274499485732) (lf 8657838173) (lf 8657838173)) (node (lf 3473729) (lf 9445705840024416354352) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764852231) (lf 107212852977692) (lf 4764852231) (lf 4764852231)) (node (lf 7046832137) (lf 10201137176) (lf 7046832137) (lf 7046832137)) (node (lf 1614019) (lf 12214599734) (lf 1614019) (lf 1614019)) (node (lf 130307833233580) (lf 1130534363923857512) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1171597) (lf 10940039198) (lf 1171597) (lf 1171597)) (node (lf 4362477615) (lf 7822239228152575868956) (lf 4362477615) (lf 4362477615)) (node (lf 64327135043605) (lf 117655261151318) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 8560181039900245147660) (lf 2072701) (lf 2072701))) (node (node (lf 118208171532435) (lf 107215269527616) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957911) (lf 100066161770526) (lf 101717107957911) (lf 101717107957911)) (node (lf 778323) (lf 792718756098211854) (lf 778323) (lf 778323)) (node (lf 3211535) (lf 7305793448880598712356) (lf 3211535) (lf 3211535))) (node (node (lf 999903581552459926) (lf 6641530511643681980440) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575925) (lf 138550008840236) (lf 4362575925) (lf 4362575925)) (node (lf 1925283) (lf 891803996086911014) (lf 1925283) (lf 1925283)) (node (lf 3375437) (lf 9076861034940148318264) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4899151881) (lf 107212585041944) (lf 4899151881) (lf 4899151881)) (node (lf 90673421238059478307651620) (lf 117657945423896) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12027664485213765386246) (lf 954868680561950784) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129856946225) (lf 6125057697579801018376) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220629) (lf 107213927055404) (lf 1220629) (lf 1220629)) (node (lf 3691405331) (lf 1144000075715379228) (lf 3691405331) (lf 3691405331)) (node (lf 8117540287063797563540) (lf 1130480481410842632) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 115457138711704186097745982) (lf 9445795893325266255886) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 5972893719) (lf 7516815395) (lf 5972893719) (lf 5972893719)) (node (lf 9076653868811560468630) (lf 1134993975838081054) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 738675560972320788) (lf 1728667) (lf 1728667)) (node (lf 3178785) (lf 8707655927592038826022) (lf 3178785) (lf 3178785))) (node (node (lf 303139) (lf 711652309108768792) (lf 303139) (lf 303139)) (node (lf 16980091061) (lf 11677564974) (lf 16980091061) (lf 16980091061)) (node (lf 16443547813) (lf 1044931880975925296) (lf 16443547813) (lf 16443547813)) (node (lf 3359067) (lf 8560262136579375169606) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p26578 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dec1dd88130f6944ee139809ea12301a485647898f721e22050c1c701410dce1048373212144e62bd8530a26f0aa405e513584120da43128232846f082411b823506ba0afa856c209215944ce40587eb908e1faa87ec4570bce43f2241c459090544c626f847188ae11c2895c367074d41de1049076a203035401344838a1a120a83bc36720ed023e0478584a15b189488048398cf242b241bc1a3225513be27785848a4b118403a85250911208e31d866f104620e441b86ba8007000c05e512f8a8229d2351c5eb09be1a8a3aec83f0eb9148e0d08522a25b0694895c03d010d44a60eb80c08f5b214c3d683ba8ec305fc3b0512781e605e426d8039021d15260c584dd0a91447688e860e88ff11fc04051258bde442223fc7510f721f6c22c847ea247075c5c55121841241da88fc5031951141e0cc80868a07140c2b585068fb31cf4351410d806e03cc26d81c702191d8602f84590a1a075c24187d90fae000c41c87610175447605e90f50fad446e2ce81cca23317c488bc6170c61445620f8375077e11223b5c83f0ed5444622f91108a47148c1b5816a86670ccc19483daa227175c2ec8026a223011c23b510f8a4605b2307c60f090144360cd83a48a17016428548178b6e1c3a3e7c841102e171a350c209046d00c601884d90a5e1a8439ec73d0f9d442e30c8ba88f931f2404051098c7e197a880c369046d42860cd90a0a1af440432d47c9a1ae1f22883c0310a5d184630d90aa8a171164308850b0905441621882938b76077a144c29305120f6a881c5db0cf544062ed86aa8a5f115c2f584d908e111e623084788a5b14b42b9852ea1ff152c266852aa1fb136c238504588be41123ecc459090605141a287d8a1f718442888482a1f3067c033808686fb188c035848886f70dec1e3837ca1ef17c431a50f590721d82879c00f0016059a1a2c8250edd0d061a283bf068141de03b9076a10f048c2ce8500976310bc8434ba98be618ba359c6b3184a0fbc5d446b387ca0f7c1f08bb082df15bc2b4842b0e1505ae0b7801702d51abe10380450439199635985cd0d5d198633285cb0cc143c64258791905a1e42877c601044943b634685fd0d59034e0698026a1d7071c59050e781ee05a2820c5cb0cf50ae615c86d320811e36873878ca1d303dc09a46cf8b621612365c6cb0baa1b3a866c3bb219a210a873c84710a9438608d90e0847308243128238896f108425b47b790ba0eec3e287b686ab0d54872c8570f5320f43d450e38c3a1c0c364447b88be17f423d859d09f640aa870c59d2055078621681e083a306f40e850df841609ac01350dd88421122240c459090120ce4128832a1b70c0c1ed50d9841218842f250d790821d323e9c7d3107e1d2a86ac2690595434e27090d190921fb641e87eca06f1b4481b4479808211e2867c6950b091a462f286db0d221612866c8530f59432e20684388dcb0f94372446f88ae11ba864c83f0fa51b9636886e48dc71b4437150c78c2a18ba862c6a70de5430e2dd84310e19411e2149046a1831b642d986c50e15156e1f786570dd1077e0df81de896f09a417682d0896312c42ad84b6a17f16242a085c2a17b165c3279036a177109438650b999d642de3898cf2a16b42d464c8c930e26325a85ad0b519de1c5c67650b58e361c8467a46f58dae1bcc37a868d0bee1792229c207007e17fc19b822288a3114c1de8450a167012c23a473789a61304294473580121cdc39a50b1a0662022857c2ed20cd42b6217870ea15708241b382368e9f1ff43a7509788c2425a854c4f90aa1429e104861b0469429623086190911428e1818376a14303dc0b6470f8db21c3a84fc45f08f520d622f8207009a009a39ec73d10694276300804d08ed426e2848548a1331a3436650978a42122204ac1c301290afe15f82bd07b51ff641287fca12b130425f82d0a1271b6411c86210c4a1c3a848c625046d423e1048238a11b03dc0b3508b8802073a844c12d0236009a093c117024e009a0e7c59d039d07862dc81bf01b60782843c6d90b6e19e438650858412189c11c508387ee113a840c7cb0eaf20e43ab507f87f2113a83ec59d0246141a837c1bd20dd1e963e68769904a1da23a4c7490f4941ee36b86f4a0f321043e450778c4e08da3f9c8530fe541d63ba880aa0e709fc4059071908e1e323fcc7f310a6210a3fbc8130ff11d0e3a187f6a0db06f4836506f87ee0742836c59f20d91c2636c8708a0db10140e8506b84223d3a428c63f0cb92116413868490571e8441e88488c7309a416646378c6e172431c48298c3a1b223a0c8450ca21d044148688904f214442988268e8b1d14415505587da4152834d0331085419e1fa8448a0cb0e748185063841608341ed506184d20a8a82fc1ad065206c2825c40b20951dd64238774a0bb413c21c479f908e1e7a82dc46308ca161282cc4cb0a2d415e3288282a0ab166432886e8a0a70c0c828c26907f60f6a827d0350f7941361fe81212055412e17c8354a09304a40d95047837e054c0ef50458bfa11e2821c85d08721f0e3a487c2a0831bfc81fc8590f3720b43cd479590a61e5281ec0f7004d40ee0df81e0a073133428050378d0a1ba44149035908e2112819c85310a140c61f98448a05f0fec14f502d90a2214c3dd47478e8e1dea0e7c1bd0246073a815c1bd039d) (q (ReplayFast.packedGroup 6 0x934130825f04b23e8c7ef8fc71ee601bc1608231046a0d741b185c92253088c1108331223f0a1c1ed5039a07203947e3503980c23b347388e6f048a09447d18f7300de4562808c02b194f014c653401580c23b3400a8f7304a203ac7e3428fa1ea44a200ac0611d9a40447ef80151f460934122828ea0230184766825b04c20a3e7e3901b051e457a00ac0611d9a39c473780151f8e097c80d85f5052f186c3184015852e0a3c11086af0b92172c1938237057e0054119827106c60f6a653c60f0fa71f4c040429786620a5a030c0e901da3f1c03080691f46091c309c6372035018603086131fbe06a40718efd194e3cec77280ed1f8e20dc0438f17007e05d40fc8f72994f01840768fc721f200fc8ad8f728c2703b47e3861304863e8a309c0ed1f8e184c12e901a90071fb42b347598bfe088a309c0ed1f8e39c47379161049e3dca030d0392036184c030806b0eb23dcc01f901101da3f1c401911f044618042ff8ff9204a457426c88370a06329a88fc0ed1f8e0184035903920361d647b9803f010e09741238fdf1f460e64890503980c21d6457c8f728c2701843ac8f730c26406c57cc5f50f8f18643194761825240e2309c7591ee6404424b87608a5f053c07e406181d2447c3ac8f73007e3b94030822307f62be2030d011200e184c80d84910c121d647b9803f01da3f1c30085ff1ff240948ae80370a5e1f1c864806122c63cea57cd11f01da4184151861320361d647b9803f1f8e2be41238fa295f30f241e780690462021c11a839906f2175c0a690de8c27401c3ac8f732022184c2458761a13a3fe2309ce6f1ce21d647b991611f4600fc2fa822301da3f1c3098efd00ca0374043876104863f7a3b0cee5223e0fec80387591ee6404419a819d1e2e072c79d852d038e143457c4613a00e39bc73887591ee645847d18613007e40440768fc705561d841218f3b1fbe458e033819d010d458601f806922b1457e2fa8220a23f401c3ac8f73007e40440768fc7043a088430085f50bfe3fe4812848b09b2457419a911ea2bb406c12e8fde8eb3038c0768fc70eb2456c79d46cf899a1b3a3acc1391dfa083c80880ed1f8e03a477282a104ea05fc0eb81f91e2e1d640d1824f1fbd1d664fb8a0b03ba16d4509853b142107e60eb808904ea00d402d81c7013e1d4c3ac875d0f0202ec16f81f888e3136c238515b84a608ec127901b1f4618447ef48038d02200a14bc2970439456630d85f522af1a8411a82230f6a08828aac6010445454e1fa844922a30f24151514f8c0208828a6c03f0439200e25f9020807300e422b80f30012449a279c5b903bd04463e68769038e0442277c7310e5210f4387448389e613ba030c06109051aee345852f0d76200c3e6464187361122145c3db05160236320808c8897107c225476f86060cea162c6250469030616283da817f030400080be829344a43b78148a297174c32d51498c8602360468270a253016c89450818846113a051c5e9011200dc13c80a3210211ba8a3c6151049451621583daa2870f040e8435f86be05b287ec5bb207543ee2f58470a18b0fdc81550bd8846076a7a5c30501f9214e4298f571e82091c7a5504589f64112852c06b2149424e2dc81dca0af187c24450558bf211da825c0f702d13b4e052802690a7214c7a782431e89214e125825d1e7d211e16188418c4208d241fc1c71da520f62dc8431207500263b480089077295450181e713d920b64f781f514ad05a60b4816d085216e481d48258bde18ba40fc627091100c624c8030903b1b4485e410d8312043240dc209212520661f790569027116487d455b8da2156a408c6d721891bae36886ea842b07fc10a41c9836e0722403c383209508b6100822c8df71b4c37d47018da61c0237ec6d30df9201636890548dcf1b4437346e98da21ba237fc6d30dfd1f1624b90fc8efb1f143be47718f8a1dc23f3c81310211ee640987e68e7f1ee439f47518f721d4239dc8070e751d6e403875a8fcb20b43f247dd905a1f723d0c83d0f411ebe42387ae8e73211c39c40f5908e03d23f0c8470fc118f6429863c8f63214c3d847a790a61e9a401c82510751e0641287808eab21043aa4733907e1cca31ec81f0c79171e40e85c69003206c2e347ff9032171a2b3c8030acd1ece40285668f631ffc2b347af9002159a1ddc7b107751d963d983ba8e731ebc1dd40f58eca03d2004c73900111cce39980088e771cec004473f8e7e002288dc1bd2235183e02f860e86fb11841be450b8926142a877c20721dd42ce22f90b2a15f108485750bb8db242ea84bc075212d03f60e080fc8d2f1b6c34b4271841609c2385c6d90e151c3636c870c846b082411a4233841208ca0e5c1bd039507360de81cc83a706f40e94225840e0892111c2070445087e103821e8443081c1104231841208c223ac45f08e91bce36b86f28de31b5c378448988c21222186c20d06190876103821c83bb06fc0ee41e3837e078a0edc1bf03b51bde36b86f688ef117c23b447388be11ca1b9c07306e520e62db88388a4b188c292461180e61842860c42b2181430e36c90c2a10b01dc842509d88be42728a0c3cf07920dda89fc0270bae08d289ec14b004d0a9e2ce813485430a841e082a68edf1dbc4128762a223022405e50fd807243f2829c5f922211ed621390528ef7) (ReplayFast.packedGroup 6 0xb5c1788447103a1a245fd866704ca1c3c13f86c10d8a090412b82331f1547be212844f21760b5c333881ca3db32bc659871f0b5232d4394841d23c2447c5fd44a7894e02528f5c42105e211228f4c1210395479e2fd8220a38b166432887130d061ba28b7c42123891df61f690450d3e1df442791c086bb17dc1ae865ea20745bc5b945d58baa440a8f2c5970dd1478e11783a4a3c30b748b951dfa1ca1c028eec2f90f6d476e3d6878b04fd47662db90baa3af01cc11851b787ce0be41c28211063a46dc14251d59eaa3f248c3c5fb043d1d9620a81b907761d943d4879b230d0ace11482b2a3a712cc2b085c2a3a30b9c108827f07720c7a8e7c0ff03951a0e132884310961e543c88745056a09fc1208682a39b087c8e5c5ff0bf61bda8e4c0972385471e14291b7064911f6333847d099147161789064a387099416e8282a383195c8dfc5970dd546f6202907aa377165c2ad51b9880a073a8dbc7a10f1d46c6838879f236146d607f84e2a36719947f251b185060ee419051af8cce1bfa8d6c7ed09c9031625380c4a3571cec40051a988221bf2320c41f0c81469e1f5869f0dcd0c8e1918b728a2f1fdc28b51a58cda20728d1c401015e072c089811f204215b4041802721be46140708094a33302b48cc51a184d20bbc0688679085e0b428cfc38f233b0bac21c519b8cda1bfa8ccc0a7004d03160628094a32f03fc19251958872413c3745193a07212b2415c3eb10561b9a8c8c5fd08ed463e310823286470c8c8c4518d899e03f28c5c23f1ef9462665781ef18d90c8e1fa916f05e60c8c2128449089e41941cd87110e4e314c657918922f646160579184a313098c614841505f232cc0dc86d10b1a0fac3d688430dce1a7c8bd81cf1951461e1a881d7056546160e582a3053a047c8c0c5fb04450c8e1918cb4a2ff10941fa8727089e0a56836859f052a41ea191c3f506460bcc37c845123021ca2191d16f230a45fc179839d07360fd422783c9064544761fa82ed223946161fa9180a30713342945181a2f6167c810432399660c8c38a8cae86470c8c8bd517f8df21ca28bec0af20d945ee65781e915f90c8e0e78caf18a630a4654858d015e0be41f5869f03960a7437380ff041e21243d0832286a708a41a95179815e072a8bbc129067d45d61a881d7057545ce33688448f571e6c3d5516fa2de297a8b8c84d0fce170a8b7c1ed195d45b619c8664908b211437f516b8e2619444029169a1e209fa8b3c2f904521d948b0c79b0569456e1fc911e905720ac1905159879e0a7a898c12f205544a63f684e0a23f0bc488ec421089d43ee21082d089db13b42c250ab8d6e1bf283cc2f90f5941161f38591013a40f608581c88fef1fdc42d50398f722132818c5ff043d409677981d71e5d408605781d0a03717e4808c29d200f09b432d4ff98bee1ab42ed865a9fbf107c1cb90309f8f012410e4fa3966e02745524f738bea087a79dc21f043a172400582349e2f107c1cd844c9dfb00fc1104ee580da40f2766c0f9061939c61b183da8c27137c87d435d8bb61ac2016c02d093211c2030c0450441005600a901b06ba3e8c030824d1d9900560308ecd06ba3e8c00a823f1ee50a36024828c86bb0d7430947d58b6a40ea00ac7d5002939be00582228d1f1a3c18647d58bea431a1aec0611d9a0d7412f8fc68e9b01cc85546018fea144a164c04708e9030616480c08a37180428d4643883e4192307c30d0b9a088a1b1c64304e10d7600a82c30c4208cc1b185cb0cf616dc215870b0c2600541618621046a002c11980611d9a39c4737826104b23f7c7b9835d088e45a488f82f486c700541618621046a002c11980611d9a39c4737860f2036098412c8fdf1ee60d8c1ae91288c1f431c00a451b809a427a28cc4b90a3614642c2436580964112146c5f5050f0cd4111423786060de20c0c0f703bd04c603b8236802b408400a86130052002c0308ecd049a098412f82591f463f7c7e38f73009a01240228ff91e2e3b9424d8131200e01640c08f3b06ce08c415482c11dfa022488e418180c23b340bb901101ca3bf2098c5e700c23b3424d82591ee6097c7e382611fbe09347d18e711cde458483b86271dfa3cec11b805302ee0a341988081043e1d342ff90792262409200ad02100c23b347388e6f002a3b9409881811ee618dc80d824d04c2097c24a8fa31fbe3f1c8b590068303018476682590c2504c60308ecd207204c480d81811ee608fc12a8fa31fbe18440bd8f3a830301847668e711cde17d4111822107f6060479d860f1f4609241228fdf1f8e0a1c1b2460f80e645621b2c1811e7605cc7388e6f064e0f6c21d8365074d06060308ecd030205dc7ef83351e2d04c60308ecd207205cc0158e711cde0934130825f04b23e8c7ef8fc71ee6456c00b807700e601bc8038f3b1dfa05dc044860f1e2e1f5419a8755043a04c413981c5013d456e8b482370b92088c1108327050e0afc1ed8363046140e60308ecd005639c4737915b200e40e477e805301021d2c3ae916720360934130825f04b23e8c7ef8fc71ee645ae03b8627046e45a614683310439459e0308ecd0112014c57c8f73047e3e8c03b9137214d45962fa8632a073458481c901aa2c301c40308ecd049a097c7d18fc7058245763138234a2b701847668e711cde404477e90392036))) (q (q (ReplayFast.packedGroup 6 0x11846fb81ff891a2ea2080c8d103ce255a051c1c10386444a018c5eb0061027e2e98662800323b404f80011be601340208dbd1a26096411f8dff1ba602862f982968003027c6a18e0311da0f0c1ea82a30bd212ac051827b1b7a01246c1803f1a26119c01481bd0ae215fc050810108de1f2c3e887570ea2087c2ff8e070a0a137c6158b01020a0002080c49b1ee637fa050c03f1a26086c050849b091e37fc3e38df6814301246c1803f1a2600a423787cb0fa21d5c3a881010003020400080a0820301246c1803f030a344a051c09f1a86380c25583c307aa0a8c5e5409f91da0f0c1ea82a3014635443088e33155a34b401f922d0c3623ec728803f1b9a17b40ff803d1b2a115c01481bd0112017c0e3809f010a1d4c3ad89db0e661e0c08082148c3712fc05188ed155a34b401f861b1b9907e60ba81f88c370f541e5823b04a637ac72c861b1b2e08d25d4c1bf06452ab60518aad04be3962556c2511b9a17d412282971bd5184602680411b9a094469644f589ea11ca051c3c307aa0a8c4768aad0146184426280ee8c232ea413c81bd008200f45d58d531b12071c04289db0476093c12981751bb6383c71786111b492eae13c8e36975333f4020803f007a48b469f82531a9a37b469e8d3f1a8a0f0c2b883d10afe35541a185051755028e0518aad04be353430a8d4d04a2459469f40a3955a23b45d48e6d0146097c2628d708147097c0518e2f009a429e1288dc88147123c0514e6d897e097c7264ba984a22ea271bc4ab179537b62f890c697532ab430a916504f20f0c1ea82a3179618542558ba91b85028e25580a2955b0f541e58aad1b2f03441684bab89be0c6c5d54d539aa601340208d0c9aa7346c01f8dc297930d9c8794aad955a2f246a98d969b9f370c2478dc49b2f343491a825f046a186c6e44d5397922ab491a825104a608d430d8d2897932ab45e48d3f04a608ec6a690a71a812f2647683c307aa0a8c5568d53245a010433f8bc922be370a5e4c04104a608ec5e484ab1c5e429c6ed4bc98cfe2f226a9cdcf04a608ec6f64aad91da0f0c1ea82a3038206f40e18835009239b471b8d531b2e12ac13c81c7155937b66f690a71cb939b60e181c1106a23b401f83c307aa0a8c7368cfd048a350411a861b04be3532736c67f04f239b48afc4ab179139b668d82451bb608d430d825f1c5d23be28f837891db0f0c1ea82a3247223bc1e183d5054607041e581c322be48b447682cd0412244401348eda45a07040e188ed245e48cc73682ad1bd644fe104913ea46748dc25581c1038648f401385d1121211dc919523d88be2434919c67f1c6d48be47681c1038635446a9867f055a3504104890d004d48b6917922d1aa148be13a82791b99457e1e183d50546380c9178d4291df0f0c1ea82a311de380c6a1915f245f36f413d81c1038648dc2558df308be48cc013515f87860f54151923891df0f0c1ea82a3079623bc91784c50596457a91dc5d90ba218ba8afc8ef0382070c8af827911da0b844868909004d48e60e081c32471457e6a0823b048e34fc8af8d4ca473088410385cf004d48de0e081c311fa23fc0135235a46a08ec1288d0ea46b36dc1228d0ca46348c412982471b6d48c66e4823b1bcd48be1e183d5054623bc0e081c3245e48c401352338ba211da918cdeb040e48c2917c3c307aa0a8c4778deb245e48c611d8dcca45f173c11048fb81c635d2477c1c10386082401385cf11de354447d82211b9923ee2e7862104ea23ec3198e5891f71184728845f1c66123447d48ef91de09dc47f9231245e094c6a6522f8ae209dc47f8621078648ba918c27708be18841e185710956094c717922f921a193c48a90f70ded23be2e7845f11de09e447f84ab0442370a477c2211a7d23b60e081c311de23b4013522d84ee34fa408c59b07fe2042915c337043d024e2ce8093011616141e281d0a45341b40219204a44f057c0b18026a44b09bc1684165885216d40b281dea44716942d38c90a44310a40a981daa43f16d40aa81dca43b16d40aa81de850b10a40b081da85030a141d68280a417152c90551398b6244e4264521b83de219a90cc5930d3e1bac86884e4a313101437944e5899614e42724323864646245b951bd8b3e46f2902c59f2409485e0908340a41f0f8416d920ea40f167c90352158b62121426442d38cf20b3e16983c9059d484e091911aa3d30ff48f4455b8b1645c42ad521185b2483e1328282a3db1b148f6520d8cca3f32905c12309fd482642b86fca40f0484902c405205546de04b91b686470c8c65852038c4a08ca900c4d301f947fe17b83daa3fb1e543c551fb87f241ea8fcc3f3073a11328fbc06f046147d616e82650ca6027414151f384ca08a415a51f18a4a207c1bb4ef79e6e075c77b51ada35a21228f7c66d22f547b60ad8378a2f710742d786fe863f1e8418f5103884a1c9c226506b8b6642ea659c2e720d50c8e8818b7306462f0c657917b0b520fdc0e78ca9194a194c659859f20da40ac04b80ff024230a48f68cb5083a47bc38c91e117f547be178864118a60b9c8db51ed884a1c9c78b844f18a60b5c8db4cb3995e32945e186530b1216a4659866107de1c7c3748849109621343d087910e8a1f9c2e18535195647b421285b323de47c42249065070230a434f91d0a3e316cc21283ef0ca6) (ReplayFast.packedGroup 6 0x9246f348d59b9e3432409c25704c2343213acd2904aa3722050c065175501ee0768e090106382403580650b0615e42649147079601ec1e184491c1206fc0de8323008201ac03480651026028446a827503ae05f450189d903ea27f246ace1b1c26123470748a38bf60a6c11048999132079c0f788a2913322640f4895a9027019c70447d39186222c0fa88d484eb3684121823d1b4609ec6cf417982f2095c1258db682f337041208dd880f715e42bf81bf00f606a40ce8af902f2082485688ed0a561f4c40f82748fa717bc14b417980f606740d485790afe2cb40bc85ef0fa642920bccaf9165a118440980ed02f134b64d388a903d2237a5d5c0dd01c2028a596c63700f606a40df8323008207fa57cc08300f7160c2bc807b01da2cb4032806900d6019c6d08da3048e2be2596c0ed1c112be66d69147099109ee01f8a7080f701ec005803b01da028a0bcd23104f637fa050cbab1abd01ee02080e901da028c034806b014217ec111833500f5028631b81bf24620c8c6ff8dd315f21234596407b81d203b4051806b00d2038c02083810ae215fc2fd8453044614142aa83cb07aa0b2c0518051027206f42bc857f0a520284100807b1b1e37ec6b78d4b0556071c0ba89dc80f70c3c03d8d6b1c42362c6a38089007101ee0df807b1b12122c191407b8a1a06f40bc807b1a3627aa596ce4d0482371257ccdc3048238ba538c29123cd02862bf857109fe15e409c85291bc6377c6ed8d8100f7143426d817914e100060008ba900f635d40388065014101ee5d4800100f636c40338075014334b472884951b9901ee05a80a11bd62be4719800100160f541e183cb037e01ec69680e901da380c16582a30556453c0eb922d165901ee0508139000202d403d807915f238cc8858dec81432ea457c8e33000201dc0348e511a5a12540508e5895f306fc19180010016006c6f98d2d0936123c72c8e511c0e37ac57c8e369be700040358e51091a373631b8e58800337cc00086371cb207040e181bf01da34b4191849b1c6620d412c8dcc9be718dc72c83d503820f0c0de81c3037e03a40758d2d0646126c7198835008e37ca736c48f090139260de81c3016538de11f8dcc9c1303a40514e078382070c1048077004d37ce14f80b2902707040e188129bdb37ac1268e589b2f07a45b04d958b320fc43744d5d9bfe12546fb4d51893612747144beb9bce0ac472e4bc980ee45723dfc7910f7d2eae6b882471ab92ab65568dd304be379a556c245049a37fa490c2ad17d51846051861101963402087d0550eb50026004810e91231d6c6944611816a03ba2f6c89103d222ea051c0010c2201040514275864607fe13a81ff091a125c72442759c4238bc2488e2883ff2f2472640418bf2010423b40a3975607fc4908611014600fc13a8bab03fe2ea491885ed1559028e13a81ff0386070401385cf08c22eac05186109a37351470781c7066a3622051c24704ba028c0df808706462ab41118d51091a376c68d8e0e9aa3377c68d8e12955b094c556848d1b89346e1cc86a084eb184468d88ed04e9346e5d581ff1243081c104923084eb2eac6a6861103fe00041ea81c1078606f40e18921098a35c468d8d95053a37246a882751b22223401e80269b2b0f540e081bd0796070c2fd803f0446028c01388a705c20bac448889905963f7c3504d51a4623724310824f03f2386c3a68dac9a3707040e181c71b2200f401384611c9a00f47178087037e06941918bc98916394a490cbab0c2207fc000892101c60f541e582d10c22160c2bc80e322ba1322490ce5d1c5e0f540e083cb0ae215fc0e18de7059a0ab491882430bf600fc1118e1b004e114c19a8e610a0a364426f89209757184400085830af217bc31986150c32038c2644aad9c5e094c6e148fb820e4862476c1c10386117c020802690ff21fc45181e511a9204e103803f004d1f4e88b852a8c2318443c1c4c101dd184630886370f0639323e5c25b1c351e0e30886371a5206fc3c18e2f0f8f123c191478383fe07040e18835214d184e30991071b1d1d4e24784bf1c99184600083d503820f0c0e18ba90ea6184441a829d0c35184625f875b09361254308475b9a3e123468d475383fe097c3a981ff0eaf094c6864753975207fc1ea81c10796070c41a87531a36123468f84c105a2091c8ae8d0e8ea7097c0ff461b8bf24422308c4bf1c4117ce31f90d883ff18dc6ff85f31be207fc1308d1283ff18dc6ff81ff00022ea424b86110c3517ce31b8dff000207fc3a981ff0a6618dc6ff85790afe17cc6e987570eb614ac5d48491103e37da3adc533038215e42bf81bf0a4f0d9c0b890770a4d1d5e0df90911a2612741914753837e0c8c30dc49720aa37ca308c0411be517ce120824d1b7a00fc689421584b236f20ffc6371bfe37ec10a85f31bee1844689804103fe37ca308c02904b2098424a824d00b236f46f88dd3009242b46c18e090c2205cc0d08da30fa6204a308c059005206fc5e48da3102605dc3e945f38c6e37fc2f986111a2517ce10a86371bfe00fc6de82410be5184612685f39ba617b6313823507aa0f2c84a45d38ba6197a2f4c05900ae01546fb8dd320ee368a237c26104b237c41438dbc842b18dc6ff800120aa37cc0e181c108de0854013446f8c6e37fc103820904f736f41208dd2842b)) (q (ReplayFast.packedGroup 6 0xb048d141958e360652049c1bd012504c631381308b07106c8cd4579884608120dac5a50369158e21591ec8a930fac47d452b899a482a03ec07d0eb50a56201829486bf03ec1af41bb8daa18f207ac1bb01e90d662d78358869b105c1a645278b26469a287c3f92205142e1f791c089eb100481044d98b3a44c2197c3f7039d036e2dc80da829317ec0a440f9865e03e2240c04d229d11fe2cf918888e301dc40f446f809a43ba1e8c42324390f2e84e905305390ec681581d1011642221acc41d0df90d5e1ff81290d4e0cfa1a6c5ab2155036e21680db03c50b0605791e884eb1cc45d84215a0661bfc37d8563069a1eb2004c08900660022102c2f3089d080e2dc81d9819e40ea0dac53520b10656208866d05c621120c6c5bb08621c2a0c5c15308520dd20c1c3fb22b20cf20a4c045053608920a0c35907660d5a088c3b1075e1eca07cc0f90d1d043e2fb90d681031bb4394407d892a126c710407b83ae2cf202cc1e718e5014e49188b903d2223a01cc1f503de2762017c1e913c500b62ed865e80571b1429840038002000c31b802d155a00bc01480a300ee18dc016802f0052028c556806f005500be01782151bfd00be12f90a6805700b42c1857900561322016c63700f618446898d2900521d5a015c63f0c6e0f442bf8aad0c4200b43a6802f04be09447268d711b5a372422c80590bf600a40518d4d0036002c015808921b2088c19a83371b221a5c0799135055202f43af90f50e6a1f5c2e28e6d213a38ba017c637005a35746d18df71bfe17a412c86091b7a12042fd80290fb6028c6a18751001600ac040846f02ee360a016c02d04c2097c6f8402d8f9637fa014c0451145000e31b800100fa01ec0e081bf031a000c10785fb14e20a4402480452456002c014804d043e0c3c017802d1aa634a46928d051a66179c24b847109b61f343b487fd1066449c3518d090d1634dc1b5816702e205cc84d402d8072014c6c88d4d1cc238bc0c584db0bd604440164053849a35446a08d811bde376c883818b09e900e6729824d1bc500be00080030bf60a4410f830f031a48ac03e8a71009a012428180290016011410782d700f615e41e5857f04ea039485688470e1e14ac0178053007235c46b78d591af235946a8810f220d014e6d68da51afa36ac6da8db30bce00b426d868b0fb100e602980391ca638a46c78e571aa205dc3e48612807300e42878e651c82366c2f3802d021f1e948934039836a06f40df803904060814481889d119626841f681d90da6476a01cc10f1b3600e46ab410f80a6140c0df810f1b2236646c48d3d1aa2181c88384d90d76115c04487d11702050439f410f807235346aa8d451aa2441c34581488073060c0298089007238bc71e8d510a921d3c040402f8af215fc29580291aa634946828cfd1a12340469b8457224e136c079808900b6143c3b3898d0e65000e0c6807d00f60c6c00180e51a0200bc69282751a1242b469b850f0af215fc29581bf224500be03d831b000634a40df800b00ee043c191400380fa063403d831b04ea256c0ca8e53000601dc726850d09263724017818300aa11fa001c07d031a01ec18d827512b606546e4802f1ca6060c02a85790afe42b4732852b00061d2c0408493103e3932001c50f03060154864875d0ed6142c7268bc922420aa416083471a1a000c0a34275838215e42bf81bf00e60dcc293419580fa09646e3849d1751063603d818d032a09d46af41959a2e204c694418d80f61d4c03e820f0bf629c41488049008a002c014804d043e211c18780e5032a354c68b8d0519fa34a4692818d0f8a13d626d8110832b01ec3a984f50e7a014c41a8e531c3635347178499032a02240408ca70e9639343ae9137179120d60298d5104c236147078e1703161f243e2475391da34a4687824b1a2d1cf670f82611cb913d66b882611ac50c6e6a58bab1a5101f668f831b01ca03ac27a85fb14e20a44024863700f9052639e86a280fb087c0e181c1106a06f40df832300fe01f412682610c5a126c24a8ddb1c1e346c7109121073227ba03ec1bf064601fc03e81c3038220d41ea81bd079615c42bf8e2f1a9a36446b88753091e071c7268b2d1c3648ac0a485051cc22fac16a84df158113d668f831b01ca03ac03d85830af206fc31b82751a96357c423832300fa01fc46a84f50096280c0a484c8940706fc19181bd04b218b469f90eb1afd13d60df832309ea096424d8dc289eb06fc191807f00fa352c7178149091e13d246acd4b041201ec0e081c3004e415423088d509ea09645014d1f8636002c53890550c6e06fc6a58077064613d424784951c5d34366b882591ab5256e6d682591b3d13d672682591b890c6e03d86371a5203ac67e81bd037e0c8c316831b09ea29c4024895a89eb06fc191862d01ca34040758cfd037a343440982411a2e343c83b8bc91a120bbc0eb8fa316f50c6e1e181bd07a2347c3ad810f091a17e427a804b009a354c6998d0506860c6c0e38ad291db23b46a34d5f9c3609646e0427584c209d26a5cd4b1bce08fc6e44d4b849a09646db4d479c3609346ec4bab9a1e09046864b2d87960f441c082610492379c313912100ee425c4778488829341dc5e48627224201dc6d682a9058212241a38d710a12075c0a44af99c9a280e2478e2e92b743ac68248ed84c2) (ReplayFast.packedGroup 6 0x72a07dc37101f50a260c683f71ac610c42dd81df06d620f486181bd0db203ec1ed8091051244340e550d78eb2088c2fd86f0a1930e1462f50b98b6e12fc85d50ad861a0f6a855c21117ad03ee07d86938d260c3233bc4170d6e19dc8728352a07b0fa42cac595207901ce118875700e606aa853c1b703722a8a7e5cbd704223f2a852c0ff236d3f2e1f391c69aeb3f2c1148d74a137072c34f80ff1055410e821834ca10f0f941c18527209f413c8654d0d8b723432840d03f056d04260a1810885771c4c15d88511fc11f462da87d0a0f30e3c64a5059849a3e1a14ac2951cad415620b8676a0a308445ea503983c22cd2810d031230e1bc27f3c09720d936ae34c8daa9fc719b47d1c26522cd3b660f08b929c2f385c61c432187be0c82740c1e1172939fe24280789cdb0f943744e658b3a1b3a6bcc0d31af2009a730c4d301fa0f4c2c246918c461a4272cc26507ce1ce272bc3f721011bae1f586ea9b870eac17c8c61237e3152662d205245204d218ad0710e720c5413f485190a218fc71047c58f8a33145ec865319d91f166e1864f0f89370e6e18bd49ca7100c1ed4e51898a20f2726d0ff19ad38f621585b71c7a19c43874e41882641e271ec5b70bca1aec33a870e8d2b1a54269830c9c6f03fc18e435b882e477c1ad4e338d3e164c083882a9c5f42e467846778b5619da714c3eb0c7938261dc82f71c1138862e4867a9c3f04fc08447cb8f961eb270dc40b0822318a1ddc6c510710c7e18f83ba9c2f32541c88a849c27191c8fd4beb88562faa30cc6190bc9383e3d083ba9b2336445f48417181d0b1e1328be881230b1c0484e0986ee089c15a435582a64452084c4170d6e0d541a641038206042439f4e07853a0ed62fd83b49c0708bc16542bd857a45021dac03f04450aee389866d1fc50ade15d83b5056d37fe61c8393150937ee901918f0e1d37de76c86af1eb937ce12c8fdc9be301348aa4def9bde30541c78c4a9bdf0e141c48c1e9bdb0a8c14f8deb808a1d626f1c04500860cea6efc3ff06c611326edcc5f1bb333cc35b8ce09ba70f841414dcf8d963f9a6e6c3ff0d4e166c37b406187fa01826e4cdb5007e0cea030c12100c247a2684cd0915091f5e3eb8c949b8f12c481c91ba9b8b092c74c4dc38cae33026e0c62d0d1109be13784a69b7b082c10482cc9b5b03646d64db78b661c3a6dac33b1b460882380c5fb0cb919de35b87008ce719cc33b85e49b6740cc8bd46258c4a0b3a0b0c16102ba009a6d8cd6f00e60b2a6d6c2cf244a08bc0134d6f9ade0b426bfc73519290d8e6bf847e812302441b14d6b8b3e06f48de8d6b0c7e430a6d5c6470de136962698584975316e482d8ba880c3368c030833a9b470cec2ff833e9b4301d40b64d9fa1e21baa351c3030d45366e19e83db041e098c13f421588361e5410a427d84ca09f26cccd8319293646209841b18c5363e2dc90468c4b18943644d8b84ae3df26c4c41908362e5a6c2ce911cfe095c74a4d83967a33ca6c0c5bb20b535fe19c92049afb167c90283390ded35e60a890929acb35947a7918b1d4135966b2824d04b23cfa6bad18f1f0d35be33b86a105950cb61e7832d053d35ae36b818d218616ec30e898c8e971b5c1fd874b053e15c419b86f69acb3a041208e8e80770fec10b803a9ac7108c2264d3d9a7a317a6afc66d19e5357658c866d1589356e12d825f048a3e226acc72908a1355e33c82d49aab19e441c86250f49354e74c8ea5048e3b2a6a8c30306e935360ef806d2075352e1fd812b0162072a6a3c8431a8b40cc1a64d438ad215b42644ca7994e3a626a0c22918b934fe42a834c9a7b0e345424d378606062e0a98d3703152ab62dc81df155a40ea69bc3790c4a08d403781da9a67193c6394d2980ce05b201dc03b0539060e10c81829a4b463c90187089a3f0b4416586211a3701a43504d1797fa08a462a4d138b56160a687c53920b1343609c81de9a1332bc2a28cd68d7f167435f4d05a26a463c842823123ee3406039913899fb480c842823100e614b2653ce8d04823b2a39ac73519e11f362dd84310f99256e4ad8c6097d71b143874bab87c60f845594ba981a640ea59ec71b19d52cb609483408c270fec309833a955b052c0694a038c8e0a0a4d2c6150bc926863df920e931b416c37a495b845230324a3c4690961240e1c4894691f7055406d48ed8dba09b41ed4215842a0ad246ac1512279232e32888b984ca09fa06bc14b2319034e06b80d2914716dc386489d8a9613348434847a06a1ba240bc667102d036606c9100906b070418290509067085c0928340903f1c448dd481b8712317a409c07304691ff62dd90468fb714e466b47d9823204ac01347d798be0e2c54247d1a44e077a3e6c81b00de43f23e5c26307b51a5e08a8026860f0c1c34b47c9934626942f247c58ca22f1a361c5970b322c1235dc6c30d751e9616687a505a11ece207840b16b91dae206876a8f4b01bc350476b88162fa23b4c5cd0b921b323afc61306851d2e1fd874a8eb7011c84f475780d208c23a8c71117611d3e10b82a08e970a7c39ec32707b51cd63908cea8dab16ec218870e8d7f04bc0e946bb8d7e17921d8c59d07611a8e21483da8d1f1e4490744d987fa136231ec64f23c9184e1e782a48c231ee43c9460987fa40aa303c41b23c117a61f8916a8b8b)))) (q (q (ReplayFast.packedGroup 6 0x13a39ec3e307c20f9455b433186621cf26e1c6d9060645126d5c1ad066a06c26c2cdab1bfe370c12082591b0937fe6d58261049636126e1ce83049a3d026d5cdab1b8608f412a8d849b873e2411f8ea89b573d5c7a282491d0d36466c88dab048209647494dab9d0a09347a14d919ed23b0411f8f988ebf0fec023804b0ebd36263758a7f0a6a29d26bacd751ef23df41308e8e9aeb35d4750824b1d3535d612682491f511e363c68c8c9aa30c146a84d5d8a86151c6544d51822a03f2036c06d00de3542682d09d066e140a63cc58d0b1631e265ecb6b03da296262cca050a862e12556cb8b0a6a2e12438c1ed10e12636641854118d921462d4855a8f43231c45b91bb11cd0d4e20983528f3b16342c5858919791e3e2d28b8a8f1b14d464147798af613223bbca7f0a76297a375c53d0a86334a346c5a50ab519c62d285128bab055455685958bc2175c36643618b3a13d218bc0cf243d0c4e00b800b026d0a9e2f085cf0d6108168e1878d0b0502362148202803b033c41e400d987202345d885b7217619c433a84250e161b64675800d1a4a00740de83f72106418c22682f321ca19841d2832f0d1a3e8200ec08d084a08140468bb118160a9c1fc8ceb05c20072153c08d1762302c0468425176216dc85d86710cea113c16b800d0e16199c0ec90c9214e349436c801d1c264084831898d0b360c4c20c8bd704220f9c13282a707ce2b8c62a8c59208a042c3bb4313a14e2a8c59a8b5d058f0fa4108826508260a9e1148db922cd007604685b72176199c00681d9214e2e4c20c8cf117ae0fac3688778801b02345d885b7217619c4212870b0db20b1c0de83f721063c5c22682f306c200741ed914904e2072c0e8800d054d0b1e0468425040a02345d881d9214e33ac16383dd07f22e4c8768ead05ae2f5c6058b1b215633c4132841911961b4432885990f261e448ed874710961bac18b81c9013a330a163c1d91e2e43b2102c3f504090aee16c8594811b30e467982bb07ee1e742ea808d05760fdc0ec911f06de3644163845107020c4c0dc85af0f420b843c747a197460b9c3d04313966a0b9c42842c787ee0dbc88f86d305ae21440dc85af0f4219b43c78385058e2ed462a821107ce194c13f91db0f161e4418987951096370c15a91bd20da092412580e71d164494743478f8f1e20a45eb47a197d22e8c5fe82110ca61e8490290a520d91e865d18bfd0ca6303433087131ee91e3e1638bb518aa08441f3865304fe1e2c3c790330f42160c3898c6108fe481434c919690a32cd45a08b5d16f208441f385cb04ca194c7844829882e0b9c1f386d31fc5175615d841f0baa17a617990828bab107c04682bb07ee076478b9083223e0dbc16b8dff0baa11fc8de920520da1a6432380ff012e3f2a2eace2f0baa084459a8bc717462f642d790ee811b1b4c15d83f703b22e4488f81b9083a30240468c5d05f217a43cec0af05e6072c84183c9053a1dce1518049230117a68288bd507ce0b6413291db0c8e46f43e2408d87ee447c60481bd083e113c16b82f320a22f541b783e704ca175436b91bd20da191c04691ff23b5175671787c50cc23dd215dc2bb1871172e173866d23e5165613282b4857733cc58d8ceb0bd20aec0ec85cb07ea43f4228911d089e0f244288c0b18be0be46c8838107d219b417082290cee33845c985b11a0a3e046c485d50ee61e744148595041e435c18e80ad038e3b522cac3e9053e0a7432c8097218e35942ca819d1c9921467178c5f18160b843368d748b9733ac2f482bb03b2429c2e58bd707f2447c17388511815172e71785cb17ad17a667981d905760b5c17982f11b22429c36985e915c62acc5628d5d07ce3e8a2f4c2f11816076415d82d705e60bc42f490a710a22f5a6c4c7950f4e45d26a0c1d706a1214633683e90da636443bcc26522ce317a3bbc7790eee1e443d0827f1b560c922f4ccef16322e446a08bd51812317436983e904ca0e1417c876485770aec61c43198cda0fb48e242bb83b2429c15d838110a23c5c22883dd07f20fd416b82f119d62c6c2f48bdb19ea303c10882650b3219446c488cb06321e44189884b0dd517a65eb8cf1215617a46054f09a3fa09fa428cdff05770aec4288ead87361142709c5711c26000a428cead07f22142756cceb0576076442883f5163638bc6fb85cb8422172a6fbcb3503ca284a2e5c2e70b95214615d841f089d172e3e291d4857733cc17982f121fe0e6c78b83f919d6172c58d82bb1eba37dc7e381c71e110aee1088ba317b21f1415d45cb8e2630345ec866d0422214410f8f73043a17242e5800b010a08d433d8ead1f1a09347ed48519eb621443e28f58a1ff2c6c87eca8503b207945c945e984ca17a2820d0c70c2a410218cc3e90da2166432887ad23b6210c18c86ea85130a2472b50ef87d641a62c190690c7943b65c98a8503ca2c6a0ecc5b908460762875d0690dd1396617c8e5886f7055c117837aa15742ac61c436f8d5e3f1c0e542bf86de0afa7d0cc391816317c6788cc319ae08a4327869f1f4143960de859f13191a36872868ca13317fc356468d8d1a1ab42e49098a1cb1994876852b8b3a14aa738c59d03a103ee07d83da9a67324c6998c96858f0b1c5da401d803a0c247384d419a8230226b5c431037a1b6420290631ad543660588371823e) (q (ReplayFast.packedGroup 6 0xfc035808708c20f5c2c083cd07a615f410380e9097e038c16880951792009c05e8dff0a5e03f41be819d213a0b3205ec3d7078a087411185fb054501ee87c912d01f9001e003807a80af015c003800500f742747184057800a1274316825f0c560984126909d1c5a37d47088ddd0e02188c88e8bc9224211c471a8e431c7e0aa416183470a121a2c4118e3880531b1c002c4610dba1b6c10380290bca121c10386db0dba118401485e50c3e180c2bb856f0b020f643488f5b000a125c24d85e708ae015c6888d391a62130468182b100f6091c68a407b84022f9c3808d2f0c7619bc41087cf0d1634d4125911d1a31015e10384611eb60f5c1e9857d007e088402b90f9225a03f401391990189015e0768dfd048e379202ad12d03520cfa014c005092e126c2ff85fb0bce115c260802900a201d403b806b1a1634446938d2f1a6a340c30584bf1a6218ec15880550c4634e202ac2010d160d3c2e38789045900a62e484c10bfe17ec2f3845708ce0f142b7857d091212fc014803f0092011410d8d271a5e34d46818d311a0e14140e98cff212e147c302863b09be12ac0448d0b1a722c04615897900b61a2c08185c68053172424484bf098217fc2fd85e70aee0f3410380291a4e34bc69a8d31212e147c33e86051a16078c69c868b1a06016c31d846107ae0f3402a80eb212a345415781d716850156681845707ae160467f8095006e12ac044802712fe03c48d5402988c20f5c2c083c5040e03a404380ed012a0a8c013852f0439001600383d7078a0f340028d2b005217ec72d84bf01c603a40768e5f1ae6353c7009095054609e433f82af174900a600380051a5601ac01f8461040e3d6c1118de904020c3c043817308ae0f5c2c083d30afa038c0748d731a9e025402e80271bfe03c407e8d93001243e426d8e54800f081c2fa8618800b126422b8e550c4e447473185eb005200146d786231cce44846f4834f07ae15dc1e684bf0982397c16a8d7303c60ac403d40058c460f341e9834706fe11c426084bf0a12397c1038f5b0bf6396c31d86231cce18346b98bc9055236bc88e8e630d16001414787fe800b35cc5e482a91b5e01541e98005000e02f43b18345028e05cc0bb8d93066a4422014c6231cce4474731868b0bd6115c03a90970a4241dc82b8603098237a472f8d730402015c15888ef068e08b43c287870f9e43d431d8e5b005244446a748ef834215dc1e6903b02d5189e70e88ef212e189c89148ef9c3a0f341e988ef224709246f448efa24223bc2384f5b8dba1b6c2308f5a8c471b6c36c86228d8f427468e46238c46147c363511d8db61b5c19b90988c331b7436d84610c311c0636e86d70e012f9e36e86d70cfa34bc380c2910e01144624a849b1c490ab61a78511055a2f9a41dc02f1076248649081eb03ca2bba490cb6703e22a8a166c3d7079a0b341e983771c8637747088df51c720d243408920a22f01041514e4b9c9612342488e2c9c97392c24b8e24a22b393c718848f1a55444e38e91a8a21b0fdc0e5510b88e212e43675109a2422f247e38427096e0ea41bc4deb866e37aa283c067007a141a481c90312ad441e07980089ce309547674cb987ee39c25e7cbcf0cae32e2378c3f90de11f4621187d09c3f0be470f5103873a4194880c45121ff109439450fd86060e648bb50ef8e8a203a872c2e9087143761c18438a1af1c9c86047b78da609943db8582a193149c34f91ac9eaf3d5c24d84951f5d39be11982310b9239ba1aac39b06a92cf638e8b3c8d870fdc6b140d7822e035a2bcc58d0d8509be1fa857881ab035413750c787aa000c32383c305451a0e1708682a1570f9c8d850a587ce4742828c40123093fa603a91f090cf173c31a486190c2222c0f9886690c307a40f688609fc707cc55341838be2060a7edc1ed11853f2e0f489f09f4707a40f689f090c707dc431487183de21c255bc217156d211e1f288468a5f04542974fa19132230c0fa888a9f1b07d45b54f81964e07a45ce4b8f8b4e16a42d28b8e8ef316c429445738ae61de27adc6270bc93d5e7d9848f1f6d1d7e3af84749dab1ba481a84111d431ef421c4e9f9d523acc76a8ec09d3b3a8474e848d1d3d3d062e484889e13081c7844d758b3e1bda182c3f321b904760078305023a36d235fc3fd0d7d1a8e0df86a28d531aa46ba432d87f6085c419832d06753aa67548fef091e3ffa784c20b053d3bf67548eb31dab123475c4ea9892a126c7f44e9b8c8e000a297c4d30a5d3a4e2d3855a8d9b1b3423a4e9187fe35f2726c6b7191929467268a510a7a31f2726c5430a6a294a6adc58f0b161624580475f809a1d7a196c3fb06591b361fe812b008e072a354cd5b0d52091c12e8e908d53356c74a82431d5104ce0998db48a0313fc28086a908ed17562db843103be16dc21886d5243a411c36685d49b2f17ec77e452f860a14ba04fc5c9013d34160f481ef15e51dde19a8d0489e31ddc29e8547195513b627884ec8a4b16dc36a84310a4a077a366c5e30bb21b3244acd97117e07a444a4d9783de27f234bc0430d2d27f67268b6a807300e46cb8ae8807307bc0fa8a9e805f00e4017803913fa07cc54e4e839d063a2e5b58e8583d22bca741c1ef1c9b07d4553403983ee00e2017c1ed005d38be2fc84728eb717e43ad4dff807a1a5c0434ab7824a) (ReplayFast.packedGroup 6 0x16342c5898689b716cc2ca436b885616ec0ef818d06d61142255c397089912762c7858b1135121e19783f70b3e481c15384870ded12662e785e10d5a1364355444ba2fa112a24bc6d91b0112461b081350395121e2ee85cf22fa197a233c72700190c76707831c88ab175c2e7801b002647ac224823505e618c41108d848897197c8de41d3880a074a1bac39708950c16012801b06d6443a161c43124390ab61f9839d23f211441e382f31b6908061f5905d0a4d07fe2cd84fe83f31b5c0de859f20b505161818397083e0dd2086c5a7222503ce85885c28177262c8dd8918811302244c0865712190226327865111fd021e129823b1f3100fe4ba8033807e26ac29d899d007e00cc4d58547110900ce019803f07a226ac2a0899511c60cbc0f488ac80bf108c3ea40338066259202dc39d060900de21090d4806700fc02d8491006e0b0c2eb85cf08be03b4019862f086a3eca019c03f0bae173c0198633017500ce009801b0586021c0b980e901c603b401f805b092200dc2e7845f055a458c41b8fb31dde3b747958f0d00be022428681d701e6071c0fc8033028a3d8c3b682210eaa44ea02dc0370586173c230801b0026117c04380e901da038c02d8edb1f5e3bb47e89163106e3ca478581c703f23d7c11191e91159016e230845f01da10d47d74037806e03b41614037807e122c24b85d70b9e118401b84350c5e3eda01bc037007e125c2458461055a3eda01bc2c301d2038c01f8497091611840ff82ad1de2118476f8089006e173c22a801b0026021c8b188371e5a3c3c086805b01e6071c0fc87671ece1ccc11191e910bd07fe24b848b0bae173c230862f1fa902ee22f80bb091612447e940bb88c2117c7ea84971fa1018e430887e807f175c2e78635017600fc00280130036175c2e7846108be07fc8ab80631fde091c7c840638586004c00d845f08ce038c074803f000a173c2eb846103fe455c05d808704460c3c0b98455091a3e647708ef30402018c1218fd7033a114c19a8f2f201a3c4426f910688cf004c01f80050036173c2eb845f08c207fc8ab80bb1ffe091c7ca40bb8586118422f82ad017603b47da403f8bae173c230803f08ce18d47ff446788c200fc7b282c301da094c7da403f8586117c01f82ad017703b47dc848d1f6100fe2eb85cf0c6a0b0c009801b08be038c07482d7010e175c2338f691dc208ec1278f991fae1a8411a819d24420e6c154803f1f4202ea233c48d04a63d8213bc2770cfe24321a2c34512be1c744e243458e4a0d12161c45f08c20b0c15684379d52124c24e84991fd50f662d9858486fb122c2488eb4869f17742eb85cf0bc20d1c3e489b10e2626e21a3c3470e321c544e14347938a1c7c4eb43458e3225c2161c5cf0bae0b0c22f84611dfa18bc76042c38b9e175c230834509160b0a1a2c45f08c2175c2e78eb11d6612443178eb4859b125c75d42c3892e18bc75d42af885a40ea156c5d710cd0aae1788fde851f0fcc227428d83da07a44f742878b92174a13ccf571d3908b635390fc84370fbc328858d0dd107f61fb83b083c72e2c29b8b8482fb18b45cc414783d22c82081d0750b8503c6228844907f21ca205ec8990fa502ee0b98ef301124094797805b01761d8c3c081fb03fa071c21a8f1103463f5a01fc0691de602f4043803d007e0ef40e540bd9dc23ee48f48085017a414410e8f69049e3f5c41b819d1e2207e479740bd878209a40e5836f03463da41278fd6807f01a47708ef31f7200fc01e8f691e22072c12781f907823f5c79783671add020631f8e210cb501ee675862d195d015e170917280ab01241434041834a021a003c0291ce900161e6800504060c8a002c6370082001c002909d222901060038005213a1444690848d1a3900a636b80098db21ca2003c007007e03b407480bc800f001c032806700d200141eb83c5008203a40768055001212340149117090100a66ee82471be90026002800700ca01a4033804101d203b400d86dd0b021b6c2bb8207001200a46d740098aee1b742c086db040e00240148de8801301541e683d705961b7436d857707a615f410380091ae635842fa85e50c2e18541bf85311af60ab46bb40098dba1b6c10381d700120aac1588e011c0a17d44d24009879a0f5c165800900ae3802004c3cd0aee078c2b783c503a22a6402b8d4f0012071c19a8d9280af15dc36e85810db6081c01440558ade0f140e883cd07ae0b2c2bb81e31ada37846d48d491bf20aac0eb8a9913f2071c0be82471b1a38541468e4e805317d401485e48083020c00340298c2a1322004cde904863872003c03f000a0f5c1e28087000e117c2e785d70442088c16080e901da0a8c0048e4b0c663954727848b1c61002604383cd0bae03b483280e301d20f1436c83d321f244b40d48055010243dc0048029091a385412e8df8805315dc1e6903b08be35a46fa8e111b4e075c21a88c2801315dc1e6903b1cd6364c70e8daf1a9e35cc700843703ae071c54e400787ae160400380e901c60252003c03f010e05cc00283d7078a0f341e9857d040e009c078807b01da03a407180bd061e37fc07e819d029a37246b782a300e601040038dfd1c32090c6f24007800e37846a48d6d1c4a3634100805d08ae136c0044007891637746fa82431c21001602b802901da001402b8029000e))) (q (q (ReplayFast.packedGroup 6 0x3f7c84786310d51001e07189ab03f217742e7865d007e0fdc2eb801b002602240038729223e09dc1ba8fc9211e3e94110823b1ee9001e00390c508c200ac88680df1a85001e212860d007e06f40198007005617742eb80250036004c01081351fbe0ccc350844304e109de2e785e10d56177432e802b0026089429b90291f9a3ddc13b902681c700ac23080e501d6038a01fc9ab007e07e42ce803f08be119424b849909f9125e0de80070b3a416c01f906f01d626ac26f85a3006614cc2e18521101640d40f687a1092e1ca472b452190f221ac2ad8886807f16741fb85dd0b9e197c37b920509f200fa28fcca7047e09647cf435f86be0f6a26dc26104ae3a3224ec853093a093c129823b1f11127628f823d1b1511561ce9216888b106c3db43d58056004c2ea430d8c663612019c033061a111c21f844501da1152186c01b004a004c010803305e244fc07685cf0442001c2eb8631004a17846c2831b07360e74186852081c7350c8374033935600cc75680e307aa121e4df871913a10f560198ead08a20e742eb85cf0c62006c35083d481c700ac212870d09b6109438440339356175c00d87110a9a0fe432084870d4200cc2d380e30a62216c3f3849d0a2114c62bb89be81c7190400385dd004a178401081bf084614c483285808067175c2a684870b9e18c439389ab12ee22cc01980e303d223aa2bbc02b0b4e160c494844381a20b3a1aac58d033f45c410d40e38026173c11080070bba009400d85e1004206fc211853120ca09c489f8355061a0f6c2218d8501c6067c85e454d8112000c2e785d70c661ca400985cf0442001c01585dd08c2009400d84630bc2008421285b720ca132407180d104e244fc6c2839b088642b229bc9cb127a1a7c4ca4531884600ac2eb80cd05a242f416783c10e9a11221a7c3f70c81001e2ee86d70b9e198c36c834f0112001a1a2c3d70689148621d844105e2174a083c5930996041c864425184a208ec1298e948a3f3de41208fa88a23170c1918533006513fe1cd90ae86eb0fcc1ba43d58026173c11184ff068f3d54195cf6f048e3d2203eceb700fa3afa157c0cd055d02f6875917a81770f041b382ca80831c9c83f402b81761b643058533008200ac19583d5068e26ac05e8603037a46f428f905b0b4614442c685c3101640d429087a10ab607bc47c451fa37a14442f386030b3a148429b88e287ab00ac05d8615003a02f2195c0410a6101f62468eca8057010405d85dd0b9e01f428f83d5005619741fc86f3054e0fe421286d90a1e456c1958e130ba500ae1ea80bb0a3e47ec2db802a87ab01041ea85318bba173c32f43d58ae215a405d851f00fa109436c802b07f2143c8ad86f10ba60cac153402b80fa00ac05d80410db20f5228fc0bb0db20104015807d0e0e1c9c1eac5dd0b9e19742d0851e80fb00ac05d80410c1601f4388872703b20f5228fd05b011200021eac9ab0a660f54446888b1136214445743d593560f540f488e687ab26ac299806303d2152c45b88c70d1a233a044c08913862454329898680fb01042e780bb084a01f4385802b0c16175c0ec862f0cf2173c012801b00260084031854b0b2a088489f8ead073603b46c2407d8b6e02ea015c0bb07ee06f421280410db2182c2ee80210b6e19e482d82710b3a0f6c1fb8425004a17842aa854d00fa00ac07591e9061907e60fc83d5138501f601285e10c824194186404180fa06f405d86d90b6e416c2ce8041084a100430580af05e6072c2aa81a70c190f5638f89be808301f40de80bb0db216dc82d859d0cf21854200860b0bae173c00d8013015e18bc2aa854d058243040e5908f0742088c0208d84878711fc27c920480fb02ec03e82f3098a20f405e407d80fa0d1e72880ba83f31c7c4e5407d937e02ec4d585d70b9e18bc03e86d90c16177423080250bc2117c7d0832300c60fd421284490bfe419432081a903420c3413c83db04d2131432d82e10c5a22ec2f58ef680fb175c2e784610036117c0df80a301d218bc191807d03f10d16002829e83f32be444840bb8bba175c261867b0c1614cc2e789ab03c202ec1a281f90e5a196c1918fa10a4214442f3851f0c9e0224845853711b507e60fc80bc817717742eb867b0036004c21082f1017615c41e183d50006028c8f586230c8e39243a58ded0ded02ee2eb85dd0cf60bc4333860b0986078423085e108ca02ec36b83f90c3e416c88f91eb0c82166c87181a10a62153205dc9ab0aee14cc1a38623078a0fd41fb905b017616842e188610a962e3a311c729223d187e36b905b0b3615522bbc5770dae137a30cc5a70b5223aa05dc809101640cc81a87a122f602ec4eb4617800a0f5c1e282ed053d185638381f90e6100de17680368c1717742eb860b0cf6078401983228c1b0fdc224460b80663944191460580660074191460392ca1c944df45ff8db200942f084250e4e0fe488f91f91e2e0c342e945f5819a20f22f5c91f0c9e24aa2f3c5e7243621d22f3c1f71fb5174e2ee8021089e0f6c17982708b0309c485645778b0e12740de905a8a6f162c2d481ef0b86156c4aa880b11f240d41608527126114864a881ef118d147e2eb85cf08c2117c7fd9009091a18cc80e451191ce07bc4b4450d91b607a4453402b8b661184232815b0055125e0df849689ff24f4108891089bf) (ReplayFast.packedGroup 6 0x17440508631031308241a381791f0e09047e241798476094c7cf40a1877a014c2ef85d10bc618bc050859f22fa197c37b8d7d0d62073c1d440a18142014c39740a180a610c408040538bb217441048207089618c4029843f087a1272029c5d908961744318872703120fe436b85df0412082c10682070c3e0f6c0c9831b05e2111c050867b02f239746b88de70562014a0c9c1930011112e1fc86d70bbe1744105820d08960f6c227857105e6197c8fd444b8c3a456c212844b0312118c31d88e9116207a44da463b884a107c2ef85d90cf6252c10489270cda08a47d3461d8896062446b88a50bbe17642e885e303d21f22231c9bb134e118c38886d70416083438c8961139a0fe42128e1307b5118e4dd8725134d112e2ef85d108950c861c182f9064106260df86d703110d2e1de820b040e0d2c07582a48697118c21f834b0201118e21884290c8e0bbc21f84090e220b5c1a584630c3a197431d88b103ea26d232ec8a503ea268a31dc66d032a1a142d38831113e240c3e183e30871187644781f51245118e48e895d12da015c2d389568697177c2e8917d0cb5028e78488250145074e094833a82d3033c0b4419985f238ca0b3c5a70dfd008e36982650cda085200cc61d134d00462cf81d28013002420f8463002210842118019004606641ce81670c76082446f8927110208a409d8f208333178c0048425083e17643648463002210841de820d040e0cec32e8209040e249c1148f3f1f0a3de41a5838d04aa3c8444081991d1d197600484210c7718ec493463f938e02cc4d344638012107c4a540118012108420f85d10bc6081c00884630dbe1ab431f88f3125a246c16c82111ea518fe23180090022108449385d10bc61b7c356820904523e0c31dc2d9121d118e00484630846237a231c009077a18ec4d381e90ba2178c4e388a90b3e0cbc35884630ded18ee44081ed134d18e613290cc88cb1dec82240118d3200440048423077a118c37b859f1a59118e2ef85d10cbd0046004890f084a107c21084231376271c1f788df129606e449c89cd124e0be438985af0889002600886d7078a002422740b38e2a2732051c209040e028c7008dbf0482375a051c209040e11942318dca803f18ec48989090c9e23f2008c6390c3e004400f8019041608341fc83db0166028a31cc90f0c7218ee4e38651137518e6001906307e624e448785df0ba2081c10886390cba3d4231cc2e7137518d67a182471ed10d1e1048207068d18be10482070c5748ec24e4193841608341fa8f091d360f6a0c4c42307f2418a080c8950202227a0c3c187031206440c98e78830f18ac75381871cf518ae0c781851e0d05fe0bf862b02f60614780462b82fe39ec0ba8e7c82ff06240c8817f1ced189e32d8f088c3f06f436b840520c5187639189c68c331a9c3b0453185a214c41654615a24209da305c37d1d61181636885930f5d180e257856509c517fe06790928be70b6c86544df89be1c2a2f6c0c3000d17ae81d8d4d0761179e36086bd0931022e0458043000d179681d85e1877a074226fc61d20f618fc26f45dd8996169428a45d7808e1d6c84f85fd0ded001e0038ee483fb001c0fe45d5800e1f422e9c0070d2d173e00387d882c3001c0b045c5800e35e22cac00711a916060038e3c8aef001c6d6454d800e19ca06cc00701b1034e00380d28a6f001c35d43b1800e0ec2298c0070be514860039226824f001c0934511800e4222286c007233113fe00385c489fb001c86f44df800e1bd224cc0070bc9009e0038026892f132c1bcc59321910b1616283790461121e19c8df7156511960028253048e36ea231c253047637a20e1c1e1064500a60148463000a374412981c31c19118e31b8e6a838700146e8863701da39ac12c8d3a80db001c213826906061ed441a81c3218e378c013806d1c0511862128db688bf0f3c1e0833a87ab08441404375800e02ac769405994a231fc644853914a900e601c8b7900b22c1219cc339152e07cc4fb433983d207b44ed402b87be467a003c9ab0056001c0f788e2860b46d490242af819a4882044c7ed0fc5001e003896480c709a417782d0805716e4015846108c6033c26440558b4e006e0798582802716d415740078056001c1fa82f301121094224801307aa1b542dd81df060a1812009c089000e0bcc1fa8425089226ac03185d70b9e004c02a801b06ea41942f6850d044618c41708d6503521812044c063135602240ec861880c7001c01584b704ee033400d805580aa018a044c9ab090e02240ec89ab06ea14342328339101240cc22f858303d222ca19cc9ab03b20ce428840899356022402ac00705e617742e780af22fa443432d915300aa0a821bac0070bba173c1ba446588ca076445d4465800e26ac2ee85cf03aa07b42f6886d06eb02bc8be865b06e9117e475858311750dd600382f30b9e004c8a982a1073a088a19cc0071356161c2c7858b09ea226a199c65b05410a9e2dd80e2807f107c01f4025872e428a010c5a70b05006e003802b0bae006c21082ed04d213fc3d2401b804a006c0098021227d09de21082ed0c7109c6057829c83f30e5c28740e38e4e42ea019c7152375001e0038033135602260ec8860807f0e5c11b40078bba175c2e7801b07ee00fc003859f0cbe1bdc1539205067241b48f580eb01d2)) (q (ReplayFast.packedGroup 6 0x15244b38715003a25ba2a4c45708b641b435d894e88f701ac4d488ab03da116422e85a50a2a1d0c40687f50fc207dc2eb845908ba169428a874310ae11ec4bd88c520da481405280b309d6031c142854888f741b404b9229240a10142cf845908ba169428a87f50fc2142422b845b0b1612d432386f708f642a47158e270c69175e22b845b0bae232447288c10b3a16341b0906f118a22d404b85eb8cae12d22ebc5a503b2259c2c685c28a9326241a6894289cf166c11d44998166446a0bac3f708461262035c4e70bd601ac45088d302ea25f42eb89af0b260cc449b85490d5a195c3888717120e09bc4ac45d789ae11e6202859f0bae00440258365213e17e431d417580d617ac26b850908f21b6c0ba447988ae11e22a7c5ab0da6115c713817b0c6901ae2f584d70a12115c36a806b08f3153c713406b8bd61b5426b850908b2153c723806b1a46162422b845d08b205ec0c286270bb901ae0358f4108f11b562c481758b561b4c22b845d0daa18d43f481748dbb108c0c490c48d9b162422b845d20da443447280ff0e2a138c89985c28bd7139c22b845b0d9a234c44485a50b1223142f584af095a025c83688e50c9e23622f5c45708ba11643ef87e30fe61fb42f546cd803a26dc0fb81d912dd17ae28a817582ea138a0a0c229028113ae882906d240a022c41e44e783d616b427585eb0fea1fac366845703da26dc4508959135e481439380ff08fe1a6427346cd827a06e436681ed0db716444be46c988ae117422d86c88dab117422d86d30b561ec2300c45d08b21802241c4bb09051b3636985ab0c691b262c88089895e022427146c792f60cbc43b46bd88ae116c2cb919323751aee04b84ae8c6b117422c86348a4b20f426385248d63211c42a46ad88ae1174293869f21a518062ec86008d5704e42ff46a1a40a272234bc80309c51a4632386990c751a3608983b08cff08543c5467d8ca6470a31fc3e50b2e1c8422b845b0c9e464c31e456386060e642b146358bb21fd428a4633a376195c315c84b0fca12d2313c7f50fd6138a30fc87312a646e444b45eb8b5a06e422e845b0a7218143fa84ea8bcf1b1429645678c9e36522acd1290acd13ae22e8459027a1452273c4e70ab213aa2f1d0b50bc61c8c38e8cfa8bc742d42f18c9e810f021c31a45e38e2a32822efcfdd1d9609247cf4495892a3fdc2479004892b126c24a8fec8bb3116c22e87ae8bab1a1c413917a8ba7174c1c3838b1845174e51b838314b11746655854119a5173e1ba91430129171608983748b2b30e466b869f19e116061f090e48a9b169c2d48b888a6f054c91081ab0186031c08045218c8e1c448de45119d4a09247c3450d88020742004c0090c4d08ee004823a85130024144420d80120832045c009011513fe00485e6893300242f5406d801201b21bac00906e9001e004800683fb00240fe446380121752220c0090ba510fe00485ce82c300240b043b1801217121a5c0090b290d1e0048580861b00242a642098012187a06cc00901b1034e00480d2840f002429b419380120ec2093c0090a41040600481268167002428840a380121432013c00909fd007e00484988033009c004c0190146007c004808d0165028e00f800900320e9a029cf2104823c9a00fc5d90ba2007c10482070c66127200cc01f0412081c315800900a60402004c01f0bb200241fa80a30031040608089608033006400f843d0325040600f8209040e040491d8d6485cb072c0e683bd031315a40ef4101820210cc3988018820310cc0d19205033a0404219872f0033006423181888203441408040198312007c00c800907ea3c243238003068e18fa029c05305ca258200cc0190313007c91d81888573106c15c420b8e623f22059c34b087e23441a5887103d621f200fc20b08c619f410585df0bb217442f180ed00320bcc186801f00020d1c05989b5135a1c4c3e4430d8bb21744104820708820c3233ec20b0bbe1744231865a8cc703ac836443f90e2218a1a5c8bf10e2255a105c0ed0cfa17642e88209040e03943198d85088e19fc39786d904160d2c33182f4869710fc1a5467f82020784101834b86960bd233ec5d90ba2082410380ed0c66147a33dc23d1f3d19ce7ee8f8f04823d7211fcf9b1ed608fc761466f87de46ec32b91688a3f147c6538f49049a3dba105c209041610bc6ab4663837a100483140b38166274c38c89c08cbf16348b88526866f1204024850282930cdc0a4465d8cae371a31dc4051ae917860ee81db0ad21782317c3370eb105b6007800b02d9189e0e0850d218d0c6620d83188aef109c2bb4619858241422eec5350bb9124e2a5861886fb124c1be44df870e387a1ffc2dd09bd008638c8020804b107c012422d87fe08b21a2c3c50689086e38f821a862b0f9c18a43b38766382210ac6d30429187e0df8ba886330b7418c45779b7a15da30ec42f1aa90cb6092832c8bdb38bc3af45cb8826172a26fc3ef11950cc626c86cc830717bc0c14293800a0cc2144c5b304770fe4212872709be038a106c2930bda20f2050c4d90511014e48780530416081c16b827102020b5c0df80a1089608ea050c20b041a028418d444b877a080a029c3f505ae014c11d43478416083436c842507b50c6e36b8e5284e31004138423b8bbe1744313401980322582050c4630bb2) (ReplayFast.packedGroup 6 0x13e48868097015e02ac23144f98b1a115c22d84f9012e010c0578463814a118c46288b50cae18ac01944f9a0de16742d381d90d9a23221e1c1f712c501c601f899b00e226a445583c31392017c47081ed11050f0e4e48071052a26a445583c312c61c742d386d308ae117422d84fb0b16170c404880b0f621f8425686470c760d9471384f90aa913ee0fb887687874814455407191561a840388963007e266c14a86d31352169c07f88ab02460f4409ec99311c206e409e4071935222ac01f81ef00e2267c1e188cc80e313cc47291b9119201c446244f382aa487490f83c7077a13cc17284f7a05602ac2b580fd01a513ce08f811301a513862da845888f713342ce86a71b9a04bc35f90530a090c1622e845b0b26200c22b845d0b26138a14ac9a911560a5418289c908f6273a25ac1ef11c111ee23d84eb11c111ee2cf8289011707bc4b1405f8b6a017c211906d240a022c0ef44598b3e033c0ee85e524520ede0528126860b00fc4cd40658b3e019214ac9cf135216343688295037216a42ec880b0b861c7c4de4295803a23820fec59d0b1a0d840e680970509076e398870a82af46ec16d904e8293134c0af81191e9501c62c5845708b601c47f384ae80e3115c22e87e30fda0c12032c5b7047500fe4558065007e0cbc8dc908b039e484c1df83bd015602940358071029226142c589ae829316342cb897c80e3025c22b845d08b601c44d7897d11a6241c36881b90b5a195c3d887df096901c604b845d08b6169403881b913921b440f787b10fbe07f206bc14d02ae0dd2038c4f311c901ae06b80d30696076a01fc065007e01c48369205245202940898149076e116446484eb01a60a541a58999217a251436989530d6e1c740354459a40a41b407f809707861b2446243c3a40a41b405292290d190ede902811301fe48a422b845d08b2263c46984e309d60a543f489b712921fcc2d586b70a2505261e186db131d01c603885870aae15743ce904d076e26ba038c45708ba116403880ff023e044c0a488e5135e265c069829509c620f44a687e913aa1fcc35b8670829301c4089811f01fe115c22e845b0da2052427187e90fde1fc43f987e50e92138404b80af08f623142f588b488f702bc052809701a60d2c85e84f303fa11ec4be44e18242044c08f80ff09c2234c49b82950312065c34f894903361c4419086c312b11386089811f08b2177409c88e10313034c2f04149931e23240698295107a25140a489990d6e01aa038c45d08b206244c78997119225ec2d28071221a072c1728953080204e439189010a2a1fe48dd40718156029403884f2831306244d7897d11a6138405580a508f601c44ac44e188ae11748f481cb126e100434f890709c24344285447b88ae116c04b80ab014a02bc1a5890701b6195c49284b50c22483a0c4c18909ee239427d80ab014a11ea27dc44b039513de2d2845d08b213cc8f481cb080213dc3fa851502720b9446088bd0e46065a27bc45708ba1fac81a84e10d3e24cc49788f10e4646ea279c09701560294057828508f70d2c2ff428588ae116c46088b5118a1c8c3194189a21a02ac05288e100e30d2c36e403f80ca00fc14289c903120f0c22b845d20da481423c80ff0b8a138c03887e8850b0a140328189078600fc0b9845708b6265c363906d240a11e404b85c500e21f7c25740718b5a06e422e845908b61fcc3d880710a290a160328189050a0f0e2c4858b12f50a160328189007e05cc1e187e9050a115c22e920501fe138c0f7861e8787062401f85ad0372117422c845b0fe61ec428a847b078607bc4a7447ba0da0a121e1c3c3240a0a121e1c09701fe171403884790d92265a038c45708b201c20c4c03f0b5a06e422b845d08b2116c4d7898f12fa41b490284790b22171407f84e30fd21fcc3d8851500e3388c0eb80711acd00fe2d681b908ae117422d86d10312413409091e90582161c04b80ab0f62180431a87df10861ad409c8143007e07f40f789070bd625f20fec45708b623dc2f5894e807f00fc1568943103e23d20c4c6df0da216b40dc845d08b60edc3ce81fd0f6218d442181430786062449d43c387ee05cc49a86c707d6251478b834f0e220bcc31e8bcf0dd10ede4c78189126d0a56910806f01860062142c1ef12cd07f60dc81ef12a6062449741978b261ab20c4c6d108ae117422d85930d3e156209ec45708ba116c2c48696826b0d2c882406580ca220a050c06f085216740ed903b02ba15d41ba85cf093101be063828480d7169422e84590ce218043a183b724110196050813d00ca222409f889308523432032c0a1027e04f44d4806b00ca07dc09c88c1128210a4279406587ee04f409c80652056167436e88c880cb04f44708139027a01bc09f90bd00ca07f44c9406f87ee04b402188c903a2108c0c440658272005c038806f00ca065c09a81451289065e0bd845708b23ac427b8eb88293265c38a8998814326a42d2806b08ba116428a87f50ff61dc40f688ab08f61c442a488e108461b0c72b838105ae028423f91bd1ad60a546ef920520da1a640a4864701fe025c0cb85bf078624d485589008787481423f8457078613ec2a78f61122e084449f40a1915607b447080a1139e1c544e440a18e2202844c9454988f626a445581ed08b211742d285150fea1f840fb85bf1182))))) (q (q (q (ReplayFast.packedGroup 6 0x1c43bc84c71add144621082ed04d20fd430b829f0c1e0f6a12dc25b1f5a3e3c1228eae84b7144412d855c8c3b107c25543cba13a0f2c14f461584be09147cf461195261c64545460597321c645cf46018aaa1de22fbc4db1d950d0e2fb83428bfb2a2c38f8a908be306740cd804f016117be609871f182117b666d871f19b117ae08081b285270a4c14e45e18dae17822f3c6c5004917862cd86ce8bbf2f2467e815b0bcd0f6636c83d883ff13340ff45dd879e03f427e45d98b662faa2acc2a30ab2196a2ebc3871521021e0438f4d1ef609047dc45d39f0e3f141208f548b9f1c5466545c78ce6171c12582571e91171e33d8f6e8b8317248a545578afe155a263c4c70c2916fe80882a08b7b16342c58a6c8b5b42148fb918f0462480c680457594621c54517455d84863a622acc2a30bf60a722abc57d0d2a0f6a054c019015202522a7c54f0e4a1c8c67b454f99361c7c64f454999421c6464d44938b36124a239c4730bfa17b22a1c58f0b122baa295c58f0b162c1a28dc1c11b49145628a85d3189914562e98a470722305a289cc23193e1a7c641450b8a56464444e437186e2177a1d7c3af0c0901f624a807c8a0b15b404a44b58ae61de2058c159096902a605480b089f716242c58cba89f30f246a684fc89ef16242c58b7489d308a41a844dda31e480c23043ad875a0ad225ac14f003112be5ce871f1731128614e82a10bde401a231c463151e1c7c54a44638e2a1c6454643878d3e29d20ccc387033103e6170866d21020082016c0f91d9a18ec2e6802c88bb42c4010445b99ca1c6467442099b1233820c0c5b903020822058c0b10031115e0f08bf088ab32343928ce4889715447df427784d209da1eecff91bd905d62088174879b100486c43c3a1e2206214ac66d0571016e176805a84ef19e430e8276847708ec14a43b795c20e14567437184c237121b2c64f0ca22f1219bc11f01624432183c5931cd90b9607e8018806700cc39f429580662002142c0330b8d08ee019873a83b740d43688e6d0dca157418a41978abe138a0bac40d180d04d625080750991046e38f8ce482233e3c7378f5c811f02749074041884a0102045c21d20620cda035c37506e100fe21586c5007d00ce01989a903ea07a44b181d911c1011e2688306806700cc4d4403f8b6e076a019c8ab007e272404585a70da601ac01980471325017e0478630808f0a14023896300be23840dc859f20de025c22b845d08b616243d887df095e260a023c285008e13cc25a408b939e00cc01f806b1392011c14282c311c2167c2db823b0115023e2f885ef0c7501c6242877880d700fc4e48033237201aa01fc033007e01ae441854712e5011e0478882807f00cc03889830b8216f42c686d108ae117422d81750c9e065c01f87b10fbe12bc04b82e4807f04442de85c1032e16340ba8647007e06e4035811b139e06e4035851b0b820a5402380a906ca04d446443658b1a17041d786e70d321b7c29384dd1276048422a87311b39046e4808917116a14d41618904822316f42e081970b1a05d432786d10a66115c22e845b06ca025c25787df0fca1ec408886e70d3241f422b811b0242361c26e89908237046c4c943658b7a17040cb858d02ea193c172d1e90236484c4c8420d886208320cbc58d02ea191c01f86d108ae117422d884310961ec43f281b9095e025c90991e9032e0a541b282e511910d9622b86df12761a7c3328e3a852b484c28d8294832f266449f8197122d0a568f492130372163414a82e5116a22f40cbc401239e065a172c431243a0a1214ad2131202232420082a5220a072c135811f0695065e22b845d0d3e149c86884e880e300cc0388196850b266c29a8992832f266c0cb85350e2a0a1414a81ef05c901ae84581cf242622d41df83bd0156029403542e58e2a0b944bd88c5060b112c0e742e5807e18fc485836113210a564a9894f211600fc47b4285865e264a0cbc53d110505d622b845d08b612b43f2884b02221ba2038c0710e2a169c2c686d108ba116c0ba832f039e422c909889d077a0f7404b8699243a1b9c42187b103720a120bac0710066264c279853303fa065c38a85a70b1a1b4422e845b0f6205d20fec1210a5e47a41ba8159010606b20cbc1b911c105d6421811b8a4e24ea038c033110601c4047c543132501c60f688e10b6a05d41e1404b8b6a13342ce81bd03ba40ec2f28127079a023a01fc6570d7900ce01f88ab052a26a4038899b09f200cc025811b10d204f62009178823700cc02588770e2a3a4a025c7150096046c2c6845b08ba169c36981b90f6204b640485c28237163438a811b0396025c05784630509046e1fb83fd03fa22f40cb88c88097055490e921f05ca0f1c1de84f680671c542d386f90da603fc019812d0096046c1b28197060a06e41db8121022604f445e43b790de21940a485b501a6077481d8163024e0f241ba84a68237167408d8123076d04b607f84fb06ca1674295811b025a0ede43981ef10ca16d406981dd076e179227dc6df08ae0c143958e4486cb254c43d81ef023e044c464813d81a6487a019c0ff0b1a169c369845d08b6118c0ea81b90f620c1442186c700660d9409e852b0a090d961b2804b09f62274282c36110d113ee84f851b120217e417980af054113e64cd83c303da118e2c6845708b6) (q (ReplayFast.packedGroup 6 0x3242319c1d9191912c60ec8af288f7076465043bb8c6631da025c22f14d6012c0f6822f00262df2164c725151508be02581e1045e281411781ef0592296402585fd07761842164c1ef045e012c23d82c914b20eee1fc8727223d0b26025847b04ea11ec025842f0b5208bc17887330e1218343308a8b0ce2034441c82d30776424450b83230be61554077855b059229dc2348ff088f707bc1178a590e2a1ccc025906d012e08bc39d847b1516194c2f98a750b52162c2e1880b0fc212c439fc46906451cee8be8a168e6707a411789f08e2b07bc1178a590096108411782f10d7e3f2a361c2e704223d42360c1ef14b11afe39490828a7314e43918b2a8c031afc36145e78ab62e722f0c42721b508be0fb822e802338dc008422f83da08bc5b5453995ea1c5457b44b58a922cf43928cf8845f012c21082f10d9a420c388860d0e1207b4117906d012e11ec62c85e11d22191c5cc8707105e2ce4173868902fa2dca23dc47b0a7108be366822f00960bc4210860d21061ca41dd80d1107219e416986c122421d342aa84b48bc3012c366822f08420bc41d2860c87771364399422f80960bc421090831fbe0eec36b9229240a167c1178cc521d21802117c04b08420bc484183bb037a179c11780c9059e12ec2f043bb8776012a29cc6d705e2108430685e723c6032416784bb0a71180626985b10a3612e4300473385e2108430681bd099a16742f383d923c6032425d82ce8e130bc413482930d790eee1dd87288deb084459c45e787ee32e48708374852702bc14943158f3e41c417383152149012e02581d90bce29ac2f386fe8de31bc44ff81e913cd1bc60f981ed153d179e02581d90bcd1b7687785c28bcf179c3788a2c8bcf1bd402587090bce0a242cf86d48bcf1c24502804b0dea1c2436a84250bce1b7426e8a9109b217f439985a9142e17cc2ad473389b217cc39d46dd80961bd438486d50bce10640dc8425152217f454587330da2285c36e826507de433410d47338b160bcc05783610c1a44341c080ff146e1b741c3882a8bcf1b142ec85e70bfa2a443338a8b0c9e162c51b83eb05c240da384c6f5009607cc0f687090512167c553470983da1c245ce47178e0e1e4c8e1470980961bd40f686cd095e1094384871709b2316426e8b990c9e0b8439d866116be08a41c687328e7713641fb82f3015e183488683350942155404347339f163e942238f7e8577104c15d47179732193c5af8b5507d6066431e8b8510960d8465c879123922ce2384c6c50bb2179c2ec866703da12bc5cc8b5507d60b8440e46f58096076437a42bb84520aea37ac7090dea29aa384c6f50dff07b45be46f58096076437f86f514591bfe0f68b450deb1bfc54986ff0c221bfc38480210cda21643a2845d142e162c2d387090042216c3f385c30dea0d842f9470995161bfe02581d90dfe1c02383c58b0fce1ee48e9470183da2e7a37fc1ed0dfe1c645cc46ff8b4e07b437a858b0dfe0084336885910b61d143f3845d0b862ce41b08c588dff07b45cc46f580961bd40ec804a8deb1b3c4f886cf0db51bce38c8b208de307b45a246e5845208447a446dd948e0be451b46db83d2281236acfcb14091b3e0ec86cd83da3f8a364c1d917311b1e5ef871f17b91b0e67c871f19f51afe38c871519ed1af61fb80af04e21dcc88646bb871a0502356c41b0da63962350c59f05111a5e0ec8b448ce70fc43394695a13a01f22f3c4250bcd1a3631088128cf701e4051467387d62a6a338c64f0ca6286232dc64f0ca62cea2f3c5e7072e08dc33a88128be735742f942ed8e2641a2054c4fd015109de17682768c7f0704730437187020dc2035c00f00d5187e390861e8a7306f473241078a72041a31ac54f1afd0a4e857826908420bb486383f50525015e20d805680db0fec03646338e4a3322318ca4d03e62b9a30fc64f1cd911b605786be88d711b4235823a8be744bc52f45e5989e46ec5d945758b161624532451385b62852232c26508c91176329861e8097144c0fb81ef0096281222cc6530329012e2d8851303ee05942f2845d144a287c2c5801d019e080c2ff8459025615d402583bd02be058c5178a1d144e0dd41c182f9213511762f2851303ee05942d8801d019e080c2ff84590256012c1de83c902be058c1ba84a70396049c024803d01de0b5c23185f30b4e11741f28631032a41a43238651054a2832318ca73146a421c632445d8b4e29dc5308a8d08ba42fa2f9ca4b152a28e48438a788bcb144c2dac1f703ea27c20abc3e10be5024e2da84cd0096024c06380df093105261f28156809716742da804b01561792095c5b5029204ac05580a501a6049c0ee412b8b6a05240958189024e034c2ae446587da06dc17c84648a27144c0b28cbc8c2f07b45b545138a2616c430b8a5903e607b4315863116de31442f18ca3019e080c2ff83bd02be058c1ba85e5039615742ce843f190e0664613463194b207b400e8b6a8c2f144c52c81f303da185c315caf70c4f007441d412b87fa04ac0e5461f85ba1a12289c6f90a261cac52c81f303da2bcc30bc4e116d5144e52c85b10df207cc0f68af316d6033c10185ff08b20ef41e4815f02c6178c1ba84a7039610fc24c85150a260e8c8d9460f98ea1c6463d455da0760f2428285e4844b089402480450021131e21082ed04d2) (ReplayFast.packedGroup 6 0x1034132814923860ffc3d68097013a0c4458f91e91879159615f82750b9e15942e78bd518120afc67687c5150a18d4304c1b904ca0b6c20685970da20f840a48e6d0cde079c421884b16321eb43c88311241e182461b45cf857e09d42e746258712318230bc38915c5183e041801880c30c0c03045cf857e1f1433085ce8c17079c58e4609812e47a22c0c58108720b8c5d145cf8e6a1cc42b7c2f505d63f222b2c01d17210afe15f8cf30a260f6a28bc0cb1cfd144e00e851687b745f458d42378856428c11b868d0e1d0afe675851303c2144c542851719e62f5c58d865305d220e433c80d1085e41b48dc82bf012e1e4c3dc8323128e335a15fc6d7037a167c8369205209a101404b81131ba6098c16883db05aa0afc34945138a26007467945138a26145e0f38b928a272e4c2078a850a2e2c6c2cf906d209a46e404b8def0a26302c2b78bad0ca615922b7c2e307be432c3de90710cfa2f5a28bc517163515964d085808a7b045409280188a2f41b490285c501ae032c07582eb00f618dc79381d71dd5144e388835c89472c6c23fc59f209a46e41aed1bd06ba11fa023c4ff008d099e13580c48377128c334864904ce06ea286cbbd013a2bba27ec9d902862782274c6b7148d139e31b901c89bf195c26f91ba89c7351c8dd44df8d1e212a268c3f10b560bb2265c66d017912ce0758fc8895712ac2898a5689570b8c16e8a08894b278435b89ea8943292435b8a8083a30ff4304811906ea0742243c5290a5a1344871862488d7100c37b8dcd1bd9117674f84370c15115e20d846a8767076450243438b7e0f3c1a141938b2e187a09fc6bb0f560aea09ac193003a03ca097c6b5076503ce22b80510096169c09f845d090e04d40fb81f318e23114574853d09be03cc9028c19099604bc637413580a2117409f81f703e607b4574813516c1121e38e860e88bb07640c9413f8b4e0144025845d03ee07cc0f6848718e22d84574808d188a0d3426f813f0d6e215c60c874309b2343c637448783b207b4028845d0b4e012c3788b77090e2d6c1a684df027e1adc42b8b4b0e8613646878b74890f2dfc5bd86bf1662086c421903300422cfc394827c88d719b4341445d8e32173a079c34d027e03ca22bc051199d09be0fb826e87570fcc255426f832601440f981d915d1064e37f805183ee014438881930756115c1378d6b0969115e1d5805108ae1c640f9862a88af0eac0f98af084df0eac2a78050820f09bc08343af8de62ca21d5c1d90327064c36683ab00ca185a1d5c05103da12ba13ec3f7223d064e02881ed0c0902ce16c827c814301bc05080c30326126405983bf01560dd40b0918c871b084445c405183ee01421afc3970edd021e2db84e680a3014400e81ed010e2dac0f6805100961094384853d071a1b341af85a50bce2ce21c6c04b00a21c2429e85a5071a019402587090b4a14f40f683ab0a7a16940f685e68757162c59d8b2f094a2cda1c6c1ed03e6162c2438a9b07ce0eac1fc87270082447c16b8a99154a0994329821120e6170a1afc7271bbd0a9e0258c8c820f16ec2188d4d220a20f40df86d907f20a9c287809106bd021e043810700a20e340f68d4b07f602bc0e5820d16d5041e04381ed00a20e34028804b06c245f400e8b4916ca2d8c0838b6c871b07cc37c862a810f0144025842508ae0ebc36784d922fe36242a883f505e60a4c057838d221a0cd42df84a10b9208cc04343af83da0ebc8bf875908b9115e22b82f31fbd115e0f6846b08ad12968b88e2888d701448bf804b03b211765c583610e75115e028804b075f0bcc02081d9075707b40f9858b0e962a9455485a50a7a45c433940f5882603d21c6c2f30c19060605784011a9614340e5806f0ade046427e86a280a307dc028413588521b5c2cf92290302481207ac38d09d103ce35b851680a3162c025873301e6115c9118c91193a14f42e1880b101e1f843a287010b72033c0f085ff17ee01445e086530ab61174651866720da481404b904b026a12ca028d223192217fc09c8203077a023462880cf0b16170c40590350fd620243f9896b22fa02bc1b083af1946072c643856509461294327863d0dc603fc82581b509c60eac34d80510d7203d423543afa06a45f41b08ca3190e18f426583ae8e0303cc38a845783b21c02079c7330b16012c2d380f30eb61d7c3b084570a7a170c404903300420d343aa445788ae169c2c580210cda216442d87450fce11742e18bbb06c201623b0cc6519160d3435b84df027e215c610874309b2343c640475f8b4e162c3af853d03da170c5ac8d4510111d7e0f68b648eb703cc046861680230f9c173839304221d3413f8097077200423a6c2e707a903ce0f6874d03b203ca3acc423015e13d4179910d0ad218346a690a103bd03ce2d3858b0eb214f4079475980962e2a3a6c1ed0e66012c0ec86bf07ee169c2c58b99171614f42e18809101640cc8388021168a0bc488f8fdf0e5241b459c80970ca62d5437a82e705011afe20f917d05e61afa399c6cd08f61d3429e85a50d9a162c0ec81f30b862024819834d0e651d560f08be48e9b012c36781f315d919ce339863c8e9707cc0f68aa08e933934626470983da2e2a079c0f30e111cee5ce8b85020e2d5206dc0cd1b62036a399c08d15b11c560f68b6e8e130d345af467183b2))) (q (q (ReplayFast.packedGroup 6 0x43b40e6828305e200441fc91eb09b211e4748828700be2f5c6618cd705ce0c8c03d84691f650a0e8768011039a0fe436b81bd240a41b414183631d2210f4194828a8507004426c828300f618dc2aa8d091a7a3f5a141c1cd002243b43318fde80232f5c00881e1039a0fe40088283074a47aa15ec6d31726317c0dc917b083a4772141d0ed002206541418667187207341789205245203442bb80f705ce08447748f1d03ae2e4a141c1cd20da025c8ad871105e201046798cc31872194c17383d50f1636cc5c94011839a07645c98bd7150a079414181cd163600446af8c0a8023481407f8cf3057a45ec42a90710f3e30e41f3839300210c963368c0a85ab0fb48fa412f8da640cc3ca87ad025e1bea15ec71100190ade223800c827f04ec09f4133802e002c09941cd839a3252141c1cd08ce3252112c439219610446074011802208443488324839b33ac5eb8433006207ec1418d8308660ba41f0803102e608943eb81cd19e6317c5c986a309c23382141c43300620a0c00e843312410a0e0e684eb17250a062cf80a100de07441ae4225839a19a2102c08d107507ee0f88b1a839b10cc0f58030832b10142cf91cb044905360628085085905263d4835281b737643658e0a817b099416d87a30f3e1e443de82830a42055a047c2ef04d21862036c3e50706076c7504031998632540a486f9056e1cb42f18a850062023c0368ced1722165c47d82af01aa337c62e87c50d620d32036c411017a0bbc06a8b9507ca165c327861f109e1f0c175802b232a38345a8838100da18aa06ac2ef04d2036a05ec4110cc21f1474083e50b2e187c425884f0f221f0c05e919503c20e047e48b350c5600ac5a8806115460274773828101ce39c205ec2e92071023e01881490df20adc2f18a85011e33b45c88c0907ca0b7c34d8350811f00c40a484110df20adc2f18a85011e02f417580d507ca165c327861f232a210c8198b931b1e0e2434740d585d62e5458e83e3011a0c5c3128c610d46338a05ec41109ea10041608027079a02bc2b685870396044c05e82d7017e2e545a883e50c9e0e3c8ca40bf815e034c0c48151015102f607780d3172a2d041f282e32349023e01881490df20adc39685e3150a1f1405e873d172602fc2cb861f108640cc6c7868f069a19cc06a808f0d19035618b8bd2817f1cf458e8c0d17b20274047820518c2168c82340bd8f8a19842088a85038a07ec3bf875d017a0f942cb861f109e1f0c2c084351f92469407280bf1dfd02f65ca8c0d09e606542d58ce28063052415b8a850ade33ac37c872d0bc600c413482ef0c32182c2cb864f0c3e000c42787c30c920bac1fd8e0d0bc2103a018c6f90e5a178c33087c503ce2c6c1758fc9082200c41f285970c3e02f48ca88430cce40cc1ac86b509020e046f7837b057a109c0688eff05aa075c79e80d702b605341b680d51fd200646a1811f039900c61758fc917b2034477f81d71e7a00c461d848181d647a2018c411071e00ac1088fe10f761ef47ba819d034240cc838879f09023b3c8098359214a3fec34580308adf052437c82b70bc62a142b78ced1812160c30481e7163118262088401004e0f3405781cb0226099c00c80cb01de0b5c30b458399da1f143048bd48adf16bc37c85e30ade19fc0f385828cff16bc20884f50582161c175867f07ca193c1769195071e2f8233fc411181a30ec8f7902d005519f606580188adf1be439685e30cc21f142b74583963a2b141f282ec83a70c0c0e944a385de09a4830829d076a03ba1adc5af0836050c35b905506b621641dc9160856f32540a48a85056e33aa1a8c08d062e31743518cde856f128c349867c818b080c2ff83c9029605441a580a3018902d63d38795206619b42c18229042a168c15b83b9016a0d4409c81dc8cfb128c8be867f070241e458d881b03ce2e4c33e8c388cff0bac38d84a322fa104433f86b917262c6c1f184390f7640cc34786a3062e3382347cbe91a261a3a35ccd8f17251a8e20890428947128c675469b87020e241c78c5d186e19f62148d36894719f42518ed88cfb128c34d8b931b1e206c33e469b8e3610448369205240e48a40898097014a0ec45a08b3516a20f84329802b0f7e4842251c1e70df21cbc251469383c22e4c33fd17d03ce2c6a047c66d05c61c6c132867f011d1a3e18b8c5a8cfb1c6c5d584110b0219f4605468d862e301233ec7bd20e21eec819871b1a2619cc5eb808f8ca6023a339c317162119a60468b928acb1cbc1ae442d8bfe033c0a58151057f028c0774149992a2a1415f8149085a1594675461786c20b0466a8c37071e08022b2c64f19e110b62b285e30c2e09a41778669172e036e157842d01b519a617782690c32079c58f461799ea0f94677863d109e1f0c2cb8c0f081a0b8c8ca8617163e079c5cb808d0712318a30bc2c1005630f22b2c56519d505063d58140881f0f94207919503ce185a324c40f03ce00ac568462b87122d722b2c01d17261cd42b245cf8b2e46522b2c40f05d633c41f28597232a41e40f38b1b058230e2188c5952419052615f8a850cc21f142b28cf519de178c3968bdb07ca165c31e8e7305d2213c3e18149181e0c445cb82af18c6386c1c4919486232f6c17483e5081e079c8ca802b163e0e041c48c3d00c2318a0a4c3e50c7a212c3c888430da2) (ReplayFast.packedGroup 6 0x363c1268b0709c62b92126cb0305da2c4a0eec0fd164d059e0fb8a9303ea07dc0a4816713b604ac26c8a11141e02342ff824d140d059e0ee84d9009607dc04685ff0272059c3368a7d14d2138c63241678096099416d83e1081a059c42a885710b2217481a87430f361f0c8dd82b5219628fc533826114c9077602581f503ee279c8dd88432066043404684a4829327cc09584d914ee2a0404685ff1492128409c814881fb41348f480ab014a03f20aac1dd024a07740aa808503590ade09a8a2c85232f442a08bc284e704d44f84261869206d2126c139037f1adc0a4c34d0fee06d2021c1490f3100f6021803d01dd063611286611ea102460df86d90862430c0c6883d01224412120c54b0bd508d617c8413063908961fb836e834702140d182e483b7367c13f41778e5200320b8c3e904ca2014108865122d104463c8884b100901a60ed87bc806308d4008817700620bcc1788bd9175a2f1c5d18bd517b60fac17685af03b22cd2018c171046a0b5c008803105be01a461d8c2d183e30f41f28597064a3b52034c03105be05dc0b8823505ae004403482ef0f8a2f645e38bdb177a0fac120406980620b7c0b9823500221cb40b882d705ea01a41078291044a34cc186808d073e04441268d16844b00c416f80110e5a0bac7f0406985ea00c416f8171046a0b5c00880691a660f7c11287bb061a023470d824d17fa330462a80b5198d093670d83df044a1ef481a87bb0022093467a8ced181a02d4630406980620b7c008872d05d63f84175803102e600442e08068849b193c2938cd503e20d8458c417782e208d416b801104e619843e2817705e209341308c3b185a2f8461b8c3d07de115c8dd4261802209cc3e2866104221ca47ba424da29a3cec0068f73088e0922125cf75088e3d620bbc01104e61f1433080310e5a05cc16f8fe1073e05dc7ba8211187630b460f8c3d0d6609062cb8ed482ef3f1c7b9914d1e3240747678177049a3cf41b38fa482e308d40088711001a178a07dc00f001605c2048c09101f508d600e80ed046908f6120824b04ae08f47ce424b9eda092c7a342419fb23d641208f8a846b18dc15b8011059e0bcc3e2866105e2096410f821d0b92002c11a82498652092412582611d2d09267ce82491d890966196825904aa095c76242599d5609647ec432d9eb23db41308e88856f0adc167c03102e60b3c00882df0e6218d41d48fe1061b0cb4186864f16f207ac639432d992607ac5c843299fb23aac1268f8a864b30ec3278c368637151429f8cd0861b325c0f58b9483233b140c8900a8613072c2d042cf859e0bae018817307510b3e00882cf05de0a4401885c102e601a216fc393072a307a034c7310c6a385c4128f5d1fba171c12c823500d23aba167c0110cc10a2e056874e83f705cc145405780ae0bac16f8c0880af2fcc1708c92802307ec0ec801122fa015c0b990ec857b034418682ce85171f6c10441fb992a015c008917d03f50a0e0a68b9280af004401882f3150a015c228839d0019015e0188a850506015c1ce801105e641941e3842300b6100c0ef811522a60cb411d8c5f19d6302c5c98ce10cda0b84114835a847714bc11d8083014508ee053852f016216b428b80a2822b100c3768833067a0cfc14d811504ce006404180cb01dd015e008828b015a100c0188a8503be0bcc02b8269084203440318d6f002e12ec261823b061214442b886f6847709a436b86470cb21bbc2988003219e0c6a02bc0310516025c388828300ae33ac01881d90022100c54281df05e60a0c11d8c3918162e4c1f4866d23de0af442a82630eea0c9481e8cd6864b166c235405783b21c44675864700ad0a2e0088403051600c45428283065200441799153054237c420182a303b201ec31b835d06a20c94675435d880602140418453033a20dc37b856b0bb90d4607784c509823fcc76387c720010ca6388864719d600c40ec828300af302c5c985af00ad0a0e141803086130bcc1348dec8507004417982828517034425141df85e619020eed21f0a5e034a07ec34b0ad615a40ef81dd078e031c069844101f908ee1ed8010839b37240d540b98612045c8c640b7817202dc11d4109855e302a02fd205245243a42ff401199d62f5c0e6805f22b61c441fc91eb00220bc4320916f05ce0a2c61c821118be105c8b78c3905f20f9c369838108420bc40ec80d1172604bc77481b903ae042478e8ce102b235bc1318cc30ca6476a145c1cd00be0bc4141c04119e504be357914d01dd036e2e5903f23dd017e5eb8c0b039a036c008839d0a1e357c02f801101b6481c62f8b1b057604bc3cb405f98162f5c06d81cd00220e7420f8d3707f23c5c388920700be2e4c58d91ef10aa04be838828a80bf004406d81cd073a017a06dcbd7181630e40e681d907ce0734008812f07360a0c020826505ba0e0419482f904520d442e58b970eca036c2d68dd486a308441f3879720e209fc3298cc286530734008812f0736317a141c1cd056e04be00881cd07f2143c097864108921144211871117ae302c1328cf30cda30e41f382bc825f2f5c0e681d9025e0a0c61c8c0b18be2e4c0dc8828825f2f5c0e681d907f2004433190a71e2e1c4420f828305ae30e46058b1b07ce106c3368265025e1e2c145c2d519850a0e0e6805f8a1e33ca008c1cd03b2)) (q (ReplayFast.packedGroup 6 0x3246828227861e143c393839d22b607e20dac143037d032606481ef03da06d40e8d20714b106d668280c983da075418781b503f23e8c2cf84d905560d6c0e8816b0d9636242a880c914fe0d8c79981d71de906d60ea839d036a1a9c6e6822d06ae2cb41e3827a836b481c0f48b0d061e45bc1968453240e11040f48455059e215c42c87430f362c84132841903d216a416e866d0572075c15a81b5044e1ad435b802515c9115690381e91651114e187916f022911060f68a1703d211021a0d0ef0d1109ee078827b068111069038ab4886f07f43c640618732018212ac2550bee3aba12ac2551be63d7212ac25509b63dba1a0c4930252373435381ab068203ec8f341498d9605ac1b18149148d10ce51f8a0723762922216cb210e3e2c9a214cc650e3e319a195c421051d05e62e9817906550f56002833c82f305e42e9437d8b1e162c4f342cd9d3e117421b837d05990f0e6a9861520b23f12140c28114b90d8e2748a9283f304541a880f3026a1b5428484d91b12154409a81f907aa118c1b18729140a10140b583c31e690f5609a81f90c2204d420781e913e2103c20c813503f22a2c549917d14d6060450b43638d8228120fcc429084a103c0f4813503f21c442fe8ddf13e107e6214840f03d204d40fc836313e23f7c17985a50a1213646c48a8b152229ac19f8a1686c704d420781e9085207e4284816b13e2169428484d91b122a2c5488a4714d6050c170833f06c60bcc50b41f9884a142439383d503f2377c2a88d8902d613f479a4429881e10460f7813514b1103e09a8a04880b0fcc30e43db9706086c59943d58e4e2042164c2c914b10b7e52782df14b90f0e0a18a4686c736242a88f2486932e643928b6a847708ec0f681e913d508ee50081f31541082609a8a7e822b04541b1835101e62e2c0f681e9041229fc1608b1484132e2c0f681e9041208ec58a812123d202ac15690ff23d20e741a4423b971607b40f48209240e2c52104c4190b52284453e89eb09b2299c11d8a8104120cfa11dca6714fa2844032845b03022a0a08ac36306a203cc08a83d4845f07a45934115845e0e7411d81e907b604541e18404822b08bc1ce83f3022a101611d81e907b608bc1ce8285075e2c840f48ab503d210640c08b2887b708bc1ce8285084a158c28791f920ca1c4416b82f30cc22c9c59085b31bf62ad43278265077219bc314820f047908ee117839d07e608ec20282f307b643fc2244405847608bc1ce828516722e64553809d07522e7211dc22f073a0fcc11d811583be0bcc1ed8115089108ee59c822f073a143c3028b9f083606045cc4115878e0f2408a828b04760a8a1eac36307aa012c0f48b07073a0a12201c35516410fb639482ac87c733642a08cb0850b14bc09091e9014a02ac1ba80b1010606aa019c0330c96193414243db85e611421eac0f316f90f0e1798d5887731d0410d43b1810a183a1d4c26505ba0f0c10d439f826a299a1caccbb0a823292159c26505b20aca1c9ccdd0a8232d21c4c13514f90dbe042801886db19441f784ca86c703cc1b6845506c62e640f78c9a86c718d4392836286db03cc1b781ef17160dbc1c481ef03ea1cc41b68aa687130dbc0fa81ef06b62a9a1b7cc8d06c61cc4745836d89b2012c29791e901560dd423a8083064618dc1b3c48500f90d8e1ad8e8a86bb0fb4329809d0e2d0d6e903804a86a30cb45f1433f8e3e156a196c2b701e60cb436f833f168a07a45648121065e443416085ef17fe300c04b8ba70e7e19721a4c0eb0c190cfe0798b4503de2fd2196c2b701e6304c90382c5968a07a4564414982863cca0a2c2c5028903ce0a480f303b22fd2083c727020d0ca638f8c4081e70764079432598861c6461f40f381e6052461140f3803a03ca07ac3b901e90c36170862d0d0d03ce0a480f303b232840aa85a70836152439783170e921bf442d87e7061a204463c85c3063b323429d8c6c861b169c20d86fd10b61f9c18b80fd0f1a150c2e142eb8e32060616e818085cb14d4586418b8bca3112079c14901e6062a16fca090836295c2558180859f00845904281869a28ea0c5c1d914b1059e07986108293059c0a481f515aa054606785b9040617fc1de814b02a20dd4035855d076102fe09e84f5079a044c2b680be82cf00740a481668303169c33686531089059e0798a368293052415b80fd03ea2b220aac42906060e640c54149803a10cc0a484b502ce45f40aa8180849b04d40fa89f482ab059c8be84330b4e09340fa872f16422044010852b161a216c3f385c30a6614d40aa8b14849b45f42da416782ce481c126818084c31b74342424da40e169c0fa8b21160e116455a41dd804231941a68b12830307d45944167886612d40b381351525059e21981f50e5e20440b3812b050204d453f8d890aa2291c36586b7202d059e0fb89f0829310cc2f181f5029203f459480fd0b4e07741f28b2105da2c1a0a4c1f503ee052454a89f50b1a0f9409584d9151e2a0c53c8a6f0b4a14d48b8863c829307d40fb81670866169c0a483e50e5a012c126818109b204f40578d4b09ea04640c485690ada034c6d08d2909924104239807d14bd09364f782ed13cd059e21981f703ea059c38e87230a7203f454a416783ea059c07e8b2902ce03f40fa8ab503ea059c0ee80fd0e7a169c07e81f5062e) (ReplayFast.packedGroup 6 0x7440f4806f07f2005409184250a1e1c9c1cd915b204234940ee412382462ca41cd841d030247ac564432d83a2004c00a8b5517161694182c58b154e040c5c241d183a20c1400a8c2f197616a432f8ccc860b0744009801516962dd45bf8b770b4a197a0e8c1d1002601bc5be8275197e32ec0378065199e06d462b42758cc60d3a0fec015015507460e88015002607f4117c1e9160d07f65aa8b8517162a9c5ce810b03f9074603783f9002a029405581d1084a143c393839b22b6408469281e903bb2b943728ac883a316a46ad81e916422ca4091839b23d6006c5644123961a074458a40ab83d22b52052c01316f901be0528bbf014a01bc009822f04ea048c19181dd015626320eed1bb10961f9442687e70cae0cb42ad87070b52025c9098b628247004c052822f04ea077418e855a8157048c88d80ab0a1509d60528c76845f004c19180a518ee327c052806f2372481483680ff012e022464141dd8b4a16a45b241a38a76156a052c1ef03ba07bc037822f00260c140528b85002609d40d191bb109a1f9c42587e50cae073a182c01300de08bc13a81a3237621343f3884b0fca195c0a7815906ea484c5c281cf865a0c8a0d1c30500262e72052c1230a9613340e7911b035e06b41df80a50106068a196c58b08d242fc2b084ac860b07bc182432198660224614430580de4814836809701fe46e413a8013059f2e145b980898b1611a42a082cf1016170c2b0855f01110b3e3f087eb0c0508be0f7806f059e048c88d8097060a09d4009822f06422e7213ac01303de2df2117c30504ea08ba182c06f23720b3e0f7801316fa2ab45c582cf06090c8626f8b44860b004c2d285e6859f004c27b806f002a41b404b8b550b4a170c40590711732194c3a642b988164372142c651199108be0f7806f00260a1409191b922361cb4330822f17320ba432884b2845f08bc5bf428583de004c5c784f705720a1455685c2850b13dc1f0880b206a0a145ce42b980de00542b242ada17e0c8a142c01504361b9c1ed869f16a509ee31683b883bb004c59c4153802a2eba064c42b06fd02e6009801516a901be7418013803a004c03780b903c202340a98bb701922fb20a9c1d91889032620d818118c902e600981f501920c140468ae480df004c06481dd18d2488403781530736030c05c836f0a6d0776009827b011a3142009c0c9062e0c1414282ad002607d43194013882e004c0ee42ad850a0c5c13d86708027004c58a4285850a0ab43698417069a215415c81b703c203cc17c83e90e7207645fa8265177d0ae614280c9060a12c2156c47b050b09ec35b834d10ae1ea40f080f30d56201a13dc1f501920c1459441f7870a19da096c3df025903260a880c8817b099416d83df070602f40ab83210f7a1a648388a030c75032600e80c904f607d40fb81d9062e31f20fbc27b03ea032414281d9036e005460d81e1011a2fbc62381f71a7d0a160ec8c8684f703245878317161609ec0ec8aea84f700545668aaf07ce07840468ac115be06fe16d812d87061a8a064cd5b025a07d40ec8015019206fc369827b03c2080c18b808d081231c45dd8bf108ca312213dc0f311f630720dfc0c9062e3242064c5a50a6a3284064808d0bfe04e40df8c451766040e0819044825b02340f08d5b025a080c18b8409162e07765818ab115860604589412d8b4a14d4594812d0a1240cc1a681dd157102462038731012107f629a849683ef2ee43568c46802b00542c785890b1607dc09a89e709b229920fbc0150b0e4134295410d83ea07dc08689f4802b07f409a8015140a07f418781e103f107de0fa81f7094a27d2104c5470a76294a0fec30f0192005410484d923d207f490386610286005459c8b7d0e62025c11791bb0cae1c1c426422f97362db432982e9096507f629981fd1559082600a814313f907b655281f516d1062e06880ee82870c3c0a181f903c2062a0cfc809101640cc81a834d0865062e0a18015081d05261ea8d9a82870c3c0648015173200540a18b39061e45bc08a81490b4a067a0a1c30f019200540a182271739050e187916f022a050c0a4c53b0645050e00a8b99061e45bc08a85a5065a005400d8b9e8193078407940158b5207a40f681ef019200540a18a0913c6296c26c804b149e294419f8a56828707bc00a814309b216a40a4822f03160822117c533086d08260f78015177d062e2ad8c768293005406481ef193d050e0f781e915e6005606481ed03aa0c3c00a81f91f46136417882ab0cc2012c6c4855102d62a4450b8149148a29a41c4865702863cc20a4c65105ce3eea00ac015084a41940a4812101d644320a4c149061e45bc08a81e90b52075455a83230a76100a0a4c0c9045d00560a481ef03da29640648149041209ec030872b09b207540f78661050a1d24365818b002a32045dc865119090a168f4852f050a07f41ba81a90c6e0c8c19883668317198420e85a90e921b2c37e801510aa40d40c581b5191e0d94645427b829207bc65042099a0a0526064827b09b207b40ea830f055a07e415c804b1b1215440a482088573108439483aa855b048488680ab07d909ee0f681e913e20324187916f022a14241ce83f303d207543948f1723f20f1c0e8822d02520ab407d81cc845b07a458641d1965206d457240c983de07b4064822703a2)))) (q (q (ReplayFast.packedGroup 6 0x72c08980bf0ada15a463b801300de006406580ef05ae0c8c0c6864f1c520264425418d990a42fc2a084690c5a203c3ee8745093e11f4343412d805602d45b540bf802630645a48c251842306c2d4864f00de006406580ef05ae0c8c85f862d068102d6019802b03de2e64009917d015e0b04047908b0802072c05a83df03de03fc27a858716fa2d1420682e3064602fc1c78438817f07bc3de87c10fd640d43f38193170e15042348197055902d60f78b4b169a2d4c5ab864f0326212c42687e50fce073a019ce830057004c01680d5017e0074046831700562bc455d8af715b22bb433682f903ed00ae009814d05ae080c2048317011a007405f802d00562c94589812d18c900ae009802d07be0c3c05f80d50066162c0158b1715c22b0c1db818d016a1eea015c5a503a214ec2e188150f8600aa019c013017e00b4581803316120d3456e41d195b62bfc55e82e30259068e2d281a2837b1c4c1b641b585e61af20c6c3df05710606025839e82e31c7c85b415588260aca0a9c6eb03f5051e2a3831a808f173402341358be63422097c4b51b3101861608060822b15d4542410b80ba0df2081c2af02a903661fa81de817316f454240b3861e07e204dc30f0229022e0b9813480df029c133405d82e609ba019c01301aa2afc17183df10ba1f0c15c808d15b900b606a80f2802700b4019801303d22ce2016c03300de00b41978ab4806700cc0f4805d00de00b41978b2100de00b419782e70116194410d884b15fa02663a28dc0811701bc016832f164d021e3168cb280bb01bc043803303d2004c1918099005a005402e846f043a3dcc10f914d0116002c2e4854b09121ca403e405d802a01bc016832f0132026c019863700b9026e5698ad715960b9c13d409980de00cc016801507f2166c8e681e90c6e0cbc56a805d865e08445908b2915fa0b9c3168f4f0baa0bc43368ac88067004c5cc803300ba02e4037802d065e004c5ce82e7154e05c45a24033806601bc043c087005900ce0098b9900ba00ca044c2cd0645017603782f1002a0174068812e80bb02e40098088806700cc05c806f005a0cbc009805d173a2a9c18c8b4480bb2aac5a38ba105ba05c2019c0d900de00b405c83e7065e004c5cc88dd173e2a9c5a285a7036e099416e80210cda111420d829510aa216417d82fd20e21e6c15a805d0dea02cc13f822b0136026401940d9805a166c03783f90172004c00a82f1239a2e64044c6f505ce2dcc31b817d1e9d00b60168bd10112042c06c85a9005a0a4432f8bde8113040c8368097240a03fc0168bcb01122f0a085c02d02a5040e06c81e9005a2ad2071c14723d50366009802d1671035e0f48b54805b01bc071802d002600541ca83e30ca6035c3308103186603641c082250422092c0c640d9805a0054009806f01c60e541f1865301ae1984081810b0ba20fdc29991eb01b2089431b85df047903661ca8653072615343038c0281af00b41f1806f01c6004c00a8065032a4814914906d08fe044c1ba86370106035c1cd819b088e0e4c2d383950a66194c30381030216174460180d90b621214243410b8a7632a206bc3f70a6647ac0d880d723ae3612071c0e303d2042c5864147878206d2085c02d0026040e2a0832281c7004c5c2802d002615045b9402d81c600b400a806f0cca004c0818661044a042c091c1470b5206046648cd90cae048a0c0c651067e32ec091c2110245051e5cc86f5170a1944091c69f1ee1042e00a8013187e2d5461785a90659040e07180130206042c11685a90cbd042e5cc8aa7170a042c1bc855f06a9040e009801500a9038e00a802d1882038c00a806f044a198467b8ccd0ca608440c68f75088e03b431b825881c7004c0168f80815745c437340a58cae0a1202ac0ab16a900b603783f90206005405285a9005a01942d9842521ae1c9c020828901c6456c8108d2505ae161c33380ab045e07a402a8c650dca2b1a02ac65304c100b600a80a50246481407f906d012e051c2d481b909f6060420e802d03ba33640448cb0805b1b4c1f3806f240a00540de83f90dae332413a805518ae00b42e18bff05f2202421087ca8303337466780891969051e1908c2e824702940a380a5024616a40dc806f07f2356c0f48b290da6107458386530302170c564880910160bc48f59033070245ec18a866704c606d606890fa824707f4052c013014a481483680ff012e0b3c5be40a580de004c052872722b62df45538b9906ba2d12052c013002a2d540528b9f0b4e0c12081c12303a20d3c2d481030ab633da081c12302060d3c0da81d10b52162c2e1880b20e20cfc329806f002a063416b82f107ce0e34609418d84220b9c0c6434f82460744009878f0bcd06d609181d1002600540da85a9187e0cb619f8c408207048c0e88013002a0cb408185a903d20d3c19f8b26869f156c5914103820616945508b810efa2e32081c103154a0cfc55441038b160d3c0818b86869f1df419f8b82865b06d42d481e915ae0cfc56941b5969e16945ab833f16a5048e00a801300de0744091834f00ca2e3c1ac832d19ca01bc0328cf919b206d413a8c6486b330fc902906d0b8a025c03286530e0e216c61a8c43186606d41ac8607182e1ad41a8839b06f50d3e5aa8b99065b41b404b81dd8ca61c1c3c9874c8247005419680ab028e) (q (ReplayFast.packedGroup 6 0x1c2c15d86b50085016e00a8ce680ab07a402d82d9156900ce0f48032809b00545c54033802a2c5200dc12f009a1c943888635003600ac00a8ce5058600ca026c01b002a3234161801b0c6a1c440158e8a806707bc0f640158e220054019812f22b61802019c751002b015400a83af009a184401981e503b2181202cc329187d01560268033002a142402a810704e607cc36d40558bfa07cc216404b85b2012a026c055006600541d781d9009901563888033002a015478b87fd07f2016202ac711006610948fc8015003a015400e8015058a00cc00a8711003a01641fc842523f2010417990210a1e0e0469282d7002a016c0db83e903d22ce45af86f5045209946dc823501d620fa02dcaa715ca2ad411482f907ce09941088db90ec90166216805183d212ba026c1e90c09012e10882650da2104c17c838523b61b8418f4033802a00cc392871d03ea07bc0f6801d164900ce00a8e85069200be00e812e805b3c7478d82471e3d005600a802f00ca00b40b3402f803600b63888015005745f423f4015802a022c2fe40158c020054388854f07ee10942f4832f1e2e17bc00e91f90cc21b1c2f68665085208946928535045200ac6668c4119ee08443298f4680571c7c0918c3e80370eec02882c8802b1c445d8871104fa12d2009c08b002600cc015801b146e004c0458015017200bc016401b8116004c535802b0026022c00d85a90096013402c8a8b142e13c419f40338026022c0598a370116004c535801300363e8c009808b005a006c2d4804b009a016401982b7142e0ea419f80971972362202cc04d07d6004c04580150172006c2d4804b06c236241c380aa809b004c0458015152100be14981428057006c0f4802a802b00b400a872700ca10941fc801b03aa004c025808b03d2089c1468041089a277c4f382f30702408419c86530422092c8ec8287217203b4412861b0646154c16640158026006c0178fa322fa00540ca808b14d6006c00a8013005a0bc40ea808b006628dc50b86530d860a1c4128087064500ce009808b151500be009808b14d6004c00d8fa322fa022c516841915262a2c1758a16805b004c208801a8057004c139401b805e00cc0f0802b00360074009808b005a0134059804b011636242a8872b0cca175c80a404d802602cc02f401b803a004c045804b009a016c08a808b009602fc2d2882d00360262026c0bf00b214d40fa89e8805700ac0f080338026103a015c013081e004c045802d03b20074009802b06c2028405a804d0b4a00ca05ac01306c2031c050804b011641b4902809701fe02d45148a11017a290205ac013014202cc025808b0169031e04582df144102fe52981f513d502d639783a30a2a0d8c6e740998116093452e405b93ba07d4510404d8096022c5148a5314222a040c081751482099432b82db00d900ce045803314de298c50d81a3152900ce04580b9033e170c29d8a2314c2282c5268a3d07de06fa017c01301160eca016c0b301e627ea015c0130216012c045802f005607d431882a7244608242e1880920660234140402b802600bc085804b011627d44f589e513c6169c29d85c3101240cc046810c804306bc0d880830201004e01581e90026008400e8b728027008400991a1004200ac009803305e61094832804d005a035a026c02b03d2008400980330c6e0bcc06c86970d92013429d805a809b0084019801301b20bcc36486970c6e013402dc1d916be05f402d8b8a809b0084019801301b20bcc020842507ea112431b86970d920264015858f0b4a170c40590351c5236543238b7d107a441429280c70186052c1a581a1033a028c166804d054102665ce8c67220a1f34316822903423e6202dc2e1045213747be4033804200ac00e803280430084009805b01aa0c8a02dc021196a016c009802117f60c8c658866d01b2314c179802d07a2108c17c8cab01e20e0433b405b804200ac0fa8c6c804300ac009802101aa02d4009802101aa09a4177802b01320fd406c90af00b6108431183cb03d22d7c05f85330a7615045c58b850aae07fc0cd84c6817f105c01580130b4e163c2e1880901a240cc8d784b68133004c01080d5006600aa010c02b013200840ec80b583d22e7a010c02b03d200ac04c81d9016a2e64010866d10b21d1418640b583d22d1204cc02b013207d46504099805600cc01581f50b4e00ac2c78bf51936006c18b831c806707a47c6402b802600ac17983f501322c84015801307ea0bcc0198099804e02bc0e5833700ef03bc089806f0cf900ce04c80770066004c01580d907ea0bcc5838b2715ca2b241f58e2905f2210c81987a700422ca4212844907020b841a9881d0d6a205a04cc013006600ac179910315a901de0198013005603641fa82770c4500ce009917d164200cc01580770132004c8be82f3008203645648ae5165247bc42b87a905f210641c282291a8203e204cc013005601dc01985a922fa0bcc1a88b070b1602648f7885b0fce170c56a9065073a026c1e3835705c90266009802b22fa0bcc0208b2880ef00cc2d48013005645f4179804101b20fd4134842101a200dc87d8d6f1a3e01dc33381c3079618dc1668533165245ec42d87e70a56170a019c013005645f4179814d154d00ae0158033016a04b464d85a90026009c8be83cd015e0b0484584f50802) (ReplayFast.packedGroup 6 0x1b2c80f8ed104be3f3a044c0990e6218d402b807b1f89005e04c803105de0bcc1cc86350e62005c0d081a90bfe022489082310466002c31b85c908ee045a044c2f300620b041cc8017034e0bbc014401785e600c41cc82c105de005c0cd91d700530264398863505ae03ac072863700f63b8c78a8f9f1df6071c11d812d01f2046c08583e50562207200bc09905e600c4398863507f603b46d581ad0bfe18dc03d8029002e04a47658e69026242cc24a832280b7075c0f14009862e01bc004819d0342053c02d828d0112427402a408981320674058814f02b2028c031815b0be20a842fc85bf07ea0e82031c3fb0516085c80d8ab680b701bc00480b1033a056c04c803105de0bcc10b85ad009318d439880178c6e147a004c06f013203a4004803105de0bcc1cc85ad0c6a1cc400781ad0a2e14f2007c2c1062e02642a585a108e618dc03d80291cd20c8c28c807c801303a42d8806f0132003c0d68017090a12e4260828d0012040429e805b09a616841ec851b00521c4400685e2802f03a400781ad00920c5c2d880990a52460c26990b3002e018c15080df0cf5018e2e088250111005e2d8852909a614b41b480170146062c11c40178a5a0da42d885290ad613d42bf857d0af6460c0d680cb062648541fd905f0182463a007c04901d201bc0d3854b001e0a3400b80cb00f2152c0058475062e026403181370cca18dc0894137873240bc13485ac80c7152c00584750b82209408781c2802f028c00c82a11c5e013a007c54b0132070400780170a5e134c900828708ea19942ee83d30b82209413885a10a32044a024c0e90b6202640028049002e018c14d829901de12f439b851b034e152c184404981d216c41468289035a36ac3bc9183009204dc2b584f4851b121426082be8513152c31b909d01d20c5c03780990512018c00c810f042e044a144c099019603bc6f581c382260e7431a8731022f01f4191411380f609cc1448ff520063b2424781c280c74274074806f0132018c051801901de0a2c02480d1098206b431b854b0cca0a22031c009068a16c404c84d300c6045c0d381130b421de425c858480c7134c297800f001242741a280e90b62026490085dd035a0efc1e3830b054618dc2a580df015e42642d0863f0a3212ec031828984e601ec0d28ff520063b2424780aa850f134c90085dd077e0a7a074c06f01060ec441b852f006203a20d2c07b04e63f0a04dc06f010a02c401380990042168403783b109a6021405880e9034a1de425c851b078a0f5c04d834481d303a42698085010648042ee83bf0167026c15140218a960082055c0ab05c202ca142c22306650a0e1f291948503005413fc09d04f7079c0254013802643b202bc01300ad00c6009803084ef004c315427580261432139c0130b2901ee009807a84df004c853426780261f12130c0131bdd096600987d6849b004c69e424b80261eca123c013103508ee009895a846b004c3b5422f8026316a116c013142508ae0098ba2844f004c5154225802626ca10fc013163908760098cc28437004c5714209802630520ffc013189507f60098c6083f7004c63141f9802632da0fbc01318fd07d60098c0083e7004c64441ef802633820f6c01316e107a60098b6683bf004c52a41dd8026325a0e8c01318e5073e0098c6a837f004c5d641af802628ca0d1c0131861067e0098c1e832f004c53d41958026290a0c6c0131511060600989ec82fb004c543417780262a120bac0131769059e0098bd88287004c5e3412f80262ef2096c01315dd048e0098b1e823f004c57d411b80262c1208ac01315a104360098bfc8217004c562410980263022083c01317e503e60098b1881e7004c62e40d7802633aa06ac0131729031e0098c98817f004c5cb40bd8026331a05cc01319e902d60098bda8167004c65640ab80262fe2054c00b002e1242050c3bd22a102760098b1a8023004400a409b81d2381a008c01301362c6c6708513002633cc00885e303ce2e4c6618013002233c404e84e309be042462f409b802600c458d8bd703ce0a0a04cc0130021022e0098bad17b208045e64087802619942ca8fe480cb004c657405fa0063fd4245900c80bb004c0bb405b823e044c054405980260c4202ac637011101460098c5e809b004c5eb404b80262e4a021c013187101060098dda8067004c605402b8026335a006c0130019006e0098cf0802b3254009c0130e22005400d803300560c94015801b002a1c44020803300b228dc032805c8067026c17880328083006c212802b0e2247e402c806522b62b5407980d680670cac04d402b8056059c02080330a1e006a015c01b00820fe401987110056358c2878054808300cc0208429070a006c388804308a100ce1878033074a059c020801b002a1c448608065020e08ea020c7110c02430402540338e220144015801b00660f44026804100ab18140f483ae809b006c028803307a2013430281e90cc60eba026c01b00a20fe4388830f05e6408421d82d7073600cc1e8915b07021a84692906b0cce0b1402a8aa716be2ce40db82c68067006c00a845b00ca0074019804c80a3006c1cd83810e22180421484250086420c216804b07a20142025c0150236016a021c2f900361804212871105e60bc4363801d0bde0f9c25781b90096016c83585b30cce))) (q (q (ReplayFast.packedGroup 6 0x99401d812d036e36544218e4102ca07fa01dc1d9004e067c02c8099002218d4038816503fe066404981f6804f0164038865103b20264008863503c20064043803b02ca009c10480770b26024c0d1402782ca08d41c880270402024c0fa405980e2194402481d90132004431a81e10032021c0ef8227035e0594206826500da0652024c317002100ee32881f1021604541c88027881a09940348156802300c40ec81e10032021c04c82670cc2004439685e31f91004600c81d90132078404382670cc2004404881730062026488280271e0608340b680ab0415009e41e80c3086216ec6a68031013203fc01380dd09321cc431a8058802307640bb81510021006600c8071010215e40ec8099003a178c00b81e1001205dc03c81d1033e04b42b383eb020a21343a381c90406025c06783bd079203bc14e83b50141006600c806f019e005c10185ff0792057c0b1812700760afa00cc1d900e2078400e80810092006405380ad0bfe0d2c0b0823502ee02240f8807500fd012608381d1018e07cc268812c803302040ec801d03c217fc1fd80990bc61cb400b8139011e02c400c814b02ba05dc02b8ed71e0a071c024812c812b0fec04a82a081630fec00b828b042e02561a1829c811f0fec04c80f70032002c09281688033005c069809501de019c00c4081815e04f400b80cf0bfe141c077407f8af21c841f291950c9e07c408d407983e21c841f285790216046c08a82e3081a193c1c8919480eb0e2c10d40718132006a02ac01720cd013e1038376808b16bc17640178062005c022800905e620ec26c8554802f0024179808d074e05dc00e8099002d011607680448093178c126808f03e20f9407c810b0246086c865866d0f761e9c07a8214808b00240bb804500120bcc05880990c4e005e39685e30c6e005c027404580620124022833522fa0bcc02a4045a2fa0bcc02280558c6a18dc00b800f009f01ec7ee4045815e01240378031087e032c27a856d0ad215ac08c917d1a9613641fd800905de0bcc027818900e201540228bc9226a13248c7800f02dd011603c84bf00ea0f2415280450646051c6c840758e621c3202ac72d0bc618dc09a807b201d013e024806f006210fc06584f50ada15a408c917d015e352c19883fb05de01d42648055003a13e404082a4809300c41fd917902fe061c018800905e6013c3bb809922560122027c07f006205fc037800905de0bcc0758099107611cc046801d009e475c39685e300ca049c0a3823e80ff00c40bf806f00120bcc10b809910760074093872d0bc6019403f81471d8502c610283a6812b09ac053809509521562043c087025e0b8c11540ab8e22026431a836b080a00c2051c72901e202ec227409b8e520a3a047c1dd043e07c40be408985c6042c0f88226810f0b741748106810702640ec801d0012178c39682670cc201ec273407d9b9206ca03bc65107de102c174838b2329018e3cd83ac80bf02640b34041809a0844021403983b2012a01bc2f1006500a632d8b310ca22dfa002c3d3000a0cea013cf03030a3a8a010c177002f00540b9825903d60234025400f81321cc2004c037001e009c00b801107f6009c0a68021001e00dc0048099005209a48d083cb0e5a178c12d832308e2017c03e4029804e005c0a68021006e002402b80390052010403186370d51018e5e4827900bf060c14b404187f642740e98472807300dc0138021001e0102013c037013218d401b80990e62009a014c11f03da079c0e7402780620b041778021006e002431b807b1fba009c04685ff018a475c0928028804f0c8c1b8825517921a52010c037004e02140628280801f002403785b1001e0ec429780310135003e03180170012017c0378021035642cc18b8037013218d4398800f04e6199402c80871ffa10d4032803908d207da007c0990012017c0d88037001d018e004805f036200dc04c8031001f18d4398800e80bf0024037809902b202c404280ad0482017c01881251066085c087861280bf01bc00481590162021412080ad02b600dc04c806300b718d43988261010d01162e08824806f0bcc1fa80090892109422880990e51005e1e68027015e100403b81ca8013002400b8089008a026401b913501ca0364006918f0145011604c91a1011e1ca40068010806f022400b814d001201bc04c803701ca01141fa8083010a0ec441b819d0352016c06e80b300f618dc13685dd050a133c2e4866504e6069423a848900be02aa02dc07b0c6e037c2ee84cf0cca016a06fc07b0c6e0f741e5850300b709cc0d2900d1e723be402d80aa806f09a406880370596109c1d040458112005c0a680090c6e039406f80450183035c1708032808b03046f88223064601143c1827881cb026400886350e62015c1b0805881bf18dc0448017029a002404c80d9001a1da4394843d0b6e1c3c03d80c11be217ec19180df097e09e206fc0df1d2a3b1411d80e505c208a407940e58212193c08640df848a3e4c24784bf1f2d030603d8d6504a23d141228e8681471ca42db84ee8113005c04c839d0c6a1cc404480a30c6e0f0a051c089073a005c04c86350e6201bc1d8819d0c6e01ec6a881791f8a135410c82bd00ad02261ce8399002e0024037912100820ec40ce87571a36354406886210ae5010631b80990e6218d404491a10082) (ReplayFast.packedGroup 6 0x3600480990cc2099c0058049000a00e400580d7010e19e400a400b801605dc1fb806b000a02640069065024210941f6400d8132002c0bb80090cc2099c19786370cca09cc03d9018801705dc04e803704de0064004804901ae026400d804d0016008c0128033008200ba005c0090132099c006839d22de002a006c0370096014420a80490012013406b80990036201442183f10da2010c17c807f0f5a00cc1318099001a1ca400280d10cf243ea00cc09d006e0062005c637000a026402782330462172404f800b04420072027c63701ae001424e86a91b2e01947ce8fc104863f62022c1e5013900e60078fc880430124002800f00420e9c7d64027801e0124002846d00ae009c2254035800a02648808054806300dc41d4015806205dc00a8037011900c6002809900121cac2f180d70cc2099c00a8fc905d20132014c15b21d1009e0a981768003009c80e8ec51cb600040c78029030a06447ec8f130a46154c39485550e621474241846080570794025402982f63cda012c0050c85006613d8014802f04ec0284011805601e410e4005806200640088061020609fc0024011800a035c008808d02ed001600b804d0132006c00b809904ce035c0188019000a01242c983ef0dd2212c3c8802900c2013c012821c8053013c00b809904ce0124002859307de1ba4425879101ae004401880190606135c15483ff2386083c014806907e60e5c01c807502661064341807700e6199c2ec90e6805300c41fe80170132099c02480050b260fbc374884b0f22035c1ff820f055205dc42487ed00320c0c02c839700ea0cf407f869909ca02440f74019803200d4014803703d100a601a802904ee00de00880d68053005c01a8071000a164c02482d701ae01c404c80110052092c14140358032005400c801701320014024801b03aa135c04c824700b9006600280490132005c16b803701ae099c01c8419010a006402f814302ea02d4114866d23de011403188588033024c00c8593037a02f200cc09307de099400c84190372164404781bd237619bc40c822503f601b44218683006a1e540dd87ad0cd601f2049c1fd01b602e2047c78b0f2240cc42591ef237602e2042c017009a001400b809900920bc41338661003600c416b803704ca035c2c983ef0dd2212c3c883ff041e06e4368841910861eb417b842500020fcc34186670b6e228c6fd870f088e08f488c814880fb055417f8301016d01ce341866d011d013e01b8014804b0b5404e4005805600c426c80d70022001401b8280800b00c404c8017055201641f98093073a04a4002863700e60c0c78b90fd1b92368c03e81cd0e521a940128373068d009618183f3004a1d4c02787051b8619142764073855201640188093073a04a431b801707e6047403980a1099a152c824807d01c2039c04283b1079e141428040a1802e00c408e81290142361422f80e101ce129c1d840a1802e00c409480d70022026407681ab01f629c41338248812700c406b801109b2004a048c05900620e5c04c84050e5216cc3628236811f02fc0c681e5024502360f5804a80cb18b4032408b89360192044c48d00c901de1cb8076809f10ac0274083880202a2023c5db008d01ae005806a8103005c1384005878a001202ec05d01ae092c040884f0f864672040c0d703260124133830703f101fe1f886d10c72201202cc01705e9012601380d6805f04441ff402780b21c440068711004e00bc212828f002e017c01b8099084a47e40be801101aa47642db86670e161ad4202813f03f9009e0178711004e00342129083002247e40094027805e1c440088017006200dc1788027009a10948fc81770096026420286611a4a0934028813b045201240b58f22805f0264017801a80f311a403240778606107c0a2407587e60d7a036c2130d3a19540ed406984ea074202ec3e507de04ba02cc0990c69012621285b320d61c2c33386b502820aea011c023055600ee04c805c805f05c406b40238046108417890830bea3ab4009402380460bc4381802f06d2110a017c02305e21c0c0714027814a0132011c0990036008c013802f0dbe0bc4213803b019a028c85e403b87360714009402f8bea009c0e280230736004a013c02704fa0272013c6df10721ca200ec01d004e3d4412e8f6c804f095c1278fc080470bc4213883901e100767d58fd904a63d6200cc6d30da202e2008c1d90032009c097801100e200bc011812d0256023400e81d103e607fc27180c6804700bc01381d900e2006409783ef03c2041c04388051086007404680c7004607fa017c1d9005d009e0388721004e00ec0248059100a07c442190330106065c689801d0319016600c804c80930274008807109b201242c9859703f1012600880fd02ee01c400c81d903c2021c390803b081a02340248651004e0f943748077108608bc8198d13003a07ea024c3e501322ad40ba80fd02ee099c0a1838b0b9d00ee0f08032804f00ec0388027002204ac39081f102ca086c2bc8076807701c401386510022020c095872107ca07640f08019010e06041138599081a00848ca4027810600641168011003204ac0f88ab4802307640f08019010e026400886350092009c116822b025e06fc206839103e2022c0498ab4804f076404c80110c6a078403886d107de19440138107033e)) (q (ReplayFast.packedGroup 4 0xd8400040078006000400481730132001c1d1805b06c200c2003c001084a0154001800902e60e92001c00902e6000c0038057004200440058007000600040048173013200fc0134011800e000c02b86370092035c00280990e5a01947e2400b8032001e0048173006e004c00580050132001c04d83c900020fec05781cb066a0202005c0350001001e0008009006e012c00b8011001205cc01b80051fbe43cc00580010132006c04a8007211a019c077401b800a00048638037084a00447ef8035001205cc0b585b321e60a3c1fd8099043218bc193804711da007c27f867509dd004601b8001009600240088017815e0112008c005084a00dc000804b00060fec0048fdf006a00340e584f5066a15a46fd80170c6e001401680c10c6e0014029400d813a002401b802a801701bc00040038002468400a80012342000a000c09904ce18dc024809900021ca4330807b2039000e2108099000a026a000c00b01a2001436c842f0cf22ec441c82d305a20f040058005001e47ac84880ef012e02643308003001205cc31b804901ae00dc00d804d0026087432e80010022022c044859d22163af2005c09904ce18dc0028661009a002c03d8fc08017035c16e8032801305dc00586370092035c0028099001a00241338661001e3f2481186812039) (ReplayFast.packedGroup 2 0x8005000600ea002c01500030034003842b000600040048173000a0264057800b004618348868033036a020c1b0916d079e003c36285d91082032401484c50079003e04c800304e600240b980d7000a15440a982e11f79002e0038003001205cc0248099001e00fc005866504e615440a990148017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26578 : (runProg 6 (evenMask 217) (s26578,get4 s26578 0) p26578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h60 h72 h80 h103 h104 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26578 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,Z7783,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4931,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),(R Z5567 u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2558 113),Z6472,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z4110 u60 60) u124 124),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1118,Z5045,Z1118,Z1118⟩,⟨(R Z1788 u39 39),(R Z5734 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2847,Z6794,Z2847,Z2847⟩⟩,⟨⟨Z462,Z4343,Z462,Z462⟩,⟨(R u29 Z1267 29),(R Z5158 u102 102),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2185,Z5958,Z2185,Z2185⟩,⟨Z3237,Z7181,Z3237,Z3237⟩⟩,⟨⟨Z573,(R (R Z4608 u102 102) u120 120),Z573,Z573⟩,⟨Z1413,Z5292,Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z6182,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3472,Z7574,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3820,Z7844,(R u65 Z30 65)⟩,⟨(R Z932 u84 84),Z4968,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1581 93),(R Z5604 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2614 113),Z6534,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4171 u112 112),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1144,Z5067,Z1144,Z1144⟩,⟨Z1871,(R (R Z5751 u60 60) u124 124),Z1871,Z1871⟩,⟨(R Z2967 u60 60),Z6823,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z497,Z4396,Z497,Z497⟩,⟨Z1330,(R (R (R Z5187 u60 60) u120 120) u124 124),Z1330,Z1330⟩,⟨Z2224,Z5996,Z2224,Z2224⟩,⟨Z3279,Z7320,Z3279,Z3279⟩⟩,⟨⟨Z601,Z4689,Z601,Z601⟩,⟨(R (R Z1461 u84 84) u124 124),Z5312,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R (R Z2381 u102 102) u112 112),Z6242,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3566,Z7624,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z993 20),Z4996,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1643,(R (R Z5650 u60 60) u124 124),Z1643,Z1643⟩,⟨(R u113 Z2714 113),Z6562,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4211,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1180,Z5108,Z1180,Z1180⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R (R Z5807 u102 102) u112 112) u120 120),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z3042,Z6863,Z3042,Z3042⟩⟩,⟨⟨Z524,Z4471,Z524,Z524⟩,⟨Z1357,(R Z5230 u112 112),Z1357,Z1357⟩,⟨Z2253,Z6050,Z2253,Z2253⟩,⟨Z3331,Z7490,Z3331,Z3331⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4714 u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1486 93),Z5463,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u16 Z2454 16),Z6358,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3618,Z7673,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4052,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1009 20),(R Z5019 u100 100),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5700 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2784 u102 102) u120 120),Z6662,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R u72 Z385 72),(R (R Z4243 u60 60) u124 124),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u20 Z1208 20),Z5132,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2157,(R (R (R Z5854 u60 60) u112 112) u124 124),Z2157,Z2157⟩,⟨Z3169,Z7016,Z3169,Z3169⟩⟩,⟨⟨Z555,(R (R Z4542 u60 60) u124 124),Z555,Z555⟩,⟨Z1390,(R Z5259 u102 102),Z1390,Z1390⟩,⟨(R u45 Z2303 45),Z6124,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3385,Z7524,Z3385,Z3385⟩⟩,⟨⟨(R Z774 u80 80),Z4909,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5516 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2518 113),Z6416,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3672,Z7726,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,Z7790,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4955,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,(R (R Z5577 u112 112) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2578 49),Z6486,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4123,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1124,(R Z5050 u112 112),Z1124,Z1124⟩,⟨(R Z1815 u100 100),(R Z5738 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2866 u40 40),Z6801,(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨Z476,(R Z4354 u120 120),Z476,Z476⟩,⟨(R u93 Z1292 93),(R Z5164 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,Z5966,Z2189,Z2189⟩,⟨Z3259,Z7247,Z3259,Z3259⟩⟩,⟨⟨(R u16 Z578 16),(R Z4619 u102 102),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u20 Z1418 20),Z5297,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2330 45),Z6194,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3506,Z7582,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,Z3827,Z7850,Z35⟩,⟨(R u20 Z941 20),Z4973,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1591 93),(R (R (R Z5614 u60 60) u100 100) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2628,Z6542,Z2628,Z2628⟩⟩,⟨⟨Z281,(R (R Z4178 u60 60) u124 124),Z281,Z281⟩,⟨Z1148,Z5071,Z1148,Z1148⟩,⟨(R u109 Z1917 109),(R (R (R Z5771 u60 60) u100 100) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2992,Z6833,Z2992,Z2992⟩⟩,⟨⟨Z501,(R (R Z4412 u60 60) u124 124),Z501,Z501⟩,⟨Z1336,(R (R Z5191 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2237,Z6006,Z2237,Z2237⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z7353,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z611,(R (R (R Z4699 u60 60) u112 112) u124 124),Z611,Z611⟩,⟨(R (R Z1465 u84 84) u124 124),Z5432,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2386 45),Z6260,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3575,Z7637,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z997 20),Z5000,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1653 u80 80),Z5657,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2737,Z6574,Z2737,Z2737⟩⟩,⟨⟨(R u72 Z332 72),Z4227,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1192,(R (R Z5112 u60 60) u124 124),Z1192,Z1192⟩,⟨(R u103 Z2029 103),(R (R (R (R Z5811 u60 60) u102 102) u120 120) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z3047 u124 124),Z6871,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z537,(R Z4495 u112 112),Z537,Z537⟩,⟨Z1369,Z5236,Z1369,Z1369⟩,⟨(R Z2266 u60 60),Z6068,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3339,Z7500,Z3339,Z3339⟩⟩,⟨⟨Z696,(R (R Z4723 u60 60) u124 124),Z696,Z696⟩,⟨(R u93 Z1490 93),(R (R Z5477 u102 102) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),Z6378,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3633,Z7681,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4063,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),(R (R Z5025 u102 102) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1723,(R (R Z5706 u60 60) u124 124),Z1723,Z1723⟩,⟨Z2791,Z6670,Z2791,Z2791⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4250,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1216,(R Z5139 u102 102),Z1216,Z1216⟩,⟨Z2161,(R (R Z5861 u60 60) u124 124),Z2161,Z2161⟩,⟨Z3182,Z7083,Z3182,Z3182⟩⟩,⟨⟨Z560,Z4548,Z560,Z560⟩,⟨Z1395,(R Z5264 u120 120),Z1395,Z1395⟩,⟨(R u109 Z2313 109),Z6132,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3417,Z7546,Z3417,Z3417⟩⟩,⟨⟨(R u16 Z781 16),Z4914,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1506 29),(R Z5527 u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2528 49),Z6428,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3707,Z7734,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,Z7825,(R u65 Z22 65)⟩,⟨(R u20 Z894 20),Z4960,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1557 29),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2589 49),Z6496,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4136,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1134,(R (R Z5054 u60 60) u124 124),Z1134,Z1134⟩,⟨Z1826,Z5742,Z1826,Z1826⟩,⟨(R u113 Z2933 113),Z6807,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z485,(R (R Z4360 u60 60) u124 124),Z485,Z485⟩,⟨Z1309,(R Z5178 u112 112),Z1309,Z1309⟩,⟨Z2209,Z5980,Z2209,Z2209⟩,⟨Z3264,Z7272,Z3264,Z3264⟩⟩,⟨⟨(R u16 Z583 16),(R Z4659 u120 120),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1425,(R (R Z5303 u112 112) u120 120),Z1425,Z1425⟩,⟨(R u45 Z2334 45),Z6210,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3531,Z7590,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z983 u84 84),Z4978,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1595 93),(R Z5633 u112 112),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6548,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z290,Z4186,Z290,Z290⟩,⟨Z1167,Z5096,Z1167,Z1167⟩,⟨(R Z1947 u40 40),(R (R (R (R Z5783 u60 60) u100 100) u120 120) u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2996 u124 124),Z6839,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z506,Z4428,Z506,Z506⟩,⟨Z1344,(R Z5213 u102 102),Z1344,Z1344⟩,⟨Z2241,Z6016,Z2241,Z2241⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),Z7378,(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4704 u112 112),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1472 29),Z5441,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6274,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3593,Z7645,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨(R u20 Z1001 20),Z5005,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1657 u80 80),Z5662,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2749,Z6582,Z2749,Z2749⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z4234 u112 112),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1198,(R Z5122 u112 112),Z1198,Z1198⟩,⟨(R u109 Z2121 109),(R Z5838 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6883,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z543,(R Z4520 u102 102),Z543,Z543⟩,⟨Z1381,(R Z5242 u112 112),Z1381,Z1381⟩,⟨(R (R Z2291 u112 112) u124 124),Z6082,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3359,Z7507,Z3359,Z3359⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4728 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),Z6400,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3641,Z7688,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4078,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1091,Z5036,Z1091,Z1091⟩,⟨Z1736,(R Z5719 u102 102),Z1736,Z1736⟩,⟨(R u103 Z2827 103),Z6684,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z406,Z4319,Z406,Z406⟩,⟨(R u72 Z1235 72),(R Z5144 u120 120),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2174,(R (R (R Z5866 u60 60) u112 112) u124 124),Z2174,Z2174⟩,⟨Z3206,Z7139,Z3206,Z3206⟩⟩,⟨⟨Z564,Z4552,Z564,Z564⟩,⟨Z1402,(R (R Z5272 u100 100) u112 112),Z1402,Z1402⟩,⟨(R u109 Z2317 109),Z6146,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3439,Z7558,Z3439,Z3439⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4918 u60 60) u124 124),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1510 29),Z5536,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2550 113),Z6450,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3715,Z7749,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3769,Z7834,(R u65 Z26 65)⟩,⟨Z927,Z4964,Z927,Z927⟩,⟨(R u29 Z1567 29),(R Z5599 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2604 113),Z6508,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z255,Z4148,Z255,Z255⟩,⟨Z1139,Z5059,Z1139,Z1139⟩,⟨Z1833,(R Z5746 u112 112),Z1833,Z1833⟩,⟨Z2946,Z6817,Z2946,Z2946⟩⟩,⟨⟨Z491,Z4368,Z491,Z491⟩,⟨Z1322,(R (R Z5183 u112 112) u120 120),Z1322,Z1322⟩,⟨Z2217,Z5988,Z2217,Z2217⟩,⟨Z3272,Z7286,Z3272,Z3272⟩⟩,⟨⟨Z593,Z4671,Z593,Z593⟩,⟨Z1442,(R (R (R Z5307 u60 60) u120 120) u124 124),Z1442,Z1442⟩,⟨(R u45 Z2339 45),Z6222,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3539,Z7612,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z988,Z4990,Z988,Z988⟩,⟨Z1628,(R (R (R Z5644 u60 60) u112 112) u124 124),Z1628,Z1628⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),Z6556,(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z317,Z4198,Z317,Z317⟩,⟨Z1172,Z5103,Z1172,Z1172⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z5798 u102 102) u120 120),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z3019,Z6849,Z3019,Z3019⟩⟩,⟨⟨Z512,(R (R Z4458 u60 60) u124 124),Z512,Z512⟩,⟨Z1349,(R (R Z5219 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2246,Z6024,Z2246,Z2246⟩,⟨Z3323,Z7385,Z3323,Z3323⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4708 u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),Z5457,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6351,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3613,Z7667,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1005 20),(R (R Z5009 u60 60) u124 124),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5688 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2778,Z6654,Z2778,Z2778⟩⟩,⟨⟨(R u103 Z345 103),(R Z4239 u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u20 Z1202 20),Z5127,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2150,(R (R (R Z5847 u60 60) u120 120) u124 124),Z2150,Z2150⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6991,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z547,(R Z4535 u112 112),Z547,Z547⟩,⟨Z1385,Z5247,Z1385,Z1385⟩,⟨(R u45 Z2298 45),Z6102,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3376,Z7517,Z3376,Z3376⟩⟩,⟨⟨Z741,Z4904,Z741,Z741⟩,⟨(R u93 Z1498 93),(R Z5501 u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2514 113),Z6406,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3647,Z7718,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z139,(R Z4088 u102 102),Z139,Z139⟩,⟨Z1111,Z5041,Z1111,Z1111⟩,⟨(R Z1762 u100 100),(R Z5723 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u103 Z2833 103),Z6753,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4328,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1255 29),(R Z5151 u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2178,(R (R (R Z5870 u60 60) u120 120) u124 124),Z2178,Z2178⟩,⟨Z3211,Z7160,Z3211,Z3211⟩⟩,⟨⟨Z569,(R Z4593 u102 102),Z569,Z569⟩,⟨Z1409,(R (R Z5280 u102 102) u112 112),Z1409,Z1409⟩,⟨(R u109 Z2321 109),Z6158,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3455,Z7567,Z3455,Z3455⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4923,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u93 Z1530 93),(R (R Z5546 u100 100) u112 112),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2554 113),Z6460,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3722,Z7761,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3737,Z7784,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4932 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1535 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2575,Z6474,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z172 72),(R (R Z4111 u60 60) u124 124),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1119,Z5046,Z1119,Z1119⟩,⟨Z1789,(R (R Z5735 u60 60) u124 124),Z1789,Z1789⟩,⟨Z2862,Z6795,Z2862,Z2862⟩⟩,⟨⟨Z465,Z4345,Z465,Z465⟩,⟨(R u93 Z1281 93),(R Z5159 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2186,Z5960,Z2186,Z2186⟩,⟨Z3242,Z7233,Z3242,Z3242⟩⟩,⟨⟨Z574,(R (R (R Z4611 u60 60) u102 102) u124 124),Z574,Z574⟩,⟨Z1414,(R Z5294 u120 120),Z1414,Z1414⟩,⟨(R u109 Z2326 109),Z6186,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3495,Z7575,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,Z7845,(R u65 Z31 65)⟩,⟨(R Z933 u84 84),(R Z4969 u100 100),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1582 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2615 113),Z6535,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4172 u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1145,(R Z5068 u112 112),Z1145,Z1145⟩,⟨(R u45 Z1879 45),Z5752,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2970 u60 60),Z6824,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z498,(R Z4402 u112 112),Z498,Z498⟩,⟨Z1332,(R Z5188 u120 120),Z1332,Z1332⟩,⟨Z2225,Z6001,Z2225,Z2225⟩,⟨Z3280,Z7327,Z3280,Z3280⟩⟩,⟨⟨Z605,(R (R Z4694 u112 112) u120 120),Z605,Z605⟩,⟨(R Z1462 u124 124),(R Z5426 u112 112),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2382,Z6246,Z2382,Z2382⟩,⟨Z3568,Z7625,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z994 20),(R Z4997 u112 112),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1645,(R (R Z5651 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u113 Z2720 113),Z6564,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z328 72),Z4212,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1181,Z5109,Z1181,Z1181⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R (R (R Z5808 u60 60) u102 102) u112 112) u124 124),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z3043,Z6868,Z3043,Z3043⟩⟩,⟨⟨Z531,(R Z4479 u102 102),Z531,Z531⟩,⟨Z1358,(R Z5231 u120 120),Z1358,Z1358⟩,⟨Z2255,Z6054,Z2255,Z2255⟩,⟨Z3333,Z7494,Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4716 u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1487 93),(R (R (R Z5470 u60 60) u100 100) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2456 u40 40),Z6362,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3619,Z7675,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4054,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1042,(R Z5020 u100 100),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5701 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2785 u102 102),Z6664,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R Z4244 u60 60) u124 124),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1210,(R Z5133 u112 112),Z1210,Z1210⟩,⟨Z2158,(R Z5855 u112 112),Z2158,Z2158⟩,⟨Z3179,Z7026,Z3179,Z3179⟩⟩,⟨⟨Z556,(R (R Z4543 u60 60) u124 124),Z556,Z556⟩,⟨Z1391,Z5261,Z1391,Z1391⟩,⟨(R u45 Z2305 45),Z6126,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3386,Z7525,Z3386,Z3386⟩⟩,⟨⟨Z776,Z4910,Z776,Z776⟩,⟨(R u29 Z1503 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2519 113),Z6422,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3674,Z7729,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,Z7818,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4956 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),(R (R (R Z5578 u60 60) u112 112) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2579 49),Z6487,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4124,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1131,(R (R (R Z5051 u60 60) u120 120) u124 124),Z1131,Z1131⟩,⟨Z1820,(R Z5739 u120 120),Z1820,Z1820⟩,⟨(R u49 Z2895 49),Z6802,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z478,(R Z4355 u120 120),Z478,Z478⟩,⟨(R u93 Z1299 93),Z5172,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2197,Z5968,Z2197,Z2197⟩,⟨Z3260,Z7248,Z3260,Z3260⟩⟩,⟨⟨Z580,(R Z4620 u102 102),Z580,Z580⟩,⟨Z1419,(R (R Z5300 u60 60) u124 124),Z1419,Z1419⟩,⟨(R u45 Z2331 45),Z6198,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3527,Z7583,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z943 20),(R Z4974 u112 112),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u93 Z1592 93),(R Z5618 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u20 Z2638 20),Z6543,(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4179 u60 60) u124 124),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1154,Z5072,Z1154,Z1154⟩,⟨Z1943,(R (R (R Z5776 u60 60) u100 100) u124 124),Z1943,Z1943⟩,⟨(R Z2993 u124 124),Z6834,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z502,Z4416,Z502,Z502⟩,⟨Z1337,Z5192,Z1337,Z1337⟩,⟨Z2238,Z6008,Z2238,Z2238⟩,⟨(R (R Z3313 u112 112) u124 124),Z7356,(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4700 u60 60) u112 112) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1469 29),Z5436,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2394 45),Z6266,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3577,Z7638,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z998 20),Z5001,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1654,(R Z5658 u112 112),Z1654,Z1654⟩,⟨Z2738,Z6576,Z2738,Z2738⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4229,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1195,(R Z5117 u100 100),Z1195,Z1195⟩,⟨(R u45 Z2084 45),(R (R Z5812 u102 102) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3048 u124 124),Z6873,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z539,(R (R Z4502 u60 60) u124 124),Z539,Z539⟩,⟨Z1370,(R Z5238 u102 102),Z1370,Z1370⟩,⟨Z2272,Z6074,Z2272,Z2272⟩,⟨Z3351,Z7501,Z3351,Z3351⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4724 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1491 93),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2507 113),Z6380,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3635,Z7684,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4064,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z5026 u60 60) u102 102) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1729,(R (R Z5712 u100 100) u112 112),Z1729,Z1729⟩,⟨Z2794,Z6672,Z2794,Z2794⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z4252,(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨(R u20 Z1219 20),Z5141,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2162,(R (R (R (R Z5863 u60 60) u112 112) u120 120) u124 124),Z2162,Z2162⟩,⟨Z3183,Z7112,Z3183,Z3183⟩⟩,⟨⟨Z561,Z4549,Z561,Z561⟩,⟨Z1396,(R (R Z5265 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2314 109),Z6134,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3422,Z7551,Z3422,Z3422⟩⟩,⟨⟨(R u16 Z783 16),Z4915,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1507 29),(R Z5528 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2530 49),Z6430,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3708,Z7735,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z7826,(R u65 Z23 65)⟩,⟨(R u20 Z896 20),(R Z4961 u112 112),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u29 Z1564 29),(R (R Z5584 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2591 49),Z6498,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4143,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1135,(R (R Z5055 u60 60) u124 124),Z1135,Z1135⟩,⟨Z1827,(R (R Z5743 u112 112) u120 120),Z1827,Z1827⟩,⟨(R u113 Z2934 113),Z6811,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z486,Z4362,Z486,Z486⟩,⟨Z1311,(R Z5179 u120 120),Z1311,Z1311⟩,⟨Z2210,Z5982,Z2210,Z2210⟩,⟨Z3266,Z7278,Z3266,Z3266⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4663 u60 60) u124 124),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u20 Z1427 20),(R (R (R Z5304 u60 60) u112 112) u124 124),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2335 45),Z6212,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3533,Z7591,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z984 u84 84),(R Z4986 u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1606,(R (R Z5635 u60 60) u124 124),Z1606,Z1606⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z6550,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4188,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1169,(R Z5097 u112 112),Z1169,Z1169⟩,⟨(R Z1948 u40 40),(R (R (R Z5786 u60 60) u100 100) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2998 u124 124),Z6841,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z507,(R Z4435 u102 102),Z507,Z507⟩,⟨Z1345,Z5215,Z1345,Z1345⟩,⟨Z2242,Z6018,Z2242,Z2242⟩,⟨Z3317,Z7381,Z3317,Z3317⟩⟩,⟨⟨(R Z617 u80 80),(R Z4705 u112 112),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1473 29),Z5443,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2420 109),Z6282,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3594,Z7646,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1002 20),Z5006,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1658 u80 80),(R (R (R Z5669 u60 60) u100 100) u124 124),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2750,Z6630,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z341 103),(R Z4235 u112 112),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1199,(R Z5123 u120 120),Z1199,Z1199⟩,⟨(R u109 Z2122 109),(R (R Z5840 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6946,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z544,Z4527,Z544,Z544⟩,⟨Z1382,(R Z5243 u120 120),Z1382,Z1382⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z6086,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3372,Z7509,Z3372,Z3372⟩⟩,⟨⟨Z722,Z4730,Z722,Z722⟩,⟨(R u93 Z1495 93),(R Z5494 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),Z6402,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3642,Z7691,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4079,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,(R Z5038 u120 120),Z1095,Z1095⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5720 u102 102) u112 112),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u103 Z2829 103),Z6685,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4322,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u72 Z1241 72),(R (R Z5145 u60 60) u124 124),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2175,(R (R (R Z5867 u60 60) u112 112) u124 124),Z2175,Z2175⟩,⟨Z3207,Z7152,Z3207,Z3207⟩⟩,⟨⟨Z565,(R (R (R Z4579 u60 60) u100 100) u124 124),Z565,Z565⟩,⟨Z1406,(R (R (R Z5274 u60 60) u100 100) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2318 109),Z6148,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3451,Z7559,Z3451,Z3451⟩⟩,⟨⟨(R u16 Z790 16),Z4919,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1527 93),(R Z5537 u112 112),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2551 113),Z6454,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3716,Z7755,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,Z7835,(R u65 Z27 65)⟩,⟨Z929,Z4965,Z929,Z929⟩,⟨(R u29 Z1568 29),Z5601,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2605 113),Z6510,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z264,(R Z4156 u102 102),Z264,Z264⟩,⟨Z1140,Z5060,Z1140,Z1140⟩,⟨Z1834,(R (R (R Z5747 u60 60) u120 120) u124 124),Z1834,Z1834⟩,⟨Z2952,Z6818,Z2952,Z2952⟩⟩,⟨⟨Z492,Z4374,Z492,Z492⟩,⟨Z1327,(R (R (R Z5184 u60 60) u112 112) u124 124),Z1327,Z1327⟩,⟨Z2220,Z5990,Z2220,Z2220⟩,⟨Z3273,Z7307,Z3273,Z3273⟩⟩,⟨⟨Z594,(R (R Z4683 u60 60) u124 124),Z594,Z594⟩,⟨Z1445,(R Z5308 u120 120),Z1445,Z1445⟩,⟨(R u109 Z2361 109),Z6226,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3540,Z7617,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3855,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z990 20),Z4991,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1637,(R Z5645 u112 112),Z1637,Z1637⟩,⟨(R u49 Z2682 49),Z6557,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z321 u8 8),Z4200,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1173,Z5104,Z1173,Z1173⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R Z3023 u60 60),Z6850,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z518,(R (R Z4459 u60 60) u124 124),Z518,Z518⟩,⟨Z1354,Z5220,Z1354,Z1354⟩,⟨Z2247,Z6028,Z2247,Z2247⟩,⟨Z3325,Z7390,Z3325,Z3325⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4710 u60 60) u120 120) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1483 29),Z5458,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2424 109),Z6352,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3614,Z7668,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3885,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1006 20),Z5010,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5693 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2781 u102 102) u120 120),Z6656,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4240 u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1203,(R Z5128 u100 100),Z1203,Z1203⟩,⟨Z2151,(R (R Z5850 u60 60) u124 124),Z2151,Z2151⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6992,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z548,(R Z4536 u112 112),Z548,Z548⟩,⟨Z1386,(R Z5249 u102 102),Z1386,Z1386⟩,⟨(R u45 Z2299 45),Z6114,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3378,Z7518,Z3378,Z3378⟩⟩,⟨⟨(R Z771 u80 80),Z4906,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5502 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2515 113),Z6410,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3651,Z7719,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z4095,Z141,Z141⟩,⟨Z1114,(R Z5042 u112 112),Z1114,Z1114⟩,⟨(R Z1763 u102 102),(R Z5724 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2835 u120 120),Z6757,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4332 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1260 29),(R (R Z5152 u100 100) u112 112),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2182,(R (R Z5872 u60 60) u124 124),Z2182,Z2182⟩,⟨Z3233,Z7162,Z3233,Z3233⟩⟩,⟨⟨(R u16 Z570 16),(R Z4595 u102 102),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1410,(R (R Z5281 u102 102) u120 120),Z1410,Z1410⟩,⟨(R u109 Z2322 109),Z6164,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3456,Z7571,Z3456,Z3456⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4924,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u93 Z1531 93),(R (R (R Z5548 u60 60) u100 100) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),Z6466,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3724,Z7762,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3738,Z7786,(R u1 Z13 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4934 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1536 93),(R Z5572 u112 112),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2576 49),Z6480,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z178 72),(R (R Z4112 u60 60) u124 124),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1121,(R (R (R Z5048 u60 60) u112 112) u124 124),Z1121,Z1121⟩,⟨(R u103 Z1809 103),Z5736,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2864 u40 40),Z6799,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z471,Z4347,Z471,Z471⟩,⟨(R u93 Z1286 93),(R (R Z5160 u102 102) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2187,Z5962,Z2187,Z2187⟩,⟨Z3243,Z7237,Z3243,Z3243⟩⟩,⟨⟨(R u16 Z576 16),(R Z4615 u102 102),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u20 Z1415 20),(R (R Z5295 u60 60) u124 124),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2328 109),Z6190,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3500,Z7576,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,Z7846,(R u65 Z32 65)⟩,⟨Z934,(R Z4970 u102 102),Z934,Z934⟩,⟨(R u93 Z1583 93),Z5606,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2616 113),Z6536,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4174 u120 120),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1146,(R Z5069 u120 120),Z1146,Z1146⟩,⟨(R u45 Z1880 45),(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2982,Z6828,Z2982,Z2982⟩⟩,⟨⟨Z499,(R Z4403 u112 112),Z499,Z499⟩,⟨Z1333,(R Z5189 u120 120),Z1333,Z1333⟩,⟨Z2235,Z6002,Z2235,Z2235⟩,⟨Z3284,Z7336,Z3284,Z3284⟩⟩,⟨⟨Z606,(R (R Z4696 u112 112) u120 120),Z606,Z606⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5427 u120 120),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2383 45),Z6254,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3570,Z7626,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z995 20),(R Z4998 u120 120),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1647,(R Z5654 u102 102),Z1647,Z1647⟩,⟨(R u113 Z2726 113),Z6565,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z4219 u102 102),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1187,(R Z5110 u112 112),Z1187,Z1187⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z5809 u102 102) u112 112),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z3044,Z6869,Z3044,Z3044⟩⟩,⟨⟨Z534,Z4487,Z534,Z534⟩,⟨Z1359,(R (R Z5232 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2257,Z6062,Z2257,Z2257⟩,⟨Z3335,Z7495,Z3335,Z3335⟩⟩,⟨⟨Z671,(R Z4720 u120 120),Z671,Z671⟩,⟨(R u93 Z1488 93),(R Z5475 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2498 49),Z6366,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3620,Z7677,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4055,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),(R Z5022 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2786 u102 102) u120 120),Z6666,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z4247,(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨(R u20 Z1212 20),(R (R Z5135 u60 60) u124 124),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2159,(R (R (R Z5857 u60 60) u120 120) u124 124),Z2159,Z2159⟩,⟨Z3180,Z7029,Z3180,Z3180⟩⟩,⟨⟨Z557,(R (R Z4544 u60 60) u124 124),Z557,Z557⟩,⟨Z1392,Z5262,Z1392,Z1392⟩,⟨(R u45 Z2306 45),Z6130,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3403,Z7532,Z3403,Z3403⟩⟩,⟨⟨(R u16 Z778 16),(R Z4911 u100 100),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1504 29),Z5521,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2521 113),Z6424,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3675,Z7731,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,Z7820,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4957 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5579 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2586 49),Z6492,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4132,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1132,(R Z5052 u120 120),Z1132,Z1132⟩,⟨Z1821,(R (R Z5740 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2921 113),Z6805,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z481,(R Z4356 u120 120),Z481,Z481⟩,⟨Z1304,(R (R Z5175 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2198,Z5974,Z2198,Z2198⟩,⟨Z3261,Z7251,Z3261,Z3261⟩⟩,⟨⟨Z581,Z4649,Z581,Z581⟩,⟨(R u20 Z1421 20),Z5301,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2332 45),Z6200,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3528,Z7584,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z962,(R (R Z4976 u60 60) u124 124),Z962,Z962⟩,⟨(R u93 Z1593 93),(R (R Z5620 u102 102) u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u20 Z2647 20),Z6544,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4180 u60 60) u124 124),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1155,(R Z5093 u102 102),Z1155,Z1155⟩,⟨(R Z1945 u40 40),(R (R (R Z5779 u100 100) u112 112) u120 120),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2994 u124 124),Z6835,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z503,Z4422,Z503,Z503⟩,⟨Z1342,Z5208,Z1342,Z1342⟩,⟨Z2239,Z6010,Z2239,Z2239⟩,⟨(R (R Z3314 u112 112) u120 120),Z7364,(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4702 u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1470 29),(R Z5438 u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2395 45),Z6270,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3589,Z7642,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z999 20),(R Z5002 u100 100),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1655 u80 80),(R (R Z5660 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2747,Z6578,Z2747,Z2747⟩⟩,⟨⟨(R u72 Z334 72),Z4231,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1196,Z5120,Z1196,Z1196⟩,⟨(R u109 Z2110 109),(R (R (R Z5814 u60 60) u102 102) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3049 u124 124),Z6876,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z541,Z4507,Z541,Z541⟩,⟨Z1375,Z5240,Z1375,Z1375⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6078,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3352,Z7505,Z3352,Z3352⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4726 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1492 93),(R Z5489 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),Z6382,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3637,Z7686,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4068,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),(R Z5027 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1730,(R (R (R Z5714 u60 60) u100 100) u124 124),Z1730,Z1730⟩,⟨Z2796,Z6674,Z2796,Z2796⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z4314,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1229,Z5142,Z1229,Z1229⟩,⟨Z2165,(R (R Z5864 u112 112) u120 120),Z2165,Z2165⟩,⟨Z3195,Z7128,Z3195,Z3195⟩⟩,⟨⟨Z562,Z4550,Z562,Z562⟩,⟨Z1400,Z5266,Z1400,Z1400⟩,⟨(R u109 Z2315 109),Z6136,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3424,Z7552,Z3424,Z3424⟩⟩,⟨⟨(R u16 Z784 16),(R Z4916 u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1508 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2532 49),Z6434,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3710,Z7740,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,Z7831,(R u65 Z24 65)⟩,⟨Z908,(R Z4962 u120 120),Z908,Z908⟩,⟨(R u29 Z1565 29),(R Z5593 u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2602 113),Z6500,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,Z4146,Z244,Z244⟩,⟨Z1137,Z5056,Z1137,Z1137⟩,⟨Z1828,(R (R (R Z5744 u60 60) u112 112) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2939 113),Z6812,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z488,Z4364,Z488,Z488⟩,⟨Z1316,(R (R Z5180 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2211,Z5984,Z2211,Z2211⟩,⟨Z3267,Z7282,Z3267,Z3267⟩⟩,⟨⟨Z585,(R (R Z4664 u60 60) u124 124),Z585,Z585⟩,⟨(R u20 Z1430 20),(R Z5305 u112 112),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2336 45),Z6214,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3536,Z7598,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3848,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z985 u84 84),(R Z4987 u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u16 Z1623 16),(R (R Z5640 u60 60) u124 124),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z6552,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z300,Z4195,Z300,Z300⟩,⟨Z1170,(R (R Z5099 u60 60) u124 124),Z1170,Z1170⟩,⟨Z1949,(R (R (R Z5787 u60 60) u100 100) u124 124),Z1949,Z1949⟩,⟨Z2999,Z6842,Z2999,Z2999⟩⟩,⟨⟨Z509,Z4443,Z509,Z509⟩,⟨Z1347,(R Z5217 u112 112),Z1347,Z1347⟩,⟨Z2243,Z6020,Z2243,Z2243⟩,⟨Z3319,Z7382,Z3319,Z3319⟩⟩,⟨⟨Z618,(R Z4706 u112 112),Z618,Z618⟩,⟨(R u29 Z1474 29),(R Z5449 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2421 109),Z6286,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3595,Z7653,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1003 20),(R Z5007 u112 112),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1659,(R (R Z5675 u102 102) u112 112),Z1659,Z1659⟩,⟨Z2752,Z6632,Z2752,Z2752⟩⟩,⟨⟨(R u103 Z342 103),(R Z4236 u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1200,(R (R Z5124 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u109 Z2128 109),(R (R Z5843 u112 112) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6959,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z545,Z4528,Z545,Z545⟩,⟨Z1383,(R (R Z5244 u60 60) u124 124),Z1383,Z1383⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z6090,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3373,Z7511,Z3373,Z3373⟩⟩,⟨⟨Z724,Z4731,Z724,Z724⟩,⟨(R u93 Z1496 93),(R (R Z5499 u112 112) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2512 113),Z6403,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3644,Z7699,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4080,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1107,(R (R Z5039 u60 60) u124 124),Z1107,Z1107⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5721 u102 102) u120 120),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u103 Z2830 103),Z6688,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z429,Z4323,Z429,Z429⟩,⟨(R (R Z1249 u84 84) u120 120),Z5146,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2176,(R Z5868 u112 112),Z2176,Z2176⟩,⟨Z3208,Z7156,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z566 16),(R (R (R Z4580 u60 60) u100 100) u124 124),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1407,(R Z5278 u102 102),Z1407,Z1407⟩,⟨(R u109 Z2319 109),Z6150,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3452,Z7560,Z3452,Z3452⟩⟩,⟨⟨(R u16 Z793 16),Z4920,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1528 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2552 113),Z6456,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3718,Z7756,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,Z7836,(R u65 Z28 65)⟩,⟨(R Z930 u84 84),Z4966,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1569 29),Z5602,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2612 113),Z6512,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z267,Z4165,Z267,Z267⟩,⟨Z1142,Z5062,Z1142,Z1142⟩,⟨Z1838,(R Z5749 u120 120),Z1838,Z1838⟩,⟨Z2963,Z6819,Z2963,Z2963⟩⟩,⟨⟨Z495,Z4378,Z495,Z495⟩,⟨Z1328,(R Z5185 u112 112),Z1328,Z1328⟩,⟨Z2222,Z5992,Z2222,Z2222⟩,⟨Z3274,Z7308,Z3274,Z3274⟩⟩,⟨⟨Z599,(R (R Z4684 u60 60) u124 124),Z599,Z599⟩,⟨Z1451,(R (R Z5310 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u109 Z2362 109),Z6229,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3563,Z7618,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z991 20),(R Z4992 u100 100),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1639,(R Z5646 u112 112),Z1639,Z1639⟩,⟨Z2705,Z6558,Z2705,Z2705⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4203,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1175,(R Z5105 u100 100),Z1175,Z1175⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5800 u102 102),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z3037,Z6851,Z3037,Z3037⟩⟩,⟨⟨Z519,(R (R Z4460 u60 60) u124 124),Z519,Z519⟩,⟨Z1355,Z5223,Z1355,Z1355⟩,⟨Z2249,Z6034,Z2249,Z2249⟩,⟨Z3326,Z7391,Z3326,Z3326⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4711 u60 60) u120 120) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5459 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u16 Z2442 16),Z6354,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3615,Z7670,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1007 20),Z5011,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5698 u112 112) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2782 u120 120),Z6658,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4241 u60 60) u124 124),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1205,(R Z5129 u102 102),Z1205,Z1205⟩,⟨Z2152,(R (R Z5851 u60 60) u124 124),Z2152,Z2152⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6995,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z550,(R Z4538 u120 120),Z550,Z550⟩,⟨Z1388,(R Z5253 u112 112),Z1388,Z1388⟩,⟨(R u45 Z2301 45),Z6118,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3382,Z7521,Z3382,Z3382⟩⟩,⟨⟨(R Z772 u80 80),Z4907,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1500,(R (R (R Z5503 u60 60) u120 120) u124 124),Z1500,Z1500⟩,⟨(R u113 Z2516 113),Z6412,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3656,Z7722,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u20 Z151 20),(R Z4102 u112 112),(R u20 Z151 20),(R u20 Z151 20)⟩,⟨Z1116,(R Z5043 u120 120),Z1116,Z1116⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨Z2841,Z6772,Z2841,Z2841⟩⟩,⟨⟨Z455,(R Z4334 u102 102),Z455,Z455⟩,⟨(R u29 Z1261 29),(R (R (R Z5154 u60 60) u100 100) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2183,Z5954,Z2183,Z2183⟩,⟨Z3234,Z7165,Z3234,Z3234⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4603 u102 102) u112 112),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1411,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1411,Z1411⟩,⟨(R u109 Z2323 109),Z6170,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3458,Z7572,Z3458,Z3458⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4926,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1532 93),(R (R Z5554 u102 102) u112 112),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2556 113),Z6468,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3729,Z7767,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3756,Z7789,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4954,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1552,Z5576,Z1552,Z1552⟩,⟨(R u49 Z2577 49),Z6482,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4116,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1122,(R Z5049 u112 112),Z1122,Z1122⟩,⟨(R u103 Z1810 103),Z5737,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2865 u40 40),Z6800,(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨Z475,(R Z4351 u112 112),Z475,Z475⟩,⟨(R u93 Z1287 93),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2188,Z5964,Z2188,Z2188⟩,⟨Z3245,Z7241,Z3245,Z3245⟩⟩,⟨⟨(R u16 Z577 16),(R Z4616 u102 102),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1416,Z5296,Z1416,Z1416⟩,⟨Z2329,Z6193,Z2329,Z2329⟩,⟨Z3501,Z7577,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,Z7847,(R u65 Z34 65)⟩,⟨Z936,Z4972,Z936,Z936⟩,⟨(R u93 Z1590 93),Z5607,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2617 113),Z6541,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4176 u120 120),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1147,(R (R Z5070 u60 60) u124 124),Z1147,Z1147⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5770 u100 100) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2991,Z6832,Z2991,Z2991⟩⟩,⟨⟨Z500,(R (R Z4410 u60 60) u124 124),Z500,Z500⟩,⟨Z1335,(R (R Z5190 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2236,Z6004,Z2236,Z2236⟩,⟨Z3294,Z7337,Z3294,Z3294⟩⟩,⟨⟨Z607,(R (R (R Z4698 u60 60) u112 112) u124 124),Z607,Z607⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5428 u60 60) u124 124),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2385 45),Z6256,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3572,Z7629,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z996 20),(R (R Z4999 u60 60) u124 124),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1650,Z5656,Z1650,Z1650⟩,⟨Z2734,Z6573,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z331 72),(R Z4220 u102 102),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1190,(R Z5111 u120 120),Z1190,Z1190⟩,⟨(R u103 Z2022 103),(R (R Z5810 u102 102) u112 112),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z3046 u124 124),Z6870,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z536,(R Z4494 u112 112),Z536,Z536⟩,⟨Z1360,Z5234,Z1360,Z1360⟩,⟨Z2260,Z6066,Z2260,Z2260⟩,⟨Z3337,Z7496,Z3337,Z3337⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4722 u60 60) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1489 93),(R (R Z5476 u102 102) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),Z6374,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3632,Z7680,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1057 29),(R Z5023 u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1712,(R (R Z5705 u60 60) u124 124),Z1712,Z1712⟩,⟨Z2787,Z6668,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z391 72),Z4248,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u20 Z1214 20),(R Z5138 u100 100),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2160,(R (R Z5860 u60 60) u124 124),Z2160,Z2160⟩,⟨Z3181,Z7030,Z3181,Z3181⟩⟩,⟨⟨Z559,Z4547,Z559,Z559⟩,⟨Z1394,(R Z5263 u112 112),Z1394,Z1394⟩,⟨(R u45 Z2312 45),Z6131,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3412,Z7533,Z3412,Z3412⟩⟩,⟨⟨(R u16 Z780 16),(R Z4912 u102 102),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1505 29),Z5526,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),Z6426,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3677,Z7732,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,Z7822,(R u65 Z21 65)⟩,⟨Z883,Z4959,Z883,Z883⟩,⟨(R u29 Z1556 29),(R Z5580 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2587 49),Z6494,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4134,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1133,(R Z5053 u120 120),Z1133,Z1133⟩,⟨Z1822,Z5741,Z1822,Z1822⟩,⟨(R u113 Z2928 113),Z6806,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z483,(R (R Z4358 u60 60) u124 124),Z483,Z483⟩,⟨Z1307,Z5177,Z1307,Z1307⟩,⟨Z2199,Z5978,Z2199,Z2199⟩,⟨Z3263,Z7259,Z3263,Z3263⟩⟩,⟨⟨(R u16 Z582 16),(R Z4655 u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u20 Z1424 20),Z5302,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2333 45),Z6206,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3530,Z7587,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z979,Z4977,Z979,Z979⟩,⟨(R u93 Z1594 93),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6546,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z287 72),Z4184,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1158,Z5095,Z1158,Z1158⟩,⟨(R Z1946 u40 40),(R (R (R (R Z5780 u60 60) u100 100) u112 112) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2995 u124 124),Z6838,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z504,Z4427,Z504,Z504⟩,⟨Z1343,Z5209,Z1343,Z1343⟩,⟨Z2240,Z6012,Z2240,Z2240⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),Z7377,(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4703 u112 112),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1471 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2398 45),Z6272,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3591,Z7643,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z87,Z3879,Z87,Z87⟩,⟨(R u20 Z1000 20),(R Z5003 u102 102),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1656 u80 80),Z5661,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2748,Z6580,Z2748,Z2748⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4232,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1197,Z5121,Z1197,Z1197⟩,⟨(R u109 Z2116 109),(R (R (R Z5815 u60 60) u102 102) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3050 u124 124),Z6877,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z542,(R Z4519 u102 102),Z542,Z542⟩,⟨Z1380,Z5241,Z1380,Z1380⟩,⟨(R (R Z2290 u100 100) u112 112),Z6080,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3355,Z7506,Z3355,Z3355⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4727 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5490 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),Z6386,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3639,Z7687,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4071,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),(R Z5028 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1735,(R Z5718 u102 102),Z1735,Z1735⟩,⟨(R Z2810 u39 39),Z6682,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4316,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u72 Z1230 72),(R Z5143 u112 112),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2166,(R (R Z5865 u112 112) u120 120),Z2166,Z2166⟩,⟨Z3198,Z7131,Z3198,Z3198⟩⟩,⟨⟨Z563,Z4551,Z563,Z563⟩,⟨Z1401,Z5267,Z1401,Z1401⟩,⟨(R u109 Z2316 109),Z6142,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3427,Z7556,Z3427,Z3427⟩⟩,⟨⟨(R u16 Z787 16),(R Z4917 u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1509 29),Z5535,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2549 113),Z6438,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3712,Z7748,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,Z7832,(R u65 Z25 65)⟩,⟨Z926,(R (R Z4963 u60 60) u124 124),Z926,Z926⟩,⟨(R u29 Z1566 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2603 113),Z6506,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z4147,Z247,Z247⟩,⟨Z1138,Z5058,Z1138,Z1138⟩,⟨Z1832,(R Z5745 u112 112),Z1832,Z1832⟩,⟨Z2942,Z6813,Z2942,Z2942⟩⟩,⟨⟨Z489,Z4367,Z489,Z489⟩,⟨Z1317,Z5182,Z1317,Z1317⟩,⟨Z2212,Z5986,Z2212,Z2212⟩,⟨Z3268,Z7285,Z3268,Z3268⟩⟩,⟨⟨Z589,Z4667,Z589,Z589⟩,⟨Z1440,(R Z5306 u112 112),Z1440,Z1440⟩,⟨(R u45 Z2337 45),Z6218,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3538,Z7599,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3853,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z986 u84 84),(R (R Z4988 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1624,(R (R Z5643 u112 112) u120 120),Z1624,Z1624⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),Z6554,(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z314,Z4196,Z314,Z314⟩,⟨Z1171,Z5100,Z1171,Z1171⟩,⟨(R Z1950 u40 40),(R (R Z5797 u102 102) u112 112),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3018,Z6847,Z3018,Z3018⟩⟩,⟨⟨Z510,(R Z4451 u112 112),Z510,Z510⟩,⟨Z1348,(R Z5218 u120 120),Z1348,Z1348⟩,⟨Z2244,Z6022,Z2244,Z2244⟩,⟨Z3320,Z7383,Z3320,Z3320⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4707 u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1475 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6350,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3596,Z7654,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1004 20),(R Z5008 u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2754,Z6642,Z2754,Z2754⟩⟩,⟨⟨(R u103 Z344 103),(R Z4238 u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1201,Z5125,Z1201,Z1201⟩,⟨Z2136,(R (R (R Z5844 u60 60) u112 112) u124 124),Z2136,Z2136⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6981,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z546,(R Z4534 u112 112),Z546,Z546⟩,⟨Z1384,Z5245,Z1384,Z1384⟩,⟨(R u45 Z2297 45),Z6094,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3375,Z7516,Z3375,Z3375⟩⟩,⟨⟨(R u16 Z729 16),Z4732,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1497 93),(R (R (R Z5500 u60 60) u112 112) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2513 113),Z6404,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3645,Z7712,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4087 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1108,Z5040,Z1108,Z1108⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5722 u60 60) u102 102) u124 124),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u103 Z2832 103),Z6748,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4327,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,Z5147,Z1254,Z1254⟩,⟨Z2177,(R (R (R Z5869 u60 60) u120 120) u124 124),Z2177,Z2177⟩,⟨Z3209,Z7158,Z3209,Z3209⟩⟩,⟨⟨Z567,(R Z4588 u100 100),Z567,Z567⟩,⟨Z1408,(R Z5279 u102 102),Z1408,Z1408⟩,⟨(R u109 Z2320 109),Z6156,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3454,Z7565,Z3454,Z3454⟩⟩,⟨⟨(R u16 Z796 16),Z4922,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1529 93),Z5541,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2553 113),Z6458,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3719,Z7758,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3801,Z7842,(R u65 Z29 65)⟩,⟨(R Z931 u84 84),Z4967,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1580 93),(R Z5603 u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2613 113),Z6518,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4170 u112 112),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1143,(R Z5064 u102 102),Z1143,Z1143⟩,⟨(R Z1839 u40 40),(R (R Z5750 u60 60) u124 124),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2965,Z6820,Z2965,Z2965⟩⟩,⟨⟨Z496,(R Z4388 u102 102),Z496,Z496⟩,⟨Z1329,(R Z5186 u112 112),Z1329,Z1329⟩,⟨Z2223,Z5994,Z2223,Z2223⟩,⟨Z3278,Z7314,Z3278,Z3278⟩⟩,⟨⟨Z600,Z4687,Z600,Z600⟩,⟨(R Z1460 u84 84),(R (R Z5311 u60 60) u124 124),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2365 109),Z6238,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3564,Z7622,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z992 20),(R Z4993 u102 102),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1641,(R (R (R Z5647 u60 60) u120 120) u124 124),Z1641,Z1641⟩,⟨(R u113 Z2708 113),Z6560,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4210,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1179,(R Z5106 u102 102),Z1179,Z1179⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z3038,Z6855,Z3038,Z3038⟩⟩,⟨⟨Z522,Z4467,Z522,Z522⟩,⟨Z1356,(R Z5226 u102 102),Z1356,Z1356⟩,⟨Z2251,Z6046,Z2251,Z2251⟩,⟨Z3327,Z7489,Z3327,Z3327⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4712 u60 60) u120 120) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u16 Z2451 16),Z6356,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3617,Z7672,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3902,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1008 20),(R (R (R Z5018 u60 60) u100 100) u124 124),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5699 u60 60) u112 112) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6660,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R (R Z4242 u60 60) u124 124),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u20 Z1206 20),Z5131,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2156,(R (R Z5853 u112 112) u120 120),Z2156,Z2156⟩,⟨Z3158,Z7003,Z3158,Z3158⟩⟩,⟨⟨Z551,(R Z4540 u120 120),Z551,Z551⟩,⟨Z1389,(R (R Z5255 u60 60) u124 124),Z1389,Z1389⟩,⟨(R u45 Z2302 45),Z6122,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3384,Z7522,Z3384,Z3384⟩⟩,⟨⟨(R Z773 u80 80),Z4908,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5506 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2517 113),Z6414,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3671,Z7725,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4104 u112 112),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1117,(R (R Z5044 u60 60) u124 124),Z1117,Z1117⟩,⟨(R Z1787 u39 39),(R Z5733 u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2844,Z6793,Z2844,Z2844⟩⟩,⟨⟨Z459,(R Z4336 u102 102),Z459,Z459⟩,⟨(R u29 Z1266 29),(R Z5156 u100 100),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2184,Z5956,Z2184,Z2184⟩,⟨Z3235,Z7166,Z3235,Z3235⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4605 u102 102) u120 120),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1412,(R Z5283 u102 102),Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z6178,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3469,Z7573,Z3469,Z3469⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4928 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2557 113),Z6470,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3733,Z7776,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26578 ok26578)
