import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s35019 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16309182643) (lf 6789194529629104635916) (lf 57349)) (node (lf 121506572181645) (lf 3309935) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288719541) (lf 7896017190651223769104) (lf 106115288719541) (lf 106115288719541)) (node (lf 16443416773) (lf 7896107283534492270646) (lf 16443416773) (lf 16443416773))) (node (node (lf 1677860873) (lf 140753864720572) (lf 7231862349700968775702) (lf 1677860873)) (node (lf 3288653833) (lf 1143993478645571600) (lf 3288653833) (lf 3288653833)) (node (lf 4362543153) (lf 7822230218754297856024) (lf 4362543153) (lf 4362543153)) (node (lf 15101304989) (lf 698140415009931276) (lf 15101304989) (lf 15101304989))) (node (node (lf 96216999387271) (lf 3162383) (lf 9076680879959936892964) (lf 96216999387271)) (node (lf 97318524510375) (lf 1008900880973979692) (lf 97318524510375) (lf 97318524510375)) (node (lf 12101424440460528091144) (lf 9371756723147742019612) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16443547845) (lf 1153011673151266852) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108525670547) (lf 3522881) (lf 8560226100085774745656) (lf 117108525670547)) (node (lf 8929043885775664726162) (lf 1008922875703066708) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13624729743) (lf 9371954890327439704108) (lf 13624729743) (lf 13624729743)) (node (lf 16175194343) (lf 7231790284410349322248) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1335435) (lf 69826975162423) (lf 6789140487533087719438) (lf 1335435)) (node (lf 794641) (lf 3449251) (lf 794641) (lf 794641)) (node (lf 1007659) (lf 9371810759746200797200) (lf 1007659) (lf 1007659)) (node (lf 9076798001593970114710) (lf 8855337980866691924032) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 900803498022609030) (lf 70927023611969) (lf 9076590800270807924758) (lf 900803498022609030)) (node (lf 10920940896786848186376) (lf 954852741401444376) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1153027620096901296) (lf 8855301930079440338968) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1827031) (lf 738668412469018638) (lf 1827031) (lf 1827031))) (node (node (lf 44533509398543) (lf 3440927) (lf 9445795905419894161444) (lf 44533509398543)) (node (lf 8781505959783715618958) (lf 1008905283517022260) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15638077641) (lf 7896107269240841109532) (lf 15638077641) (lf 15638077641)) (node (lf 15638257831) (lf 936845489918836784) (lf 15638257831) (lf 15638257831))) (node (node (lf 3691192343) (lf 3375437) (lf 9076861042636729712710) (lf 3691192343)) (node (lf 134702322573461) (lf 1144046257687216240) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843418129) (lf 7822284274044454305838) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946257) (lf 8560027915313891016712) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 13221568645) (lf 140204310421719) (lf 7231799298206673846292) (lf 13221568645)) (node (lf 1368227) (lf 734172510832263184) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 6346382606463792283672) (lf 4094074925) (lf 4094074925)) (node (lf 15101141145) (lf 8265060189303468556360) (lf 15101141145) (lf 15101141145))) (node (node (lf 80999653353768227677749252) (lf 2105569) (lf 9076861016248450646038) (lf 80999653353768227677749252)) (node (lf 90673421238059478307651620) (lf 819740898585133084) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 97926681115943859833552900) (lf 9371909843336049639448) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 882790749048438804) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 114910844559503) (lf 3457325) (lf 9445669805729839185958) (lf 114910844559503)) (node (lf 35737416605713) (lf 918841539252813888) (lf 35737416605713) (lf 35737416605713)) (node (lf 42336231399437) (lf 9371954881531346681884) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145161) (lf 936856485035114564) (lf 16175145161) (lf 16175145161))) (node (node (lf 963870386017198214) (lf 3408215) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 65424767508503) (lf 6346382602065745772560) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027399313) (lf 8264961099116549947444) (lf 14027399313) (lf 14027399313)) (node (lf 70926083956785) (lf 7674674271766769500168) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 2617434119) (lf 2007273) (lf 7231952420594004721684) (lf 2617434119)) (node (lf 3691372583) (lf 900809545336029200) (lf 3691372583) (lf 3691372583)) (node (lf 532543) (lf 7895981166252251250712) (lf 532543) (lf 532543)) (node (lf 1827019) (lf 698140414741495816) (lf 1827019) (lf 1827019))) (node (node (lf 112710479093893) (lf 3318163) (lf 8781442902787499622436) (lf 112710479093893)) (node (lf 6936768500368374268044) (lf 1080953531236483100) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15503909063) (lf 7084333436405832597532) (lf 15503909063) (lf 15503909063)) (node (lf 1876069) (lf 1071941933532561430) (lf 1876069) (lf 1876069))) (node (node (lf 12013723795) (lf 3424567) (lf 9445615768031868780592) (lf 12013723795)) (node (lf 132504104607889) (lf 918844280247222307) (lf 132504104607889) (lf 132504104607889)) (node (lf 114912724033677) (lf 7527136367765052981292) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726061) (lf 1071984265065775208) (lf 15906726061) (lf 15906726061))) (node (node (lf 10268893333) (lf 3162467) (lf 10268893333) (lf 10268893333)) (node (lf 7010591510958326464662) (lf 7822194185559232315408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309215443) (lf 7896161325630509187124) (lf 16309215443) (lf 16309215443)) (node (lf 141303419347153) (lf 9445777875628221857800) (lf 141303419347153) (lf 141303419347153))))) (node (node (node (node (lf 286739) (lf 13724904574675183108148) (lf 8781478918390379118604) (lf 286739)) (node (lf 990895282651873420) (lf 3482023) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526455) (lf 7084369458605781860368) (lf 12953526455) (lf 12953526455)) (node (lf 9003002017000365523092) (lf 8265060179407863906358) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 79791760533807327459983364) (lf 70927023792239) (lf 8707601875600417259542) (lf 79791760533807327459983364)) (node (lf 7046750217) (lf 878287699444989976) (lf 7046750217) (lf 7046750217)) (node (lf 96718788228421268288241712) (lf 9371756720948718764056) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1810637) (lf 792718755963994124) (lf 1810637) (lf 1810637))) (node (node (lf 11745222791) (lf 3277077) (lf 8560226089090658467876) (lf 11745222791)) (node (lf 97318524477583) (lf 1144008874291871788) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399367) (lf 7896026204447548293148) (lf 14027399367) (lf 14027399367)) (node (lf 7449944167) (lf 882796796832153638) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516071190661) (lf 3227973) (lf 9445804923614265196600) (lf 99516071190661)) (node (lf 64324987412517) (lf 1080980466318344259) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071978771065159878) (lf 7527082325669036064814) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16175194287) (lf 8781316786604770230280) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 7158066364012550996100) (lf 13798732086116386258998) (lf 8560027918612425900046) (lf 7158066364012550996100)) (node (lf 6509797401) (lf 3359103) (lf 6509797401) (lf 6509797401)) (node (lf 1548459) (lf 7822338300747308433424) (lf 1548459) (lf 1548459)) (node (lf 14430150809) (lf 8265060184905422045248) (lf 14430150809) (lf 14430150809))) (node (node (lf 9597722763) (lf 1729453182927241280) (lf 7674674279463350894614) (lf 9597722763)) (node (lf 7181017131) (lf 1008889885857701912) (lf 7181017131) (lf 7181017131)) (node (lf 680003) (lf 8265042148516679974936) (lf 680003) (lf 680003)) (node (lf 8657838173) (lf 882790748645785614) (lf 8657838173) (lf 8657838173))) (node (node (lf 3288473613) (lf 3277089) (lf 8560081975002093977638) (lf 3288473613)) (node (lf 35737416622125) (lf 864791188510081078) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560226109437932765320) (lf 7822338307344378200092) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781959) (lf 1098975076504469552) (lf 16577781959) (lf 16577781959))) (node (node (lf 5838659603) (lf 3490125) (lf 8781713142954398154832) (lf 5838659603)) (node (lf 134702591025317) (lf 6346364587667236257808) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192721) (lf 8265042160611307880494) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913457) (lf 6789149491433807593480) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 11074183301) (lf 16577896681) (lf 6125057704176870785044) (lf 11074183301)) (node (lf 3557138469) (lf 774698305241579536) (lf 3557138469) (lf 3557138469)) (node (lf 12953559213) (lf 7084252369413516525592) (lf 12953559213) (lf 12953559213)) (node (lf 761939) (lf 8855392030659290234956) (lf 761939) (lf 761939))) (node (node (lf 86321394720907) (lf 17248821441) (lf 7305658340891777351716) (lf 86321394720907)) (node (lf 90673421238059478307602444) (lf 878307490923020316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7822338331541218279556) (lf 6420241642551826022428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 1062934734143586324) (lf 1876163) (lf 1876163))) (node (node (lf 114910844559497) (lf 3408175) (lf 9445804913718660546598) (lf 114910844559497)) (node (lf 7583834161) (lf 963875879145463872) (lf 7583834161) (lf 7583834161)) (node (lf 59928820162573) (lf 7527055302971760164908) (lf 59928820162573) (lf 59928820162573)) (node (lf 109412288176133265261412394) (lf 1071964473856475204) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13745439023113) (lf 3539287) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123407855654) (lf 7084252365015470014480) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085556937) (lf 7822284277342989189172) (lf 123709085556937) (lf 123709085556937)) (node (lf 111225898279995991730552880) (lf 9076626821371245559816) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 10134560903) (lf 17248886969) (lf 9002839851673342902292) (lf 10134560903)) (node (lf 127005338427527) (lf 918841536031588368) (lf 127005338427527) (lf 127005338427527)) (node (lf 8523341879) (lf 6641611576436974796824) (lf 8523341879) (lf 8523341879)) (node (lf 1663131) (lf 828747552714588168) (lf 1663131) (lf 1663131))) (node (node (lf 7526974222789667537028) (lf 3482023) (lf 7231952429390097743908) (lf 7526974222789667537028)) (node (lf 8707709974640019669132) (lf 1144000075715338268) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1646665) (lf 7895990175650529263644) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 792723704772952100) (lf 7315693637) (lf 7315693637))) (node (node (lf 29138736029715) (lf 3211577) (lf 9003056039848619868208) (lf 29138736029715)) (node (lf 8855301943827497320592) (lf 1080973874818842696) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8117504253868195217548) (lf 7527172396562072010796) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177901) (lf 1071986464089030764) (lf 16175177901) (lf 16175177901))) (node (node (lf 101715094446217) (lf 3342691) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 9371720687753653223440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 8265105214304626065460) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314353) (lf 6051207673089068548108) (lf 141303419314353) (lf 141303419314353))))) (node (node (node (node (lf 1204357) (lf 2007269) (lf 9445669791436188024844) (lf 1204357)) (node (lf 237593) (lf 3309941) (lf 237593) (lf 237593)) (node (lf 12416622745) (lf 8264961079325340647440) (lf 12416622745) (lf 12416622745)) (node (lf 12618104422856248672278) (lf 9371900852629469298742) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 84122371432581) (lf 1153061708850118878) (lf 9445471638550141501462) (lf 84122371432581)) (node (lf 3825508361) (lf 819744752580083736) (lf 3825508361) (lf 3825508361)) (node (lf 106115557171377) (lf 8264961083723387158552) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510338135) (lf 936833944040112140) (lf 6510338135) (lf 6510338135))) (node (node (lf 1140973581) (lf 3375385) (lf 9076734923155465437220) (lf 1140973581)) (node (lf 131403519221903) (lf 1008901984982138926) (lf 131403519221903) (lf 131403519221903)) (node (lf 13490512009) (lf 7379562406379015110684) (lf 13490512009) (lf 13490512009)) (node (lf 7986864231) (lf 1062940781927301158) (lf 7986864231) (lf 7986864231))) (node (node (lf 117110136348821) (lf 3162439) (lf 8707800059272789360708) (lf 117110136348821)) (node (lf 64325255864341) (lf 1080981565829988419) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071978771065127054) (lf 9371756733043346669614) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17114718439) (lf 7231799291609604079624) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 4630585349) (lf 16577880279) (lf 9445471634152094990350) (lf 4630585349)) (node (lf 4362280977) (lf 3473791) (lf 4362280977) (lf 4362280977)) (node (lf 1564827) (lf 8855391997673941401616) (lf 1564827) (lf 1564827)) (node (lf 1761481) (lf 8265096213702441074752) (lf 1761481) (lf 1761481))) (node (node (lf 7453250302387237781643) (lf 17249067201) (lf 8781532967083465801750) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 1143997876691820568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728707) (lf 7896125281440327368728) (lf 1728707) (lf 1728707)) (node (lf 17248821471) (lf 1044920335231418382) (lf 17248821471) (lf 17248821471))) (node (node (lf 5435957257) (lf 3211559) (lf 7231952430489609371686) (lf 5435957257)) (node (lf 3288719377) (lf 1008906378532118582) (lf 3288719377) (lf 3288719377)) (node (lf 13758980235) (lf 9371864809538799108124) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 882806692436803640) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546404981246148614) (lf 3244369) (lf 9445795942803289505896) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 7084234350616960499728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716473473078722576) (lf 8265060175009817395246) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 70926084186217) (lf 6789194527430081380360) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 1105927) (lf 2105591) (lf 7674584206371291693076) (lf 1105927)) (node (lf 99517413499013) (lf 878297594512916496) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058205) (lf 7895909108658213191704) (lf 12685058205) (lf 12685058205)) (node (lf 680011) (lf 9371954907919625748556) (lf 680011) (lf 680011))) (node (node (lf 112710479093899) (lf 141303419248833) (lf 8781397866791225835556) (lf 112710479093899)) (node (lf 130303739125901) (lf 954852741669879836) (lf 130303739125901) (lf 130303739125901)) (node (lf 1630279) (lf 7379472334386467536924) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 738672810515529750) (lf 1892547) (lf 1892547))) (node (node (lf 936845489248256140) (lf 3375413) (lf 8560118009296671146032) (lf 936845489248256140)) (node (lf 97318524526737) (lf 1008911876090257472) (lf 97318524526737) (lf 97318524526737)) (node (lf 100344827885064449117683724) (lf 7527082324569524437036) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 1062958374113345606) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759301641) (lf 3473755) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104730988573316399126) (lf 7895909104260166680592) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 132505178579089) (lf 7527172400960118521908) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107217) (lf 8560172030501967134728) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 11208351879) (lf 1040507) (lf 8560172037099036901396) (lf 11208351879)) (node (lf 1035923583015338118) (lf 963849490866397200) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575607) (lf 7527055291976643887128) (lf 12953575607) (lf 12953575607)) (node (lf 6510321741) (lf 1044920334828765192) (lf 6510321741) (lf 6510321741))) (node (node (lf 7527046286980976582788) (lf 3211529) (lf 8707691955289546227748) (lf 7527046286980976582788)) (node (lf 61026184060967) (lf 864785697394393132) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874311) (lf 6715425576528734748700) (lf 57729796874311) (lf 57729796874311)) (node (lf 107598678076773038304034852) (lf 882795697320525860) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 46731190542357) (lf 3440955) (lf 9445804919216218685488) (lf 46731190542357)) (node (lf 3691421747) (lf 963882476215304259) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 9371846803936382615596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855504637150434525356) (lf 6493884492663606050824) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 828746454143238280) (lf 3309929) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825655861) (lf 7895990169053459496976) (lf 3825655861) (lf 3825655861)) (node (lf 12544308434414017740820) (lf 9372026952319524274228) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445818464107209818288) (lf 7231862344203410636812) (lf 9445818464107209818288) (lf 9445818464107209818288))))) (node (node (node (node (lf 1204359) (lf 16443547829) (lf 6051207674188580175886) (lf 1204359)) (node (lf 204817) (lf 3252619) (lf 204817) (lf 204817)) (node (lf 516147) (lf 7822284257551779889168) (lf 516147) (lf 516147)) (node (lf 16577650887) (lf 7527172407557188288576) (lf 16577650887) (lf 16577650887))) (node (node (lf 684626317392527492) (lf 1148553160883421374) (lf 7674593214670058078230) (lf 684626317392527492)) (node (lf 7046897713) (lf 900809545872900120) (lf 7046897713) (lf 7046897713)) (node (lf 9445602264933595545776) (lf 7527136356769936703512) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 778327) (lf 1098963530625744908) (lf 778327) (lf 778327))) (node (node (lf 26939175854089) (lf 3440925) (lf 9003056033251550101540) (lf 26939175854089)) (node (lf 7010555477762724118670) (lf 864790095440904244) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912455598217) (lf 8265006121918684200988) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 1153012774474874918) (lf 6912794663) (lf 6912794663))) (node (node (lf 7822230218758660702340) (lf 3293511) (lf 9076861041537218084932) (lf 7822230218758660702340)) (node (lf 93091568025198314593337364) (lf 1080987063388209219) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843418185) (lf 8264961095818015064110) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017710) (lf 6125057697579801018376) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 4630814725) (lf 17114783927) (lf 9076861011850404134926) (lf 4630814725)) (node (lf 10625756967207180632080) (lf 3342721) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 855787295240175770) (lf 9371909838938003128336) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101239449) (lf 8855401031261475225664) (lf 15101239449) (lf 15101239449))) (node (node (lf 42333143965709) (lf 141304358904033) (lf 9445669796933746163734) (lf 42333143965709)) (node (lf 59926672416805) (lf 783715955829489692) (lf 59926672416805) (lf 59926672416805)) (node (lf 46734412128261) (lf 8265096191712208519192) (lf 46734412128261) (lf 46734412128261)) (node (lf 843877) (lf 738675560972320788) (lf 843877) (lf 843877))) (node (node (lf 97316511015053) (lf 3457321) (lf 9445561719338782097446) (lf 97316511015053)) (node (lf 62125695688721) (lf 900825489529700416) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535388921925) (lf 8265105201110486532124) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145191) (lf 1062950677531951160) (lf 16175145191) (lf 16175145191))) (node (node (lf 819738705199775878) (lf 3424597) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9002857885867424645268) (lf 7895891089861657165840) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16174948557) (lf 8855446057362144362542) (lf 16174948557) (lf 16174948557)) (node (lf 62129722499121) (lf 8560081958509419560968) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 4764803079) (lf 2023609) (lf 8560036929110215540756) (lf 4764803079)) (node (lf 1026915284114751620) (lf 819734301515366416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1548445) (lf 6715389545532692463640) (lf 1548445) (lf 1548445)) (node (lf 1810643) (lf 9372026976508780085344) (lf 1810643) (lf 1810643))) (node (node (lf 95118293082253) (lf 3219847) (lf 7305703376888051138596) (lf 95118293082253)) (node (lf 103915728511117) (lf 963877533110681628) (lf 103915728511117) (lf 103915728511117)) (node (lf 12027736550504384708614) (lf 8264916049926136627228) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925283) (lf 882790749182656534) (lf 1925283) (lf 1925283))) (node (node (lf 1543675923) (lf 3506485) (lf 7305793455477668479024) (lf 1543675923)) (node (lf 132503030849681) (lf 1080971125838446656) (lf 132503030849681) (lf 132503030849681)) (node (lf 114912724082829) (lf 7527091331768779194412) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016382146554406048989228) (lf 1098992668690514000) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3825410057) (lf 3408225) (lf 3825410057) (lf 3825410057)) (node (lf 135802102669479) (lf 6420241635954756255760) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353681) (lf 8855337974269622157364) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363537) (lf 8560226073697495678984) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 13356032135) (lf 16443613405) (lf 9076861015148939018260) (lf 13356032135)) (node (lf 3825524773) (lf 1080953530431176720) (lf 3825524773) (lf 3825524773)) (node (lf 17114325175) (lf 8855220865286147522584) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 1107970729612066824) (lf 6241755165) (lf 6241755165))) (node (node (lf 3154239495) (lf 3195149) (lf 7305793448880598712356) (lf 3154239495)) (node (lf 91277957943850287122169894) (lf 918828892922937388) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535120437257) (lf 7822230220953321111580) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 1062939682415673380) (lf 15638241445) (lf 15638241445))) (node (node (lf 83417800140907063963435012) (lf 3350935) (lf 9076680890955053170744) (lf 83417800140907063963435012)) (node (lf 12148170899) (lf 1080976071694614604) (lf 12148170899) (lf 12148170899)) (node (lf 16040730823) (lf 8855355984270085161004) (lf 16040730823) (lf 16040730823)) (node (lf 13503521126143666995246) (lf 5534689829625983565832) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1286173) (lf 3309933) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 7084360451406527102992) (lf 4362543157) (lf 4362543157)) (node (lf 16443416787) (lf 8265006136212335362102) (lf 16443416787) (lf 16443416787)) (node (lf 16577896691) (lf 9445471633052583362572) (lf 16577896691) (lf 16577896691)))))) (node (node (node (node (node (lf 90117) (lf 1108019665060905138) (lf 7674638245168773726220) (lf 90117)) (node (lf 846763051944411276) (lf 3375473) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 101717107974297) (lf 8264952072126085890064) (lf 101717107974297) (lf 101717107974297)) (node (lf 14295802005) (lf 8265042165009354391606) (lf 14295802005) (lf 14295802005))) (node (node (lf 40133852274697) (lf 140753327849660) (lf 7305649325995941199894) (lf 40133852274697)) (node (lf 7046832167) (lf 1144021517400522768) (lf 7046832167) (lf 7046832167)) (node (lf 70922862534705) (lf 7896017195049270280216) (lf 70922862534705) (lf 70922862534705)) (node (lf 14832804045) (lf 738675560435449868) (lf 14832804045) (lf 14832804045))) (node (node (lf 9731956871) (lf 3211535) (lf 9445615761434799013924) (lf 9731956871)) (node (lf 97318524510351) (lf 1008913530458210348) (lf 97318524510351) (lf 97318524510351)) (node (lf 13490512069) (lf 7084369465202851627036) (lf 13490512069) (lf 13490512069)) (node (lf 16443547813) (lf 792724804284579878) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321931657349) (lf 3547567) (lf 9445777902016500924472) (lf 86321931657349)) (node (lf 1482805) (lf 1008922871206674499) (lf 1482805) (lf 1482805)) (node (lf 14966907023) (lf 6715425586424339398702) (lf 14966907023) (lf 14966907023)) (node (lf 132507192058031) (lf 7305577260705321746440) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 1597579) (lf 69826975031351) (lf 7231862345302922264590) (lf 1597579)) (node (lf 794689) (lf 3187075) (lf 794689) (lf 794689)) (node (lf 11585104751533025017898) (lf 8265042144118633463824) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101255893) (lf 9371846814931498893376) (lf 15101255893) (lf 15101255893))) (node (node (lf 900803498022609028) (lf 70926084087873) (lf 9445525681745670045718) (lf 900803498022609028)) (node (lf 1400875) (lf 954846689523949592) (lf 1400875) (lf 1400875)) (node (lf 565315) (lf 9371810764144247308312) (lf 565315) (lf 565315)) (node (lf 17114587351) (lf 747682759824424974) (lf 17114587351) (lf 17114587351))) (node (node (lf 1140957193) (lf 3473695) (lf 9445804912619148918820) (lf 1140957193)) (node (lf 8781505959233624260750) (lf 1008913530995081268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027399305) (lf 8265042150715703230492) (lf 14027399305) (lf 14027399305)) (node (lf 16577847527) (lf 1044931880975925296) (lf 16577847527) (lf 16577847527))) (node (node (lf 5838675991) (lf 3391821) (lf 8707908152260916215888) (lf 5838675991)) (node (lf 103916265447589) (lf 1144046255204073539) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192777) (lf 8265006131814288850990) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946225) (lf 8781388844198808289288) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 10000375941) (lf 140204310323415) (lf 7305586274501646270484) (lf 10000375941)) (node (lf 1400995) (lf 702640711203520528) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 6420169582758764707864) (lf 4094074909) (lf 4094074909)) (node (lf 1843353) (lf 8855401035659521736776) (lf 1843353) (lf 1843353))) (node (node (lf 81000833945388945089052676) (lf 2105537) (lf 6494001601647080685604) (lf 81000833945388945089052676)) (node (lf 90673421184014633310388236) (lf 878301993364799516) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 112713432342661) (lf 8855446045267516456984) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 891797948303196180) (lf 1892581) (lf 1892581))) (node (node (lf 97316510998665) (lf 3506477) (lf 9445777892120896274470) (lf 97316510998665)) (node (lf 62126769446957) (lf 954868685058244672) (lf 62126769446957) (lf 62126769446957)) (node (lf 59928551710733) (lf 9372026939125384740892) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080992019110461640) (lf 936856482887630916) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 963870385950048390) (lf 3424599) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 65424633258023) (lf 6420169578360718196752) (lf 65424633258023) (lf 65424633258023)) (node (lf 16175079633) (lf 8855256909476329340980) (lf 16175079633) (lf 16175079633)) (node (lf 111225898279995991999184944) (lf 8560117987306438590472) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 4764917767) (lf 16443580601) (lf 7305739396888977145876) (lf 4764917767)) (node (lf 88859811120685952352403462) (lf 900827137522073616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523358271) (lf 8264916047727113371672) (lf 8523358271) (lf 8523358271)) (node (lf 1826971) (lf 738675560167014408) (lf 1826971) (lf 1826971))) (node (node (lf 112711552835717) (lf 3326211) (lf 9002803831672416895012) (lf 112711552835717)) (node (lf 8707709976289488486564) (lf 1080949679992627228) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430036103) (lf 7379481341585722294300) (lf 14430036103) (lf 14430036103)) (node (lf 7315726437) (lf 1107970730551590934) (lf 7315726437) (lf 7315726437))) (node (node (lf 14161207443) (lf 3473719) (lf 8560181059691454447664) (lf 14161207443)) (node (lf 864788446912544912) (lf 918844286085726280) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130306155323533) (lf 7822284272944942678060) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177957) (lf 1099005862830047336) (lf 16175177957) (lf 16175177957))) (node (node (lf 101715094462601) (lf 3195235) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 7895981161854204739600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 8265096207105371308084) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347121) (lf 9076861008551869251592) (lf 141303419347121) (lf 141303419347121))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2007283) (lf 7674728317161321299980) (lf 77978150488493595035746308)) (node (lf 8117414155484147122316) (lf 3178869) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12416639129) (lf 7379517363785671557136) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 8855355989767643299894) (lf 1761367) (lf 1761367))) (node (node (lf 84122371432583) (lf 115457138711704186634616894) (lf 8781388851895389683734) (lf 84122371432583)) (node (lf 3825606693) (lf 774708756306296856) (lf 3825606693) (lf 3825606693)) (node (lf 106115691389105) (lf 7084369463003828371480) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832738461) (lf 828747552983023628) (lf 14832738461) (lf 14832738461))) (node (node (lf 783705509597364358) (lf 3211543) (lf 8707800041680603316260) (lf 783705509597364358)) (node (lf 131403519221927) (lf 864786796906020910) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035271) (lf 8264961085922410414108) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986815079) (lf 891803996086911014) (lf 7986815079) (lf 7986815079))) (node (node (lf 117110136316053) (lf 3260741) (lf 7674737355146901635140) (lf 117110136316053)) (node (lf 64324987412501) (lf 1144030862041055299) (lf 64324987412501) (lf 64324987412501)) (node (lf 999913480043151502) (lf 7896017207143898185774) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114718443) (lf 9076464691784659927048) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 1089541) (lf 13798700558169410289718) (lf 8707601871202370748430) (lf 1089541)) (node (lf 4362313745) (lf 3383707) (lf 4362313745) (lf 4362313745)) (node (lf 1548443) (lf 8265060158517142978576) (lf 1548443) (lf 1548443)) (node (lf 15101255881) (lf 8855355995265201438784) (lf 15101255881) (lf 15101255881))) (node (node (lf 11476770955) (lf 2105599) (lf 8560117995003019984918) (lf 11476770955)) (node (lf 11745468587) (lf 1008913529116033048) (lf 11745468587) (lf 11745468587)) (node (lf 1614019) (lf 8855337958876459368472) (lf 1614019) (lf 1614019)) (node (lf 8657838161) (lf 882783600545136654) (lf 8657838161) (lf 8657838161))) (node (node (lf 5435957261) (lf 3326241) (lf 8781442903887011250214) (lf 5435957261)) (node (lf 26941189365777) (lf 963870381587324982) (lf 26941189365777) (lf 26941189365777)) (node (lf 1663051) (lf 7896125283639350624284) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 1107982275759226928) (lf 16577781927) (lf 16577781927))) (node (node (lf 3691175943) (lf 3539277) (lf 9076861048134287851600) (lf 3691175943)) (node (lf 134702591025301) (lf 6420151563962208682000) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396716473473078755400) (lf 8855337970971087274030) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 70926084202577) (lf 7674593206973476683784) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 13221666949) (lf 2023669) (lf 6493992585651732906004) (lf 13221666949)) (node (lf 3557072901) (lf 878296495001272336) (lf 3557072901) (lf 3557072901)) (node (lf 12953559197) (lf 7379400274593406222360) (lf 12953559197) (lf 12953559197)) (node (lf 761931) (lf 8265105227498765598796) (lf 761931) (lf 761931))) (node (node (lf 95117487743115) (lf 17248952545) (lf 7674593222366639472676) (lf 95117487743115)) (node (lf 97318390292645) (lf 900809546141335580) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412634141899923931268) (lf 6641602571436743295004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 1071941933398343700) (lf 1876131) (lf 1876131))) (node (node (lf 792713258540826760) (lf 3440943) (lf 7231952435987167510576) (lf 792713258540826760)) (node (lf 7583703057) (lf 963877535526600768) (lf 7583703057) (lf 7583703057)) (node (lf 59928551661581) (lf 8264925065921484406828) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 1107993270875504708) (lf 16040960235) (lf 16040960235))) (node (node (lf 31337759301653) (lf 3359067) (lf 31337759301653) (lf 31337759301653)) (node (lf 93696104730989123407855638) (lf 7379400270195359711248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912724066449) (lf 8265006135112823734324) (lf 114912724066449) (lf 114912724066449)) (node (lf 111225898279994892218925104) (lf 9445561702846107680776) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 11208302727) (lf 2105529) (lf 9076626827968315326484) (lf 11208302727)) (node (lf 127005875298439) (lf 954852740864573456) (lf 127005875298439) (lf 127005875298439)) (node (lf 516143) (lf 6715398552731947221016) (lf 516143) (lf 516143)) (node (lf 999920077649821850) (lf 882790748243132424) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 7527046280383705464964) (lf 3514795) (lf 7305739405685070168100) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 1144021518205829148) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120453701) (lf 8264925057125391384604) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693605) (lf 792723702625468452) (lf 7315693605) (lf 7315693605))) (node (node (lf 29139004465171) (lf 3277113) (lf 9445777897618454413360) (lf 29139004465171)) (node (lf 1080969475564880016) (lf 1144024264971190339) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8707800064226900869260) (lf 7896107278036934131756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 1099008061853302892) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268876937) (lf 3424613) (lf 10268876937) (lf 10268876937)) (node (lf 9076653868811560468630) (lf 6641611572038928285712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262509879364) (lf 8855401024664405458996) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132506789224625) (lf 6125057699778824273932) (lf 132506789224625) (lf 132506789224625))))) (node (node (node (node (lf 1335429) (lf 2007253) (lf 9445777877827245113356) (lf 1335429)) (node (lf 237585) (lf 3162487) (lf 237585) (lf 237585)) (node (lf 12953526425) (lf 8855256889685120040976) (lf 12953526425) (lf 12953526425)) (node (lf 14430134471) (lf 8265105215404137693238) (lf 14430134471) (lf 14430134471))) (node (node (lf 110510650499205) (lf 1153061708850118846) (lf 6494001593950499291158) (lf 110510650499205)) (node (lf 7046897701) (lf 864780748853870616) (lf 7046897701) (lf 7046897701)) (node (lf 141300197728433) (lf 8855256894083166552088) (lf 141300197728433) (lf 141300197728433)) (node (lf 8523620447) (lf 1044920335097200652) (lf 8523620447) (lf 8523620447))) (node (node (lf 26939175854093) (lf 3490073) (lf 9445669804630327558180) (lf 26939175854093)) (node (lf 131403384971431) (lf 1008913530592428078) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595147913) (lf 7527136358968959959068) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927751) (lf 1071947981182058534) (lf 7449927751) (lf 7449927751))) (node (node (lf 6641530511650192507012) (lf 3211591) (lf 8781587035567761784900) (lf 6641530511650192507012)) (node (lf 64324987297813) (lf 1144031961552699459) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071978770662473870) (lf 7084369475098456277038) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203773452463) (lf 7305586267904576503816) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 1409392645) (lf 16577880247) (lf 8781442890692871716878) (lf 1409392645)) (node (lf 6509764625) (lf 3506559) (lf 6509764625) (lf 6509764625)) (node (lf 1466539) (lf 9371900831738748370960) (lf 1466539) (lf 1466539)) (node (lf 1761433) (lf 8855392024062220468288) (lf 1761433) (lf 1761433))) (node (node (lf 1155085) (lf 17249067249) (lf 8560181045397803286550) (lf 1155085)) (node (lf 1417261) (lf 1143997876692082712) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 8265060162915189489688) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 1062934733740933134) (lf 15101305041) (lf 15101305041))) (node (node (lf 44533509398537) (lf 3227943) (lf 7674674288259443916838) (lf 44533509398537)) (node (lf 7583703087) (lf 1008913531129298998) (lf 7583703087) (lf 7583703087)) (node (lf 1925323) (lf 8265096193911231774748) (lf 1925323) (lf 1925323)) (node (lf 7584161893) (lf 891813891691561016) (lf 7584161893) (lf 7584161893))) (node (node (lf 100615582834835) (lf 3342673) (lf 9076870070726705397868) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 7379382255796850196496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 101553901350691461164236816) (lf 8265096203806836424750) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129722695761) (lf 7231916385199915925512) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1006706695) (lf 17249001657) (lf 8560027921910960783380) (lf 1006706695)) (node (lf 125906229502117) (lf 810737552788455440) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548469) (lf 8264843990133075312664) (lf 1548469) (lf 1548469)) (node (lf 1007691) (lf 9372026965513663807564) (lf 1007691) (lf 1007691))) (node (node (lf 86321394720901) (lf 3162371) (lf 9445480653445977653284) (lf 86321394720901)) (node (lf 103915728511141) (lf 954848888547205148) (lf 103915728511141) (lf 103915728511141)) (node (lf 12027664485213765386246) (lf 7527046286976412385308) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892515) (lf 747682760361295894) (lf 1892515) (lf 1892515))) (node (node (lf 936845489248256136) (lf 3391797) (lf 8707691961886615994416) (lf 936845489248256136)) (node (lf 132503030849709) (lf 1008913531800387648) (lf 132503030849709) (lf 132503030849709)) (node (lf 100344827939109294114947084) (lf 7822230229749414133804) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1071986469458493610) (lf 1044949473161969744) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1677893641) (lf 3490139) (lf 1677893641) (lf 1677893641)) (node (lf 101717107957927) (lf 8264843985735028801552) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353737) (lf 7822320306140008218676) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107185) (lf 9445615746041636225032) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 13355835527) (lf 1007723) (lf 7674737328758622568468) (lf 13355835527)) (node (lf 1035927981061849222) (lf 1008895936393117712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575599) (lf 7822203197156533583896) (lf 12953575599) (lf 12953575599)) (node (lf 6510321693) (lf 1062934733338279944) (lf 6510321693) (lf 6510321693))) (node (node (lf 1171471) (lf 3227913) (lf 8781478931584518651940) (lf 1171471)) (node (lf 61026184060943) (lf 878307491996762156) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120453641) (lf 7084360458003596869660) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 891802896575283236) (lf 15906709733) (lf 15906709733))) (node (node (lf 46732801155093) (lf 3473723) (lf 7305793459875714990136) (lf 46732801155093)) (node (lf 3557187603) (lf 1008918477656555596) (lf 3557187603) (lf 3557187603)) (node (lf 14027415751) (lf 7822338316140471222316) (lf 14027415751) (lf 14027415751)) (node (lf 1957999) (lf 6789032397843495747592) (lf 1957999) (lf 1957999))) (node (node (lf 1286299) (lf 3342697) (lf 1286299) (lf 1286299)) (node (lf 31339772813337) (lf 8264925050528321617936) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726246480931749908) (lf 7379562420672666271798) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445818464106941382832) (lf 7305649320498383061004) (lf 9445818464106941382832) (lf 9445818464106941382832))))) (node (node (node (node (lf 1335431) (lf 16443416757) (lf 6493929531958414721038) (lf 1335431)) (node (lf 532505) (lf 3277175) (lf 532505) (lf 532505)) (node (lf 516139) (lf 7896071233846752313360) (lf 516139) (lf 516139)) (node (lf 14430036119) (lf 7822320312737077985344) (lf 14430036119) (lf 14430036119))) (node (node (lf 7379382255801213173892) (lf 2105473) (lf 8560036930209727168534) (lf 7379382255801213173892)) (node (lf 7046832137) (lf 900827138058944536) (lf 7046832137) (lf 7046832137)) (node (lf 1153027620231151800) (lf 7822284261949826400280) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1040479) (lf 1153006726154289164) (lf 1040479) (lf 1040479))) (node (node (lf 44531361898505) (lf 3473693) (lf 9076843009546522525732) (lf 44531361898505)) (node (lf 8781505959783715651750) (lf 864790088998453300) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15638012101) (lf 8855301932278463594524) (lf 15638012101) (lf 15638012101)) (node (lf 16040927463) (lf 828759098861748272) (lf 16040927463) (lf 16040927463))) (node (node (lf 7822230220957683957892) (lf 3342663) (lf 8560226107782356140102) (lf 7822230220957683957892)) (node (lf 93091568025198314593222676) (lf 1080987068958376032) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535388905489) (lf 8855256906177794457646) (lf 44535388905489) (lf 44535388905489)) (node (lf 1974385) (lf 6493992579054663139336) (lf 1974385) (lf 1974385)))) (node (node (node (lf 9463472261) (lf 16577781975) (lf 6051207677487115059220) (lf 9463472261)) (node (lf 303139) (lf 734170311808974864) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 8855446040869469945872) (lf 4362575925) (lf 4362575925)) (node (lf 1745097) (lf 9371909865326282195008) (lf 1745097) (lf 1745097))) (node (node (lf 42334217707533) (lf 141304358904001) (lf 8781695096670051434518) (lf 42334217707533)) (node (lf 59926672416781) (lf 783712101566103580) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926090784102505085681668) (lf 8855392002071987912728) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942183) (lf 747682760227078164) (lf 942183) (lf 942183))) (node (node (lf 114908697059469) (lf 3375405) (lf 7674728331454972461094) (lf 114908697059469)) (node (lf 4362477613) (lf 900825483422752832) (lf 4362477613) (lf 4362477613)) (node (lf 59928820162635) (lf 8855401011470265925660) (lf 59928820162635) (lf 59928820162635)) (node (lf 132506789404873) (lf 1071957876786708536) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 963853893275631750) (lf 3473749) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1499191) (lf 8264825971336519286800) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 9371954891426951331886) (lf 14027432081) (lf 14027432081)) (node (lf 70926084153425) (lf 9445525674049088651272) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 1543626759) (lf 17248985321) (lf 6789194534027151147028) (lf 1543626759)) (node (lf 1026919682161262724) (lf 864780748316999696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1564735) (lf 7084324427007554584600) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 698134917183275016) (lf 1810635) (lf 1810635))) (node (node (lf 112710479126669) (lf 3227907) (lf 7674638258362913259556) (lf 112710479126669)) (node (lf 130304007577741) (lf 1008895937198424092) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430052551) (lf 8855211860285916020764) (lf 14430052551) (lf 14430052551)) (node (lf 1990851) (lf 891797948437413910) (lf 1990851) (lf 1990851))) (node (node (lf 10134659219) (lf 3522869) (lf 7674728336952530599984) (lf 10134659219)) (node (lf 106114751766673) (lf 1144019869408149568) (lf 106114751766673) (lf 106114751766673)) (node (lf 112713566560397) (lf 8264961094718503436332) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177963) (lf 1107999867945271376) (lf 16175177963) (lf 16175177963))) (node (node (lf 10330428896601853558792) (lf 3473761) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 100617327796375) (lf 7084324422609508073488) (lf 100617327796375) (lf 100617327796375)) (node (lf 8855446076609772716176) (lf 9371846808334429126708) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419347177) (lf 8707800026287440527368) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 7305658333200028598407) (lf 16443613373) (lf 6125057705276382412822) (lf 7305658333200028598407)) (node (lf 2617548809) (lf 1080943082922860560) (lf 2617548809) (lf 2617548809)) (node (lf 17114325167) (lf 9371729699350954491928) (lf 17114325167) (lf 17114325167)) (node (lf 15101305045) (lf 1153006725885853704) (lf 15101305045) (lf 15101305045))) (node (node (lf 9961448974183116652550) (lf 3244301) (lf 7674728330355460833316) (lf 9961448974183116652550)) (node (lf 91277957880799342247591950) (lf 918841537910636588) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729259970569) (lf 7896017197248293535772) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 1071946881670430756) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321931657363) (lf 3375425) (lf 9445615772429915291704) (lf 86321931657363)) (node (lf 16308936883) (lf 1080976073842098252) (lf 16308936883) (lf 16308936883)) (node (lf 14027382927) (lf 8265096202707324796972) (lf 14027382927) (lf 14027382927)) (node (lf 16175194347) (lf 6051198663690790535176) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946329101) (lf 3342701) (lf 1946329101) (lf 1946329101)) (node (lf 3825639449) (lf 7379508356586416799760) (lf 3825639449) (lf 3825639449)) (node (lf 14295916693) (lf 8855301946572114755638) (lf 14295916693) (lf 14295916693)) (node (lf 16443662547) (lf 6789149493632830849036) (lf 16443662547) (lf 16443662547)))))) (node (node (node (node (node (lf 155653) (lf 2007157) (lf 7231952416195958210572) (lf 155653)) (node (lf 990878240020267148) (lf 3408241) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12416639157) (lf 8855247882485865283600) (lf 12416639157) (lf 12416639157)) (node (lf 16443416725) (lf 8855337975369133785142) (lf 16443416725) (lf 16443416725))) (node (node (lf 4899086345) (lf 134156258083004) (lf 7674584207470803320854) (lf 4899086345)) (node (lf 3825524745) (lf 734172511369134104) (lf 3825524745) (lf 3825524745)) (node (lf 8657575993) (lf 8264952076524132401176) (lf 8657575993) (lf 8657575993)) (node (lf 1810645) (lf 738667312957390860) (lf 1810645) (lf 1810645))) (node (node (lf 11745239183) (lf 3244303) (lf 7674737337554715590692) (lf 11745239183)) (node (lf 131403519221931) (lf 1080958479508570156) (lf 131403519221931) (lf 131403519221931)) (node (lf 128106595147973) (lf 7379517370382741323804) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 792724802137096230) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516339658901) (lf 3178821) (lf 8781713129760258621496) (lf 99516339658901)) (node (lf 31339638579237) (lf 1008922877850550356) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040648847) (lf 7084360467899201519662) (lf 16040648847) (lf 16040648847)) (node (lf 17114734831) (lf 7674512142180183867400) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 1335443) (lf 13798732086116386390102) (lf 7305649321597894688782) (lf 1335443)) (node (lf 1946361873) (lf 3219847) (lf 1946361873) (lf 1946361873)) (node (lf 1564861) (lf 8855337954478412857360) (lf 1564861) (lf 1564861)) (node (lf 14430150857) (lf 7822338327135587500096) (lf 14430150857) (lf 14430150857))) (node (node (lf 1138699) (lf 1729453183866765376) (lf 7231952421693516349462) (lf 1138699)) (node (lf 3154485291) (lf 963877532842246168) (lf 3154485291) (lf 3154485291)) (node (lf 581699) (lf 7527172385566955733016) (lf 581699) (lf 581699)) (node (lf 2089183) (lf 792718756098211854) (lf 2089183) (lf 2089183))) (node (node (lf 26939175837705) (lf 3490079) (lf 6789194543922755797030) (lf 26939175837705)) (node (lf 1450033) (lf 1144013272338382900) (lf 1450033) (lf 1450033)) (node (lf 128107132035209) (lf 8855337961075482624028) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 1062946279485440048) (lf 16040911047) (lf 16040911047))) (node (node (lf 47832447000599) (lf 3440973) (lf 8781695128555888640080) (lf 47832447000599)) (node (lf 103916265447573) (lf 1144046259834699888) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750363153) (lf 8855301942174068244526) (lf 53331750363153) (lf 53331750363153)) (node (lf 70926084202601) (lf 9445471630853560107016) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 11074117765) (lf 140204310192311) (lf 7674521155976508391444) (lf 11074117765)) (node (lf 1466531) (lf 878287698908119056) (lf 1466531) (lf 1466531)) (node (lf 4094009373) (lf 6641530511643681980440) (lf 4094009373) (lf 4094009373)) (node (lf 1646745) (lf 8855446071655795523656) (lf 1646745) (lf 1646745))) (node (node (lf 81000834017446539126980612) (lf 17248952545) (lf 6789149506826970382372) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 864780749122306076) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 117111747289221) (lf 9371954879332323426328) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 936833944576983060) (lf 1925349) (lf 1925349))) (node (node (lf 114908697043081) (lf 3522861) (lf 9076861025044543668262) (lf 114908697043081)) (node (lf 62125695672337) (lf 954868679756505152) (lf 62125695672337) (lf 62125695672337)) (node (lf 59928820162629) (lf 7084333445201925619756) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 1044942876092203076) (lf 1925227) (lf 1925227))) (node (node (lf 1253401) (lf 3473751) (lf 1253401) (lf 1253401)) (node (lf 65424633159703) (lf 6641530507245635469328) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206673) (lf 7379562419573154644020) (lf 15101206673) (lf 15101206673)) (node (lf 111225344864161882050265136) (lf 8781478916191355863048) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 4765048839) (lf 2007225) (lf 7674674278363839266836) (lf 4765048839)) (node (lf 100617059360903) (lf 918823943845543952) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309039) (lf 8855211858086892765208) (lf 4228309039) (lf 4228309039)) (node (lf 1728715) (lf 747682759421771784) (lf 1728715) (lf 1728715))) (node (node (lf 112711552966797) (lf 3350935) (lf 9076590807967389319204) (lf 112711552966797)) (node (lf 8707655931444491223180) (lf 1080971123422527516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15503777927) (lf 7527055294175667142684) (lf 15503777927) (lf 15503777927)) (node (lf 7852597349) (lf 747687708499165220) (lf 7852597349) (lf 7852597349))) (node (node (lf 7748434236364146507923) (lf 3506487) (lf 8560226095687728234544) (lf 7748434236364146507923)) (node (lf 1080969475564880044) (lf 918844288233209928) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130305886822541) (lf 8265006130714777223212) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 1108013062084804712) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268893321) (lf 3260771) (lf 10268893321) (lf 10268893321)) (node (lf 9076653869361651925142) (lf 8264916043329066860560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929188018558074372242) (lf 8855392017465150701620) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057660081) (lf 6051171644292049518604) (lf 132507057660081) (lf 132507057660081))))) (node (node (node (node (lf 1106053) (lf 16443662517) (lf 8560226075896518934540) (lf 1106053)) (node (lf 188431) (lf 3195253) (lf 188431) (lf 188431)) (node (lf 106115288703129) (lf 7527091316375616405520) (lf 106115288703129) (lf 106115288703129)) (node (lf 65426780905495) (lf 9371864823832450269238) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 110510650499207) (lf 115457138711704186097745982) (lf 9002749780780306956310) (lf 110510650499207)) (node (lf 3288637449) (lf 783715955561054232) (lf 3288637449) (lf 3288637449)) (node (lf 141300197744825) (lf 7379517368183718068248) (lf 141300197744825) (lf 141300197744825)) (node (lf 1810589) (lf 882790748511567884) (lf 1810589) (lf 1810589))) (node (node (lf 1187857) (lf 3277079) (lf 8781587017975575740452) (lf 1187857)) (node (lf 105015240155279) (lf 878307492130979886) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455614601) (lf 8855256896282189807644) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274567) (lf 936839992360697894) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516339626117) (lf 3293509) (lf 8560181070686570725444) (lf 99516339626117)) (node (lf 31339638464533) (lf 1008923975214694486) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071971074081079438) (lf 8264952088618760306734) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 140203773485231) (lf 9445399573259522048008) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 872488965) (lf 13798732086115580952630) (lf 9002749776382260445198) (lf 872488965)) (node (lf 6509797393) (lf 3408255) (lf 6509797393) (lf 6509797393)) (node (lf 1564851) (lf 8855355968876922372112) (lf 1564851) (lf 1564851)) (node (lf 1843415) (lf 9371864829330008408128) (lf 1843415) (lf 1843415))) (node (node (lf 13624254603) (lf 17249067249) (lf 7674728322658879438870) (lf 13624254603)) (node (lf 11745452171) (lf 1080953530968047640) (lf 11745452171) (lf 11745452171)) (node (lf 1630403) (lf 9371846792941266337816) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450695248) (lf 891797947900542990) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 44533509398541) (lf 3309861) (lf 9002803832771928522790) (lf 44533509398541)) (node (lf 62125695688749) (lf 1008906378532012067) (lf 62125695688749) (lf 62125695688749)) (node (lf 7181279307) (lf 8265060165114212745244) (lf 7181279307) (lf 7181279307)) (node (lf 15503777959) (lf 1153018272033013808) (lf 15503777959) (lf 15503777959))) (node (node (lf 5838659591) (lf 3178833) (lf 9445795929609149972560) (lf 5838659591)) (node (lf 134702322458773) (lf 6641512492847125954576) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396644407632368042000) (lf 9371846805035894243374) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 70926084202545) (lf 8560036922513145774088) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 13221798021) (lf 16577896633) (lf 6789140490831622602772) (lf 13221798021)) (node (lf 6778429477) (lf 783715955024183312) (lf 6778429477) (lf 6778429477)) (node (lf 1581245) (lf 7526974227183351070744) (lf 1581245) (lf 1581245)) (node (lf 778323) (lf 8855401037858544992332) (lf 778323) (lf 778323))) (node (node (lf 112709673787531) (lf 17248952513) (lf 8560036937906308562980) (lf 112709673787531)) (node (lf 97318390292621) (lf 900827138327379996) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670170696942895236) (lf 6715389547731715719196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 1107970730417373204) (lf 1925351) (lf 1925351))) (node (node (lf 936828446616682632) (lf 3457327) (lf 7305739412282139934768) (lf 936828446616682632)) (node (lf 62126769446929) (lf 1008911876090232867) (lf 62126769446929) (lf 62126769446929)) (node (lf 100344827939109294114947140) (lf 8855220876281263800364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 1153029267149291588) (lf 15906726091) (lf 15906726091))) (node (node (lf 1677910025) (lf 3391835) (lf 1677910025) (lf 1677910025)) (node (lf 93696104703966975552176150) (lf 7526974222785304559632) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132506252353741) (lf 8855301945472603127860) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107241) (lf 7305793433487435923464) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 13355786375) (lf 1908921) (lf 7305793440084505690132) (lf 13355786375)) (node (lf 819750800901554310) (lf 954842291477438480) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8523341871) (lf 7084333434206809341976) (lf 8523341871) (lf 8523341871)) (node (lf 1810525) (lf 891797947497889800) (lf 1810525) (lf 1810525))) (node (node (lf 7527046286980976582794) (lf 3547567) (lf 7674674287159932289060) (lf 7527046286980976582794)) (node (lf 1433647) (lf 783720904101576748) (lf 1433647) (lf 1433647)) (node (lf 57729259987013) (lf 8855220867485170778140) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 828752501791981604) (lf 7852564549) (lf 7852564549))) (node (node (lf 46731190509587) (lf 3359035) (lf 9076861030542101807152) (lf 46731190509587)) (node (lf 1080969475564863632) (lf 954875276826345539) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8707854109071898132620) (lf 8265042159511796252716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 1108015261108060268) (lf 15906676909) (lf 15906676909))) (node (node (lf 12416393365) (lf 3178857) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 7084333429808762830864) (lf 1515577) (lf 1515577)) (node (lf 12544200348022960848916) (lf 8855446060660679245876) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9445818464107210014928) (lf 6493992581253686394892) (lf 9445818464107210014928) (lf 9445818464107210014928))))) (node (node (node (node (lf 1597573) (lf 2007221) (lf 9076861010750892507148) (lf 1597573)) (node (lf 532509) (lf 3211639) (lf 532509) (lf 532509)) (node (lf 499763) (lf 7379562399781945344016) (lf 499763) (lf 499763)) (node (lf 14430134423) (lf 8855446061760190873654) (lf 14430134423) (lf 14430134423))) (node (node (lf 110511187370117) (lf 1153061708849987774) (lf 6789149499130388987926) (lf 110511187370117)) (node (lf 7046733833) (lf 864774695835664408) (lf 7046733833) (lf 7046733833)) (node (lf 141300197695665) (lf 9371765728147973521432) (lf 141300197695665) (lf 141300197695665)) (node (lf 794719) (lf 1062934733606715404) (lf 794719) (lf 794719))) (node (node (lf 44531361898509) (lf 3375389) (lf 8707908128071660404772) (lf 44531361898509)) (node (lf 131404458746023) (lf 1144009973803499566) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027399365) (lf 7822284264148849655836) (lf 14027399365) (lf 14027399365)) (node (lf 7986798663) (lf 1098969578946330662) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822122132367603810436) (lf 3227975) (lf 9445669822222513602628) (lf 7822122132367603810436)) (node (lf 93089501971846011145191444) (lf 1144031966183538774) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 7379517380278345973806) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 7674521149379438624776) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 4630618117) (lf 17114783975) (lf 7674728318260832927758) (lf 4630618117)) (node (lf 6510092313) (lf 3539327) (lf 6510092313) (lf 6510092313)) (node (lf 1466523) (lf 8265105194513416765456) (lf 1466523) (lf 1466523)) (node (lf 15101239497) (lf 9371900858127027437632) (lf 15101239497) (lf 15101239497))) (node (node (lf 24740957888523) (lf 17249067233) (lf 8560226081394077073430) (lf 24740957888523)) (node (lf 59926403964941) (lf 774708756574732316) (lf 59926403964941) (lf 59926403964941)) (node (lf 46734412161093) (lf 8855355973274968883224) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821457) (lf 1071941932995690510) (lf 17248821457) (lf 17248821457))) (node (node (lf 5436219409) (lf 3260711) (lf 8560118003799113007142) (lf 5436219409)) (node (lf 35737416622097) (lf 1144014371850010678) (lf 35737416622097) (lf 35737416622097)) (node (lf 1663115) (lf 8855392004271011168284) (lf 1663115) (lf 1663115)) (node (lf 7584161865) (lf 936849887965347896) (lf 7584161865) (lf 7584161865))) (node (node (lf 100615582834823) (lf 3375445) (lf 9076897092324469669996) (lf 100615582834823)) (node (lf 9002839869819446395028) (lf 7526956208386795044880) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027432137) (lf 8265105211006091182126) (lf 14027432137) (lf 14027432137)) (node (lf 70926084186193) (lf 7305703361494888349704) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 1543577607) (lf 2023657) (lf 6494001592850987663380) (lf 1543577607)) (node (lf 810742502000967812) (lf 810727102260609040) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12684992669) (lf 8855139800492854706200) (lf 12684992669) (lf 12684992669)) (node (lf 12765696389844770111562) (lf 9371954912317672259668) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 95117487743109) (lf 3187075) (lf 6789194542823244169252) (lf 95117487743109)) (node (lf 97318390243469) (lf 954870333855924252) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027736542807803314182) (lf 7822194192156302082076) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990891) (lf 792718756635082774) (lf 1990891) (lf 1990891))) (node (node (lf 936845489248239752) (lf 3424565) (lf 9002839867066505691184) (lf 936845489248239752)) (node (lf 106114751783057) (lf 1080969474624847936) (lf 106114751783057) (lf 106114751783057)) (node (lf 100344827939107644646129676) (lf 8264952087519248678956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 1062963871671484496) (lf 1941613) (lf 1941613))) (node (node (lf 3825410069) (lf 3318163) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091751) (lf 8855139796094808195088) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085524113) (lf 7896107282434980642868) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192074449) (lf 7674737322161552801800) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 11208417415) (lf 17248985325) (lf 8560181044298291658772) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 1008885487811190800) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114341567) (lf 7895990173451506008088) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 1071941932593037320) (lf 6241820749) (lf 6241820749))) (node (node (lf 3154255887) (lf 3326217) (lf 9076626836764408348708) (lf 3154255887)) (node (lf 61026049777679) (lf 900827139401121836) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259986953) (lf 7379508363183486566428) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 936838892849070116) (lf 16443580645) (lf 16443580645))) (node (node (lf 29139004465157) (lf 3506491) (lf 7674728341350577111096) (lf 29139004465157)) (node (lf 7717953587) (lf 1008918473160097859) (lf 7717953587) (lf 7717953587)) (node (lf 16040730827) (lf 7896125292435443646508) (lf 16040730827) (lf 16040730827)) (node (lf 69826572574767) (lf 7674476113383164837896) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269907) (lf 3359083) (lf 1269907) (lf 1269907)) (node (lf 4362543159) (lf 8855220860888101011472) (lf 4362543159) (lf 4362543159)) (node (lf 12544308438262509764628) (lf 7527136373262611120182) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1990771) (lf 7674584201973245181964) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1597575) (lf 2023543) (lf 6125057700878335901710) (lf 1597575)) (node (lf 794649) (lf 3309943) (lf 794649) (lf 794649)) (node (lf 417835) (lf 8265006115321614434320) (lf 417835) (lf 417835)) (node (lf 118211661586583) (lf 7896107289032050409536) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 900799099506311300) (lf 70927023743073) (lf 9076545764274534137878) (lf 900799099506311300)) (node (lf 7046897673) (lf 918817891968114712) (lf 7046897673) (lf 7046897673)) (node (lf 1153027620231151792) (lf 7896071238244798824472) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1843423) (lf 698140415144149006) (lf 1843423) (lf 1843423))) (node (node (lf 3288473615) (lf 3490077) (lf 9445777891021384646692) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 878307492533633076) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13490495625) (lf 9371810766343270563868) (lf 13490495625) (lf 13490495625)) (node (lf 16577798375) (lf 882802294390292528) (lf 16577798375) (lf 16577798375))) (node (node (lf 7822230220957885309060) (lf 3375433) (lf 8707800060372300988486) (lf 7822230220957885309060)) (node (lf 101716973740197) (lf 1144037461594194016) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192781) (lf 7379562416274619760686) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 6789140484234552836104) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 10000343173) (lf 16577781943) (lf 6124994653782087483412) (lf 10000343173)) (node (lf 319523) (lf 684626312694005776) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 9371954874934276915216) (lf 4362575917) (lf 4362575917)) (node (lf 1745049) (lf 8855446067257749012544) (lf 1745049) (lf 1745049))) (node (node (lf 24740957888517) (lf 141304358772929) (lf 9076843001849941131286) (lf 24740957888517)) (node (lf 59926403915789) (lf 878297595318222876) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681079912863791333380) (lf 8265105198911463276568) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843811) (lf 792718756500865044) (lf 843811) (lf 843811))) (node (node (lf 97316511015049) (lf 3391789) (lf 7674737338654227218470) (lf 97316511015049)) (node (lf 3288702993) (lf 900827140743299136) (lf 3288702993) (lf 3288702993)) (node (lf 44535388921869) (lf 9371909845535072895004) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257865) (lf 891820488761327684) (lf 15638257865) (lf 15638257865))) (node (node (lf 963870386017198226) (lf 3539285) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 31339772698647) (lf 8855121781696298680336) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206729) (lf 7379517383576880857140) (lf 15101206729) (lf 15101206729)) (node (lf 70926084153393) (lf 7231952413996934955016) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 2617368583) (lf 2105589) (lf 8560081965106489327636) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 864770297789153296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 7379472332187444281368) (lf 4362592311) (lf 4362592311)) (node (lf 1810587) (lf 698136016694919176) (lf 1810587) (lf 1810587))) (node (node (lf 112711552868493) (lf 3260675) (lf 8560081973902582349860) (lf 112711552868493)) (node (lf 103915460010125) (lf 1008892084880957468) (lf 103915460010125) (lf 103915460010125)) (node (lf 15503794375) (lf 9371720694350722990108) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 1044920335768289302) (lf 1990819) (lf 1990819))) (node (node (lf 12013707411) (lf 3359031) (lf 8560172052492199690288) (lf 12013707411)) (node (lf 132504104607917) (lf 1144019866924638272) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510062301381) (lf 8855256905078282829868) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057873069) (lf 1153035864219058256) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 84122774184073) (lf 3490145) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642742935) (lf 7379472327789397770256) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839167571) (lf 7822338320538517733428) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856721) (lf 9445669789237164769288) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1122313) (lf 140753864851676) (lf 6493992586751244533782) (lf 1122313)) (node (lf 7046750245) (lf 1080971122617221136) (lf 7046750245) (lf 7046750245)) (node (lf 1144019871287656622) (lf 7084360455804573614104) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101305037) (lf 698136016963354636) (lf 15101305037) (lf 15101305037))) (node (node (lf 96216999387275) (lf 3260685) (lf 8560172045895129923620) (lf 96216999387275)) (node (lf 91277957943850287122169870) (lf 963864884029186092) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729796874249) (lf 8264952078723155656732) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 1107975678689460260) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516071190675) (lf 3408193) (lf 8560181064089500958776) (lf 99516071190675)) (node (lf 12282388627) (lf 1144026463994478659) (lf 12282388627) (lf 12282388627)) (node (lf 16040845521) (lf 8265105209906579554348) (lf 16040845521) (lf 16040845521)) (node (lf 132507192090799) (lf 6124985639985762959368) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10478164998020038557708) (lf 3162479) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4362543129) (lf 7527082309176361648144) (lf 4362543129) (lf 4362543129)) (node (lf 14832804037) (lf 9371810780636921724982) (lf 14832804037) (lf 14832804037)) (node (lf 16443662515) (lf 7674593209172499939340) (lf 16443662515) (lf 16443662515)))))) (node (node (node (node (node (lf 90119) (lf 1675403390463279156) (lf 7674674273965792755724) (lf 90119)) (node (lf 990895282651873428) (lf 3457393) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288719513) (lf 9371756716550672252944) (lf 106115288719513) (lf 106115288719513)) (node (lf 134704470204565) (lf 9371846809433940754486) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 4899151881) (lf 2089087) (lf 8560027923010472411158) (lf 4899151881)) (node (lf 7046897703) (lf 702645109250031640) (lf 7046897703) (lf 7046897703)) (node (lf 8657575985) (lf 8855247886883911794712) (lf 8657575985) (lf 8657575985)) (node (lf 14832803997) (lf 747682759690207244) (lf 14832803997) (lf 14832803997))) (node (node (lf 11745222795) (lf 3326223) (lf 8560181053094384680996) (lf 11745222795)) (node (lf 105015240155303) (lf 1080971124496269356) (lf 105015240155303) (lf 105015240155303)) (node (lf 110514274869385) (lf 7527091322972686172188) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 828753601303609382) (lf 1892455) (lf 1892455))) (node (node (lf 117108525703317) (lf 3195205) (lf 9076861034940148318264) (lf 117108525703317)) (node (lf 31339638579221) (lf 1080980469741125716) (lf 31339638579221) (lf 31339638579221)) (node (lf 16040845455) (lf 7379508373079091216430) (lf 16040845455) (lf 16040845455)) (node (lf 140203907735727) (lf 8559955857719852957704) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 1597587) (lf 13798732086116386390070) (lf 7674584203072756809742) (lf 1597587)) (node (lf 4362313753) (lf 3416479) (lf 4362313753) (lf 4362313753)) (node (lf 1548467) (lf 9371846788543219826704) (lf 1548467) (lf 1548467)) (node (lf 1761493) (lf 7896125303430559924288) (lf 1761493) (lf 1761493))) (node (node (lf 1006739467) (lf 14167680482237615964224) (lf 7305739397988488773654) (lf 1006739467)) (node (lf 3020251147) (lf 1008895936929988632) (lf 3020251147) (lf 3020251147)) (node (lf 614467) (lf 7896107267041817853976) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 828747553117241358) (lf 1843297) (lf 1843297))) (node (node (lf 44531361882121) (lf 3522847) (lf 7674638259462424887334) (lf 44531361882121)) (node (lf 3288719405) (lf 864791194952532022) (lf 3288719405) (lf 3288719405)) (node (lf 15638012041) (lf 9371846795140289593372) (lf 15638012041) (lf 15638012041)) (node (lf 16040911015) (lf 1071953478740197424) (lf 16040911015) (lf 16040911015))) (node (node (lf 3691175955) (lf 3457357) (lf 9445777915210640457808) (lf 3691175955)) (node (lf 101716973625493) (lf 5756068777307456864272) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843385361) (lf 7896107279136445759534) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856913489) (lf 6494001586253917896712) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 13221601413) (lf 9372058511608756486326) (lf 8559964871516177481748) (lf 13221601413)) (node (lf 1351717) (lf 774708755769425936) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 6715317487938654404632) (lf 12953559221) (lf 12953559221)) (node (lf 1008923978503880856) (lf 9371954905720602493000) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 81000834017453136398098436) (lf 17248952513) (lf 7231871364596804927524) (lf 81000834017453136398098436)) (node (lf 90673421238057828838834188) (lf 864776894858919964) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8412670172896167502018) (lf 9372026936926361485336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 1044920335634071572) (lf 1990885) (lf 1990885))) (node (node (lf 114910844559501) (lf 3359023) (lf 9445795906519405789222) (lf 114910844559501)) (node (lf 4362477585) (lf 954870336271843392) (lf 4362477585) (lf 4362477585)) (node (lf 44535388872717) (lf 7379481350381815316524) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 1062957274601717828) (lf 7449976939) (lf 7449976939))) (node (node (lf 1677910037) (lf 3490135) (lf 1677910037) (lf 1677910037)) (node (lf 93694038668630720082395158) (lf 6715317483540607893520) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16174948497) (lf 7527136372163099492404) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991998988336) (lf 9002839845076273135624) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 9597689991) (lf 2105577) (lf 8560117993903508357140) (lf 9597689991)) (node (lf 127005875364007) (lf 918813493921603600) (lf 127005875364007) (lf 127005875364007)) (node (lf 516151) (lf 9371720692151699734552) (lf 516151) (lf 516151)) (node (lf 1728667) (lf 792718755695558664) (lf 1728667) (lf 1728667))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 9445525689442251440164) (lf 6346382602072256233604)) (node (lf 8707709976289488486540) (lf 1144003926019784732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8486466154191170060422) (lf 7822203199355556839452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 747687706351681572) (lf 7047258181) (lf 7047258181))) (node (node (lf 1220629) (lf 3522871) (lf 8707800048277673082928) (lf 1220629)) (node (lf 1080961229026328720) (lf 1008916280780783688) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8707854109071898132676) (lf 8855301941074556616748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177933) (lf 1153049058358591592) (lf 16175177933) (lf 16175177933))) (node (node (lf 12416393367) (lf 3309923) (lf 12416393367) (lf 12416393367)) (node (lf 9076626847213796245654) (lf 8855211853688846254096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 9371900851529957670964) (lf 1744981) (lf 1744981)) (node (lf 141303419314385) (lf 6051198665889813790732) (lf 141303419314385) (lf 141303419314385))))) (node (node (node (node (lf 1138821) (lf 16443662517) (lf 8707800028486463782924) (lf 1138821)) (node (lf 1288081174635397134) (lf 3277173) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 12953526453) (lf 7896026197850478526480) (lf 12953526453) (lf 12953526453)) (node (lf 12617996332616565440534) (lf 8265096208204882935862) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 110511187370119) (lf 115457101795695841518534718) (lf 9076536757075279380502) (lf 110511187370119)) (node (lf 7046832165) (lf 810737553325326360) (lf 7046832165) (lf 7046832165)) (node (lf 141300197744817) (lf 7527091320773662916632) (lf 141300197744817) (lf 141300197744817)) (node (lf 1826911) (lf 891797947766325260) (lf 1826911) (lf 1826911))) (node (node (lf 9346855575561) (lf 3326231) (lf 9002947946860493013028) (lf 9346855575561)) (node (lf 131404458762415) (lf 954870335063883822) (lf 131404458762415) (lf 131404458762415)) (node (lf 15638012103) (lf 9371765730346996776988) (lf 15638012103) (lf 15638012103)) (node (lf 7047274535) (lf 1044926383417786406) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108525670533) (lf 3342661) (lf 8560226106682844512324) (lf 117108525670533)) (node (lf 64325255864357) (lf 1008923970718318659) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978771065159822) (lf 8855247898978539700270) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040943791) (lf 6789077433839769534472) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1409359877) (lf 17114783987) (lf 9076536752677232869390) (lf 1409359877)) (node (lf 6510092317) (lf 3441023) (lf 6510092317) (lf 6510092317)) (node (lf 1564843) (lf 9371864802941729341456) (lf 1564843) (lf 1564843)) (node (lf 15101255833) (lf 7896161332227578953792) (lf 15101255833) (lf 15101255833))) (node (node (lf 13624270987) (lf 17249067233) (lf 8560172038198548529174) (lf 13624270987)) (node (lf 15772016811) (lf 1080947480969371672) (lf 15772016811) (lf 15772016811)) (node (lf 1663171) (lf 7822338305145354944536) (lf 1663171) (lf 1663171)) (node (lf 15101321425) (lf 936833944174329870) (lf 15101321425) (lf 15101321425))) (node (node (lf 3288473609) (lf 3326245) (lf 9445525690541763067942) (lf 3288473609)) (node (lf 4362477615) (lf 1008906383028650038) (lf 4362477615) (lf 4362477615)) (node (lf 1679563) (lf 8855355975473992138780) (lf 1679563) (lf 1679563)) (node (lf 9076870068535266164902) (lf 1153018270221033520) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5838921751) (lf 3211601) (lf 9076861061328427384936) (lf 5838921751)) (node (lf 6936804533563976614036) (lf 6715299469142098378768) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716465226405969936) (lf 7822338317239982850094) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856716849) (lf 9445480638052814864392) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 7231862348606289805445) (lf 17249001705) (lf 7231862348601457147924) (lf 7231862348606289805445)) (node (lf 88255274414894044026257412) (lf 783705504496336912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058221) (lf 7822122132363240767512) (lf 12685058221) (lf 12685058221)) (node (lf 778315) (lf 8855446073854818779212) (lf 778315) (lf 778315))) (node (node (lf 95118293049483) (lf 17248821441) (lf 8707610890496253411364) (lf 95118293049483)) (node (lf 130304007577771) (lf 918841536836894748) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670172895966150788) (lf 7084324429206577840156) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 738675561106538518) (lf 1990887) (lf 1990887))) (node (node (lf 7674638247921714299016) (lf 3506479) (lf 7674674293757002055728) (lf 7674638247921714299016)) (node (lf 106114751783085) (lf 1008911880586788928) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344237589254090412032012) (lf 7379508371979579588652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 1044943975603830854) (lf 15906726059) (lf 15906726059))) (node (node (lf 3825410071) (lf 3440987) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730989123407757334) (lf 7822122127965194256400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085556881) (lf 9371810779537410097204) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419363565) (lf 7674728314962298044424) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 10134610055) (lf 1153056760913526968) (lf 7674728321559367811092) (lf 10134610055)) (node (lf 1035927981531652258) (lf 954870333050617872) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1040447) (lf 7379481339386699038744) (lf 1040447) (lf 1040447)) (node (lf 6510321749) (lf 936833943771676680) (lf 6510321749) (lf 6510321749))) (node (node (lf 7527046286980775231620) (lf 3178761) (lf 8560118002699601379364) (lf 7527046286980775231620)) (node (lf 26941189316623) (lf 878297596391964716) (lf 26941189316623) (lf 26941189316623)) (node (lf 40136939708425) (lf 9371729701549977747484) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 828752499644497956) (lf 6778560549) (lf 6778560549))) (node (node (lf 29139004497941) (lf 3391803) (lf 9445795912016963928112) (lf 29139004497941)) (node (lf 1466419) (lf 954875284275494988) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 8855337969871575646252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 5460866824533992112136) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416393353) (lf 3211625) (lf 12416393353) (lf 12416393353)) (node (lf 35737953558581) (lf 7379481334988652527632) (lf 35737953558581) (lf 35737953558581)) (node (lf 12544308438262509879316) (lf 9371954894725486215220) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8892402629997261095088) (lf 6789140486433576091660) (lf 8892402629997261095088) (lf 8892402629997261095088))))) (node (node (node (node (lf 1138823) (lf 16443547829) (lf 6051198666989325418510) (lf 1138823)) (node (lf 794653) (lf 3228023) (lf 794653) (lf 794653)) (node (lf 499755) (lf 7527136352371890192400) (lf 499755) (lf 499755)) (node (lf 14967038151) (lf 9371954895824997842998) (lf 14967038151) (lf 14967038151))) (node (node (lf 110511187435657) (lf 1153061708313116862) (lf 7231871356900223533078) (lf 110511187435657)) (node (lf 3825606665) (lf 878307490654584856) (lf 3825606665) (lf 3825606665)) (node (lf 869299194305118384) (lf 7379562404179991855128) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8523604055) (lf 1071941932861472780) (lf 8523604055) (lf 8523604055))) (node (node (lf 1140973577) (lf 3391773) (lf 8781695104366632828964) (lf 1140973577)) (node (lf 131403384938639) (lf 819754099167117364) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035269) (lf 7896071240443822080028) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798631) (lf 1107976778201088038) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822230220957885309074) (lf 3260743) (lf 9445777908613570691140) (lf 7822230220957885309074)) (node (lf 93091568025198314593337380) (lf 1080987066810892384) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750395977) (lf 7896026214343152943150) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718383) (lf 8559964864919107715080) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 4630683653) (lf 17114783959) (lf 9445669792535699652622) (lf 4630683653)) (node (lf 6510092305) (lf 3244417) (lf 6510092305) (lf 6510092305)) (node (lf 1400987) (lf 8855401004873196158992) (lf 1400987) (lf 1400987)) (node (lf 1843413) (lf 8265105220901695832128) (lf 1843413) (lf 1843413))) (node (node (lf 24740957921293) (lf 17249067201) (lf 8707800033984021921814) (lf 24740957921293)) (node (lf 26941055082509) (lf 878296495806578716) (lf 26941055082509) (lf 26941055082509)) (node (lf 55531042086981) (lf 9371864807339775852568) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564942032) (lf 698140415546802196) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 79724190736521) (lf 3326247) (lf 8707691956389057855526) (lf 79724190736521)) (node (lf 62126769446959) (lf 1144014369366499382) (lf 62126769446959) (lf 62126769446959)) (node (lf 1679437) (lf 9371900838335818137628) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 1044936279022436408) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 118209782161559) (lf 3391829) (lf 9445840980998586548332) (lf 118209782161559)) (node (lf 9002857884217955877012) (lf 7822104113566684741648) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206733) (lf 8855401021365870575662) (lf 15101206733) (lf 15101206733)) (node (lf 70926084186161) (lf 7674638242969750470664) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 2617319431) (lf 16577798329) (lf 6789149498030877360148) (lf 2617319431)) (node (lf 1026919682631049378) (lf 819744752043212816) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1548461) (lf 9371648634557661675544) (lf 1548461) (lf 1548461)) (node (lf 1827037) (lf 9372026971011221946454) (lf 1827037) (lf 1827037))) (node (node (lf 112709673787525) (lf 3195139) (lf 7231916400593078714404) (lf 112709673787525)) (node (lf 130304007577765) (lf 963856087936163868) (lf 130304007577765) (lf 130304007577765)) (node (lf 98531217821732469624815622) (lf 7895981168451274506268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 828747553654112278) (lf 1925315) (lf 1925315))) (node (node (lf 1204243) (lf 3473717) (lf 9445561724836340236336) (lf 1204243)) (node (lf 132504104607919) (lf 1080969471201927232) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827939109294114897932) (lf 7379517379178834346028) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 1071971070926241872) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 31337759285257) (lf 3375457) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107859607) (lf 9371648630159615164432) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178546321) (lf 8265042163909842763828) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192074417) (lf 8560181037701221892104) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 13355901063) (lf 17248919741) (lf 8560226080294565445652) (lf 13355901063)) (node (lf 3288653861) (lf 1008913528579162128) (lf 3288653861) (lf 3288653861)) (node (lf 12819292335) (lf 8264925054926368129048) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 1098963530357309448) (lf 6241820701) (lf 6241820701))) (node (node (lf 3154239499) (lf 3178765) (lf 9445561718239270469668) (lf 3154239499)) (node (lf 91276186993368266130636814) (lf 918828887084204067) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729796874309) (lf 7527082315773431414812) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 1044925283906158628) (lf 15638241477) (lf 15638241477))) (node (node (lf 46732801187861) (lf 3522875) (lf 8560172056890246201400) (lf 46732801187861)) (node (lf 12282405043) (lf 1008918479804039244) (lf 12282405043) (lf 12282405043)) (node (lf 14966988999) (lf 8265060173910305767468) (lf 14966988999) (lf 14966988999)) (node (lf 69826438291503) (lf 8559919828922833928200) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269899) (lf 3178861) (lf 1269899) (lf 1269899)) (node (lf 3825655833) (lf 6715425569931664982032) (lf 3825655833) (lf 3825655833)) (node (lf 14295916741) (lf 7822284278442500816950) (lf 14295916741) (lf 14295916741)) (node (lf 7986913395) (lf 8560027917512914272268) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 1204363) (lf 69826975260727) (lf 6493992582353198022670) (lf 1204363)) (node (lf 532497) (lf 3342711) (lf 532497) (lf 532497)) (node (lf 1007667) (lf 8855301925681393827856) (lf 1007667) (lf 1007667)) (node (lf 135804116066455) (lf 8265042170506912530496) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 900803497552822404) (lf 70927023743041) (lf 8781442895090918227990) (lf 900803497552822404)) (node (lf 10920940896786848202788) (lf 918841536568459288) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1153027620231119024) (lf 8265006119719660945432) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17114603743) (lf 738675560569667598) (lf 17114603743) (lf 17114603743))) (node (node (lf 5435957263) (lf 3359007) (lf 9076861023945032040484) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 963869282075697204) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128106595131529) (lf 7527172387765978988572) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 891809493645049904) (lf 15638257863) (lf 15638257863))) (node (node (lf 1677910023) (lf 3457353) (lf 9445669823322025230406) (lf 1677910023)) (node (lf 101716973740181) (lf 1144037459110920259) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395921) (lf 7527136368864564609070) (lf 53331750395921) (lf 53331750395921)) (node (lf 70926084202605) (lf 7674584199774221926408) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 11074084997) (lf 16577650871) (lf 6789077440436839301140) (lf 11074084997)) (node (lf 1351843) (lf 878285499884830736) (lf 1351843) (lf 1351843)) (node (lf 4362575901) (lf 9372026932528314974224) (lf 4362575901) (lf 4362575901)) (node (lf 1843401) (lf 9371954901322555981888) (lf 1843401) (lf 1843401))) (node (node (lf 42334217805837) (lf 2105585) (lf 9445777883324803252246) (lf 42334217805837)) (node (lf 90671650296583557193433100) (lf 810737553593761820) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926681115941660810297348) (lf 8855401009271242670104) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942115) (lf 828747553519894548) (lf 942115) (lf 942115))) (node (node (lf 114908697059465) (lf 3440941) (lf 8707800042780114944038) (lf 114908697059465)) (node (lf 7583703085) (lf 918839882200670272) (lf 7583703085) (lf 7583703085)) (node (lf 59928551710789) (lf 8855446047466539712540) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638241481) (lf 891820486613844036) (lf 15638241481) (lf 15638241481))) (node (node (lf 7896026202252887867526) (lf 3359063) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424767508519) (lf 9371630615761105649680) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948553) (lf 7822239241346715402292) (lf 16174948553) (lf 16174948553)) (node (lf 62129454063665) (lf 7305739390291907379208) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 4764852231) (lf 17248985273) (lf 8781442893991406600212) (lf 4764852231)) (node (lf 1368103) (lf 878307490117713936) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 7527046284777389129752) (lf 4362592303) (lf 4362592303)) (node (lf 1827027) (lf 698139315229851656) (lf 1827027) (lf 1827027))) (node (node (lf 95118293049477) (lf 3293443) (lf 8707655926492527198244) (lf 95118293049477)) (node (lf 130303739076749) (lf 1008913529384468508) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490512007) (lf 6641611578635998052380) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 1062934734277804054) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161191059) (lf 3408183) (lf 9076680886557006659632) (lf 14161191059)) (node (lf 132503030833297) (lf 1144021520621748288) (lf 132503030833297) (lf 132503030833297)) (node (lf 130306155323589) (lf 7379562415175108132908) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 1062977065811017832) (lf 15906726093) (lf 15906726093))) (node (node (lf 101715094462613) (lf 3514795) (lf 101715094462613) (lf 101715094462613)) (node (lf 135801968320663) (lf 7527046280379342618640) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430150867) (lf 8265060178308352278580) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856689) (lf 8707908112678497615880) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1140924421) (lf 140753864851644) (lf 6789140491931134230550) (lf 1140924421)) (node (lf 3825606695) (lf 1144003925214478352) (lf 3825606695) (lf 3825606695)) (node (lf 1581121) (lf 7379508360984463310872) (lf 1581121) (lf 1581121)) (node (lf 1843421) (lf 698139315498287116) (lf 1843421) (lf 1843421))) (node (node (lf 9731956875) (lf 3293453) (lf 8781532974780047196196) (lf 9731956875)) (node (lf 91277957943850287122137102) (lf 1008900885470511148) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12101532530700077023300) (lf 8855247889082935050268) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906676901) (lf 1153011674963247140) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516339626131) (lf 3473729) (lf 9445624779629170049080) (lf 99516339626131)) (node (lf 16308953267) (lf 963886874261880899) (lf 16308953267) (lf 16308953267)) (node (lf 16040730767) (lf 8855446056262632734764) (lf 16040730767) (lf 16040730767)) (node (lf 140203907735783) (lf 6789068426640514777096) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 103914386137229) (lf 3285391) (lf 103914386137229) (lf 103914386137229)) (node (lf 11511056563710617616408) (lf 7822230214356251344912) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 14832803989) (lf 7527172402059630149686) (lf 14832803989) (lf 14832803989)) (node (lf 16577880275) (lf 9445480640251838119948) (lf 16577880275) (lf 16577880275)))))))
set_option maxRecDepth 524288 in
private def p35019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c3cf89990ef22754500530f93264a32986c74b0ee1485e1ec827283bf077c90b530589564c12985c61f210949de1578438905b14cc3a94829a4ee261a0ffc1ff03351aee41686bb10514c160259304a6131c8491353078bce180c25f90faa60b146c26653038616488297ec28721d944f689e810d25fa3e7c03590cb050e43b40f7851d01414c060f780a0a5ff003400e87010c02133289ed13d1f3e4bf608b902700e20a2486542cd85b20b3421c52fba3ea264a97cc00d00324bde30283ab033144f6028910b21f601b4882806b227a01a484290cb050e43b427684a310b221ac888911325c61ec4976c99925da1cda97ac8d513094bce36a8798a5e30b6c07585370aca43ec01884bca5df003400b86e322161b9c16d90fb0aca03aa976c9d513e149ae256850724d54bae251806309da1834972d2e325ca06c2974c7010c0249b28e6c4ab23994b9e5068806a5cb4b444cb52e38e2a183426b52e183ca01a404f43e98e5201b427343e787ce10b41f452df807604dc95252dd80b6029c00552db9432241296cc6db0d9e4b5e30d84e6a5ab004400681b8a5a700340dd52d193fe24321dcc52701410ed61dc8427076947ce03c91f2a59f170c966c69d0d6d4b2e360882513c6289450a52c98d4a1e1444851fd88f647f2963c657258b11e444a41c18076026400b80ea837b070400c81bca44b20e491252c3847e011412a52c18a5e162a95fc01f01a247424a0ca0912814af6102815b23a102be2c88589015e042a4a2c98312894aee15282fca5731c1412e52b78e961e6295ac0a901cd4ace05d900ea563086410f8ca087c311dc1f052af82b606ea956c6c30d8a1e6291bc2fd239321c48e4493da46e24f289ec70d0e1e44f2955c15b03314aa6054810aa54f1a8433552a5815203aa951c21918c548de5138a2c8303060491b52a1843208846615239a47208941098c54a53f195c32d8588a52f088494b4977946a108c4c18976a53b0f2c94dca2f12c328844b0529989561c0426786870c0e46ea94bc2190426314a91bc687237508ce1108219043e327a104c1f3041108b691b8237046608b46245295843e08641098c48a52707dc0f980e8a52311cc24b48d591aa2644945528f80361b7a946c7192517129426a52898cc6162a943c9ff141d4a161bb8438a507079491952818096065293fc2410e4e1b7a30ac1630c2a179293ec72700d609c293dc09f0142019c0a8527991aa264426a5277944a23c293ad261135949ce4c88a2311dd49c61558318937328844dc526f8f2e042c2c5526d89561474935c041099949a660f821517a9499e69f82131875499622f8488a4c7128c25e52619446264292fc21d1885497632e86690ad1496e688821b18954966034809aa007048c098812f200540fe0e981cd03b240fa92bc21517614956033925380da162a928cbb9035e2eba927c07124993ade75b8e61038e397a75bc1d3039a3ada926c0790b15492e25186e709ee12f2924c52f0ad10b3e1678438a48f1fec335524590362202078c15b032903b6076800f01e1211635188451129490e45b8894a47b11d434f88bd112a1c8c226867f11061d2c0ce45578d3e48f22a8c5510c96155a920c66f0d5948fe3428813110948f645e923b88ea225a91cc21918a948de91b8c530456327a91bc2250462346291ac6891105128629986a50f16225c2178752833b220444187f90df61b7a0cbc1970022067224fc23f007e1c0c1d4825a81471284212849e8143028c00680a0a46701a405052318096132246cc00b11b2235a2acc0ad0ab203aa917d1c313ad47961a791e4a45b11ec44c522b8dee131a914c6f90e85489e1209226a41f12b4907522787ae09ca912c4791125488e30c84e6a44309043908270a43f0dfc21c521d895a142c38f84e6a4370ddc1f152198096066290bc15b037d25ae4ff896a942312ac11f804d005127f651189fc91c32384508461d8ae615dc30e866a9d6b3ad433552158e0a0134265521393aa2632908c7eb06d5483e30d850909cd24be0ae843891cb239449740b183ee02c2906c307060210e2905c67d0a5e16dc2b452098af615e418f52078e5609ca13ac24104e948160b081b8a407056c0dc51bd8d0246f2900c455040d063e0c781810051081e3438206a3ff1a2c10451ed83e647b28fec6a50f2e225a8fdc2410e5a09d28fcc44b093947de4c488fb943223ea8f5c44d0939256e0f991ea921327fc48448ed91da256a51bca19146d47d65128986a3e71cb413949bf945626fa8f8c9d9138f289c49e49c393be271a473c8e7138547be4e389df12c9479e0f991e6a3db1a2c8f5c44b041147a6344856ea37f1a2c8df51e78d1a11641044a2994061f1a503c2ab0635280e5148a2b140523a64748a06a3cb112424b51e387d647862198322a3bf090c1228438a3bb0aac17351cf88ba473a48bca27122d476e4be8953944e254a8ecc4af096219aa8ebc5dd0c2147561bb82ab089e10e28e9c451030a46ea8e8c209040a11440cc51cf86e20f2a8e6c7010999472e51a8489130323b44c049e191aa278436051c9911a28c44a6ca091299251e5158946a38f056c014491f9456247a8e2ca33124b277c49251c3945628a28e0c447092d46fe0f980e5237b115410448eb91d62472103c1f3030e081a8ddc1f3040d46e63a984370cd5) (ReplayFast.packedGroup 6 0x18344c99343144a043c4c38a0d1fe94bc60048f9f09ea0a248658241053a43b42fd90db07b21cac1378a0f25df264451188ef26a9286e7cf81c902b2002488284f5094a0a248658241053a43b42fd90db0e2e4444971860d132e27fc48681b10776286c139471784821c5a965c7a5245b21ac88949b7944e26da90bd2470cd6058c2f2513d8612284a884c5e91907128c25f4ab190b2444250dc26d0e4e0c242c64a1386161632507c30b263d283608685fb21b63e7c004801725de4bc489e49e58e1a4a2a49ac2411269278e08380288bf717ec7cf496980ae25a412090ca92d3015c02a90cb210a24d61eb91f28e8b217488947178e56485a30fc797245917ee14d8009a21221b4004458383d24d2a26cc077265113562fd866a86ff160c3354051895a01dc30f84e6801343b400490cb00a2442438f84d509d212b41bf806d09ce4c2c305922322221c5c430910f0fee20ac50a8a25141a4d949ad90fb20a20e44404437f80124d5c865400980a2442438f84d509d212b403c84e721da4ca443388610c66189c842910f00123e7c9b2935b21f641441da8391039617a46404009a212014403c922322224ca484283c1221e1fdc38f84d509d212b427386130d42182c120932f00aa136488687111056002450f90fb12f24c14487932a8013443488791110fee442425186ed06fe0024379910a89b34424028807926060a5c86d437fa21e1bb425191110fee444c88480510e3e12b488688910e22222464a8ab125961d1436f837f1005002638887471056285450f8a2512f2278c48786c1001206c2028d10900a24c42266c7d70e85014649a84cd1f3e01ac8658069210a0ef4882871900a21294884885510c24444887860d0fee20ac26c8a1a899b24d4006801d220a1354274910909de43ec436885510c21bdc98284cd21da44448879051076a18f431381d707220a1464190cb0c1a01d48424935a21221b4876910509aa13a4884885510ce2184888910f0e2a1fdc9af8f9f12d2436c9ad905107224d9487d88091416288c50989350e421c6c865910d077e4cc249ac861221e0e44882885522221c542529367219601941df823d10aa4444430910f0fee1bb44048a0f141627fc51189e5126a284c36082632662209c3a282ed221a221c3eb8798a6cf4c9c2c8d3030b1b1634330859092d344244339113090609fc8658721221221548888861221e1fdc26a84e9048209cc9ad83bb20a20e444b4880921f64d9602086f724da18f404f48098dda17a44044969a212218488784d509d24d6c828839110aa44443fb8715141628345118a25142625a441583ff0c1618340e2908526c7027c9b0c01103754d7e88790ed09aa442427790fb0dee4c1482883b507220a5c86d828521961c84889911109aa13a488493032442443418387431112224c1ac8085180d13664ff899709b14d7607d890194462402996c2bb0dd2152c996535b83d64d2a982c6f7260902be35080aea6b309c499cc10501414c16301930492db28ac4b6842289ab442426a933910da01e4865806d26af3e7c14290ec94030f1450048bb88ea22ec24e5319a63249b487d5339a21213544369338a6ab045c0445349a67a4c729a1c02f2692022299cd105267201a40359343219643b484283bd0a4e4d3642a934ca68701a4842808f26854ce67cf910521da4d5403a9338a6ab43b42528051210a21544309111221e1c5430683c125c61fdc50053538de61d2c3e687708d731ae4945534991ea25e44cd84d3894a134a972c60d07824b92470c1eb007a026a26ac4d51f3e4424470886d26524d229a8c24123e54d26876871f0a2642149a7809f007a41440e59348a69f12b431984e6a69b0f9c0e78c8c91c313547cf910910da149c4705345807a0262470d105268a079487684a510aa2184888910f0fee027c0158041007a43ec82886ed072217a425f88e110114d16293908521da4d140e281cb20a24d2e01e809ea68b4d1404f803d269321849a3d05121da443c1da839118fd4d168429105268743b442a88610c6607ac888910f076a414430683911ba94d0625584cca67f4a2c99ec0fb25b6265299dc68704094c3e4c38a2500ca4c3a99cc285219528064cc8a0110554c663018605263243ea99bc3a5073e10e299ac52f0b1d4cce3ef8742a663219c42a88612226444488788890fee209a985c3bf077a4c2c888532f83a24ca4842532d8e8e1d62995d05102b206c2994c71f095a143c96b532786124882992c6d10da600a2991c117204d488e256871d0a1e488a990c7130ef14c7e886931d8e264a2a98dc02f01114c66376910e8e7f20bc36f44d5a2121cfc26a9310a62f14143a144d590aa44443798285052e432c86d82410e4209cc13887df07760c243a1902700a64c0c88687110a1e219c43091052226443c25284d511121fdc4cc8a01104d4c4e4bc8a1e859f1dc443d82ce9403275450e498d848209ca39fc73f26252386470898c8e7f280439f871f048209cc13884770e3e12b4287886710c221b4273861b07ca109c43f473f8e3e12b442b90ed050a0a5c86590db048209cc1389303107e20cc18084e70e7e20b436f531590520222500d10b220a28043909313a1960a14988c86d21d9280602c84a510ce21544369113222243b438a8285052e432c86d824104e24c0c176910d09aa)) (q (ReplayFast.packedGroup 6 0x77c27484ed21f612ac020896921b64c04902809f0286421400c81c720a2180c90c84c9032a0e948ff41df920a209400491050e1a129400181df20a20c54842920521f600dc43284bf221d077e48280af038a000c01e81df062b241418a8a01220925d623b91d492d32ac418a4905920a0c5605781c50012441400190cb00d63e7c18a49378082027a48ec91d0846277c4ba4315a19624dc828898712d226644ea89f1001244143869207132109ce035824124fa1c9c189831504e5261e876800320a200f403580af038a44142528ef5240e21ec86d935b013214740a190fb1fea00d40e78a0d130e421249bd0cb00124414386893712d226644ea89f1142b432c004882513231cdc9168241000600243de87a521b64434185927c92d3000c2989111015e071400491050e1a129426b92e30c16286c8424937815e075487648258006002437286e7221e4ba487d453180d61c5a167c979126d02be0579105000607ac41284e9001213b487d84ab0c0648c493686cb0dfa14c484292e9221e481c386899121960b3c8768859222218341e287f712d220ac0ab8a15243228941c192e6859f002441284e913220b3a298c03d00d214c404d4991800607ac01e84bc8a63056c078802901b61a2c298856c84e709cc1e98438930f264c5128987260e03c434692bc904b000c0f5803d104a432c4c890ed1402077e842806902b64b84318863b03be10140cc4825a40e000c0f580090e1a129403592790e2e442c435886526b644448429113221e18c431f860d25c61fdc65e899913aa27c450e8824a4f3000c03581eb007a49e484292bf21b60264965c13d00094afe43d90eca4f3000c03581eb007a4b8431892aea40f000c00486e10dce4c62901c1fb01852ac61418008921b14bc2b640af80060024882920309da43ec974910f015e243486590510e1a48148428159156225a63fb860d078a25a2901c0af121a432c8829203210a2806004870d094a21644329111221e1fdc3068a0125c5480e88290510006002438684a52406443c372920521f600dc25fc5e9097d4816020851d25c1480e43280ae897f12fc93c8984921b000c057806b220a00240f7890d1f3f13a4276809f008243ea486c0af20a24414001806b0e2e444412080090e1a1294885908502b218349718999132e27544ff89f1121a06c41dd82730e4e3e7c886510b800607bc035824100121c3425283d704e61c9c88681bd0c16135c4cc89d513e23e7e432910f0dca4b2c39b4a13a196241697e800890f70a6400440afa1da414400491050e1a000c05784e909da43ec974910f10f6079484281591f3e4444167800300820904035872b013a09c4482813d14253e7e3fb83c10c1a25a60d8882b2626243a43dd0ed00120b3c0048003220a13b487d804109d212f6035809e815f43b400480af059f0a1c86540afa0a2000c057908503ca25a487d803700121b9c03491050e1a129477a8905141a264c4cc8a2513aa261c4f884bd097e1cdc29b85e90f36443c43d879b0482000c03480091dea09cc13686c30d9a1c9c183910d0f3a4814167910a941f0264007810a90f70f741ed8a0f1fea152c88586fb059e1d3c43d8438941f050c16681c087bf09041ef9206941b0904507931d04e21c9c886496980064ba428e9346815f43b48289105000605644b491111322432c03580af120926461438008815f1cac0574969894a4b92057c241015d241687680090bf70a6486d439f8cca1882001c0091f3e0a74876800300b225a488240039f3e002414e90ed0512432c0018935210a17ec86d824100f21cb4057c27106120012017c2ed01f5000e017905100123e7c14490cb053a43b40f68003210a01fe1eb80752405000e7cf81cd00123e7c14490cb000601c4002c20d204d000e00491050e1a12947cf84f5073e182c26b899713fe24344ca8a19120a0a2486582410bf6436c0578003000a01fc0d883bb04da0bb418480fb204d02be7cf8009220a1c3425284f5073e182c26b8991144623bc14490cb0bf6436c044810d2646090418482710e4e02ba017cf9f005e002414490cb04820a7487685fb21b6283484283d700ea09b4184902703a64414004870d094a3e7c27a839f0c164bbc26b439f80123e7c88284f50512432c120829d21da17ec86d839f07ae01d40ef826d20a20c24507802f204e264451188ef257e07149aa52bf80123e7c14490cb053a43b450dc3d703790e7e7cf9085039a00248428a0d20a23e7c14e90ed143607b497c910f0dca006488284f50e1a129414490cb0bf6436c77a92bf0c0648641cf83a5241a4bc4985911125c618343fb899913aa21ac31f89f1143a444c65e88258e6e2274412530b84820f64395826ea5e307b4653860d15614afe7cf8009053a43b48428a0d20a207b414490cb143601c4813910509ea1cc487d85290062329c978860d2221286e8428f9f039a286a89ec52f0b112a96120827304e20f4c9064a1b9f3e002414e90ed141a41440f69105094a13d414490cb0e2e4444971899713fe243430682410e623bd45528ca70a52180c0258a1b04e209b436183bb099e06c40ab8029032a1a2c95f4a1b80123e7c14490cb0bf644f486d4a0d80123e7c8828289219600bc0e48a1b00e2409c50692f1222128360048f9f0512432c0389027001a072427a84a525c6) (ReplayFast.packedGroup 6 0x4a364d88988a22b47dc0614a23808244545118fe503d607bc9749017204240b41da81fb072233d450e82050d161322846c40b07cd288e88a91fb251a288a81dd03b20fe0e448464a2383d607bc9748315040a08341da903b20fe423451192cb9fd207ec81d52bf9456054295ec6fd12194ae630391cca51b0104918c06d246149f603689eaa22b010488a922d8dee48b2919c4cd0b1944568fd8003246601b40359115222548ce0208003013a05449199029222607bc4ff902124f30a1c80e5233a3f6000c9198a2b222949b6779866aa47b421c2789082a22b07bc88a84f1245548ce020923189ce1b0c916c63d2681478e23b91e2a45708348435115a20e445414390c8a453083483d5227841a41fa90bc3bd077e423a90ac54724c51ae635c9262a41f40942759022a40f01a49b15051a0a243aa8ffd10721920a0c86c51fba5c200448f9c06903ca06ea8f2c93304c5436e86d910709ee43e28eacff709ee3fc28e8c6ab239f21ac81851bd8e4a139a88ad0ef09e243aa889d02909e24092888d02909ee408a887d0cd09ee431a886c70d0f7e442e9459105a4ea16c287dc7bf0f5e445a876c5472495436e27884eb21f9432e37e84caa10b1efc3dc9114a0a3436414c9106944328846555027819200a2494c8d1014523f605381fb0066030c11c892911f93fd634082049f3f047c0958fe495632ac477ac2870532430a558d0dd04fe4332515c58d144f0c2c512c72704e1288e1c88cf49443325c46680a292131a749604179877606f2005c1791212002a50ccc9f042a314a504c2131a4527fe39684e693eb047c09a901e93d71c7c27349e9823e302a4f3d1d9242d277e0f991d0801312ac004430780760c1a43dc06710f527760f692f6899b1c6c26649d58f464cb24e9c4a525c5274691e8556849f08ec12744bb894612ea260c4a30981260e1f791ce84c708f413144d7894a135a447c871111d222e438888a911b21c444649679306259a493c983124d25ce4ef89729353277c4ee497993be26a2489c9df1225238e4bc88e2925725e449548f592f223d246fc9d511bd23fe4ea88fe934f28244d3499f9412267a49cca0912711bc651086f092ab28844aa4971944e25c246eca2711b9268e51389a28e9328ac3a449cb9456272a4aeca2b12b924a64ff8928936328644d848f9944a23e2469ca2311a51d264fa87488de327ac37846c193d21b024e7c9e70d8119564e78654939b274432a49cb939619524b9c9d30ca925c64e68654884725c4211496f92e6108a46ec96f0845002e46e800a91b7236c00548d391a6002a46fc8df0015238e471800a943b07cc99d4a1580be4c72509c07725b10ee60f783b887d312b41f44a0d847e4ae230ac4b10c292806032928c93e712ac91849f188e647924ccc4ab2455264603a9226930f01dc90749698e4248a2487c1f3237905960fa81648563090c1584271848209c2137c24104dd080e0f98202840b07cc102420b83e6082a12ec23f04b9096e11f825a84af08fc12b4259847e0962136c24104d9132625584c8899f12ac26744e7895a139a1c0c2450701179625885e484ab08fc12a44cb8956132a263c4ab098d0f7e03a83de8c3f1a9430f40518e520142485c0752611241e0389326908b11e442246bf80f247ea0efc4ab242902be02f8065203900262b084ca800b10cc21783e280070024001800500d2077c88280af00be019481390cb0d7e241c485813d21b60a6487683d725aa18c404f490b920e000c00286bf0c6248ca483c6bf03be441405780652196017c8138003000a0024483813d037a436c1eb829921d9241e001800500d21afc3a2490580521b441384745a6c2026235fc00303ca001235dc069255d0c1e0a1809883bf00140ef800300d212b4183872d25ad0c1e002861b060e432a2fdc06903c6027a183c1df0006001400492fd00d2078c9b141df8a22000a002d0850d7e43b40e786bf21da000c0ef908500120014031805b220a409c39685fb05d701ac120830904e1001600181df00d60c1c274935b00121afc8768003015e0e94888908507821c2c0ef872d00d612b418384e909ce182c82881590362243c4bc8a1f10561aec3fb910f000a000c1d291110b0a4434444874485cb0b9421482ea91af196c2c746bf8006077c0358241210a002429891110e1607bc48280af095a1cb48f9851104e20eec2c1809f0142139c176933920a200ac020803b021a182c813815921f63fd405384a301f6240c4838a2512f2235c50f86bf25b9241600181ef03be01ac120908500c6016c88290270e5a14449ac41dfa10a432c0ef8a1290f704f404c4825827a042a0efc00300c202bc2888009041a409c0ef813d26011afe35f882a897f007c0734307a10a0c1c00181ef015e144400484bf0506028496590da897f000c0f78009015e0e94888870b0a2201b486582410e5a09c404f80a105da00ec08681051fea409c05380fb120e25e44f98a14860f002400180af074a44443858511210a01b425690ed050e0f0486582410e5a139c305861710f6436c9ad91f304e2414418583070612072c0ac858f07ca409c0d8853506fa242c4878029144a25e401580410076235c50f90fb1fea20ac25186bf25b90e9628884ad0c320fa218ac6570cb6162a0efc28321b502be05781c5220a000c0048ef5120a))) (q (q (ReplayFast.packedGroup 6 0x49844f6851d02ae431a0bcc0c30a4e030c27485ad1402266c167871900be164435d82ef02f20a0c91546bb818613a42d680030066164428e90d721ba1b9c500926113da264c8fa87190e6e1b8c3dd90df21ce27a4825820d0d764b9a4f4c037190617a455846e18dd2029c01a82bb018a47dc931412185de048402e80a7006a151c07d8903120223e44d680c5067e16ba2d6c0c30a4e00cc061851123fd05e60bc82628b2307bc06185270066288a187c68b242d0c169258161a51a16ba057c037023e029c2a392028067030c29380c3000640b4019901d205240944f480af0a3a408c274864502c2050c2c88fe482c31b9c98783e91fca05844f6926109ae0c1c0349019050e183480b902082c31b8c39b902b0f361eec14382db20623fcc81041578dce1cda019d02d018613a4001851d00663b9486690c9218e017c38686e72516264c93091f513da0fa437187371fd6433c3cd87a70f76050c16d836706da43448698305061e124c21c922902c247ca019c4e91c021b8408f84e913d212945008993133600cc91584e913d2055c0a184e9140249844f686e303de26544d88fe70286083410e90890b5a0b6c29b81c09fcf18fc4358bbb041a1aac8484157841a4b5a019c1ef059e017411e8069060e3fdc8fa805d047a06ec0de92af02ae0eec13180f711b200cc7f880371fcd00ce1f48033209d1b86370922b050e489a370ca011336129402e823d00d2079418386e1050e3fda700d107050e43ac0f78e01260d3fce24a836c9c0343e4883805d047a01a41838e011fe53fde03483071fee029c0dd92af02ae414c01988e2a10319fc43e46e38dc61ecc39b502d8a22030a700c4a3014e0fa401a8e0113093fa6239849a9c03234c0ab81ba956321d487141a9835223622c8d30f07d10ef697d83e881870ef403580c30142027c01d85908dc343bc7f792dd21d116464ff92be87d300d487643bda3f61b842c883e9018621b480e901920420ef49a646e1a3f61644370820d15611bb63768c82956321b455846e1a3f648a48fd80c307d2164493e930700be000c0508143021a28044c9899523ea4b6c10686e0926f068c0d08e008dc33fa405380fb05ea422c26686e10dee420401a92148b23164480e9029126e0a0c80f49378b22407481491fb20320fa40618003126e4094050810d050e40845008995136247442d887bb239d405e42c902e926f01b41439021060e160c04f8fe5202e010481181c703f6151c62592f9194916468fd8591041a4b9a2c8c20d018602840a1810d0b220fa48fd80032106421c83d92d71fd2017c5008041014e265496d89b101f60bd484592f5126e08742d885ad0f6614dc8659088926f24dc2d78cab0a921f4c84449378f7621ac8484591818647ec001806d0142027c086802b008200ec01e820d210e42047f492cb014e151c88a43e98186000c1f48591203a01ac4ff8937241d16461f480c30006164443683e90006030c2c8927d241e1bdc810827f2466407a2c8d113036244421f4c0c307d201ac4ff902d00d6027c01d80a10b220542816c3e900d627fc0618003126e436a1f4d02d10da0fa281dc0410dee132a1f4d1fb244e40b41f491fb041a000c978907b0dee163413f84cd20f940b61f492309f3f198435b49e98e1e1c6488343e9818647ec001806d07d227ac8de84e70e0e27a402d809f0142010401d810d221e47540538f9f05ea40b407d83c525b64792816d11b09ee44027cfd11709ee43fa4f4c93725c906c6020806d013d030e0618f9f03d607bc81d9017204206c40458143203e12044f492d120521c844308271131a0ed481684770722371405188cf092e375c225821719e94b4681092798532407a4f4d021203e09fc80e41b1a07627a48fd8f9f018600ec9779019203a07140f581ef20420a1c8149021077a405c0ac902500c628044cb92d10362183442a902ea07707bc0f589e91f3e030c8fd92f724f2050c430820d076a41fc83e903b0902371443380a2a60f08348415279800607ac93c52f783de00ec97b92ef0286083483f9087053241f297ec78904e14bde0f581ef25ee050c51152f7800649e608f831524f2190c6115279842e088c5e58c15242f112c8dd4ab1a0fe41ec13f907c93d33e7c06191fb000601b41f489eb13fe07bc93c89e902862ac491349e987ce489c914921713d14b9e843907b050641f2916c03b01393e7e0018f9f23f607bc916800325e20834907522d80da27ac4ff92e722213e7e061803b00063e7c97b922d22254bde03689eb13fe40a480e81ef050e4082977c06b013948f612080289f3f3e7c061803b24593e7e7cf9231a3f6000c106923c9f3f030c01d923094472ac487790c505064352061d1fb0006288c0f581ef25de4bdc0618fe52046405c2a381fb1f3d4be634582049f3f0c5410292491a3d030e0018a231f3e47ec0f581ef25de4bdc10680c2a22b445487640c39fd2420c84092cb014e00d42a3805f018623dc47d926113121ae297bc06d13d627fc97a9279a04249e481452f5a44e48ac1439228a5df4bbc888927d241d4bbe977820d25e3420c2759080a5df01b44f589ff25cf443c97384f724554b9e87e828721d14b9684384f721014b8e01a870d21da4bec26b52dd806a43b438692f4a5b301ac51352d79fd2421c84190810e1a017c01a92f521d9) (ReplayFast.packedGroup 6 0x46848a284eb024128061de90c1202a0b748c381ef001645b42c1809f20f200fc0ac911f04760adc46988f701891d1616e918703de0ef4860800b00ce160c04f9079007e071c3a2911e87ff002c8b684e90a22149c8d091af00c61efc1ff43bda02a002c8b6920523320ef427485230a4e46ac8d7812d0a8e0fa43df8160877b002c8b692e1007e0ef488f49e983ca496216ec00b22da0b7413f914491b721848da42dd801645b446d82dc8cab26e432a49758e06096a46dc00b22da3db446d828b223d16462c8809c91fb0ddc23b83e491b700fc03581148f4f1be412c45df8bbe4a9a3a2c5952332091c8b6901505ca15ac15b854718bd0f760fd8bc0877b0a3c13b828b235e4514485918685bb0a648d741c185ba095208ac7210df22634138825b12ea096201bc8fb11b5002e1de9039022a13a401b914500d60f740a4809d00764054053803f223e08ec5009199094602840e2802b0e8a41e498081e5230e43041c681fb00b605640054115806e451496c91b300d60ef481c81c12342017c50a8993132a47d496d89b111fa405405389e92356045407d82ed244209c48d786c30f4e0fa42d791990a6e010428e84ca93d30ef481c81490a4627a2507c7eb0e8528060208519013923f601b914500d600ec0a1809d0a460f7243bc70504b10f760e083bd006e28ac8a241c1877a40e401b914500d614444ff861b135900de43b874520f223f428e85110a46149c8cc91a1235646bc01b8a01132647d492583e90a6e40540a18a0f07ba0702507c2d51fc923f643b874520f2283c0a48143235628948c381ef11fa46bc70081c721824b8401f8fe584fa447a700d079202a07ec625827d0406447c22a8451156300fc12a4a25941e05248d588fd050e46ba507c3bd13d240e243bc4e910ee46ac0a49301230e283c13c911e941f13a41de9039007e4b844d6487789d20ef481c8877235e23f44f4c0a103ca26b610690c091fb219c8db874520f20ef481c810d02864054355886d230e075424288fd0a6e151c81d919890ef13a427884f7234246640368041013e0f760f783dc8e8b00f40f58745234201b4288809e8e8b00f41de90390e8a05240a191ab202a26b44f4914525b221dc50a91b293d31d140a491ab135a0ef481c8143202a00f443b8a00935b13c427591af260a466243bc99323ea083486092e1240a149c8cc83e9235d1d160f5803d10ee45143a280a090ef01ac04c47458a3a466429391af0a4646ac1de903900be1c34274928b132647d41f49015007a0a1c8c3827d223e0b541d3825487bb0a1c8c343bd80ce04f41de91990082147404e43bd827a019c1de918707ba07bc04c43dd87ba45144d6803f223e09f429391ae87bb0ef48c3813d00ce0c240f78a0e877b26b4274813d00ce3db44f4911f007e28948d7874510ee0a1c80a914505d60c24361872d04da096412d91a106ee0b4c165843907ba11c4860836b00c616fc94583bd2355289629389ac93d30a4c13c91af120e45124d6c067027a027401f911f014227a48d78907228a09e44d649e9852626b60f79186932f010428f809c90ef1c1c38782eb22891d16054803b027a019c3a28099223e0b5496180eb01ce1f060c284510d1646ea3a2c067027a09f48a28309255115c64af83ca8ad715ac32d85708bff492429784d58cae162218bc3171449047e2ff84d48187202c36f40338006030c019811f205a40943a287c12032018c03584e90a4e147481490230e1a1b9c43b90210a6240bc4e9860d24c24b8c4f68fe5060e407c3df873692d709cc2c64877823e030c019902d0b1a149c81492d924f11f0608f803300d6030c29390290f8240b42c647c18e4e4b644c6901f07ae0a6481047458c8a030a371c407092d16b6168874f0b591ae64a0896e87ff16bc4d789ad23ea498435c43db80be2854179933c8627056c90c42af8f7e1e9c8704179855e1b7a08fc003023e030c2938033062605e402f800300d6030c274851d07b61b8c1ff8727131a0f5c35d910d24551aee106907c87ff017c1ff874521f61c3488543ffa1ba435c870870d0dce1e9c9768a1487b7030c28e831302f2017c001803309d21aac1ed886b223a440c873870d0dce1efc976928a87bf198c334858a8627000c08f80c30a4e0c4a1edc4d114550c4e0bc805f000600cc03580c309d21aec77b90ef07fe1b8c86e87450e4e09c44c68477062648ac1ef83db223610e438a928b132a26c42d890850f8221dc88e4745a22e43ec8828a148b23191404c43ff82f2017c00180c309d21aac88e86e321ba0ffc945871510a2446a1ffc48100061aac88e80c3006601ac4cb896b0e8a025c2c88727131a0eec1069087043a4abc1ff90530722217488c4745806601ac106908703ca1d12371c17909a228ac01946bb82f2017c00184d1006601ac06184e90e1a4a2c4c9926123ea27b437186bb0dce1cdc3df87bb1456437c87389e9209608340f592af20f928ae0358a2a8d771474268806b21d228ac14c90d68c0f181c267459189a216320bcc0c30b2205e4816803300d61aec2c68727131a0f5c98346bb8e620c9482845ad81560ac22c8c5110a4e441a0bcc03300d640b451590d882af0fa42a381608067055c80e80c30066407c29382832051055e2d680030066030c0bc90c302ae149c866415780be13a438687bf2516)) (q (ReplayFast.packedGroup 6 0x40b63409216a057208c4455029888219d405f902582ee07f2811c03f013d40764e18a32a0331c0c12b501781b2082280ac471080247027fbc04904a93fc637c82569fd71a044ad4fe784ae0954361800d04e13f9634082089fc711c4203849a944b280428981b7013d2806289927c92d71bdc98b47fd8086066c0f982010cd51d4603791c68ddb272c4da85f2862f16843a841158d3e2252017c5e90dd9002e08a802f061a002c8a2430d80e20c5a005c00b1fc60a14144830c83ff010c0ff819b23be409a1eac96d12760b1208ac115228a002c7f183d5050a461a3ebc04504b11d46987926287ab21b41ea91ae8e0b1c144b543d5822a451400582891fc504561ea91af022a3f921ffc04907fd04560058fe3022a0a5c8b6450b8872134e3fe838087ab002c7f18115053645b20ffc04303fd0ef60248703075a096a1cec04709910b2e382804d099d06a61588438822b00bc393903900163f8c7b6830b04e209bc00b800d022a1f5c8d7829d052a461c88f83d507a6142c21c82cb0ea20ac208ac02f06161c9c137800b1fc6045436287990d4a11e444a81a9235e1be41ce41a9805e0c2c3938271001a09bc0058fe31eda0a7414a9187223e0f4c24a850b14020d9208ac02f06161c9c138807500f20034137800b1fc63db408a91af053a0a548c3911f07aa0f4c5124115a3421294860800b1fc6014c08a886d230e0a440e8911f077a405401680a7021e022447888ef24c24a2c26986bd035104560058fe309d213bc08a87429c0319ac0af85e49907186c28189fe935b0ea412d496b809a4d0230bc5730c27185c309866a8a2f180c4f940098dee145c004490180964ae2004c0470011236e2a989a713990dfe2c0837e8e8b26c447943ff8df20e8e1d3825a85bb1fac16cc5170e850b4e38f874282430ddc1f241158dee4662017d1b300163f8c7b6802f001a00ac08a91af05a6048480a8047008a010c8cc911f20f209ec14682910dde45148b691870e42241c552890b2072124416c90c100a60ffc16e91ab0236022447891f5190617a446d42dd828e1fac1b642d3801a0044007800b1fc60b4c8b683a3233213e416e87eb23550e8e0058fe314220e76436911f0522461a16ec4e900163f8c27791a10e3e21b43a191870df20a4488f42d380160b4c7f14121822a46bc0058fe3024245b4169c2971fc9048608a91af005600340058fe31fce002c7f18907244240e41768053014e043c9a491a1024202249ae88ee8243002c7f184d912010456015800d001e002c7f18289053a0a6c14a9145230e45b488f804d009201148cc9079202a13ec08a91a100b2048486083d704da0bb41849039014e043c9a4412180163f8c0e4896b05ba46ac81c83090282042a08ac6e700163f8c27d8295223e0a6c8b6829d230e0a248a28f6d1c0224d4396903921822a94029810f03920b4c1d1808904ae23c438191f5221246d2017d1b300163f8c7b68121202a00bc1ce911f022a46bc144829d053613d48a2918722da3fac8d04115873a447c274800b1fc63db44369187052e0a148b69145022a25a403c87eb234213cc8d5439d80161d147f1430d9fca46ba017c00b1fc600bc18691af073a447c13d8291228a461c4858901839a43021cec00b1fc63db437c825b073a43047f3807502290e760058fe303a207248c383a720f10c360058fe3005e02040e2802d1eda0a2414e829b052a45148c3916d223e0c3400c807900ea01c48d090c1207207240538a1520f2264c1d388f904aa064c15981f901810c362858aa50d86096c12c839d0596483421c83d504d900be0058fe3005a3db418691a1135a40e4029810f011223c447788f9120200bc8d78289053a0a6c14a9145230e45b488f8feb80f21cb4552850b85a60e8c12a402f80163f8c08780a700a6142c88f827b228a01e401792208a171c7c0058fe3005a3db437c82590566031429b8feb2332151c8d5850b0e861fac8b68281228a01e408a4feb8a0a132a4d6c00b1fc638048d789ad22da241c7f3d145050a3f9643691869c0301cc0058fe305120a6c8a2916d061228ae3968270861b002c7f18f6d12d646ac16e9039061a46bc144829d05360a548a2918722da447c038830904da09c41e983d50d86289612d8259074628061658438861b002c7f18f6d135a45b40a08907228a09ec142911f230e1be412d825905a60b2c1ce8439061a122c90849ad80163f8c7b68281051a451488f807102290b76016810f05b925ae3898059005a049c01a928a85bb014c16e412180163f8c090911f0e8b09ec8a2828d22da0a548d78291230e241c81c890b13590ffe00581cd1fc5070629087428243002c7f183bd230e04848a28289050207021dec00b1fc60a5c14e81c1a2da46bc16a87a68243002c7f18f6d038245b414d81208383070416a825925861b0c362839d154a483400b826f05620f5421c42dd942a00d6939808880173db4005916d05ba461c0f7803500760ef428885230a4e46bc1478283223e45140358099026e25ac0e0c3a303810ef601a803b05ba461c0f7800b22da027c03591450506048643691ae806b00d48d582dd230e07bc29180a1027e40e41de89ac806b002c2ca82dd230e07bc01a80410a3a49ea01ac00b22da405409683bd2182466425180350a8e0ffc3a29039014e016c500806d00d6) (q (ReplayFast.packedGroup 6 0x8446688d2508820cfc5658acd089a27448188d2719c621c415289369a43312c467896f064a0d5422690831a42253c1f6840f12520dc46b5821119a22b345658ce308820a94130842310e227446934d6b9896233c2269083129e119c4b78355064a2a6454d89d11a09312e6b58c4b042e32a26b5c211043a348a690c44d12de0d5419290830936253c22d84751a0a084410e81a107ee348c6688ce31a4a349c15282610eea0be44a58961079e208c6904d0598ba31bc6258cab195a0a9413082170d361dd465482f9129a28c444788230c5a329a5e5c839112925be4b7821904222f2a4b7cc4b04262eca45dc44d1175253e64682111a0924de1308422925331fc1088cf48847119c21148bb919a059492590831252088410e8c5d18de32345d9846b054a0d8405188bb07da103c6568c7f10e211041b8832704c2108e211896f12c225348864929919a420c9258165257e24a46b68ca9184636a470181a106c211ac15280a311760fb42078e472596375a494c8cd2106492c0b2894f1252127445d83ed081e116c96885d90c5a216443687f30ee644640de81651ad632346ca8d571b7a084449b83270492341483e92c31fd535ae0de81651ad631746378cad18fe329c152869b088240e26b5c165042224dc6d38d711a8e35ac13088232139369e96b826119c636b46c38da71fd6092441192c3211d4b5e84e9093064e36b44118da6a5a32f745d98bef1816309c5fd82a503424b2e438844106e2098446e895f078d253e1b08bb304224a9c5e54925924a253a95fc8cd0432084c65492a718950bde13082f6a573112c84152a78d024b3a946c5530c9e1ab293ec33f04920b0420e8396a4f7112c24d5279928623ac0fe52739282486292dc0db23d94966432849aa49711cc1ab849ca4670b24918d1f7073548ae4098880a4531134913c8c320614866152832d058948561248396a42317742f7520f88b2220a906c681235d47fe2978566a3f710f48e7897d0912106c20c82c5073247de4aa893ea39f271c4a991cea3e7116410351e58166479a8eac5c70f1204142c751d182ce17b2272c1030f0213942c651cf858a10741cc51c79182470640a888081ff14d407f51b784ca0f828dac463111546ce1fc9264a35f232c96751ab86b6468620991048dc711c43715199919a441a8c3d01d0c2145b646191458892442486551158892230c884500b8b8e402a06ac4572229032e06a80caa2370fe41a48488a2271dd444640cb819600a207fc0ff016143b60b3839a8ecb1bf49a041658eca059410a8223043e444c84590ed23cd444e0b287650c86424488990c682cb1d940b2911b192d447e22b88c10cfe220288dc64308ae422c70f868d202e088460a492192c2248288ac67f22294466393826ea2271154889511784f644a288ac8c51225444e3409016a117422c68882231a45444659e822316cd443e2098496a21b0f1c10682f6a2171bfc12d50c188ea1a7c24d884d11291d9622490c10eca44141ad88c3221228265048221042e2f2a504ca09184544268f3868d05b6220a882c8c301451d962098764a05f11241a7902ea20703648f351019c06085c68250f989c21b7a1e4c261079143b669180d9184543ae1ae90db919a432e20980a2a193171496650c18c861d92690c62d1a4142861b890a08317062c1d950a18d3611bc3ba833304c222345178a3112c225341e3820d05fd408e3ba8a288ecb11240b2876506b62ecc1098221189632a48758fea8ecb059422487651952088410b8bb32206312a3b2c1650eca408c62582131766233c827c69d0b8a19fc35b5023889232ac7f580d9119e2ecc8278cad093a028c239847118de32343ba80f506720fb4237840f0c5a31fc653837104c206bc41183cd05fe25344b1476582ca1d945d982130442312c6548a218d02432a3b2c44902ca1d94468867f12271da4441476588920d746548217189603641018765119a12723b2c44906ba1e6c23f842f05ce0b843b28049074628820b2c1c50436084410e90c121b6432485081651a4603641ad81c5119a1274217835b0b8e408a0b2c35b038a43e446885d9093a40c4216842f08e2408c06a80cb01b21764468892907da1a6c2378acd1596338c68281a121da25944928913041e03cc0a9807d0d3a4b3c18a81db0cb2196c03681670b1e00a48de861b02c943b613083ed078e0dc42078cf4a04705440aa82e100ce408a850d101220a42848768d24a1430d6c0e2867f202e442444d849d014640c42388ce30c5a220468281bd126e3484426833310464282884c1c5119e18b48189083037a24dc67190a38666428a883c40f0145441669191038d1a405a864d09121921a0470f510186b643e472390ff88ea22dc24e50f986b6413c69390ed81b23faa86dc1c521820874108821b04322f2c6118c15121e436c875c2db0d02437e4678882945328a444650db843208445e5821d18460714860821b182a1a0446790d18146433e4328880a197234496750c9a182424480b90c7192e086460a50c7843e086c5d950c188921154848d25b042a084464b508b842e085470f508986e209844b79087929a0be281cc87110460dc481c508388e2420a842c471089a420e204849aa0f311348185051885e0b8a827c475117a12720c8c191237540e64bb888ea0630d54817c4730939) (ReplayFast.packedGroup 6 0x36a40018f9d20420a9407c82bf0b6224fc4d9895511ea4c6c1cd4e03900a217c2058e0306e20e5c4ab89410592388e3aa8e1d8d1a483a6d5c68d1b551d3e8f380b301b61d3c30f8dd68e9f35b47228e410eae0d0c402843d03e60e0c34684591b56059c0bd83f923f6226c44f88831c8e1bec40587710e961d3c9128e0307020dc421c839908f6255c9398da89b7b0c84111821f1846118484589451b7a479a70dc83908f237ce35288949b7b35b47228343087a02cc06d8e410eae1a3422c91d31102375c44d83f9091225f44e38dbc9b8b195c32d91d49abf10f4194910c928b1a3422c88bf11010c868458e1f044230541908dff1c310c868458d5f128a0c843aa87571c422ce63468459117e220a4d5c70304b925162208dc50c3f1a348e943219c3e088460a8b391abe422c888868d08b2479c6d591d3040e0324069816702f6386c0148321044230540458dc5016619c434a8d5f0b8e040c0a9832506b2367496191af0492274449f8941000637cc4dc81b50842187c4e685dd0c66387230fced1041a3a82210c6510a7217b2190ce1f0442305459c91112116479c06480d30d1a36ac0bd802908b2081c70d8167016619c40f98e21084214ac32881030c3e367490c893f128626e44d48321113622043ffc8050bdd187e4d58e230d4a187c3cb866b0ffe25142f249ab8d2a11bc44e832113ae470c656888b0ee620744a28e1d104637cc0da82652119251635084e30b25108670f8e210b3a19c434a8553134226ac4a292191b3a49ec4e58421067e0b1293dc5dd1c3a49ec44d889d1c464b2e23d92bf906e1a8c44a527b93462764190c59d0ce21a54356431d864210bc18e4a1d830e28728e7c1050f120d6418f51c9916620dc96451c5906e187a8d7c327221b0a9416251018ece159a702c78708f6225a6ffc0db23cd376633f869f115e1ada6d5c459237535be05989d0984b116461291e69a4b0cec4e84c258ac648d2605c67f235d2fbe06d8204941322e496745578cfe4b3a29ac1650aae14d432184131412112c5f74a099412028c4668d2497df104c8828bef1ade35b41b0822117b92fbe8f28bef0d1a46ea5f7c1670306061412a9101044237645f78441054a302a5f7cbef184a0d546d54bef86c20d5c5f74dd99bb20d845fd4c0b864a092415f893f12aa302c70283711bfd38161ca83f11bff37fc7024c0b864a0d846055101864a104c7228dd706ae233422082491b523f8c1528e0321bf0dc413083f11ddf3bbc2114c0b88961a348f388c7237602cc7f18d8702ce0614605875513a22fea504ca0906c2349672282171a491cae395826ea1830c9c4e84ca58eaa361a29ac55702ca14d46528a0908961e6c20988c3211e4286051909d88e60d9a847c4131c0f230c24d4dff91863f8a6edc441067e36f612482c8917b22f4226867f218222026d6c44d11923f8a6b5c4131ad53656209927a9b0f11344414d718cfe113486f4d6b919e126a6abc249072925be34d846f104625ba6a7c447081a126a6a3c07104d9349e152826105f134869a8858c9a0b01444ff83e299c71dd4656c46f0d3622324a7c4751162126a29ac55702ca3294461894e816314d40584ca788e60d5424b494f8826253c23a844d0935253e20980a306aa253c6538da9042e1a346714ca7929e1a346534cab8b3a28a2653c46b0826028c1928cab195a21c434d8775054a11347f1849b220210b46538217088a341440a887f07660ec40c48cf58dfe0962653c7751a46098444e91c905f1253e20980a306aa0c94653894f195632b42268fe3220234842208445238233d2690c2a510e21dd42358881102a341410b908919e934168448dd6995b35b410b8cd09957349c10b8e46929f11ac225925b23763f8c0c28cad1c06381c6ab8dff0d2a22744a78caa995b46ec0b38209195a35b46b88d4f07e222748504cad8166253c4e8846b1bae376c6e88695113a32ae2ce8c4a994f351c6d4821719c6112c10491bb1fc602cc4a78167030a36544e88d86994b190c2ab4c8d8c26164a63fc6cf25e531be15283d498bb1ffc2f24c4b865a408a613d29b111d25be0d7888f238a083a2abc8c30aad24a64b6893b058122ee40a83b08aaf059445d892912de086410e8c270896155c1928327067e12742398daa984f35b45d98bdc8aaf25bc10e8219125222ec2ab8c251c8a2ece34090c88aaf25bc10e82191252112c841868d0aae302c8648e028aaf112c104894f2376059c05983f7034227442ab8bb3206243246d44bb397de2fec2398a9b881e126a2abc467054a098454d82f90ee61dd45d985572192309a5d9ce470d4a48ea54dc9491296271c4b09219082a0f1a4b7c9290896420c45d816518ba32ac646846712de32a4110869517661a34225903118de0cb48418c8d041246ec4a780b301b6059c652859d13a231fc207849b08ea32b444e902293a311044e8496f8896420c64684670d023fac31691bb0166329c0b381af18ba32ac4a7862d194e420c646833f12dd27461b883f104920e548fb82c892df2a6c54c89d1110232b44028815104631fc1b883f10882473c2b8494f8eaa220a494c8bb02ca25bc62588cf1a42028c204894f08ce24a462e8cab067e35ac83c8d049b4f1bfc12b4d6b95362a644e849299896233c0b288bb1a42028c204894f081e24a41b883ed12de))))) (q (q (q (ReplayFast.packedGroup 6 0xf6621b84310dd60c7c08282d9008210ac21b82e70fde0f6455b828f05163d141dc8f3087b310dc21886eb05b200fc793865d0cd201042b7803d0f461d1c18d82ed005610ac17386630cce0f6474189d50a9627dc5ef89fd025a1de40018713241249b21ecc7a3051e0a2c1ec854b1d260ee474544c18bd20e4c6a943d98dd21d1c0f98cd30eb227dc4fc89fb13fa484c47287790982093c383871102ee263475f83d91d991fbe33481f30cba3a5c73a82bb008200f42b78f491d96152c3f74d49886e10c472d8e6d025a48247374ab7956e01340208e62956f39ac01f8ef08fcf0f5c96a47b79d1a13bc7468e8f09f215ec74845459e7a15ec2a246eb8f6e1bac3f38ab695df3bc42778ef2956f398c8ea829b04e21c8477b47e78dd61edc8ea828d051e09c43908e708dd71edc3758e83051e09dc74992211d0d1f560fb91108dd7197433482d9008215bc215843705ce1edc3f38f2700821e8c3758ef10a9635246bc82f106623b943ea8bde8dd7010414782770dd6152c7a292211e111bae13b86eb007a1e8c3a3802b03e6352466987591af20cc44fd8bdf11ca02443ea824f18be05bc75d47e79df60a3c13b87e6949707cc3f747b785b210ac21b82e70cd207d40f9865d03ee2844024856f0f6e3d2474b8ecb0a960aec3f7c1fb19a51f9e78992211ec11ede32e866903ee07d4508856f05b200fc015842b086e0b9c3db8e5b05023a1c138872105363a4a3dbc7a305761edc2a586e913aa35246bc89f905e20cc49098bdf24c61f5473284f90b8e3c323eac2710e42171c3f747b79cd60a0478482710e420a6c7a24619930e176630c83e485b310ac21b82e7241e0b64215843705ce07d4218865d03ee1f543db8f2723f62bbc18f831b048200a42558eb50a8a176474b87a3160e443474987e7110517660f98ab70172152c52592730bb2085c5814eb59e4e07cc55b84ab1d2a3be47a380b90a8e292c7aa813f160b0a347394aef9e4e47ec0fa81f715de431c5828f6905e23c44482c24112092c1657791fb0cd207d433181f70a92152c75a8b051eae162417884ad247a3c3275ac66903ea198c0fb8eb5048200a42568592960b07d40fb810b0b8e170493980290d962c14265918ea4e712ac583918f8f463d22863caef03ea07dc74a8e970f460bc41798e871cfa0904085802909562c1c2e385449e4f3c9c8638e948f6f1f5416c842b086e0b9c33481f5086219740fb856d0ade12ac014824106361edc75a8aef1e4e49cc74a4f27856e0aec77c4eb59d6a0bcc1778f129d6b19a4331865d0cce3a8c1788eb48f6f07dc3db47d585b210ac21b82e70cd207d4218865d03ee3c947448f271dd249ec15e856d0ade12ac014824106363c0c57782f51d4a1ede2dd810a85b310ac21b82e70cd207d432e81f70f6e3c94744918f1dd249ec2b6856f095600a41208f030da61b2c13e8f230faa0b6293dcee9057a07d40fb91fb0a92152c7908f1d095600a412086cb1e06132c28c924584f6399a8c7c42b086e0b9c90747b7885610dc17384310f6e463c93d8319248949ce7438e7d1d060bbc15c8aeea48b1edc33481f50cba07dc93982bb15de0ccc907919725a200a458287d50ada4912968c6690cc612b458387d50b15483e0fa81f7241d49ee8c7842b086e0b9c3db86690cba15fc2b6924524e73a1c13b82831d061e9c749524583ea07dc15d91fb0a8a15245088f0d04ee000a46ac4e911a9483e12c823f0d9200a28fdc1f503ee2be457d80288a8b47ec2a485451d1947ee748854b1e8147568ea8277051a39928eacee50502398a8cbd197051e0a0c77251979dee09dc787518f885610dc17387b703ea07dc788918f005208fc8cb518f885610dc17387b71e22463c8cbc2771df1463e3648258a22304fc08547b78cd207d432e81f7048200a425586c90ade1edc74a911104b23be2888c4ab1e8e1b2439382b715f6151c7aa828f1ebe1f5414687430a4a39ca3dbc65d0cd212ac2b7911105722bec8cb87b71d370a3c74947b78cba19a4255856f05722bec8cb8e8d0a8a3a4421587d5160e1edc8c78e9aa32f0ae4255842b0cba152c2a48f41051e3d143ea8b070f6e3d348c7c85b1109444636484ab22220aec57d854b04b23bc2886c42b086e0b9c74481f503ee44341208029051e1b24888c2591d05443674482831d0d2bbe0fa81f715de2bb401450c785723a0a848c68508a64912846c3a904ad422e45f84590d1a1d3c441880b10314086121824106313f4e8f380431b553b461178235174d0eb61d689aa9d430ab418f4e45895612bc2b348198ec61d6c36f480f901e206436f4e418ece15ba164c70112024d04070820a85870b2420b82c2873f1a841cf85929c07085c5e44dd78a5e15ba6ded18f1fb213bc8cd4da98fa24c3260ac223154d26ce27c84f71fc119968ca8fd309fa465a32fc1030cbe19942c78593028e01e418e45358d0e2304409874e82cb059460a8535136532a608184e30b19308e05980f302a1305660a8165218e14d484885b117660c8260ac53502ca16c419090910d02325c10c8c15219214d40b289b38b622304190474f88b222022d8c21d0446325a190ce1f043632a20b2c53502ca0714321908b0642088c10f8d6d184610f46de88050e9e1e6c30f8dd723ce02cc06989ab06760fe41248e0321aa0d640a381430272) (ReplayFast.packedGroup 6 0x1cb478e8ed504e213ec0e487f51e420fa409393148feb10dc21892088eb307d430d81ba833f130416c8f231d12001c21b842b0d861bf437f86fb05c2067a2d9c05900ae015478f8f03126a3b520cfcee904763c742518f29005610ac0f9865d086a199c149829504fa3c6c7338f0303de00f429889911d7a18241db8f2b1daa17a41c987f702b233e46a98c81101202d40cf88d3141513060fa81f70eb200a436484c087470a7414a8f1b07463ba2260c5b305b23c8c00387b91e3a07dc0fa8759005212b478f84ed0fde399c374829d052a0a2478d8ee91e06130412d475985b21d6479147ef8a4605923dcc6fd0a2a1e8e2af84ca8b670b6479181f503ee16cc0148759847e0904377cee904fa3c0a2d9cf2105b23c8c74480070cd210dc21581f30cba12ac36486d71e3a15a41f4854713162b3c94385b30f361eec3b88f2d05c221d479484ab1e3a1b9c364825b0706201c42887f71e5516ce1f489891362151c27b812b042e16ca375c215169d1ba60fa81f726491b862da87428c4b19a4331871b0e3e16221ecc4eb02c90b66215865d10c2219c440416983ea10c421a81bb0386079c1f1400785b205a40038f1d009a01047748e67052a0a4479182bb90da3c6a003c1691d123c9416c842b086e0b9c334865d09661ba42a5856f05760af477480491d7a00fc73384b3005607cc32e866707b218949318989131e23ec47a82570e063ca430485e91bba34a405b816f000d189627d8ff11e450f6601f8e67009210ac21a83d909f63c8c436886107650f660248ebd007e399c01592631312263c47d88f507b2048c003c089000e480a1ecc0491d7a00fc0e98e668577197433484b30ade05a47448f250a960b64215843705ce0aec01f80491cce0f643128f1b053a2184791462587b21c0c84643d99d7a12cc32e86671e5218243ac42bb8cba19a4259856f02d23a24792854b05b210ac21b82e71dd20aec733804f0c4a0f641d588848c4b399c77482911e350f660f6854b03e6317c0cb808704f635a4781807f1daa068c3128d74857707cc669803d03f63af20b4c2d9085610dc17386690cba0aec74a83d90ade3d1c3708e73007e3c9c77c86eb02d2024c1278f550a4a0a3c7af424f825a151c5ef41699ea200fc0b48eb3049e3d542a384eb1ad1093e0f9813f049e2f7466880b91ad1093e77c84ed1ebe0ee41458f3882d33d4401f8ef90dde08ec01e8ec9094600ac0f980a70226017c0fd8bc10182024447b88ff1882234c4968169049d1bae15d842b086e0b9c16c83d91e8e1b84739803f007a3b24793865d0cd215bc74a86eb0af23d542a38a4a8dd70aec16c86e11ce600fc77c8437086209dc145828f1e223ce47af872104e2144c18f81ef26711b8615d842b086e0b9c370829b1ebd1b861468ef90df20a0414b82571e223ce439084c1880a26321ecc04d00822c1477c40c5814e044c06242bb885610dc17382d907b21b8426082bb0cd2197437587a30ada39bc2a4812d0fdd1e8e370842b086e0b9c16c84c1057619a432e87a30966152c2b781f319a610ac2188217042a35dc6b086b509391e8e215843705ce0b641ec86e10dd6130415d81f31cd6012c72f812903f62f042bf814a8dd7130415d81f3008200f43758ab71d8204a40fd8bc10122310413b828b051e071c7848f311e8a242c76c46eb8cba19a4020856f007a00fc15d854b14963ae43758ec50f7235e413b8ebb0ef31c9c97e46eb8a961974334856f0a4615e46b48ec309da3b1c43087788983396c020803f007a3c9c741828f1d26218473f8e831d1a10ac32e84350cce3a641db860909811b8637083d905363a4c38d8e93085610dc1738281051a0a5c7438e831d16263437c840504ad1b861ec82d90dd61e8c3fa86e1053615fc75846e185361b847a2804d11cb0a3477b46e1824a13bc37047f58af20a6c7a747a38cd219742b686eb024a0aec03e842b086e0b9c3d187ef82aa2f7a3d1c54905363d4a375c28d0dd51d1e43188848dd71bac03e874723a91de6215865d11091d1e215843705ce197437c82970e8e423444247598bd235ca3a3c2811e0d1bae14b83d90e36049416c842b086e0b9c0fa81f7061a09c44c6874714223fc4375877d12d210142748ea71e621b862a586e08e8f21b477646eb802a10ac21a80490df23fc493f8545101a0eca2a2c4350cce1c5c3d143d985b2004c00a842b086e0b9c33486630862197421a866723721bac18d83d9051a0a6c14b87590a8a3bec7b087471e751d6621a86671d063a4c74587478df21c8438b87ee8a8b197433482d90cc6199c8dc843708621bac18d83d9051a0a6c14b87590ade0c7c0158013002a10ac17381250e8e1de42a585448ef30aec0828bde8e8f1d1c7a286e913aa152c27789f92426498a3a3c713094a0aec3a387210ef23bb479886f90dd227542a586df13ee2bdc3fa89e08ef31c8421a866712161c5c3bc86f90fdf1b7c3d1d08d10051de633184d10cce18847788ecf1dfa152c3068d748eb3004c00a84350cce013477b87791dd90f6621b84310dd60c6c32e86630cd2199c8dc82d90026005421a83d90eb212cc55b828f051639c473487798e421bdc38b86df10c6200a3acc3d91cb60aec215843705ce0b6421886eb063e1fbc3d1874705da19a432e856f1cd627542a589f713fa04145ef93211a91)) (q (ReplayFast.packedGroup 6 0x15402c84f3005a19a40fa81f30cba07dc1468ef7047e28442b485291e8a347c6b48b65005201241288ec71ba205bc0bb8089105212ea02ac1f503ee151c4c58f44806f016c01a81f503ee0494738898b006a016c03f81251ea600dc7b087af1ce204cc74981f703ea12b40898241005200ac7a284f90a8e0a3477b80491d8e053c02a8edc829f24d44d8405580aa07240e04037806a01fc02d81251ce204cc7a98e9303ee07d42568113048200a433481f30cba00dc2b48f450a8e0a3477b80491d8e0c340a781fb1799014e4058880806f001c3a5805b024a3a4c0fb81f5095a044c12080290e5a01fc01a84370856197437e8a1124fe0b8477b823b056e00dc3b887cf033a10d43338482806f012c7638e7102663a4c01581f30a6e13142c2814f1d622f845e08a4900a6029c062816d006d04960898007024a141637984ad0e9649fc21a866726a220cc241c80b100504964368124838316bc3a28088824b219c089850513f601fc33186690b1e1edc32e8569006a10ac2188897093204947378e751cd639a473d8547090638b491181c0824b10c433188970cd2163c3968133024a488c4fc8275020a282c27c8f351eba27f47ad4a0b9e623d347a589fd8906222461047b78f6e396a4fdc50f02c927de41f83e48a0b00d403f8007022610ac21b81f703ea284417089f70a0927e62188435244613641f249f783ee07d4508884f90da213a282c6630cd214142c789ff03ee07d42568241005212cc3968e5b1cde39d455b812d056e28ac9a8896b020a1f6c8e4883f1cf62fa40e0c8891cf1044e0e08e65022600d413f89e190da39a2404c6f3086a199c3a586df10c6215c40141c1822600d4140829710da3c1a092cf5709f23d22089c05b101101fe01a805b05b239c403f8437038210c42bd831f050228ac787407f80b60b6473880351d26070421b81f5086207dc7a781130636262c7b08f4f0e2639c4092802d1e8a13bc03f49d583ea07cc02483a703da064a03fc05925160a5c4cd8f3711ea02240e281d3039a3b1c03f8edc93630a5c79b498f8fce3b72089c05b05b239c40e08f611d2600d44c78f4509de044c758871502c9263e01a81f503ee262e50888e482c314540b048099ce2202401a49699e6613bc798492d9aca085c66748f791ee242c5ed832d183d242e194833717cd23de5ec8bf506862fb2427c28d052e3bb238ac1f70b82042a370c42b086a3fc4907804907651806215865d051639a41edc86910c622020e0c0070fa207041ed86f31b521c6c37043db800e070402d803507b639c22a2c4ef109d0eb602483ac87b71d2c140828d052e3c3c77b8f3704821c9c37f920f0a8a005436f41c1800e016c01a843708560b840e086011d261f4437f83db0e29213e2bc8f4e8e2b1c54393880985023c3a38ac5791e9e016409288091eca1c541408f0f061a09c475882ed100d2026215865d10a21fbe42588808c0310ac21b82e10c02001c3e8874b0cc610c43f7886711291fbe38d87ef0a4225a2403c0a7267d1fbe21b84310f3215fc18c4601885619742eac84f109222020e0c05b000e10ac21b82e11ce21c6c37f87d103810f6e0fb81f5142213a42bc85d507b639c22eac4e90baa13bc1ed8f4e8bab13a47a283db8e361d0a02dc007086e07d421581f700b6175430087ef14220b841ed47ef8af21ef427d84f5100d1ef673684ed1cd5180602d803503ea07dc3de8a111012234a2eac05b03ea07dc2ea860114221ef63de84fb09fa3d023dece6f09ee39aa300c0350536234a2eac0350536175446980348bab016c01a843703ea10c40fb8a11101239ac2768e6d0af60c7c1418a2b1cc9016e01a829b00b50f6e37e87ee82c31804263413382660494748405b87b61ef402d8e75006a1ea447b8e6b1cb6058473743db87b6016c73a80350f5223dc7358e5b0cd219742ea8e6f0ad2151c096815518591756284816487b700d402d8e750f52396c21581f308621c2c3de83db1cf61274094848702ca49a468d85d5042e38f23dec5bf02c91c2e33486630b110f6e01a886b053239a2089c0a702260f6a02dc8f71cb600d400387bd0f9e0a0c14c8e651cd21c9c138830d0e2e26441768e5d1cf2398405381130e16016c4858579267e39b2485ce5b1cba044c73586690cba39bc2b4814f0f7e151c61648ff80be4cfa3dec0071cb623dc73580351cf623fc73785790fa239b473d87bd0cc6199c14182991cca39a4393830d0e2e264472e8e791cc21884089860d186e170472148ff8f7a05861f48547025a058247bc03503ea07dc50888d3851e398a404c29b0069201e2bc8f3c8fdf157c6d4453183ea07cc024819489831d2c93f419f83e62a2410a8a9680c70a54774403585b23c8c74484c1033e3c7c38680351cce010401f8f1d1dd213b4149827d0fde3c6c7818f2103de14c41f487e71e56261476a926100c6183426b403580560a5414e84f5051201647748f1b1e06012438b8ebd1e56201c0e281e71daa048c01a89d2900f016401581230fce3b544e981c90069067e260802b05b23c8c744819f1cce0a544038ee900923af20cfc19f09820b6479180070cd210dc215866308621974020803f0a220b84774829304fa3c6c78181ef0e5a028413893390fea473c2c785692619201e0fa81f7052a0a741448ee91e363c0c50889350b66) (q (ReplayFast.packedGroup 6 0xd40068e6700f6397403883dd085610dc17882e70f4e4752178c3dd006a01ec72e807300e201bc7328e67086e10c413f8e69093e39d418d82f110ae0bca24fc01b003a1c6c40443dd806a01ec72e80711cca399c1418e70860b39b427887bd0f7239ba179ce611cca39b43318431086a199c73c83eb0c4218341e28d9680f700d403d8e6d00ee0bba03dc03500f601d4177c20d1cc104be3de8e7080f713440798e67006a10dc2188e65063201ec1778e5b006e07cc0a58bc303f6084472f81e1175504763798742806f00d401b8e890246044473380671d4900de0978129023a396c0338e7c806b001c01b805500be00d211dc2171579055e0f98a45042a297a096c7a916d1049624382f317d902be36486cb0051017e37e80410a321e8a01ac05f006a049401b8157007a00fc057805f00aa00d41478e831d7208ec2158437006e00fc1708035025207ec0b28093025908ee8cb823b0fea28aa096c055006a001c21581f3086204b45e087e1067612745e44157815e00d40fb81f500521b24256805f00aa00dc2918156856f3a3479881fb074e3b020abc28305321ba404f81650476096c15b84ed1e12055c79842b79e16055c799423b851e16bc2768ef282af100c4c640af806e055c25d80ae82af017c01a8125847e09048cb40af80be3a4c02a8037006a001c05787d10afe3ac40928157086e07d40f9843103ee1bfc01f825b0dd200a4572833306922af45648319202a26320abd1971dee1c9c145820d1e6e264476e412d806e00d421b81f5085607cc0fb8bd5148a0cfc0148bc1007e0b82092c1fb1d8e00f40f58523013d02be02f8037006a001c057812d086e10c418f8124825b017c7498055006e00d40fa81f303ee04fc0968029013a16d42df85bd02ae291410b8a7682af0d2c57280b916f504b601b8055027e017c7498035086e10ac01f803d05c23bdc76382b7025207cc1ee412580aa00dc33486630faa28ac2c940af9ec23d1421b81f50862197433381f71e1e0c6c178919704fe1bfc01f825b1e6e00a424f83a71ec6182476385e9161d017e02a8037000e19a421b866308621bcc3ee85250e861c6c390871f06361f542c9405b9186127202ac00700b6015402f80af060a3d4a057c03700b6017c02a8727006a001c4c680af0dfe00fc12d8299080a3cd2057c05f047600d202fc03700b6090425d8505015e017c089c4f109ee3cf202fc0af0a0a016c02a872704e20bb401a8125025a1dcc01b82410976097c0ab8f3d02261c3402f880682af07dc0fa805b0482055c014803500aa0c34092812d0cd2197401b84bb0ad2151c0a88a6882af00d428287bf000e016c01b8241097601541828125025a055c31240af806a1414003805b006e090425d8055060a0c3409281f503ee12b4014803f007a18941f4898911f60a3c74f80af1d71189601f85ae8a0b001c02d86690cba00dc12084bb0ad20154182830d006a049421b81f5085607dc7a2854707be12b4014803f007a0b8477b8ec7056e292a182c30d0cd2198c182412580b6015400386690cc60c340928e93060b14142c54125806a016c02a830d006e090433481f50cc607dc092803f049f00a4256858a824b0a3c7414055824a00dc02d8241006a07d40fb80551ea61c2c2568029007e08ee147800280ab00dc02d82410cd207d433181f700aa00fc1824055806a00dc02d812500aa19a432e8241097615a421b842b08620b843858a2b063e08ec2d78105049d16be7a2828f1de10c16014816d895a162202ac2b3026601540b64133807e483a02ac241097604cc02a84f71d260adc77b4055848212ec09981f503ee01542d784ad005200ac11d812d056e151c77b90fb060908ee74d8e82824b19a401b805b086e198c218872104e2263418f81250b1105b674882b7000504ce0998e8c824b10c421a8a010a264ce420581b713ed016e01b8035000e10dc21581f30862016c09282e102da08ec18d870b232e1bcc3128a010a261d0c31687db093a1d1419d821519911d16334865d161636746d184bb0b2e15a46cf423b806a049411d45af8cd2198c32e86671d1e0adc936416d824a00d48cb816d000e00d401b8125085610dc17091970c4a1bcc0f984310e162804289832f064e1d0c31687db093a24b225dc1f503ee12ac0208028890722ac440423b82da465a0e0c4eb1e8905b6003842b086e049417080370de618949a987cd24ba147c3a14133856e3bc2092c05b03ee07d450886690cba15a411f8037007e00a4092803502663a3474384eb02ca149c1418e92829f2aac1088ade826707dc0fa823f007e00a450881331e12053c141886d1e89053e13f8f30826704b40f9854709d629a45678b65012e084454f4125895a00dc21581f308623a3c79e8547159e07ec10882151d862a7c5a081e9092d01fe11f803f0051016e7868e91006e00d40fa81f30cba199c0fb828304ee09fc7a980031e6a08fc508803f07fe127c0148f411d8a3d6430485e903f62b5202ac4d10e1500de01a805b00fe00dc16c805482273d24754830d1e11015633481f503e619740fb8e931ce23d4c7a7802d026613cc252805900aa044c15b8ef7047e28442b485291e8a347c5b08b65016a00a40248ec7024a23c40448281052e07140e48f0f131e3cda092d1f511b205b425d41139d2639c47a98f4f0266) (ReplayFast.packedGroup 6 0x1fd60278f5f03ee07d45088ef909561fd4014824104fa3c423fac1f703ea284477c804f1ebe010414a8e728fd71f3c003804f1ebe015c7aa81f503ee0524739816509f63d1c50882951df11f3e0278f5f00ae3d5421b81f5085607cc0fb87cf028a051c739816509f63d1c50880470ac21fd23e7c04f1ebe015c7aa87cf1e8e1fac01d8e73100f13ec0b247eb809e3d7c3f58f51095a07d40fb880900523c4411f827d1df11fae0278f5f0fd605923e7c0470f9d1fae02b8f5509ea13b47398f4700761f3e2b0929285ab10dc21581f303ee03a4076804505c5013e02b8f55009e0b540638e7285ab013c3e78f11050209ec7928ef9008a0b5490747cf80ae3d5402780091e8e10dc21584310cba10d4333872104e21f3c256920910121fac0a3804500861d0c77c8ec90dea3dac1db8609072617a46e9808517fd1f3e02b8f55009e00247a387471ea1141e277928a809f1f3c7a880571eaa15ec25685070e3e487400387eb03ea10ac0f9843503ee25ac3a186cb0dea1be4014804f10da18cc31383b1032d141e00387eb086e10ac2188149014201fc28382e90bb635ac1b647cf82ca001c26888071e22015c7aa8829028220943e78e72904b015c7aa80070fd619a432e8997014215bc412482980ae3d5400387eb0f9e39cc0a485070142209632185da8f9f07d40fb84ef0f9e3d1a403c6690cc6241c98185928f9f28443dfc27b1df11d1e27781648a0f1fac334843703ea10ac218865d03ee15bc50886f705ba0ba438d872106460d9a063c1452459015e33486630b2a1d1c2c580571d2a1efc02384ab018e3be44048f110a0e09dc79245078f7e015c74a80470f9e141c0fb81f5095601b401486cb26821ba427381430c52026a3e7ce730f9e1d1c403480983ea07dc120807900511efe3a387bf100f198c33485950b151efe06385950cba19a42b380571d2a1efc40387cf1ce5201e21b842b03e607dc01d81430feb0b8c07747cf8e8e031c77c85950cd2198c146827b1e4a3c4403c87ae8f7f165432e86690ace1d1c0638ef900ae3a5421b842b0cc6049c94982e3001a00ec739827b1e221ebe513858e8e8f031c77c80571d2a1654334865d03ee1d1c79281390f5e01cc3df810b0ace0c249498f1100761f3a3d7c0571d2a1d1c7928139018e3be42ca87d500ce39cc03887ae8fab19a433181f702160c442c447bf80ae3a5402385950e8e3c9409c8127018e3be40fb807302161ba418483531e2225ac3df4747818e3be402b8e950b2a10dc215832505c6049c09b8b04824f19a40f9865d03ee03b407380470acd031e02b8e950b2a19a40fa81f30cba07dc02280c71e22049c5088567252603bc16a8f250faa04dc3a347d580ae3a540fb80450b2a19a40fa8127047e00a42569288824f049c2ca86690cc6162c02b8e95008a07cc0fb87d51e4a04e416a80e68fab019c73980c705023c423a3c2811ce5049e0368e73018e3c4402b8e950b2a049c16a83ff85023c921dcc42b086a21b41d9825a818f16543348663249e031a093c0450cd207cc32e81f701de21dc2b340c780ae3a54022823f0b2a19a40fa866303ee00a4256858b00ae3a540fb80450b2a19a40fa823f005212b4331830d0b11015e2ca80b30e8e3acc06380571e2201c43d48006818f1f541dc8e730b2a19a432e80b30ada13a427c81df1e8d015e1dc8e7300ae097c3ea802d024e1d1c75982850f6e3ce41ff8ec9018e01cc0378f511dbe072404488ef24c2274c42b8f6c818f1f541ff8ec90df20ee4739802d024e07d40fb8a111e8e151c0fd81d3011223c48fa88f9005e031c7b582b321191f561dc8e731df21f543f0c2951ebd1ea61848071144e1ea23eac7471d6602cc3ea8f11120e01c401a47d59df20ee43e7c27b1ce51ebe13d8f1087731d1c75985950cd202cc33180670f5e001c1888309027a3c442c484ad00fe3be413e8f5f04f20ee479c47bf84fa3d7a03fc1f503ee01fa3a3c7bf0b2a19a43a38e730cc603cc288858a8f7f1654334865d016615b43a38e730cc603cc2c587cf1e8e151c0368007095a163c3df8f1103ea10ac21a866703ee1f54014803d007e3b2477c827d1ebe133437a8f6b076e18241c985e91bb91f563658b63099a13dc7af47cf80da010425d85070d96132a3dfc7471ce603cc2ca86690166198c035800725b2163a3a3c0f30b2a19a405986630e8e1efc92680348f7f1d1c07985950cd2198c2c780f30b2a19a4331830b0b5e162a3a3cf11050a1edc79c842b0cba1d1a3dbcf1105123d7a3d7c1f700ce209400347a98cd2198c2d785888a0b09f47314125824a1f8c28247a384fa000a3a2c21117a5141632e842b219d04960928505006a01cc33486630b1200d4038806700f61f741ee42f39e4613d478f41258a0a10dc21882f30fca1f743f0831f0b7e059402f85c7006a003401b930100f61d147918f61024a3d9a3a2c4fb05361ee478e405f806a3a94758805f053601ea02fc05f00da3aa42768eac8e173c3c17a8f608c4b3ac427b8ea88b7b16f45628a85046a2b6a2dec5bd04222a4a2dec227182916be03c8a2a8a3325044bf42f385e6141628287cd0fa21f4c01a86690cc6146403d924d07b91466334866324a514163e987cd006a01c4033807b07bb0f74781829b1e1d0f7614082891e450bce33486630b1d0bc614b8f0680f7)))) (q (q (ReplayFast.packedGroup 6 0x1c8408e419f818200e402f83b9009e198c218830706161bcc3ef84cd023a1c7444c819f1e263c5c772842b086210d4433886109363c641d88f15090a22241c78dce833f10c4331805f077200e4027830706161bcc06084cd0fbe047438e8899086a0f8c21582791df63bf41df886709363bfc24288891bf9030601c805f0772013c06083070a4e0c2a060c5110182017a063c1f70612042a060d2d90cd2198c29185888073017c02786690cc6067c96c83d701820594288858907ae03040b280390a223ccc96c8f3b1e6e1c240a487e506d60db4176830905b63a9c38a8e8a818301ac12084bb086210d4063935101271edc30d85d88073144404984e9086210ac24d87e325b219a43318f3300720c242c9403987723bb4035824109763cc401c92d91e7607dc138810b06ce1ba475382b305b600f450a8e8b1d7e264c053811103f623e4060409380d610ac65380930dd209c21ebd2d90cd2198c37987df0e42241c3a185250b1d067e02f83b9009e0c1c16c8f3680bf013c0cf805f00ce0f5c76b820d1d4d0f5e02f819f00d6019c1eb820d1d4609fc75240c79e6e3ccc2768f3080ff1bfc16f825880bf00d401d80af0dd2017c33481f50cc607dc3158029048201fc29380c68c5700d4218804f0856125c3348663095a04cc0ab8055028a162a1edc3db0c4b08541118ade87b72b2410b8b52826707cc099419f8862013c215849703ea07dc03480350076017c1ed807f048200a40f2806903ea06ec04f819f0c56127e10e821b16a50f6e0348035007619a40fa866303ca06e404f8099144a149402a858a818f02743a180c700aa1f342c743d79da609fc13c8ed507723b3a185cef704f23c3a183c30705260a1c77243079dda09f4783404f83de013a099c213043e2b22087c21315b5015609b813d0069013e334866300aa013c099806700d601b40348ed31daa0a0c0874133809e015401a803b013e1ba402f852700fe26447678ed5051e3b7202fc2df0265013e02a81f50772017c7678069037606e41eb83071dca3a0c1ed8ef7009e000c3ac860b0cd2198c32e866724da13c4032920525c63bc2027c149009d017e02f80550cd2198c033806b00da01a4769827d021f3b7424f859280bf0154334866307b618943df87cf07ae1f84902805f0a460c2c3348663027a162a02fc0a102ca052402f810f038307047a747e180aa0f6c31287590f9f19a433186671dba09f476992d90e2e18845158511267202840a4858e8f7f07d4331866703723b7413e8ed30e2e4d443104625860e07d40dd8edd1d0209f4769824125b21c5c25d8ee11dc63b6438887b71db61894276826d05da0c2438a8e9c8f6f4b643348663145627fc184850d0b1d189612084bb1db24b6476d84ed02ca189417582711d3a0bb438ac0a7022223fa312c6690cc607dc37482670126042c2c943db885619741ed43b9807e00ba127d295049d015602a800d007600d402083b90142052409e86248ddf1f7c37987708c4b059437782d90c491bbe1068eae8c4b083431243ff8fbe1bcc16943b9801a00ec01a86690cc6024c288852306171f542c5424fa4ae2e9a02bc815076d015602b805510f6093c04f851107bd02be0fa81f7015d0b76215865d0ee21bec440424f80da015443d805707bd043e13e84f11e15017e786827d1ea5015602b810f00be015c04f809900aa04dc127852700fd093e33481f50cc607dc120824e821f19a4331925480ff465c3778f2280bf015c33486630dfe00bc12c82df24aa00d202bc04f028a052401a808d027e21b40b2820d00bd013e29180a0805f0b5c67a400780ae3d54027802f000e3be402780571eaa14843f0400b8b6a03b2003c04f00ae3d5400385091ea1001e005803f1ce601fc7a3804f00ae3d5402c85211ebe1c3400382dd11dd001e02780571eaa14847af8007001600fc739805900923b2401584e901121edc14e81c503923ce43f38ede800f002c01f8e73001a01140038e95021a043c4128eb28017015c7aa804f001614847af400b809e015c7aa800b005f148c739400b8e62002c7a884ad10121eda005c07f1e8e00c4398804f09d2015c7aa87b705360a747928f3913aa3b240058f6906163dac017898524c22854759807106121c52185c7031359002e03f8f47144e1c9c185807504de4c2c76f83bb001605640e492ea85bb4984283407f80ae3d5428a804f809e003403f8f4702ca0b7478883ff1d6601cc03383b887ff0b74788816500fe3d1c027800d041a3b7c0348077077339cc7a884f51ebe4bfc3df93050dee0ee216ec16500fe3d1c027800d00ae3d5403c806b1ea239cc27a8f5f00121bdc39082dd086e10ac79282e7051a1e9c77c407f82ca013c006801d00fe39cc27d84ef1ebe3d444048f110f7e013c00e800d10123c4438f80571eaa0ffc37c8a0e80ff013c03380691d66083476f404f885607cc21a804f1ebe1f3c74a80070fd61fd47a3807f104a3acc0b284fb1ce600f401f93011d923be479c83af03f604441c68bc4904b07dc08583091e220a2413e8e73007e3be203fc7eb0f9e001c0278f5f03ee01fc08583091e220a2404e8e7280ff1fd47a387eb0f9e3a540278f5f00ae3d5421b81f5085607dc0b284ed09f63d4473984ad0af200a403f82e91d660904788843703e610c47b4832305ea293455c80b715d9) (ReplayFast.packedGroup 6 0x4a3a03dc2171891018e0318bad02e22f12031c17702e62e9a01cc23f008a00a201bc663086210d4333880310ea2252016c6e724c5001e0038093018e00dc1ee803900fe00d403c80c7006e00e403f803507ba01c401640398072018c791403985362392016c0370cd2198c0168592806f031c01c807b1cce39c403f88d2805b1d2c06384350cce0f74393812f132200dc14d828d1e9e3ac476e8ef7094a016408c86ff00fe00d4749801d001a00b4053927f04b609641d383a905663b1c40181c902b24c2c17680fb12064b6c47c88d9132a23cc06286bd0a0e022429b8f4509d2077a01bc0c7025e0bcc76a8f1f1e4616cc14a870d1dd24a2c37f807f133600d401b8e8911ea003401680890746072475e412f825e0a7414d8f1a825f26c479140c7885619742ea812f018e01fc01c807b0e4221b40b082f11e05058614082851e3504be063807f006a00343d386f304b60074436823f0de610ac21a866710c2200c1d986df0eba047431d86450a6101fe022807e818f00e40638e671cc600e430040c7818e213c77440c785220a3415d40c1a3aa3c0c9228ee88127013c003405f8f5201c40a080c6809f00e421584350126030402786ff005e0b5c02482570766218408987a900bd044e0898e711cca0a1c734405f8cd2024c027802f001a198c3d7404f8182024c01c86690cc604943d4804f1cd2017c0978e70809f024c01c80c1024a1ea43348663009e04bc282404f812600e406081250f5219a4331804f025f0c1c287858a824b067c7318e6504f239a2060c09300720304097886d024904be215865d0dfe0b5c84688810fc63fca092c6690cc604bc3d487af0cc619a4926812e818321b40b082db0182003401780930072049409741618182003401780930072198c0b0886d025e01e403892c082c30304006802f012600e40f981f701de0494436812e824b01c40a640c1812600e4215865d0182058401782d7008a42340928881092a0d94082814c824b0d84092416190da00e40978a270126198c33487a90b1d030604980390d861b1437e86f30dfe02bc060812f04e20d64435835105b904be26683b91ce10306334865d01ae15a2049c0c10b820b640b080c10282051c3f280930dfe00bc16b8049025e21b443086e0825f095c0fb81f5142207cc0b28087025e0a2414e873509f613d47848f31056e3cf49a8840318a904be0b281f703ea284421b81f3086219743338f451d263b1c758854509de07ec7a7830b1e6e423409786091ec61c2c19185e919cd024e16c8161018205040a387e5007219a433182ef009e13342828a2702ca024c0e0804b05d604bc2c942eb82ca021c0f982950e6a13d47418eb91de607ec4ff863318a907060b281c1052a13ec77841c182ca13347a2812f09de0702049c4cd048200e40fa81f700521ee4256809303820a5417542ef85de058216cc161001a00bc3dc82d9060a0bbe43682ee860b133403c8165038213bc27a8f4485b3170406041c19e9e0a5477941618182170401c82d91ce203040a38e5b0fca07d421581f3086207dc0b2873502c20f5c0e08247005e0b5c0248a11156e397c0fd83050dfe095c1d4885d1cd239ec24d84851a350c1672f81f30cba199c73b86090bd234d20e0c1411cba398c02f827d1cd207047324161885607cc21a8e6d0f7a0c14276855f0dfa0584025804d156e39dc72f83b7072607ec67f411382260ffa177c307033f067c14882851dc9067e783827b1dd90306060852105de0e3c0cf800d00e201d401785d9052a3a7c1068ece8bb33ac41068edc833f0e3c0cf80c08a0b3cdc14a8eec809f0a74027438f85de030429087e5099a00bc16b804906da0e3c29084cd0dfe095c2158431086a0ecc42e849a899b1334787827b1ded133614482951dc90ffe79b82891e0d0e3e16b836d0dfe10ac32e908d092a2202177c0c10a2a14843f2803903ea07cc32e86671ce239ac1778e65050e09f47348e630dfe00bc16b89d5211a0114006825706da397c3048e771cb6100420681fb0bd206e475b8c4e85df030401c819f00e201d41778e5c833f14243348663018e289c2c940c1807210c421a80c107fe067c73883d7071e39a41438e650e5a4d4430c89fe87af00e40068079005e0ee62828e64871f0ffc01c8e710fca10dc21885790af639740e08e65064609f41b382d71cc5070649a82ee833f03041ff87e5061607040cf430b886210d41f6829d050a3c3c396935100f2261c2ec84e6833f059404380850fca07cc0cf873509f649a45de84131e61067e0b283ff0fca10dc2188f371e8a04bc787827b1dee0b5c1b385450af60c8a097c9350b5e3b74184820d1d6103060b287e5007203040cf812f0382024c4b4829510da3d3c175c4ef1e8904be0b280c10fca00e4734886d025e07062af86fd098e18dc2ed419f8fca00e437f802f05ae013412b836d033e2784097419f881e25a2060c7e5085610c421a83ed01821bfc01782d70092095c1b683b310ea126a089c29d050a3c3a060c03900be0b64027409395de398a02fc293053a398a027ce7105223bda01cc6690cc6017c1dc8039018205940cf824100d64b6425d8307009e1cb40898149018e164a027c05f009e067c03592d90cd2198c175898d0126164a089c1c10526044c00141c183823d4a049c06b086210d404943078fbe)) (q (ReplayFast.packedGroup 6 0x23741c482c085db115c176405388ae014a732c4570871398e4558df29cc3008400d810a8f9f11e43e74e5f87e60f2a400c8010bc60e0272ec76919ce21fa725c96f1c6d235e32b88d68a1b143404d4c2788d2309c1e84e439c9602e469c40e9803e03a2587c697161d39060b98d329c27230c6fec409093137ce342922a9ba706940ba43e586fa0f926e8c76b0575176625584af0b7e17623b5c6890ed5373e34288809b3f25744b683c70546097c18c4d9d915a1fd421288088ed71dac35cc81110f9030e344923511021d7c3b580c2871b204c43e4387871a0e1c35c82be870b11041c24d9788be11b471f4d7982de05dc65c4a0b941636642348dba9aeb11e441c88b71be535ce1528d98883711943ba869720710e1648a891b12da250420e8385057d05d62348823253a0f3a0b5c16b02ea238a180c3711c290bfe1be8438800b0c0400242fb85fe106c17d4a1d849228726b4c2952305354e48c8955072935261ab8473093134866908dc107f63242690c3f707e2321268fcd1f1b820fe46fc4d1f87e20fd46e54cf588e60d3c24c4ce785ce0b8c669c04512e9320e010801301d132061bb881517bd317e22991c0989720543448bde986f114c1d5849a985b11cc1ab838e982b114c2078e0697eb11cc300478d887a0b02379c78d0de52fa621e82c497cf00340ca4bdf88a6289c4424bdd8f1e2c2a5ecc3b300920ec25e5c017001a03aa39dca2710fd16fe011801501cd13762df873b09ba14a244cc8991bf20fdc64f49f78cae196c4fb83228df30a1c7d746f58df21bd41da47098e1235941a28e3c9737348418e4b9780ea0c725b1c24304820c6a585c7b916152d8647487c2924324841e34703875e1c0c12c4b0f9046223a3c7c78f0f2a1b7a585c31d1d4209940144b05867a0d2c6bf4af78d12120e229881509050b76344876705b90eae1d584cc95df205445584cc95db1d5443f4ad58bc619aa4b5c6a112d52ae62c7858d0a6643e255bcb7316ee00a23ebc7030fae0eba525c47917951c0e1d78703076528ae0b38daa944f0ec437f8792944b01bc0dc4a1d816e285615282be941f11b417ec77505f928362d7858c941711942368e1693ff0a4c89449fd9f523e641498fac93f707c431981c287570eac6d549f9896a387a1a3c347069638f24fbd3510b25274e4e990dd222e3ee24e9c9d305120a5486149e38c8a387a4f0c1b5236d27567dd912f04f6439a4e9cf9b04fa3e9a165c4cf0596011c170444f889e205418382d7076126c669f877519d526b614b829b050244d24cdc4dd0b1920362f08831101a0dea4cbc4ed1fa926567d78fbb05063f824c9c099131600f4101498fa3860f3a4c5c03b0131262632b865b0b2525ae297859292d3136c3508588929f00ec04d48e591ca3eba485c2611c290bae352830505d6225a481d1391f5e0a4486948ff88ea126a47dd1190e56224a47cc7550f9523d625985ec8f7f1e143df48f3a616446435f826d1a8e0e7e03a839e91e31a2c48648e59f4a09f47f048d38cc6225244cc3fd07ea32421bcc379076121ee40a894490ef114c44d91c090e7114c45f87f4887f10fc21e8cd8909f1da445f830690671a8420c4829915647f2412c8ab10724b1c4404817a3b20672404c7850f791fd63b392348fd7136c2c647e7896a1542129c44f04a6205c1d847e180ce02723e7c89b107237ca3dfc8b324491ef635288968f7304244f1425184a206241da47b7a5520034952418d82fe063401447af84c244923d4c1af19791e9e36586c9086610a415683b3076201240be80288f4732440d18e1286f70dec401479387620ecc02482588efb2e5c5cd86de8ef70fd48ab475986361d6418f4179a3be05e421c475d808a4ad238bc0710e2d1d66038898c8e9f08248dd8043254905b6257816c8e931e8c89f473f808e133a390c261225d1c56035826c8e17226c8fe4709869a0d046bf46f38f261b7a374c8b323f9064622881908dc3099c1f146c5906620f436f46bd8ef61e0436f468388a246ea325c6a10b1d18ee3be87830dbd18ae2368c4a862f169c18b430b913e0c2a190c5b106411086325842085931c04164461988da444a1dbc52f076d181e34891d682af08640ab4335866a242a300c44d211d177e11b8ed08bb31a2472045d588ae44222d9c8730e9115161498ef487af1a6c1eb43cf88d20f3a1dcc69d07710c1e2298306860b1a9418242f38cfa0bca298c0770eb1141e226894e8a0b115480b41918d0e0642269c07719050e862258206856f1bfc15b419f8742067a0b4c70102d101360268876899b1a343a7441f8a3e40ea20cc07913fd0ffe0268a0c87bb08247e980ea87af11bc44543cf8d2e40aa1e6c69f25890ee629785b70b1d0b26263868b05910ede95e8568874f036c50e43a386b612721c7c8c723d50c2e2318775066e28a2183c81510fd0c163c8883511210bce29785b70ad90bc641b889085b30b642c742ef8d160822176c76f24690bae3c586de85bb16e448642d9a55201cc2c442bb906a1cfa15bc04505be0972138c3cf08320f320e0c41f1399067e0ae84d282d3012c30341618d0614bc2ef403983ea07dc01c4157842208745e9412f80ee0144097402da3ea00b2099c077025f186c0b441198b6a4b02063c2151c5101560338054818b2c4410b8ab8812704cc0ab407f803a) (q (ReplayFast.packedGroup 6 0x104c77740b5868e4214192835b06aa282c43880b51a16336467589b1088239f205ac347210a0c941ad83551d32108c05a8d991a960fc41b88249089a3a0c2098b111626110c87b8df31b6605dc826839512b223ac81482e91b6202cc2dd86890186000c44092490f76240439e90ee816b0d1c842832506b60d5474c84230eea113474180b51ab60fc41b884b38ffa0bf63198d7c816b113434d8775088621c45058249054a42245998b2d16622cbc2098df315da383c0bb8677070a02cc05f80b5017a38242dd8689246a030c001888124921d54383880509660b04494893b127e0dd41b991c3128e26e444682fd0be61eec07c86510de2237c2d989ce95db2cbc599844321ee43cc6f98e0f02ee2bb48148e090b76030c001871b0f7643ba576c91b123225044aa82c115da0e6a211ca0b1a42108c75acd4104223312211c8711d6a342c66c8ceb1d1e0dc422082a508453ad675088710eea149422182a521120932750c21118ed3a6672c8d3f121635fc6dc8e1510e2110c15283f106e2108a735c04d1b4e15ae961856a994b00cc0a649758cba3294003481784920cfc87345258422318a289c4e10c410ef62268fe2868f03a4601834707e20fec6088bbb06d711c4300434781d22f4c842834708e608443008bba868f03a45e98211177603a461e8c1117e6300c1b88c3b0eea1ff43198c34862f0fb428342d184223502126cd0b04223242125c4cd1b56201473540e99d4203a4168861f046503a675080e9102e11e468f810d08f60dac212834705a20c1413782331d323ad42668e1d1b560ef4125886303d2274a125d12521aa25d413d824d049645447d8811d0a3e144c292914b229a0c5c8a74ebb86e2237240bc2d108b2205a75cc24920f93ad610f8dca9d6306d413283e6902f03a416881f323be1a9444b881711290e1e1fc83869d5f4b0c7fb820287a710e41e983189d5347dc1ca4ea181d211d4168844b03e6477c35288952476205e3c587910f5307cc40b47a38f521e8a40bc68d102d23fe22588fe9d3f14bc2da856680ff398403f86de9d33087c71e4e97843e2d4a6b9cd731ab51ea60d087a89217242c6dc4e758f623f6a168c2d11d4904a68018f7502523eda725ce4b025604c47b94e4ba00e048c7e042d185a203a423a84490936104c94b497584fa0a2486a8fb1007e25d412d86ff10fd390e00f8019021501fe03f80230215365e1228025003606ec1f54bdd870210e2582c76d0e13204443f42d185a23a921c3c24921a90b7e212888085a303a4086844d08ea12748fe836681d303a41c382d101d20b7c10c914519890b7e07482df070f087c71f42fb84920e6a16fc0e91b020b4472c83450432331430f8def23ce02cc6d581671c3a1d5422c8fe313a2385a168c0e904263502074c21f05be0bec70e91e7099a36ac38480e91bf2033c5a78b531fa60e1c0bd80290ec21bec2ea868d00a61b7c1688269160a2f743198e4a97bb2d3c5a980f31ce92c163b9810906390b4607482df05f6387426691e705a207cc22b8dab0e12067c23e84388ffb11a44118b0f25360f22384c2df05f6479c06780e9169e2d4c7e98dab070e05ec0148e1d0ec2133437d868d036a102c02986c50dbe09ae13583e6889f110c17442df81d238f46b282fb08b20b7c8f380b30e1236ac0b3844f1bf20e1c30f871593a2372a227c2fb23ce02cc6d580e91c7a359422c82df1fa60e1c30f817b1b96110422784771c3a133437d8b4f16a60434405836d17b9113e6b287091c7a368c6cb82a5243224ec4a380f505f90e1e074823285f703a475242e98cee409216fc7550eae48d471440e9889a3ac416f8fe3070e40bc5059145205e3a7419c8775089a3f8c75082ed021a104c30080a3085a113c74f826107e203a417482db0e2a044417d894d14622c3c3198e428e2b3fec88c900885d3461488c913681d3104c300842d0146113c217844d1be640bc1768fe30eaa361c43f86590cae196c074871522721ec4174471584da1c5403a81f085d3218489a40e9877a0ba43fe804301d10e1e16f8bf505be104c086836701450b7e758844d021a0e1c582902f252e133470e85d523ce0eac16f849d1d2e11c419c8df310c6399c00c826d1326274a582cb05070e0fb494b84cd1c3a36ac8f383ab100a1d540b380b325463a641248ea8870f113443880a309360c9422d847108e63a5c94b8387099a38742ea91e70eaa4a8c0598eaf102a3a62758c44d10e204349508fe31c2a11a42098eb09d6738746d591e70eaa35be0b38d6e9d6311347f18e150146126c192847324ce36e470e85d523ce187c3aa8d7f016637b4757c2a51d5b11041b883d49d5311049194ea78c8a059273bc68b030639da752c21f04263462751d1cb079d3a861098d0a9d3f084c67e4e9d842633aa20dc2a508353a6e0d781749d3308646424e97843231da1c3c21919210e161c2838703f93a56144912e9d2711a45874e91a0be446482a4e8f99d609846854d799c8235e46294e4182de3902746c2491afd3a2684e849a9d0740646d3887e9bfb11c46fe4aed900a2bb2740c4711c2539fe3ba8e7d854a422273dc44d1be539e621d83989cef03841024e758f1e0c72739c173242139c6233846f1c2d2376152844111b939b629188e09cd7059c1cc4e69801e007c0cc4e679b563f4c0cc4389938e) (ReplayFast.packedGroup 6 0xea61d48cd29207240c14282791f493b5613c912e9da715e486c4e8d9d1a37b2768c2791f553b3e24d908308ea211a766cdb324593b2e2cb800297cf00645f34ec9889a21fa763c8c109993b1646488809ba70dc46e9418b86ee100c0c54ec39186361a690c8151a413b061a18488816b22ac05a4ebf9cf62f3a75ec44d118e1fd275ac3ef091139ee4618e7a912711ec4494e6b9cd63ace12480029d431d9c18bc8bf062d25de43882a512ee18626d7cdaf0b1935f66be84fb09ea4562582c45716090e36233838c9d3310dc003875508560b9a748c44124f9341603b8d049b2711a46c94e8f842e08745444e7f8c36373a73ec3b112020eba248c223092139c6297890a9c471a9c1ed47a984461ea2707c645269d380e00b800d01dd37467db827b224d373e03b84e69b67005c00680e69b5f192c273473f8aca1cfa6cfcfbd09da3efa6bed15d09de458a6bcd17709de45f26b9c97d091135be7dc8fb309da3ed2693c6c309cd3486229888496df10b421283b096c3007c00880ea966309dc1468faa95db08fc5764b2d8d1a2212587c4472521055e35381568de329a42cb8a62831b06348dd429985321bc2576c24305c52ae6338866f1c49292e338866f1b5d282e3aa800693fb19c43378c2883bf077c26389f30e020ed24d8c68d0e9d26b637b934092c719cc338866f1a51055e94b8157042e2e9a4a5c21d177d04d6338866f16dd04a60949003025604d47b84299935a252c14182991f51252e4d68fad04fe3f0a485c6890acd23ce3b18767099d1ff606b8028801f003c006810a8f53085c56247a38446085c689407b8446087403d475f8dfa131a39fc6fd0e7d00fe036803f01391cf639e87a30ebe09f414a89fc8f471cf414e828713f91d7e7ce828921891cf639e875f04f20a444fe475fa26a09ec7e1473da1de43341428fa08bbf1a9c2ef822d179208a45d846f18de24494894829d1f4d1bc63788fb9050e3ec2378c289050a45422d9c17d03121ee2259c2210446380a177c0db05dd124610e8a9287931a9c119821d04462ec21e3c6870a090e8e00c800d03350e3634c81af041d0d1e90c893d0c310c5e342838c816b0c1435280b50ebe1282126d0f3111243d205ac0c31ba2109444a4049809247f4352923b0f161e4405a824d068e0c5c6aa434788ea0e8a18bd1fd1b1a1a9491d877308ea22545258dc1257e11ac13083971296258440e8de9035e0c5c138424d80921a9491d878b0f2211d444a824d03e6112c8ef87a8849b01248fe8475068e23ec1e392bf0c0234840de87a307920ccc25985b30922093484945b3849a4252259c1bd0f460f246f981971af240f4126c26104990f267508cea878f01248fe8db90d4a48ec3c58791016a11ac23a8895103a1dcc1a38e1512160fc41b883c912c625341cb8d7f074711241d14397864e0e5a1a3ce1b009102d623a889501d229cc05a844b0f5102d60748c3b17e60ccc6018475112a207491d8773149630441f8837108ca09841e48963129a0be41528be50892055c24d84131775012607480b5089601246f78c0324b640c42379083220636346e082611bda0ccc6f7877501d2300c5908b231aaa108c4a68a31161e37a435084cd1c3a479c37d880b0ee21b343a5826f2256051c09c8ab884972d845184049816a112c074824b1cb230f492d8e51206236ec23592b9009236ec70b826106e20ccc6c08eaf04921104152875712523bac77391e726a244646a381470b19092e05a844b01d20d1c2d984b3009240bc608837107e211a45f9833304c2092c1e381a1228a2eea125c775049512ce2d98347016a112c378925b2062282c39e80a307da23cc19984b30ff923ce6a5833f11e51ff619987fc8e7b112c757903124b60c9447987750ffa12cc1f88d731ab6382412484410eae0b0449d894705f238748f38285050e050c7d193531f4112ce3ba873d06e21c1c25947fd9a421ff2479cd991a9636c43ab8dab1ade479a3fec7750e7a0dc4383826118c606841e3824b92be258c4a9894d05f2105c125473d9ae6356c704824908821d5c160893f12aa13346d5880521d91bc62d98347016a03a43788c108e0f11a419f844110e239fa378c0e917ca0cfc75945b3a57202d21a3c871016a112c0748c3b206211bc6dc92b91c2a0dc41a3804981b20d6c10191f9085e0b84173804922150d1e7468d7f08820c9c1528e2312510ba667e8211190902d61a380b51bda37bc67e90851b8239c417485b3219632122d9c0b5042233f2211c33f0eea349a1cbc2a505f10ba6192835b06aa35546c6877504c20a9417c894d146208445878c850c6637a205ac0b505d2432c75a42e9816a432c1cb8449210a16cc17480b5205e342c1b883f119d626c474783330ffa34e46f981971af2416c4799054872f42142d98d0b07e20d1c43882e9016a3364124833f089a3a0c1cb841321a90e5e2268cd908820924685837107e239c42118c5308e604140d08d9f12a20e541cb8d79100a373a2d9c0b5219616cc22482e9016a4214378902f1d421dd419982611be6065c6bc8e908de3421412645b3816a432c17480b5089a3a0c6f981971af21494124833f2095108e2118333067e352a174c0b51a7e08448658cc2816b42141a3832506b60d5474c8423016a35046c08dbb1c2e110c12482a507e20dc4130844d1d06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a7432b83d30d0a1e642c38663012605441a8845702a60f6c781827313e1054636b86d106221a7432b83d30d0a1e642c38093002a008c077815106aa0f6a342c6d70d9211648818771110a217444143d38da21b5c3cc83110cae1a740dc85870cc6009c36d8023148a11646d583dd0556191c239834f13e20f4c21c93370701191e45981b886231b4436b8799012612b4257858b1e320c440828f0923b219fc258ca450371024e36886d70f321b242be84b10c8e1ad435985b723b210ac4418da9205e024a323c4b10afa06e45228a3f0c8a26342ed44b18afa17142588f1907b512c636b86d10f3212c4215922689631b4436b879906aa11cc2be85c10b8a18042568027003a12c422691d90d0a191c4618e130932216479a4f0f895e12ac34580e50ad13bde3498ef19e1a32b2459c22311653a5e2258d759186420a2dfc4af095616fc5eec6890ad12da65b48a7d0b3e2dea1e3c68b078d291610b822114892da62ce8f128563127c1588a5f843a088c54b42b1893e009c45b84751aea297c36b86db004647f474781f3089647e424d835b081e0ac45ee4b538cda09d40f991d894bf127c51fc221043a28fa459c22114bd1fbe45591d9086210ac3f78894893f2da408588b316a61b5c36488ab093d3a061118b4091ff11d447f4b538d4e2d4a702c21715c92da645986a71bfe2d4e1ed8b3388ea1802459c64502161a9c3528b330bb6263444386a71dee0f6c45b88b296671a94256801d095e008c9378588964722ac70d4b13962629f42d28b68962716a42d18a628c1312b425586091b7a13b4581c4f51f9d23fe45b8d949167088410b8a5f082623fa085c8b30215182625684ab2316265c8cd410b8d4a042a12ec87b04b9042e70284ad003a12bc011810a8bb33cdc17685d882171e142c9860902152b7e1b090ca955719c479b8b408c13171c3044a778ece38724c6c1f30d164762304c4ad095e1a9477842758ce619c4567425d9be6399a101c8c7099a38743b48ebd0d1a116401183dd06c207b643280a2837307b45a9860915be06e453b820301d23cac8f341b9837207b45a9860915be104c46180a306c23c9a0dcce970406263400e86d103da2d4c3048adf0896080c84181b91e3e09d45898b331d2e2c8c55586c9002a0d841ae8a771606097404c808104c209247cc498d83da01245a9420383da230c5a941b983da2d4c46181ed16a6182456f844b1d022ccc74b8aab0da2009c00e849d037211cc4c6821903422c4c1308a772126080c1938b029d2f07b45a9860915be2e1640a88c309992d9e177849fa2063cc20f6c1ed164611fc1ed861f093d2ade39a87ca893f127c5554625899a1f8c44241ed8c4a479c6d58459070611fc3648027003a005425580231e1e081c5c28e9714ee440c06d8b0304ba2adc32281ed16ce12d41fc824921d13c3e8f384590dae1b240138aab1cce08c46f9923f14ee22fc8818f0e9e831da459c4f3d8ece2ce26bcc68d08b238743fa8d789e77115c3b4887e9227115c4894f3984920cec86a4f378ba23c2e3448f0a9af31da41ee481b903635e47e14f3583721882101c027002a11541014f33895e12ac34585d1078f036c2b4420381b20f1c0cc82029e4f03a470e8a770dae1b2492d91030ee13c863b88ec29a9f009c00a819b0c7a064a381c8b10091182630484130e052dde4638a1d8ed2361a304c8c30c12353c0244609a20a0c947908b131a9e2c8c221860906c20d7475e8a7716062ddc50e80b70cf249e2790c8c31e3e028c209821115553c7e1aa835701d229da6a7c8c30e06103c22386c91a9e3c7c051842d06b63c4640a87928e0707e40a746098e062aac0b38609164605bc79046099e4e1c0c0b386091e213cc63b88e1c9e5700540118ebd118e03ac3b48e1c9e5321844328fc29e4f28ac56f4bef8d162fba381ca2b0e060f6a792c9a70aa13c8e40a8d9f88a60eca40dcd9f09ea13ec8b94609895612c440d86850c113c866d58ade9e3f084c53b47038e06059c013801d002a191420988cd01460d8404e844d1fc627ea381c70314ee3c7646180e88e0728ac56f8167002a18f44618b850e0605dc5914f1b895e12ac3b780dd23d11c0e223840d1a9e028c216835b0e053c660f9868d23b13c5e8ca854b20212b365668b65017e2bd278acb650b3a2da2789c5a914d13c465c2817115553c3e06d877091ff291447f8a829e1b48bc3564f0b895e12ac8804a8995122a5c1088ac89513086c10a8a8895b332b45414ac395d62b644b78ac29e13007400a929300693c1e1098ae49e0711cc9384efd86c2436a77dc36101453bde10a821f148936be5a084b5168d053e747814e974b04dc6d74b599dee2d644508ba49def228c77b4ef98d4619aa669c6a519a53bde44e8b5e9c8b19f4722416d8d3a05b277ac69d0cd5265e27d89969a93111c6a44ef3934e1532778c7850b113bb635786b323b13b9e10e821718a91b3636186cd0ee1160e03585829afb112c9254d6f9afa35ba0c5c81b03153b962cb87a29dc70ccc8114ec58cfe3b12770c14901411d1694b81570e8a2eea2efc3c904662eec10d8c1c845b08b42ef8bbb183a089c5e94edf82724a9276ec4b31d4a307410a8bd2943301ec50c8edb8436084468c4ec5889a3b126a4c8cd081e352276cc44906ba127276bc4530cfe471a669c4752485) (ReplayFast.packedGroup 6 0x39474744ad81e601fc12d81510372024c256823b042e0394702858715d618642c68a330b2a36ba11dc01d005e05440dc9103047503960179103003901fe00e802f02a206e433686730ce2141478d8ace803b05440dc8a45003a00bc25784ab0d1603943b7856e803b16e412d8a7d005e05440dc80930dae1b4436484ad095e1b6c5b48a690ce228fc00e859f00fe29442c986a5150622743ba8ef68b1700bc1a788c30b1516e60a88a6e8803100490d45a58d26186200ec02f01261b4400e8473069e0aac52f8758803b009c00e8015004624122cfc473069e281a2c8c35d2195096e017835d119a1b2400a80a3081e096c3b489b28b1700bc2248dfd01261b4423982ab0eb1161e572889d0b0d080e458923a805f080c0178151029d161e1588aea8963230c18342038dae1b24101868d1e42054401781b924b628fa149c8e504f60a548a1428b853a0a4c7d24135944604d4145828f04ee44d209ac13504f227fa187ce89014500be258830f005e005401191e70d1a03ac2b18ec289630c3c0a884b089ab11b44bb43118d261a445ca430f918600bc8d0814702921b24013801d089a479c7f184130c0210b44fd8f111a9d042e19f89d2805f042c322802e85732bac55e877515850966300841311864282017c151037228fc01781510372496c747410b82ca00bc08586d10d920ae43a182590c110ae6017801d057216fc470830e857300bc04986d1095a007425784ab174a17fa12cc15103722c4c2d1925b1c0904b62398357092d042e75e802f82a206e404984ad057200bc94f812d021609643ed844d10c2220212cc15103720ae4017812d0b3e024c4668586825b0c4478a410b82a206e415c802f0b3e0d842c5402f8572024c36886c9095a007400a84ab09aa00bc085919d23221d0c4668587013a16442778fda821700bc36b86c90ee21bbc3ed886d014500be15c86d70d92009c00e8015004604b43b8858b06c20d5c101802f01d6027448280030c122b34085412d89aa0ae404984ad095646748d49191234613b42c882590b1604b48b342598d92009c00e801500460d5448282590e9116465b28af5002a008c07592b314c513563aa8093095a4a7c76142b98d9200542dc82b904b2000a15cc5a50dae1b242c887710b72024c00a80231186387426a80ef057246a48d1900f0f4a2dec58380bf15c90ae646186d70d9216443b88e1d0b72135425584ad0b4a14a40a881b905721ec470242b98126469415c879f160d0ae600a8023057a0ae48069165028603aa26ac0150956008c70e91ad01de3c5c26a90108d631d5c31545a590ce164436b86c90ee2218476445918b220d842d245b9895a12ac049858d253e1ac44ad92df0a5216e43a086848d6305440dc86451d1d16e625680930b1a05440dc86d70da21b2436d8b6900fe0d5c2d2c7410b17024c46387f289ab0af457d4151812612b425781510d621ad42c44151812612b425784d502a1161e1b087f089ab1acc26a455789e213f47e64151812605b4762844d0d5e4764218925881b3000c5988dd0812703640dc80930d0207cc8ec80d90d3a06e2049c09301b206e40a888d10aad054606c8151037109d633f92cc84bb431486a82811f3904d6892827d22a1042e7fe827d201903662d280930216036409a88a11166226c013898d08b2097209ac13501b23a3a09ac0d90b72024c101813515561bc408586930b161ab209ac6f1021616e43b98134846b21ec73341358d26118c4468a33135208d454f86710d59036608585b901b22284709827523e604d206cc7ef01261e2437885b9095a009c00e80150046161c07983151556384c44d8adf18be191431e8b5f168e2c7422c8e1d23ce1f4c48280d8963b2c742558ac91a9e05dc8374adf91362b7a555c27504062aaa2c3c7ef0de216e4049858716a640dc70988c715552d4e25590351136191431e8adf16bd161e2dc858716a6384c44d8da901262b7c7114e138de2042c34987731de136be4d486ac9b53161c78c40d98d92005425580d9040e0964001822316be456c13b913a96bf36bc59e4a5f880e27c2378c0930de2297c459c2031d1d1bc637885971d4d1bc62dc80931d02085c1018ace8b4b024c52282031165167e378859f0b4a2d922c8c4ad003a005425587410b2214a2586c40d1df5042e049810b04462d7c1018ad9842e2baa2c5c0930ee6275c8e1858a952f439c88e828321a526ce22490511db126365648229152d1fbe04987d90fa2171c70e8a448c0b0cf41248fec8b73024c2dc8f0b0125162e446846308da1e245864569916247aa1e3c4af09560f1a2b3c4cd0c0a36aa0a8c6431511024e04981510d3e19fc3f7415183720ac4049c093131a12b425785671366162c34e81b91c0a024c25784ad0ace26cc2c5869d037226340a884ab062a15a406d822114f926ce0a880930da21b5c3cc8587020a3c642df45678da21b5c3cc8093131a05447878567020a3c1c53e4567895a12bc25583150ede159a4c6c151012626344d98a6f844206e24d9c1510da21b5c3cc8093095a12bc25589b3020a0c542c585690d3a036c0dc8e8f17ea388a4d9c77301260544541869b131a06e444e8ad9146626a451f86450c7a2c4c9208a6e931b1a7433e8e450eaa001c8ec43d3812e054a188c5a30b2e2dea139c9b30cc9054636b86d10622)) (q (ReplayFast.packedGroup 6 0x412414190528dd7090411f8a9687333ec413d9124852b02143198645052a085c37586d30d961b7422688c31d92432c767933310dd0a5607381e5010a0904402884b07ce0a543198677088605dc10b8b8d165e17741b885ef137a23b41f883988ea308a454740e7810a039c3a8878f154e085c542478f88261e263d486eb15b505d644f81748ea31d445538adb0dd618cc00d81f1004a1e223a8c2170ea11e261b581c28ea32a143a881f10f52215431982410036009412281c308e20f8a14ac2171641039e073823f052a1e247bd827d04f23e1c4368f7e8f1307643c44295848208fc8248f7d052a0a4482c886d20ad1e2613d8289209a21b482946df8cfa1b7a3acc1d51ef11c064118700810b0214391c8c1209d039e0b88173157d021631b863f004a190c7338085153229841128aca810b190c01286371cce18fc009801b01361d64369862d09ce1b2c9a08199010a039c5298225157d039e043817307f63e0c7c08f7f09da21b47c340859182190c01286371cce039c31f80130036026c3ac86d30c5a139c36593410332090411f8a8f14762a1404281771f063e047bd8f7d1ede13b413c87231e52447a277c78909de41cc27c906c89df13bc279906e8f133e0c7c084eb1f091d6631b8643118219fc8648aa1043229aa073c0130042039c1768c828ea70fc41fc8b268ea3090411f873c8e93091412181f308b210e239dc1f308e2112c8ef4723950a02dc545470186e2397a330c75b0e02225c32b8661110610a43a94701884a10bc441865b0ea51bce3798f952152075c82246f38de63e140e890648de7072c0e48fc082331a8426d81188de3153c32885ec85c316ec486420185c2385410082231bf50b863218c9305c2304c10082311bf50e6e194926485c323045d942cd8cea12d42aa4201918608046498219043a0b8460942018826028c2ea91e7059a112c24d842d0fae080462f42cd88960c3c92d8d5d093611cc05182cd1b863abc12490f71c3a479c366814304de240a166c39b1c2a3b5c44d84cd0d1a112c1cd8e152376067c0b38feb0166201470e875503e6370c378849b093a10e416683ed064a0a8c6ae8441058a092491846f1913613340f68473113638741cd8e151fd60adc245889b0baa0d9c44d839b1c2a17547f584cd1c3a496c0a186cd10c209bc39e439b913613344028e1d0eaa1a342258dab23ce059c0598221182640c48818d9b1aba0eb462f8dc3088209248d7893f12aa0e6c1f680a3028e1aac001419d833a225236fc69d0b6e1ada170cbb31c2906e642188410a49053e41b880b0db61b7a083c2ab029e0d4418c91dd03720b82058c2ab019e041c05846e3896a153236fc6a311211b6e3c8878b0a491b5e0748a72812b1f541ef408f812a023c01446d19102195c32e889523be0aea054c4f10b5649d44f240158152010c00a46c988a6205439d46c588ae014c58288830ec214920cec72311061d2c0ce43cd90720f3235ec74b0e4a149202dc44d00b51a1e0d981b501991a1635285330f16163a323c0470e7e133c3808884802b00543a8418d802a06322d9c0150b6502d600a80b481870054061463b802a2c2a304c0150f1d17fe00a86f28bb3005435e42eb802a0baa2dfc0150f7105e600a81788577005415d45b9802a18ea2cfc0150d89164e00a908a8b17005440c4587802a203a0c7c015031d07fe00a81fe81970054065419d802a0672292c0150dbd00a600a802889830b6c76f42f18d460bc2257c359063912b609f87e08627180c0f08312895701b431e8e0f0d8649aa24fc04109910f6e013852519b105160a2894e878f1e243f841dd807a01a40ee809a863f25d421c4311812624b410a8cd88563092416140cd802a03343fe40d3802a034c813425ba07e3dfc0e38f8e8373005437f84c08073005401c803482db004496940c78f46031c69640e599b21d5c69f4093842e088c6674027842e08746204023880623f200ec43b223500560b681b90446009c3228023003a2cf400a825b004e190c319863d03722d2c5a383110bba19bc04980e516822d7c2cb924113b226dc11dd1d11b55024e00e80270c860f6a011c027093e008a00ac027002a008e32181b8802b007418f8b3d04762b2412d8027002a12ac01182b101262d6431e8b4116be165c1e3884f15e603bc05f900a878f007418f8b3d04760ac40498b410b2e009c31e8b4716be2d6412d85c716390c7e32280268477007412d823b168e226c274816d03720ac45ac866f1e662ce434684591b56479c4408b4116be1d540b380b3100a165c2a885f5057326e44d2425b803a05b4323423b8c7a009a0b6c643004d024e44d801d0bb22d62013c093004e06e411d81f31dda05b211dc01d1511009e0138a3e829f0aac1a8831e80ff1d5459c402f9e1a1862013c07f029e009c8f38e670d1a440c06d802e829f01fc2b3807f0d0e22fc8f380db0d0901fe0a78637003a009c00a8a890d02277c06d807e82a31a7c44840e58b760f1a03fc0270a0a399c017c6d70d92348443d8770803b05440dc82b10b1605440dc8695005e00741ad858700fe226c865407f895a161c15c81510372039412d8e05047601fc4eb91c30c322b6215cc1510372039412d8e05005e112400e835b0dc6024c25785950b4605944b48217057101fe0a881b900fe1ab22c3c1510372) (ReplayFast.packedGroup 6 0x3f7218fc5bb0f120c7c3c347a98b76036c478477d89222d3a317c689249104663d480c5023223041cc862f028622ea317c119048208fc433886b0e790c7e34e86d300364b043178842857b217c18f41198732046413cc35b22061cea0b0c903227243dc13d8fca82331ea41cc86d30d9609e40a4813d02861df408c81610dbe031445d41618db21b2c3b882bc82331b2c009823f1dfe00cc4cb911d0f6614bc08c816126822f723d9c23f00061b64365877122421f8c3d98b78932f1b4c365877d8a4e1d0a13cc241047e0a4c13c899721a60a143be90f6932f09e411f8241052609ec148877d227109e611f824105263ebc7d282791f961df643184cd0efa1ea61cc88bf132e26340a187a91c3926368f38996857b263413e91a720260af48d8498d848226324cbc997117e0e641b089b38dbe1e224cbc02107320d7c00980ef11c926368a391411ffe0af615e854915f123961b08c0b1177479c3c447e380063fe42a491208f53090411f87e30fbe0a4e14988e521a60a2488e46d78c2a19aa1ccc08511761b5c08780210f52290410b8c0b14e50976120823f04ba122c1cc4977918611340614975a2321cac4484969918242024a7cb611ccd12f6020851d03de12f218cc6c309950bfe4098944837f11645964107802200340df40cb88ee0d44810847705560c641328457020e032c0fa82fe820f115c23b82ab1d32487c083492d88223c8a31dc4770c75122e192848a923b13dc4cb490587e6374a2d2c89d0b491986456866091a7112467a440188e210020c5c4530315192e1008d0c879b22d41e6438988820e221c2c4450709106e220841a8c772d8c31d418d88a20632262c2211d490f7e2dd816107be07dc0fa84e3019a00a4262925c840714bc2dd864a833b113423a88b1033a080a468c8ad0fe922ce23a88b7257d0f8e122824107c50f861be81b307c1210619288410487213422b88b30485213622b88d08487090c12286dd1cc92106192842315e22104321822315fd21062118af104362a2a375c3711d351b7621280c50dba241404285bd0da61b2c0cd828f1be61d0c48280c50dae0904122823f012e275437580e7102a10441d840e78026009407346eb96860d245c3428f84821bac147912f04fa45aa147c277051e450a36ec4250dae1b6436586dd0efa1a3488182ef0ee2217c4424787810a16f23bec0c50e7702143c446dd818a1b5c120823f026a216c042831f0f11122e120823f04ba09dc1468fa8863f1a348818786818b230c2268243048a0c7c36e86d720f211d42268905033603145738217209e2e72062c6d90da611d43cc8241047e021406287750666448c8a4917104f2122c8c446dd889a241457086d70db21b4c36586dd042e1df20cdc89b0e7624740cd8b55089a241410b8ae083372474353889b108221340cd84590f11066e44d891d0d4e066c426c6d90d96090c122844d0a0e11d43688439109a234a420c91d113a226c420844d120a085c573491d8e76226c36b86d90da60904122891d010a2d3c226907921062c44597833312ea09848ef8475173a1e643ba912b06b6122c57f86c90e0e2c8248ec89b0dae1b6436986cb0dba1df6827877c8e77226c39d847f123a1d243c4491d88fe10940cdc9050f11039e0cd80e6920b1b5c36c86cb16cd1cee44d904f0daf043c36b8a41010a085c53946d7821e29e448286d7010a29ca36bc10f123a24b4087874908e6293423a8a7f113a169451687750d3621c439d8a5708b61a3430f8a5306e2237452391bf14ca167436b492d821e0c948d0891d843a28ea482c0851175043e0878085021a22ea476c3ef06e239e2468c76915d9123e20283b086370904121831a821f02140868021091e043c3d4c8c71d7a11343468a1d07b9123e04288d10e92088424746d78f5228a2247c10d08e6398436c86d308ea1e6436586dd16221b5c3be8b9d01ea123c19c877520652346042810f8442043a420c8d110822d52468c8a3113a2d6a312c4590d1a18923a9c75316320fd458b47d18fa21f9418e40859dae021245dc8bb0446088452d48bb969e087c539424b849632b218dc47b06350f8e6cb840b07c522ce5058aec912f4d048ff48438c82139a3c3c6d90d96133422c88bf110a0bbc3b8431b8f0e0c6a420c8a1174120de45784cc90331a3410244238f72108c2128245047e103c45d480f848208fc8738ed522ad108e3dc847308e211d42118b2516122cd458a8751848208fc19382610492430a211c7b9084646842398a8d043a02145884423884621c43a847db84920c9c87347518f7211c422d80850ea2468440c8ebb106d1d460428b21118608748658a8e884700942118085234239ec5908e670ea1108e34d88710fb61ee4238845b004a02148d08423103220dc4078aa7155a39ec10b82351509203e1b883f3101d20de57f821d1515203e152880e90332cbc10e8a90901f11043fec96d12a24852211c949145a186444e8aff08462cba3f7c37109a91f6e04288050f7211cc238847508b610944618e7b1102133434487db15fe2e745978b1116422b6c5c08b7310e20dc415284410fc3247481447db900a230c26682172196087454247d58d3613523dcc243048a113421c865d000e1ea63aa8ec28f3f004c00d809f0bae02623c8cfa50502434a3a8c751157d1e3e120823f2096))) (q (q (ReplayFast.packedGroup 6 0x17ac4028ec6884718dc211867509ff190c10d8aa2884717ec34d889f10e218fc25184a9094a129c4e58423133a26845168cad0c9215343ce84ff02c9192631f86098b3205922fdc5fb0c12230429a8ec71c3a20143aa86491716128c25484a70cea153415c85ea8c931a7c70e84cd0df61a040f98535060a202c312c14f04ba19ac2f2815f1b55182631f85950b3237645b545ff8c862aca2fdc2150436190c54345f5900a17aa2f8c4231382183a2ecc9c1136e17b22dfc8c10d6d16f654a8b4523e62b1a2dccb89030e2b8a2d9c0970299167e45e821b094612a40fc8837100a17ac33a82190b272cfc52e8dff158d162e25484a50346183a2c3c8051d8914962f886490be912ee2298815104912468c18fe1050a450a246c3771b3d0d4e155835319cd122e3b488ad1c39108e25384a912e10f8e2db890887bf1f245018cac822b22bc33f886510b222042128114872730241108df8863701cc4f5431782f6034a175cee502c90af633f82bb85361ae4263429b8abe1d7a14bc43d1d810a5622c89b0851f1d5444d8e1c851b1da43f84283881e39ec0cb4107820e17ea140c42d23c109fe8818dff0d9a38720a8c8b502a109e647c81be84ef1a742db913c826f04dc4c5425d8df61d340124013802625da0cec0130339091600983de802b004c00a408f8026023a121c0130d0d090600986bc847f004c36d41b9802606e2117c0130d89053e009814e81a7004c06940cd802603320c6c013031907a600985b2816b004c05a40c38026030a0cdc0130c11065600985fe8327004c2ec418f80260baa08cc0130b7d043e00982ba81df004c2dc40e78026167a06cc0130975031600985928133004c2c540858026161a014c013031d009600985248043004c014401b982e08545e6401380260094073401380420314012886902320904009801b047e0264420808481330084062802510d204641208013003608fc06c808593a6026415e80c5010a1cea06cc0c5010a097419f8b54818b0464120823f026a219c010402580420464120823f004a219c09a40578e824d02012c411010a0084012884104ba0cfc45f8b54804b008443480251632008442f80570232090411f89d30dba078c062839310a6102c861907d21ca0f1459340c58232090411f90e3225a09f48b44085804212343dc405780420464120823f03d2015a012c0210232090411f802500af21a44e9402583d236ac23f873a80430094010825d0db10086010819a804b009401081950485009601080c50042043c52d819b0042046436986cb048208fc1478743012e09dc4ea402181b2046442684230026006c1228021004a015c04f831f0c7a2d0c0f78dab052a2b1202bc025021e046442684230042296c57880d9012e1d0402b8a93163209243c7817302de2d0c17f8ac4804b043c08c884d0846008452d80d900260094042809700ae064c17f8198810b036400d935a8043036408c8241003608fc11781350e824d6c08c8241047e08bc09a8741109a0914364808504ba203c077827900420fe459088a1164909e600d801301b2027436586891d421d9c2e8889681df006c00980d90232090411f822f026a1d0404e884d048a1b2412e842304f21d4c01087670ba21892010c11920b608fc86a8013004236ac1f180ef03f64002117c119109a021406c822f03d236ac08c84230f1108be08c825d01b2004c00d809f00ae1d04117828e84bb0cec420422f8036004c04f87410f3e0214117825d154d08be355822e84bb021408c884d0846097417f85bc84bb2c84009802503322e040b986dc80af004c0128245047e21ec02b422f8232090411f9165000609f489340d981b2039e08c884d0846021424840d982322134211808501ce2bc457f80d9045e2ad2073c241023208fc13f89d5109a108c087824501ce296c53988a114fe0c6c13c831f149a295c3a88a5281cf08fc120811904fe274c4268423048a0c7c06c825d0fba0c5c073425d82320364140815481b308fc120811904fe274c4ea884d0846133470e88630fba097406c86ab090a2d3a140c013047e090408c827f13a61d0436586ef2682213401080ef0d121d9c2e891fe84ff210419d8119109a108c122823f063e2c64124828d04fe0a04141848b10da3e82146c241047e3e6414b829b091621b4866427784821d2413b828d1f5d1d26120823f0f211bbe08c884d0026008475082ff01dd1b7608c8241047e412c82a827d20b91b6608c828f10da203a332c46d246d065608c86dd0e91015e2299091032a015a121c1190486108c3c346358cf6432213cc47904f118be3f487df1c39039e0738b4315a208bc5c044918efa124410d8aa68997114417743e3957e092455a4399854a283a18fc4110d9109e6422883907c5046636c801304f2046447986cb0ece132c31a839906c20bfc3c44279873209e43d486d906c20b7409c831e84f31b6408c86cb00260c5c267411987321b642e382791ce2046444d82790db20e6470e835f00260084077898c8c4b1e1440492c90fda1094424887e84f304641cc82790b8e066a13cc39904f20e6431786250db20d8433246d983360462332c39901b6046444d89b28c4b0e640a186d90d9609040098025047e00843b886ef01de1cf46d589dd0c4918be31783990db21b2c472877084e7199413991a709f6) (ReplayFast.packedGroup 6 0xbc4252c223171d123629b84070106128c25484a7173e2e2c5d183cd8bd6167477989ba85e31bec0a742278a6e020c25184a9094e2ce417f8945018a22fc3aa8407100a0f342f589bb134e15341788b8f044e2e7a1e6cb7f044e2e2a178c59705e20c145c942f1844e18c45b542278efe0bc208ac08315ba04541118ac6822b020c56e822702290916082824486d71dcc0828202822b1294563808315ba045434988710952129c1b58473157608744b98a87146608842d28a431dfa2b8a1b5c08315ba08743008a86822b01cc56b8ae9094a22cc563407380e6123456383cd022a140457484ff035e0dac560450180e6123456384750c020452246c08300e612321e6c073079a2b1c252c083091b088c56e43cd80e6020c56e82278cde39ec569419d8d4a0672039c1150106089c039848d14ea0f348f98406879b020c5ba85010d1a020c25184a70742485c4ad8b8302ce153c05989bb079a269c2d0855517321d54252454f8106128c2548167030e17b45c1448d822a089c039822114ce12346d58167030e29b48f283cc891b1164346859d14f6088c52e921716ee474c4ad88c7185a059c5248a55016638747f18a4f0eaa430452c4073822a47cc03941b5836606d40694407810614945c1867516e901ce08a8227091a101c29284a30952479c6d5816902ce0c5c2f68073136912362468227022a101c29281c50946129c2e691e71b5605a4059831700e626842a785550b3a1d542dc84a5918e3872039c6990952129425389bf139601cc307448d844e0454203848d0a4b19bc3388b6c891b04541138407038a12344da84a3095236ac0b385ed044616f2246c6990952129425389bf1396183c8f38dab062e05a4039c4a3094a01ca203c6990106128c25484a5094e2e0c5ba91e71b5605a433a831702ce17b44da89bf1396183c039cf3f041a01cc75542279bfe04540418407113629dc1138691091a14941108a5c8a4b226c53b84590186228c45083051745123644d8a771c3a128c1d08dab23ce30940b38565091a162c5c4889d11fe2e2a246c6ab1e85101e08a848d1d7a0e842928691080e21c46d581670b0e162e25184a9094e19bc34f44079d7a0e846d581670a4a1a4425184a9094a161c33785ed136a26fc3078221035e2a0452c84070a0d161e1108a6c8a4b020c78e8a74891b020c2468a750a03087c5a8448d822a07141118a5d0b7a19bc2468b5d0a023cf45ab45018d2216a4356850113ad1236337869108b2128c25488d116ae16a435689d9115626dc2fa84cc822b020c08a8aa9150e1234337867115462a7473d8a951bfe161a246c5251566020c554868d0d4a0674246452581062aa434888710a4a230c2464587846e28f2292c459094612a425384cd1be6201455186550bd512361118a94822b087408a80831706020c10d8e7b16a10ae615c855482d3116434686471032012c0b484cf0dfa06fa15ec86510d6220213ac405091909c68f2854e83f30984138411584361a642c589c1136e04540fc422781d229d20fcc083094608745cf8add16a236ac4588167099a201429241158346020c27f821d043219d456e8a751bfe2dd2041c2bd04ea089c08a80830bfe07e457486811fd6485c05981670d7a0f3625184a9094e17ea15ec275010618b415e88bd17250af613a869903f20af41e681a315650f36041827503f21a6415e81af1b5a2cda15ec5ff0cee020c25184a9094a183c4e089b70b0e17aa13ac2bd04ea020c76288050bfe128c25485eb0a0226d215ec2270bfe19b433a86df2192299c10c8643153909d643882270bfe18b413a8ad70d360f3433a82bc879b18b40418feb0166089c08a84a30952129c4e689a70a9e0af636f8b7084eb18b42ff867710e2089c08a8083094612a4253867f1ae23b1476b8755100a2c7c0bb85f3136a26ec4e589a70d1e153435b85b716e1089e4678082822b020c467811483f322f404141158b2a09d2041c2270106190c54a4083844e18b45a481f9158e17fc33b8171094618fc59d84a90bda26d42808b5d1376267c0e285e71bb222bc2ca808314ba0f3476b81150b9e2ca458d8197057a0fcc83045018952129c4388697139507e62ff82270c7e2cec2f384a3095207e4341859f138227144db899f0bda19d42c985010105167e31682271692167c5ae86970b151a0e34085ff044e059c0b986831635167e2ff862d044e2d2434c858b138226dc2cf46bd8dbe2df22ffc5ff044e1af45a28535158d1af632185ff0d7a1b2431b8ad28d93233c362c68125991af62e286bd043218dc55146bd8c6e29b22ffc6430c6e084455144ff90e21a5c27f45fb8cea17c62a782b90bd91406113863f1676166c2d38b3f0a022d5a2e6cb6d07422a7227fc4a9094a17c2211cdd9115e3092113c64309fe173421182270d79173627f8423042a2a1a077c7f1101603ba211c423043637fc54e45018a5e173433e8767118a0b74485887d008e473227fc21f0c86086c51e442389fe108c10d85fe8847108c33f8a088847140421186430bf5140632484230c86086c55740838946129404185008c9322e495345fb8c922b8a27fc6370c8613fc2fd82150d7b086c54345fb8cea21c425484a70bf626d434d89ca8bf719d425184a90bf51ae626484c7001a349a34fc6550bd91a1e8f38b61046919261138aae8bf7)) (q (ReplayFast.packedGroup 6 0xd742248e5c8ccf0a2c7f044918e961c6c3e6879885131d5416a427b85123f0413d913285130a44768416b892205ac7e5828922710ece33383b28d7b1b1c36787428d3f07d4497439f8d7e351c88c826d0e560e7a310c76524910ece400843882432144310402386ee20fc23b8405004604841d98bd901e11a66339866f1a2908ee0fa8ad484171a241bf418388ae204411d406380c62f3c5db816f17fd033e22a8021019e060c105460182fe18ea0b5c16b092106de6de891d1606462a06fc46308da364a011c1b70045033e06780de86fb0df4732450d80da14322b1c40d182a205425891a105ae2dba15bc6a7056e18cc3a2434b843a2ef215bc2b705b71154461868d0baa434215bc63307910a56346827905b6256c8e9834b1b0e0adc2268fe31fa6468420986010baa11cc2b18ebd018a1f943e987df052a2f2c136899b0d23027439e456385b609e41a591a10baa104c226830e8697230c13c42db8d1a09e416d8ebd16ee11ea16dc279170a39ec733868d1d86256c16d8b610ac6230c2828221259a03a216dc279089a230c841868d12b63b0c5c282b71b5639ec0d484cd0a0a40bc16d80a310c6264c1a5826d13a51a3e26680c510c61e0c3f941a9803200340cc40538d1a014a0aec01f02ba06a2343c9ab056e06fa13cc505043e09e428282190c863272341c8c51af1198646086de8cab115c6f945e78bce06fa1a9c8bf08ae1da41a98f3a821f1e1440492c9060a1984212882f021e026438445fb960a043a280c16711d911ee17f86868703202c0c942798a0a09e410f8e3681bf037c0104279844214120cac5fb1c72227471d41798e62216c13c40c38d4a1402029c05308f611640f98aef1156030c2668e1d10162044366819502f248940cf838116c22062061c459115613343b580c3101619520a7c4591cc6053a029c8ab160a08bc0298655832a20d444946478d1a129e45584a68c4b11645778e630331183e20288fc8bff1db43b080248bf7228c4508e5686970cc41a58db68beb23346ca45e7900a17ca2e6c89b0b7b1dd433245b98896167e209812c8b17162c2cf416b853a1be2039c07302d516a603988e28b3f01cc4e7459380e61b022c5c07311bd161e03988d8897f12fc0dd40e381c60462179c2f30eca482a2b2c475116e2a6a2aac43d05f514162828c1b0446159461a45058a0a15542b28c35042e44545e845558aaa2f8a2b4c75513a1155622685550a0a0c9446184130c02420c283845b08e6303c61c8bf10aca21c41528c35042e2f4430f91e71c3a300405987551d59159632185558a0a2ee410d8211043a306c5e88c351fd640b422580b302ce23242ea8be31ae21d544648505064a3b5c8418c0113a2303a282c5550c8614122aac5551836086c5dc4481896a45ec24091608aab141446480a310ca3b122a7cdab002a479a2a6c4750ad1141661a85050446306a282cc3511861412292c68d16ed1416865821d1771063e352818e8a0322ac582818f912a20bc0c744ff919e1b7a254c74113d5129e182822e894b092487344a3848e1e32246c8cf2105020e39c809880e701cc10b8082880f120c1838453102a196432b87630eb61b44087842d100622443bf809885bf20ec4188024859316ec99a408381060b7c1648b50879b02cc16e42df80e6020c16f821115510b7e039808305be084c53a8efd05e3230c02442df8106104c0398447042629d430091a1102a12c4216835b144d0b2610a8072857322b416f880884771db44424227a3b623b20c3c45904760b24113881881c30344070802081a7034c8f3414f8d4a1a340f988ab099a3874182880b1022189208ac411076901fe023929880e701cc0a7807f022a061c34988711b56059c10e858b1cf62a8a0c3c07f0446061a11dc04b12021d940df418780e601fc10e8a9480e70454039823b030e226c0a7807f113a18cc5a48b910d1a11646d591e70c3e361c8658fe31e82059c0598b1f0eaa0c9459589d115f9061e11d814f00fe1a4c438811500e6061c6d591f302ce162c5bf41879b56061c0b3869310e212a4253846f0442162c5368b4524b6479c292831712e228b44ec888d0d5a1dcc138c595195108ee111807f829e045404182b9155209c45a8807f043e29d203fc083094612a42538dab23ce47cc11d8dff02ce02cc5c18b9916ea101c2f689bb134e01fc2aa4271810604540a782b9155221c41d0869b05e229d492d8a2b04e10bc604182b915521a6c1d088711b56059c1388ebd1e390ae604182b904362d4215ccdab02ce21c4041869b043229d492d8e7b04e3020c25184a9094e2e0c203869e8477020c5c1868d094612a42538505160236ac8f38dff02ce02cc5ba84070bda1d5c15c42379c3a21740df42278e7e06fa0cec68d0339053e08a8073044e053c4558271046e2df20a7c2270106053c5cf8b7d046e2d7492d8221150108de0418b9f046e37fc540414f8106053c17884a4829f089c2668e1d0df6053c041823b171d0bc626682f11c3908ee5a48b7124b60884538422788b2020c25184a9094e14dc113823b04e238742668df30eaa2014203848d05e22e3c5bf83cd172109c646188ab16b908ee113808309fe22ac5cf8ba31726167411d8627171508ee33884a3094e09c425184a9134a26e411d44ff844e11640418e1d099a37cc3aa8805091a) (q (ReplayFast.packedGroup 6 0xca403a88bf013209f47968293143211f422c8e1d1b5608d43ad815c8527318c38e8a19190a116475784a484fb01d41498a188133026450c407580ea0b3403a827d06b6230c883804884fb01d413e82cd9e3a2eea13ec0752452318c6618c77065a0a94659875700ea09f46298445017e486449d91c3128e11ac1668cc510e21dd434d8ce307aa0be4447889b04be20741e180490802324213ecc6318ee01d41668cc50d3601d413e889b170a012213ed1e7016611b46618775065a0a9465987570c3228b451889c7129a23a416182f904fa1f0a166c5650e0501d634f80750467440c50c4075998618943db8cc5193e32cc631875704662eec0828a1908c6227c22c91e71fa61a346d580b302ce180464887c9059a063444c829712f6470c65683cf0ee632f418e865f0d42138c03a812118bd0b368f380b30d1a327c3ab8463113e32141f78371052e3a6c4be8cbd13461a843138cb91cce08ec318852b059a0c823e4cc910166327c231889f0686051c44c89d1052e32144bd818d238632b41e78773195232f2300c69b03e6118c44f87d10f9224ec4e391c312fa32b400e87730c0232123e8c463113e1f2449d89c7238625f48da8297003a20741f68c85000a1d023e4c34317d2376c151874119091ede41486248d3f08cc5dd462598ee327c631843d198632cc3ab8a190c4a331444f87b68c4b318c64f8cc319661d5c63b843d15de11648f38fd31b5622ac70e84cd190a02cc31281670b5a201490c869f127e11e44aa88ed19211ede34d91e5068d1d3e6e28c5e893b12748168feb03e61a745d9866b023e2d843db8c8d0bc912760f984732062127424d8bcb0e9e2a9419146cf91821b3a1bec2ab08ee0df23e3cc49193605dc63e47b98f7233dc0b98d288f7305bc0b88ddc8edb0f3c0d2876c8f67303405b8d588f3f0c1c40a8453109e103c1a68c148f3b2f5c44e8bd48f33112c81847919a7a227469d478f888e420a3c6c32714291e2629588da8f0b47bc8eb472987f6413238ec453102a0c1c258c40506ee289a15cc34d0961026622c868d115a1e1415c85c711064b243fc80990e3a1ca43f9858d027304e48f34335866a23da3c3d2c300050ab61568740831b479c064818c8e4f1c9c4c8478190a237ca3bfd2ab07ca066213ac81504e91df6292847a8edb208c8c34753889a35d2260c7d10fb23872149c5c7117e031443d8b3923ce3f4c34387390f0213040a18a0d05251d462e388bf018a1ce43a1c7810fe514ce22588cd0e86028a046c1030119078e0f18533043a088c64c474d887a10ec6a846bf8b4638622a8c8c318bd144e3a48c1e897312e4451889d194512e666388a11941078e10e81e30446144c25c889b0aa2328444e92cb1945154644d81e3205e41e436781568973078c8e28513044608740f18533079201ec25c8ca31942440c8f38c5b01661d5c3138551193514ce0f184730a660adc35f81568aa31a5433886ad073e276451989a3195a15443b984b50da20592289c1e3185a144c03d408d811a054a1cbc773072d1b3e22c868d23ce3f4c6d58df30d9d1d2645088a3187d1afe73d8c150d7d1d0e34682bc8e8311dc942473b978e02ec66647098e1203121cbc359020a0e5a104c4590d1a0d6406288bf0f061ce4133831d0fe604ec10440fd81fa0404010472186b2031445f87098f061ce42e387f2807700ec04f46d1820a1b4236ec2a3239d14ce91481e2872f171c5cd42df92a6271c19f83891d21032e08280ca83c70b7c45981e2870316741cf894324310a0e2328261072d078e16f821d03c6085c1c041e385be0a0c10e821703c6310a1a5c6a725420d2a1cfc671135225e494642838506078c16f428385060b7c10e86fd073e2274773439f843a1bf40ab844d0d4e085c62a859d19c61dd451888e90a660f6c1ad88c32106311c1cf83330e410a0e16f82830716231c12e438b843a085c621428d8b8e000a141c6a705060adc23d874485070b7c46686dd051a08740f1836100b6116c46680a3089a3a0c353828307b61bf419382a510e20e2c380c21718890e2e22082492096219443f90e30eaa0e2c49443a984422ea2173c361118e113479d876905ce0ea417146fd842e315a37cc32d13a11bbe2e381930fe10e060f18c4c851b0d842e38f3b160a0e0414646dd902a2034258840f233202643ef883b10dd07e61fb81f88db711b44388eba8db30924825434d885a289a012c80b0049078e461825c820f078c0834335869a043419a424198fe0902343c0450d0d17ee45585fa80a71ba40294399865a0e62141c4130505162e234858a86a7213c1a9410f915a043a203c8ab080d15962238564826f019c09b46d388da3b8a2c5c1a50e0108d617f823485bf088c03d851305be087425ccc990b3a328225bc4b9096e162a146c8bf05191b462e087ea8d930ca463246b182e23722299c7570d910b7e11182de8a2722fc12e439b887a0e6a16fc21d00f60f2464c8c6d0d2a0b7c881825d18b622ac45f8ca30d62328216fc89b04bb1a84313868d1b563f4c70e84cd18be066495586fb1016178c11d853304ba0b7c28946cf98be2d840cc46cb888a0dc43f046c9865a1f1a360ce2b113a38b21a6c34d1b4a0d146a2434d86720cac6b34335869a0cd41a08d4c84834ab412046bf929e479a144c00705123a621aeced9085e) (ReplayFast.packedGroup 6 0xac433c844501a7034c4a188eb03fa059c13a8dcb2052062a069c007067e376c14d82c48187221c6b283651c7a368c3ba82a508da0cfc3ab88710d36030c44d80d31a320ac433c844524320f544a1836f11d60c7c0fe8dcb02ee062e31e8e3081a70d9471e8d65067e479c30f8e1d04fe4b0c6e592b704924382061c2a50eea0cfc3ab86d30cca16542cc80f307a6387a00ec07300ea00748818315003a030c0699103042a032c1e140d3a2060854065889f0692342c06981159d36105408a40d38c6634e2061c01d2206030c1a4889f10e21a6c10a8ceb07ea0fe43ba8ce31a1633f45168a310c66062c4748d391a6619d42ee897101a605e639a8ea681a70f7c29d87c28187440c1a4889f08c621c434d821519d61dd46718a2d146228d44db894d1302100424488150822105c12882f904c2342c319827503160ddc69c81671a66094c33a85dd099e25c406185430a7614fc8029175028e452a061c4210da50076231801d0186034c18a411588c63a8a069cd7f067610f48f38dab0c3e02cc0b38ded1d1a0b341fc8e1513a20dc43aa83951c3a254c44d8d728187007418a8d7f1b720a941b2833b087a118c43891e70c3e02cc9618ded1d1a0fe415f90d51276102c180896c811b205408a401d831e007410a80e5000e02341f683f907ea33f46858453102a0ddc3a0879313c21e9a046c215087e0d2444f846310e212244bd897d12fe470c49c88e9195a0f5c3b9881d000a342c1e78d390da2348c2cc8ab6800b271c66c840b011a0a8c2198429000a0b7c8ab915319fa21d4513408d88ee0414003832304be02340f68cfc811b09246ed829f01661cd40618d22803b063c44f846323ce36ac8f9861f02d205ec06980b301160b3468f845b05fa04040a985950692023444f8463052e35ec6aa8d6d003a1cd425a897f22c245744748178852f1a6c44f84630eae0a5c514897f0ee623a418e87cb26a205943988d6e85fb02cc1928147113e11ec6aa83711d360bf223dc89f08c61d5c14b897b12fa470c4e38cad079e0b0c3b98ca9049237a222dcd5b08b6146414b445b9ab637043ab8dda859b36ac0bd80d308163ac442588510999063e1b28349113e1a6c10a818f087e33ac18880e50eea0c2c15283470b2a308c332418f86ca36ac8f9861f02d205ec0698ff701160d2411b86450d9a059408e8d6f0b5e274a07cc2151a1633f469c837107de3a6a07bc6271c6101ce03a82cd00e6009471f40739c7e20a471f8b231bf2116c44d8da31c7a35943ab8b4d029e34641588679088a486449d8943123e23ac0fe81670c66229471b8a39071a03e407b80731b96205420883071e460ed421686ff031d116e5918df91aca38f46d1832d0d4a0d9413088ab12ea44ba200c461042a007467e43dd828e000a1e1c3f51a150b36166802522060cde10a8d408643059c496402591560092046c5c101190b361668e59029e0c5610a8d3e859b0b3403a8215105235046c0868d23ce36ac8e983430eae02cc0b383171bde1a1c04589d11c2e102c1328eb105cf215439e42cd842a01d41668d411b7636048f391f30eae02cc72a8d5f128625e416b86451c8d0b5e2cc87e6859b01d4591814f062233ac68583430d4a0b3444d848505ae10441b289750f5d0b5e6858075059a226c3528ceb06220d0c21e80e508c233f41b88311054a0d944ba824904c23c1449442cd99d60c44152834311560b3467e841106ca1dea166c343087a11841f78371052e25ec4b683651e5d06263aa88051abe47dc476417d82fa062401040c38b8216ca012cb0508ae0c1406184a7085a0b34250802510fd0b3632c87610bfe21e42fd88028563359405f8d188537372c15181ed88a61d0203ac07500fe05743168c0b03d908e60d78c4683db23240f68bb5042631342b3902d1fa632c45da8cb511923b1422688150d9e35d473392ab0baa40bc6478e4318e206bc07a8339203507b673d81ed04720ac417388c91d8a35c433f844d259a18fc14d8165057a218425a80a305ae3b8439a82cd22ed0b9e5db8213189d0b367e8829121f90ac6464867f089a0af41874239a4722ef20f6c8c91d8a1b3c2ea81ec815b3fac7628d710df6232433f844d07ba1b343b880ab015a1b543a5849c80ff01d4605807e8467235c18a91bd1c0601b40a6407f80ea08cc391807f19320ac4651869b10e208e45d885a1049e1a0422a91bb121e02cc34e868103e6230476b853504ba38747338c9b04f21d540af86750bba1e24335429398fe179203fc72305261c8c11c821f05622efc44f824f08aa243c88f88c10a6a18fc03f85d5176e2194240816485631c8c323824e8527087c5da427d87f23222119c07502ba08ca11cd2b1177908ce367824e82bb1c8c03a409981321b246504099866e0cb462d4075813205743a2877d00e9057604c807506c2231c1c780a3085e0b9c04c807506c215346628871071e11c4648845b185a31dc086847f0f3632cc63182a502ba39ec8cc88a91972321451c86cb125608e20aecc6306c2231c6168c77089a46646428e830fb5026603a809904663d041164099993e026424384851136318c03a8a1923ce36ac70e84cd0166059c3aa887b190a05744ab89410561057664288050aaa318a04cc075013211ec11640998132057403a83590e1228620aec8bf00e9026664f8c6318ee))))) (q (q (q (ReplayFast.packedGroup 6 0x327c2209219068e24fc44d89b91be6220412e8e31100a38dc33a8e728537001414d8c9e85f736ec1308e1685f32054002801d1b46346434484450906317c5ef8e3f11360dbc3ea42df838a0b2400e42a3a2a23fc486a42458d12154211fc2451c6d08ee43b8ce2800b00141518e4f1bfe0c52002c00505f211fc1884005800a0be416f41b981221d9208ac3ff1b4e15ba07cc0970b960532011c52f0475001623f801d06860be421f8461060206e410a8a191a82227c34d800501f228d44c084890802114c314881500460f0a07cc89f06d62232002c2f9042a350444f847f14321a241a18d39000a10446408d0b07ea0452002c89f01f2085467e869b113e21c423f8a1908c21a241a185bb08020fe4124897b12fa25fc8e18939111a222c3b9881d000a1d543d08787121908ee11d86a10b76080c960824109c60bea0dcc30108c211fc00e868906860be421f82151a8233ac44f869b054a186426a8a2d146a0dbc4e3898109120fb420084531a4220543aa84a3076100de35186890a5e16ec99a92c104761a1427180cd0ada0edc11f81b90bc200dc77c431d871a249495d42c98d4a0414164408989d20222180c47f05fb02d400e42fb819a243217cc21b08b211fc177801c85931e5c16442df88fe3b6a166c5990dc50b2e1bb8815080a2f7a151c47f0a6e086c00e429b829e3b6a14bc4591d5d09a645f8b0501a73cec40586ee809b007403a80d3009a085409d88bf0e9e33f2026c2150099094e81481771aa5013603a801d01a604ec0268cd882771a3422c91bb23ce031418b8783020209a2026c21507060134069801d1a3e01d4129813b0c66342c69c8823035e260c4b08a2f072e3a4a129c6e91b02385c1f78337027722fc1ac868d08b246ec8f380c504a61a3c18b8783027609a613484ae84a70e0c1ac84591d5e3ce2026c01d01a60d6403a8253081618f407b821500990a3e2e383c6809b33646998cfd04920cec1fc90d51fee013480c905b229617a48aa425386b21a3422c91bb23ce0c5c045810104ca054c26084ae81a7007403a80d304a60622135d02902ee24644aa8d56831336640c4825f9a961a3422c91bb23ce187c59c8167016636343aa8d2484a701d40468189842a33aa069c075003a034c0c4821504be043c12981b519fa114c45f84110c6609846f986451a7234cc69181df104612d41fa91790e5644c212fcd0b0c3e3702129cdef0c3e0cda0c4c075003a06240da83108313034c03a801d021e08540c4410388760e0c34684592376479c4a281670166201468f810305f507f608188ec831306241c1847d038207cc34684592376479c59c894502f616b428541c190e20a94194843b1a160dc41f78936836b171c34684592376479c06284e5062d062621d8d411c2e1a3422c91bb23ce0fbc0b380b3020623b4402894482070a94194895712a625044be82c5051e0e6a069c21500ea007408780d300ea023467e80f7917e1c72069c0d319b2023634684592376479c0da8317117e38743ad8763018a102c04640d381a618cc31e83f907060ca46a088bf1a720924205869b10e20a9421d845f1a6619d42ee81890b8e000c07b82bf1fde24ec4e5853b0a7243c439f90e881ef03dc081418988163fdc0268ab11d063fc40f88427084a1914682881b1a45040e001854921e103de3aa8da7058224a400189410a7a0702069c68d08b246ec8f38317036a02cc0b3843b117e38742668755100a357c49f895505f61d8c3ad83ed018a0236073826a803b00747148e4f00ea11840468e51113e031c6d591030c3e059c6bb8ddf0e9a0d0c0698e0907de0dc4244897d12a6355a069ce4f1c52440c6bb83430c3e377c8f38687059a102c1b28386811b0094414801d1aee38a403a8db11646382445580c723ce36ac30f8e1d099a02cc0b381891bbd01ce0818020803b01cc03a801d1c7a023422b80d305560d4406581fd113619545828e31059603dc3b988890f4a1eb40828b9b063a17049a88e1f131212d4440915d1092457a07bc6551c62032c6fc82510d3606bc7498a2f11ce03da0fec69b019637e43198e37035e208c1e78a2f0c7a239c0f6d1d71c61063e6fc8dcb0317347c37540f79046475a069ce3d1b460ccc3ba808d01a6226c07b8df904c2094434d846d035e208c7498c271462107484340f78caa38c434d8da32206346433c845710e218cc71b85dd031603dc3aa830710fe372c4028443031e07f448a8919139626e429f85f2831f19e42a585430dd903de8818d190caa38c40c5869b06661dd443880c3031e268c07b82d713c5063e50281ed0f89062e0b3817704ea372a07bc679136e25c42a085ec81a738f46d183330eea07b41ef80c38e6a278a046c0c31c7a359419f875708de062c44d818f1a320ac433c80d31bf20234516895f04a61dcc444810501ee0c7c62f842d086627da07bcdf91b96347c1b880f7079606bc71b408d888a0cfc04642539d2609463198e3681ef27440bb80f681a7111433c8e3d0eae034a0c7c2cd031e37e20c5ce3d1aca0cfc3ab818b1bf2063c68c82b10cf21114128877304a638dc1e78a2d011b245c4e381fd1bb60b0c0b38dcb048e0232129c6d11c3e166439a87cb140a268c16b80f684a31a6c237833f0eae28a40f6c59913c5063e8f38dab0c3e02cc0b38714831735943ab82cd1a32) (ReplayFast.packedGroup 6 0x3fc039814c809b01dc0dd401d82b64a02002c005003a0d6c026910711860072026c005003a0d6c4618b0505e21da4069401d803a013476d401d800a0074048c35f0ed209a200ec00500fe00140ae91ab003901fe06e876f012101368818005800a01fc439807f000a22fc3cf804d038a001403f887b14310136002807f117e0574586887b018e001403f887b01ae03dc45f815d161a037c23486450c66317c2298df3009a38dc718869b035e208c2ee86111392249c2e3820f01e608ca06fcdf9009a382206bc00500fe035c203887b05a1035e03f8005080e394445f815d161a013471f40bd8bae054a03fc00500fe3bf405e80d71e7a0c4206bc07f000a3bf405e8d65038a01346bb40bd800a02f406f80578ece22fc344887d10163a843b585d105ba47fc0c980d700ae1fb206fc07f000a3bf46e581c5009a377a05ec0bd0c7a01fa05ec441000a22fc03f8efd030221c405e86891e7a1d9c077887d100a040c06f8d1f024237e46d18371054a1ff2090c215038233aa081c0bd0d12001445f876710fa202c3fa84291e7a03bc3b585d1030221c403f8efd081604840c48e311a32368c33b846f054a09241938103079a0e120c4c40b0ba2048412483f9020743dc0c9882d01ce093205ec441000a01fc77e818d020638c47148df906e202f468c8d1f04d502f603f80051dfa37e409d81890179040e0c6807f000a3bf40e2804d1c12031c03f80051dfa04ec081825e831b110400288bf00fe3bf4046818d1c6238a468c82b12052246c4a082490f1a368c1ac8477031e1d54147418f88821b74163418d80fe00140468efd038a01340634181800a01fc77e81811e7a367419b8e3e8303001408781808313001459c8dab23ce1d540b380b32181060603f80051dfa071471f804d1ca104861ff856a817b00140c48da280ff01fc0c083da80ff0604174800500fe0d840c08e7b032e3af403a844d118e492c05e8e83064e04820c0c07f000a00a646383610146133406288630051052e34b858b104606943c2407f94320014390807e81df22fc1ac86890ece17443b580ef10f9048672086d880ff01fc6b28dcb0492368c1938c9f07f60a9400284411672251417f8755100a38c41608173246101fe50c80051e7a086c03f40298b8e1d0a002c121005200140618e3c824300a400282f11c7903e69618ab10295024634482e08053024401480c3881e113460a8815057102f61088cea81230bc4014c0bd012200a40e2801d0d120014690887701861dcc08285bb0b1a104440a82cb17be4d4414040c38eaa0b2471f8d65067e030c12540bd800a368c01481c5003a02f43ba80b51c7d02f600280bd1bf235946d180910052071400e868905062534518823b090638fa05ec0050052071400e8dff0122100c17c8d64812302440028dcb0052071400e86891aca048471f818d017a1dcc082852f0b76080c71b818f04921eac3c38180817b372c6fc83711bfe34646b28d1f017a38c411f846f035e208c94e8e92817b092419f83710d3611bc4388445169a05dc1ca895112ae256448f91c312da24e447488eb111e0aa4153844f1042207c05980bd056a03e4079820f0356069c1e285a9053e1ccc2c940f981f2387c39a82a10f8a01f42ca814c831b372c6ff86891aca11dc2058249031a1dcc082852f0b76080c2c7858d0302198c12192c3006607c431e8645074607fc41983e0831b18f41288dff1a3238c471f8dcb0d1235943058249020a14bc2dd818101664b0c2278003122a246c8e18941195a1ed46ed4181822a3292090c09105be00a2048c0051aca368c6e581211c7e02443838df8812300a43198029038a007400281211bfe1a2471b863d038a00742dd8da31c7e1dd46b2832d1b96346471881770cee177404883991292245c4db844f016623d492440918816071400e85bb01e6024412182e12492053407c81b8812308340798d191c6219dc0e2801d0b7638fc4388da308d635941528dcb030206340d0809106ca095475c41a1829a02cc32283851c3e42a485384f31f1d063695685bb04820b848ff80d70a064d020c0c365213d048601481c505f900a60028c9f1aca3b6c346845923ce0bbc7148757053638fc34d80291bf206040c8818d1a4238c43668c5f113606840f6889b016604843b98cad145a268c16b86311c3d048627186a10202197c6548121028e2e5a0f6ce3f0d361d5c6d192b704e218aa0d0ce31193e38dc2ee876c8303327c6fc81a11c7e1a6c22c82ef1b96060471b8627193e11646e581811c6e38a41f98dab1fa638c40b481992556178c350825d024221ac26d89f921490606411858b120a259444d89c31be607b2042c32d18dd00a60028c9f1db61164177868d03e6091c23b802906ee348493b86cd0ee2021437f848e8053091c23b8005193e3b6c014883f1fa636ac313825d10d61dfa014c005193e3b6c14b8dcb048e0a6c71f8d6508b20bbc714875723ce03240598fd31b561a3471b81a3058600a40c08df31136376c49d91c3195a1dcc082923f0d9a099431d81470f0216348f184df1b9d0b0e6e58c9f25560fec12482bd20fd091e002829b1c7e1a6c6b28c9f1db611641778e290eae479c059868d03e6368c1808dcb06ee34842d68439065a101440a8c5f16de226c1238ce3127a0b0a180ce3f0eae479c05984590d1a)) (q (ReplayFast.packedGroup 6 0x414111822101de3062064c7570b3a0a6a046c633017a36ac8f380b302ce47cc0828223022a032404680ef1bed032608a80bd1b56479c18b80b302ce47cc7e980f7052e041411180d30192042a069c0b301de38ca064c46f0116032405981890c8a05940708da11bee034c132840b05cd045605e8dab23ce02cc0b391f301ee04141118115167204ec3aa864502ca03846e490c11b41045605e8dab23ce02cc0b391f301ee041411181150217053c0854115822a03bc717411582420f3c6e48e33145a1d5c4e38dda821703bc71a4105844601cc0828221182d041605e8073044647cc07b8dc7021637d43198073044638940828e268217479c05991f31c4a1a540468e2b0c8a08dc0f68755248247c46ed4105844601cc05e8121029e38b207fc167016603be75380e18ce2165c25a80e113b21ab4327864d0be103864d189b70de1037e113845d1d69036e22c88d080e701cc06d822304422f6a06dc0db1e7a02f206dc22300e6088406f8bed054a11ac1b48335017a479c6d5817b01c202cc07b829717f2110460f86950d4e036c12480f30a9e019c038878d1dd63e6c86185bd021624ec4b6829f050a30841b7839301de11e442b83ea81bf02f46d5817b00e6088c11080f7052e2fe460f8e770232036e6d5836d067e092480f820d03c241f2039c0bd05de10a45f7817b1cee036c1d385bb01fe01cc0478214817b085c2598115021e088c68e8223199e02f40828ce1054a045443880f719e6110445f8249064e0a7c06f8d03027a102c0b089071fce0a2a08ac0bd04460a640bc8d131a361674667875701ee33cc4558249067e04540a091ad1b4e000a0bcc10502f10a6602b8298853f0dc41f889368533088c05e8ccf01e61a540828ce11a360cb415285bd053102f605e84b2831f0924680417999c2063c68e4097812e17040bc429b873e250c6ed40bd8c7a02f214cc0b51a390a361fc8f3882f30d940a940f98eae26dc4d1829e817b088c14d89630d4e0c443d181790d2a085c05e8ce101ee0a64353831108821e8c2e3824901f2250c4d486ad0c8a0baa07cc327054a1e3416080b30a9205345588002817b03dc14c86a706220d6405e82eb049203e414641798d2a085c0bc8d1a853f0b3425a86510ca60e242f541798b3a1ab44ed88e90eae0cfc0bc87ca817b025c05e429b80ae0a6c10b82231a36168c753429b8b7603dc14c86a71cd60c4214cc223042e33ca148c2170446345a069c40b1d6211dc069802084d311041c041f19a3a0f3c68141919b7e0f3c6f340f781ee19cc337867104d20a440f88191099608741108bb683e309a43538a19070601ec22381f102ad0a4610e8c4d032232ba134c2230c7a03dc33691d301861a620f8c40f194d06e666e8121199903de07b8aef01ee05f42298223042e1a543538a19102a120c73188ab15ee101c25d825d0822195c68a86330f46346c6818d170b3a06bc35689d7137e181c40e886f26a622420bec38308ea141c458840d186e01ec83c815681ef088c10e80c301ee07c430f81911946078c64d8269006e048464540f78186088c10b86a71432347431e8d150522048468180f70d4e030c50c8223042e347431e8d1505220484681841106ee312c0be4121835e04820bec223042e030c68d86a714323474148869507061e8c0c7859d03721ab40be89d7131e340a148c223042e1a9c50c828f8c66345a041c453117e2054440865910fe21bc1bd808282fb1044229817d04e90a2e14586671f950a2e1458d6921ed0a2e148828b223905f61bb89e102fa07dc15642719982228464e426b88de119c64a4269902a06fc22984b084bf114c731425d91560c1a0d3c68d13ce06fa03dc1ab00f6069c120c40f11860902128d25102422eba0d3cb8502ad01ee10e86a70792069c03d887b15de440c25c822301310936649889d1929092e36386c3108d026664c80991945091e10e8243842e31420ffc8c70f3d05760ff815d043a085c11085050186158c8818c508483028c1ad80c2847f3af40f1423b86564aea0ffc63302ba09140f1415d82ba07fc111821710f6345a101c21d196107fe10181fe84670a9419382f6842b1a2c3d480db0c41080e439815c8383085c68e415d838205741118e3882bb07040d5821504461a5410188150c3e2bbc0df821d006e33043aa815d196108560e0822303e2080e10b8d1683e3132c0f841ff8c66078a0f8c3c90f8212ca0e0c1f1038218cc03d41f18792187c2594037843a3272011c6a10d1200dc01141ed8b3a1afa0e0c61f0996078a0d5c1ab0372088c1108d8517d6070477e8d8e838306e41118d850356085c66f83a10382362c1108beb24b63624525844b0d2a167447f8d91113a1ab44eb91c3079e35d46c141c18c6606aa0dcc1ab0372158c06141b98446085c30f8ce0835706ac10e8c68835706ac10e8217170a310a0d9c84f01ed06ae10e822318d9069e2658a18834b114c3fa41a1843a321a0b5c89d1a0105860b08ff102d5063e2368d1b199e344c0c6c89d03130cb40c4409998b611b4650809903131a4c3ba87571955060610e84b882bb1674185412190460f3c80e8606822b0acc8b78da7102d040e1b8846511ba15c2077c2a321aa1cc45588fe70531037e8738ff115623f9c8b58e9513290376961811481af06bc490838c81a706cc1f240738b76) (q (ReplayFast.packedGroup 6 0x24e5998091829a088c045889b0122024c44e8e1b0381024e041808b042e346a048c6ab0d52020c045889b042e346c44e8d1d004a085c68186a7012602d4063809119e6120c12e825f102a104422980970ee60d343de40978822338468d832d035e035c07980971a2a0c1468881df096a03e44c49193130e42c207cc5dd0f164d4c3b8886f0dfe20741da860702ce176206bc46b0639024605a863d042e340c1b88ce108d61a940d78d1501221dcc448881d0c0e27244938967071a0bd41e840918126340c6708d1b0c8a345435380c7065a0a9468880f912920a0a041c0831dfa02446a4807a812302440418c2d0b8e226c04580831dfa08742268e8301ad05a61b883f104a5035e35580271d660262041c2170b8e022c44d80d7212205a44508d15034a344c10e8c490822191468884b50b2e077c04181b31a0621540d790ad00a207940db41698116043c1118d1c81af088c06b415d8f8e04e435840d781ae0536353808b1431035e32282170d56022c44d85c70122344406b800307fe4b0c5588ff11b4e05340db85850fd904e60b781731a29035e667824919e5022e44d81690d1a38743aa813901ae0674881895b242e08740598167011601ec3a9824d02ba227463d8c890df2319a0aec07b034231948608c788117226c70e84cd0272035c881868d242e0eb44ad845904fe05a47f1831704de104c0458645023a1cf206bc13901ae053c0c040d78272226c70e8755099a20146ff91f323ce36ac0598167029e191411186c102ba2ae406b816082f30fbc0bc41398052088c44d868d122605a40da807b052e29dc10e8e1d099a1bec63e8c5b1932031440585c70ea2064c09c899b04923b2c64b41798876479c6d580b302ce07f20b4c89b23fa088c390889b1c3a1d54266880508b208743cc84b91bfe081c8f38dab0d822ae405981670c8a035c0ae81618bba17bc0b289bb096a3c920aece33113a38d20a0c18f19b903866ff8036813301ec3804037806e0264064c8b1033a1134017821d042e05f483c854d188a310c192835b1d06009c22082a504923c0414f8e1b188d026601b9229013200dc017821d019203844618e7b0282057465b8c8f024232ba0aec16104d601ec0ae91e71c3a02cc3aa81691912331c1348c6682d31a540b4859d0da505a664981211975058663d8c6b024231ca0aec2171dce009c62b818d1885050601781e3037a085c04c8037043a440c1ad8ee7188608e485140e1805e0874064826b0132078c63a8141048e330465f9103031a3182064c753006d026601b8361005e087410b8c2d00f602643a88c44813300dc1b0802f03c602643a88246813300dc1b088c701460fb41c78471085e00bc616807b0a9a113410e80c91d0602643758c6b0fb6316204ccc7b0fb6319a01bc02f0d4e28640a78223005e087464c8037194216743538a192206479c07b8c5b016631f43ab829a806f0264017821d0446328c0178223006e1a9c50c821d08b2082445f8df31916048464d4099805e087411186a7143231b48818099005e088c10e8c990d4e286422c91e71b5602cc0b388bf1be61d440628c9b02d2050c07084dd0b6105268f3829707b9035e0f68e2b0b2e3882017c217005d032e21d832f236502361b883f101ad00be017809100e500be03991ab00e6440c017802500e500be111808d0f46346c34a828f1a3a167433880cb005e3382065c59d0ce201cc35689d72386032c0f8408d80e614dc8df808c81af119c06b403783c600da0a0c1e3040504f62328232827707d41be410b8356363203dc38300f503be1c1815c8193115c72e40bd8a2a0aea046c07300fe1e8a039c0731cf6023405e80c904422f82064c0731dfa023405e821701de335205ec0c90216191405e40c981923bf403940c9819203bc085c08d0215045611082171781042e03984130a0e11346ba8217037218cc66b408d8c8a023207fc19d180d023604680ff017b01cc4618fd323ce061c8d08e1d017a3cf431787e5179602741398164817b01cc461844b017903fe07f808d00e63af4076844d119a104c07b81051aea3a0c12490f71ff20fc408580bf0f65042e39d8d06820b088410b8bc481ff0234064c25900e502f6209830e811b18cc0398efd01ee01cc05e808d23ce02cc6d581670d2a1a342268105019203fa082c19d089a04146f58de51be235d40908200820b36ac8f380b302ce067433887570b3a0e7c3568a3313b2268c2a98651020a378407086451ba9041635689d9136e36ac0b3844d118635d426687ff032103fe8d08d751d860c942b482008193479c05980c8811b01cc22680bd01ee02342098d7501fe141c6538105042e34ea082c2171a1234f43838ce881ff01cc22680f7082646844618d750a0e3a0c07f8105042e34d2082c2170c9604846a140ff864a1a5433887570b3a1ab44ed88e90f961cc475981490515023622684131aea141c10b808c817b01cc77e80bd01df01cc74b80731b56479c18b808b01ee112c20988c3194e09fc1378160817b01cc77e80730826141c22680f711863a0c6538d75042e023405e85bb1d6619140b285a31a8634d469d81210c9502f66978d071a6234ac20d8ce4811b340467c8cfb024233c2039c08d044601cc6b080bd23e636ac8f380ff1ac5034e1528327053d023605e91e7011a02cc6d5816723e6) (ReplayFast.packedGroup 6 0x36ac0b391e701661a3434b8871169a38a460e8da31c6211bc07a85dd0cea22fc2668e1d1af2244c4028755014a3594220832b054a0f54162837506e624ec49f891f128e272c4dc820f047614b42f981ad0eee12da013c0230c86004c34b88711c5230746d180251c7a11bc8f98dab004e226c19c85a11c62059c5168a332046177433a89b712e61d5429f85e6804f004c0128e3d1136338a011c023005e23fc8f6868b242e05ec1d0860b03e63af401b8026805f004c011868b0c1607cc22c802f1c7e47cc7f28dab01a205ec34180131c7e00de297869d0b6e19ac14982d8805f036c21188ab004900a60098048804b004c0748c1c804700940148023089607cc8f38dab1fa6231c07584cd1fc602ac0cf843908ea28840098c3d1b760bec70b80f50119008e0098023181638fa011c649004500a6292801301aa122c71f4025804a23fc321802780263c7461e40258c86008e009814f1c7d004e1118012803f28d44c080ca8027085c1108013003e00940118ebd118e087401b8ba70b2201ca011c01300ae007e0128099003e026401280b50791004e0148013012e031c9148029043a0094017925f0ea6008c012802f00f6020c01b821d188e310c1e7807f145a1b6c01340c782ae1d4c5e3802500e60adc28281211d7d025e014801300af00943538bc9005e2862009c0c701a602641a580cf0a0a0adc3a98057004a03dc009809680af026401280f70d26087402b8bad17562ebc22087ee819f034c04c860b004a087473d875304a22eda063c0990792026460f8693004a01cc90091bf056e27f460b82950b3a1ab44eb91c30b4a0f3c5f680c71811007e29288c700e6007a014c221004a033c0148bd71842252c069c02522da01ca067c02f0052026407c40138d4214bc22584730d1607cc00988c30cd61e5427083b312d60c0c15e8498819322fc00f40c78d1a009403980b1830602c434682ab08aa07cc23b813b243e3994067819b04ca04241404023804a00dc0178c5518a2169403f802314623104079894d073102d67a080728053053c01480250d4e28640178edc813300940704097804a078c15b8072810708743804057804a01cc1d44029843a067410b8029166608845d34029819200961108057010600940148749183e227461040838442043c0128029010621ec2594083804a020c0148bf91142301a012c2210052026404b8b85004a085c3ce4099844202640148083012e301444e80fe812f226c3cf80b50442025a05ac22111360d74041844d0052167c0d58ebd17fa226c04c85f521963874319864508e236ac8f387e5052a2fec5fb817b179609842cb81af04da070c84c4099810600a40824097810600a410e8bac8107015c04b80290106228c44e82211841020e11080970106015c0148512812f087404b82210106015c0148bbd113a2efa04bc221089a020c02b80291136104c10b90cb09361e742ea909c810700a444d8097003e088404b8057013247cc04191e7016636ac44d8e1d0eaa133453b8167100a1aac35480290446305c31982790c8a058204cc0970052226c04c801f803e35e204cc0970896226c6be838300523f8c865841321d63abc6bc8fd30c8a18bc00b809d04da1cf204bc0290966025c1c1802911360d7408a40978442110404b821d005202d45da8ba70ea639ec5d78099176d02d622082b3089a30b41c1802911363f8c86d84131d060c9412482171786031c5e340979d7a00a425940938816039c370408b816e181200fc01f0469020e0148c19114230ca02bc0250052053c2594025804a226c8fe8029021e11341b390fe8053015c44d80d70146015c01480d303c6496c04980b50116020c1aa80ef012d035e02b802901a6078c22680d68127015c44d844d0052034c0f1868911020e0c176876b04ae496c73d80b5011621941c18ee7113a1bf4114809281a718cc01440b580ae00a477e823e805300a40458083043a02d4660889d197d02d644d808300ae022c01486ab0ea6090483c90cb08260d6c05a82170f2102d613f91e7029209bc0a3814304f500a602b80831dfa087401482428117015c459808301160674123408b9666015e02b808b01a60602045c08b01a602d40f140d38c66022e02b8083032a053c148405781a6022c02b81e281a718cc0454099849205a2048c44101a5022e0878083043a09c40da82908107226c04890790106228c44e808b01320702041c08b0106026410b8d431142346a04cc70b0121025e04b816b19fd024e0cb8c571a6e05040b987288123024c0488099113a022c07c82290116024c0488099113a1bf207cc21d18ad0266045808301263b9a048c7cf0122024c03d808b012e0874622409784520262048c09301160e2c44d809108ea23ec04580930a9a0d6c04b8217043a311a04bc091089a226c049807b1d06022c73d8197042e025a06bc6890579025e30581bd004e0984124904920f6071c11c40938122226c1de8093012e2274048808b01ae090410b8d0081af024444d90cb06b60c942098093012e22740458383089a3a0c06b821719dd035e44e8217070633740a08d0f0882031e15290de812f226c04883bd0122020c04580970482085c67f40978122226c865835b064a104c041808b070611347418097042e33b204bc2170c96336c1b8826107e20a9422082491ddd)))) (q (q (ReplayFast.packedGroup 6 0x3f44279918c811f196c7cf408d811a3b5c04a8075011e0844697408f816a38ac226808d00f60304729809500ea021c316808f1c1639340a58e488183023405a88bd1c5502d604a80b3843601d204ac6430119024e03d81731a69023e4608df280e303dc03886431779021e225848c80e301c410d8c1e80e3021c28280711cf603dc46488bd187e1134618814b2106304a043c62d01ed01c603d8ed701ed017e46088c301b5015e33f85be80ab3b5c29a8198809f013c62086430169013e05a862d00aa337405a821b199e233c66b81a304322f0431f8cd1010e013c02b891103b6017c66a81730482332a02fc0b5119e18d202bc95d00ae332c2c587531999015e05a88cf088e103c3c78ca7199a332441181f8809f0fec1fb804e80ab02d410d88bd199d013e665878f199900fe10980b48073084c05a8249015500a601c8357009e00fc2498028807f00fc2398e06809f230c223803f1fd101162229279058900fe1ab8495081e00a201cc027007200fc00f8633012500fe081821901f100e602b8102806b230c07440219d8a3b5c40986431ccd002e12d903f0eb1001e010800b03ea10ac239800701fa040402a8035092e010c06680751d6e10245124007804210ac2398497004207d4003828901c63a62003c021081e001c006807100ce095406040078042001c3aa800b03e600d401c82d50af615fc13b874480430d54005842b0cba00fc15e8020807f07cc3a24021919e0d5c1aa834f08560c3a005c413085611cc6b584730856125c02f89f1025a329c010800b0bb6042401f81f30cba001c095875501b23b346eb403f821219a40fa842b0cba10d40fb81e9075e1f5c508804f0add00860fb81f502120084005842b086a11cc01c830906ae0254022803f007a0ebc01b842b1ad500e601a8039011d0116084800b008a00d41a78357012a04ac08981e90dea0b4a022c1f703ea00840228124811f10dc21580070eaa0b8c093400b885611cc88781f506aa0c241a78357023207d40fb808f03e6190409d80e9092a02cc090800b0246001c73785b504260394058413b8cba031c07b80070eae1d5407a84c31d3d04ae0928ff10225002e0058e87050a3a2a090c1f30eba0492005c1f31cde002c72d40b38b2a04ac0988e5b000e1d54093405b81aa0414090810308e6479c0598dab02ce1a3476188c300b61d54817832513a2031a090d1e7016636ac0b3868d020a03541b883f10242031c5bb803682431104152832704923aa415f4115a37e08b2087c5730cd501fe28f8041268101ee03f8cff042201ea009c0131c8101d600980748153004c05440e580260392074c01301d1042e0098c62820b004c608410380262fca07fc0131a9503e60098c7681ef004c61d40f5802630aa079c013114d03be0098d0a81cf004c70b40e1802632e206fc013193d036e0098e3c81af004c6aa40d58026300a069c013190903460098de2819f004c64840cb8026314a063c01317c903160098d5a8187004c6bb40b580263362058c0131a5902ae0098cfc814b004c5e94099802616aa04bc0131775024e0098db4811b004c7274083802630f203fc07f00f701ec643407f802637b43408219180a171496680131bda086c4678dcc80f7004c3218dec80e70ff41fb8c08809319fc024405780263a72029c5810c25001600987df01863b5c002836c804f004c0024025803e18cc14a40238876037a00fc61f0c86004c00f8025004616e401340238026009460180e90046230c6e54025804a2fd400f4025804a014c02b821f0026304403981af104625144c1880512be36ac4a9850080e7004c6088c3b06e20fbc0d7817480af009400f8057052e01ec10f807280f7102c23b868d03e60bfc4a28b39018a2044405875b0f06099c39c883d01260a041f3872f0c2a0dfa039c01317ca102c03f405780f6007a012c013183a014c0398df901063594046889b004a387453b87551c5202ec6d5816700ad0236009818b1bf1020e00980731bf23074029801f06a603a444d818a80e7014c00f840b00f60a5c03980c504ce1ce441e83e703ca1cf2039c013003e01ec6b28c1d1c7a0d14074889b08de1a5c30581f31b563f4c8f391f302f604641b6863b04921dcc80f89f514520834001875520fa15642be81a680a7007c0398013003e014c10f8c3c80ff0db4146407b8d1a02c2039c01300a638fa024c8c1045d007e321801f0092187c0854049803e01cc02488ff170a004c6018dc11bde03d41c6896f12461dd44a68ded21d604f46aa4049803e187c02440738ea6007c024818504e9012600980279b96008e009821f1805007e00f821f0045007e009801f0c862fca00fc027241a007a013c023043e004c00f80230706009c61e88711e820a5c5f28049182206bc41183ef020501260098be508fe102c1b1828c804f004c24588ad17ca133440287bf02f2304200fc023003e190c009821f17e5007e3218023004e004c34b821f1876227c00f8618804f008c009821f029e30f2011c0230092009a02bc33d13a1012622588c71fc6479c75e8525179609b48f38ebd0a4a2f2c1c18fd304aa104c8d086450c5e1a4201bc8c3005100be3fd85e4804f190c011801307060bc2011c0230d2e009c79e91bf0c86004c19a8c1d1b4635940128e3d01ea0a942e640278046009c8f98c0b0026) (ReplayFast.packedGroup 6 0x14e77485fd0bee00ae2bb810e8013002400289d3000a43740048f9b0192000c40390d701aa436477484d3083241f430b85fd0aba01d44f980788013001486e805321aa002401590c3097a160c05090d72096032c86c89350b76017483e402b8056182c00290dd0e1e002402990d50c5a2164432862710d6439487190e70fee024c034907d00c20f144158a1f059e098c050813f0ba2407c24f82f521ae43840658ed280d318b400290dd0c364364065807d21ad01760e380748057001486e802b21b2032c86b8009008212b490286bb203d00ae00290dd0e1e08f4004805321aa0e942bc90e521c215ec80f82f500ba00ac13183bb078a041c83e402b801201b40a28fed0af6407c053893112664b6c07d810d0a1a2384015816d2096161c0ac907c8013001400490dc80a7001486e805300130024001405380a6001486e806900d6435c06590d900da05147f6857b0b76407c088801680d7014c1f68005008204d40358027013501f6020802713d101a600290dd00ea01a486c80cb21ae145c03e406987da00140e7907d130e1cb409a405380a6000c2db8075039e075483e904b0b8a0772029c00521ba002606c80cf21ae06c486c4005800a43640048f9b0a4e0224029800307b2435c03f80410c72188c0198067013d014e04480b700a616dc03a405380123e6c43690d5016e022429381cf03aa41f4825806902b600f40a280530c46031c07840b78c86022643390e7003e024a03ec1d52095005686a904b21c60ed41c880d7016e00b2004c07d002a000c00290d90a421d1c86b80091fda048c016407d802a000c00290d90a421d1c86b80091fda4c148258ff503a607ec09180bb0b9e190c5d34015800a4364068863f000a4364068851b21ae00c42ca805900fa04c400b8153002a039c04488d511dd039e389871921c20c3486140798392412a002c50f000a01e47cd80e701e6000c06d90d70dee18b431b84a9001a4d02079c0e70b860012073c50f0e3e2184002811d12d101e6002862d1401001626c907d0e3e219c436885510c2439c86a90e521c6024c04a83c10fee039c870800507ce01e43bc40e7812a024c38888892592209c0738a1707ce28dc03c85af01e6383c30783fd04f900567cd815302aa074c0e6904b002a41f2080c6370c7e1d9207fcfd90a923dda07ec16d1b6612fa07bc7251b9d03d6274873681df13a493140ed89d2135a071c4e9251503862cd816481bf169c0b240db89f2059206cc4f702c9035627a816481a313cc0b240cf89e20592065c4ed02c9032627e8164800313c4000408586ee0212048c0910f8d02ee28d80ba814b0714052401d83c2007203fc6f700fd016e76b805a818f1a047fa803d13bd03160748016818718dc35986af1c0102fe2e585c9002d02ee03a86391331021e3168087037902b636f80ac817313fc03a40b182a6005a054c71b26a6115c2ff87fb110102960f98099a52a086c1088bc8812f07540e7904680a701a40dd402f86fe014c2fc802e807f059401f89eb09dd016e013805a812b1e6c049c89b01d200b601380168003026405489af000200b2048c1c50125022e83481d31f8d02162028e7c810714a404a816480b7016c2ef8b850e89016e00b861f1dba016c30f87531db9016e0718004805312d40b240178052005c346805b23a6177a02dc017170a00a600b8029009f00942ef40298ea600a2022c64300e900fe06c803f20de13f4838403f89f613e483b403984b6073c005401f803e1e6c6058004803f302c3a98027007202e400f863304f100e60138edc8027004c06580d302ee0382009c01301a202aa01bc623099100a602d8016804704a424a8e4a802f02943a2802300523b7400b879b0ea6025a00bc0f50072031c05f80830cf2017c3ab80370826005c222846f10e20a941968085008a0dbc1904039a1d6158c01b40298e8a2ccc76e40239dba3af41228036802f040c0148b0e800b017c0028097002e01d443980751d7a037c086802306820454085402380ea3af406f80d3019e1d9c01c80cb14ee06fc44d88051456008a01cc0751d7a08ac06f4017812e017c058801721d603dc04b401781ee00fc05d810d118e11342998e8301da005c01c80c501ae013c1f884130b3e022c8004039817600fc2998017021a03b4463844d1d060cf401c8fec807f043401280bb021a03b400b80f7118e11340148e83007e00e4742821301de024405540bb83fe02ea058c097021a009402f80971d7a131200bc10d002d025e002805f004e025c06188c70b22009c04b81ff004e031c75e844d118e041406a805b01da02c474183f10492104c7f740c3804e001404b8027004a3b7205cc0270191005e05c80b1018500160e2805f01b603f4013844d04321d1492585251c3a133402d8d791b560eac00b83ad01464d1413680050e7903f601381c50bbd036e45f805f80be036c013821f00e1017e013807101d211fc02f40f98cfa14bc77a40f7821a009426240bb821a187c76e40b1816203d405f80a4816302ec05b80b08127057409c8cf280f701ec0b7809281cb170c94f92ce81a305c406840e38f3600d205cc0b90176013a045c3250662022c07f401d8c06007204ac095036e24742ab40d99f023e1427b8f86819b1c8c01340c187fa0fdc6fa40b58b8a009a04ac1b7012a13e42758fd6812b)) (q (ReplayFast.packedGroup 6 0x10200ec01d007e1bcc0e481d701a2429a01fc01d01e21bcc0e58f97019e3e4a009c0a700250076029805120ea034483b401380f600fc042801310ca0312009c0ab009e03dc01f8013073a027404f80d300de011a009c0ab00f6013c07b803f009a007490288190026026c03b4057813e015a009c07503be004c029805103b2419a04dc09b011e01f404bc0850ad901de01f9205019a0134055801d00f6017c0b680dc808f011c2ad9341015e1b1c36b404f80f602ac01f804f009a0074066920500ee21ac04d80d700bf01d4012805f01cd01de055803f009e023c03b408582da039203bc09f0b110076382801d06261144042405180a603a40649072809f134c50986b9025e02dc30a820a809b029c063403f819a4a0c041861b007e079c0de886b0812013c03f802c807f020c30d804d0106186c0558a130c2a1064028813301c600dc03b815b007e075404b404d80f60132063c07b037900ce0638033100e032485640f19f823efc0678fc281bf1f3406f40e781ce3f0202fc1d303b24192020c08100ee010401581c500bd02b603e809523fd025e03d8074808302040588a130ae602543358075015a1852011c07900ea073c0ec8f790046410c0798040804701d40ec81cf1ef2008c020c0ed2089008e03a81cf03b23de401180f101b2025c0538a00804701b4020802281e7033c1ec8097083e4102078c1cf2081014e0298f8481df033405040ed816a0282075c4310856126c05240498e3601249a940e981aa033c7c2409d813a01f41ce40238632008a073c1d51f09031e7ca8f9101b23e5a04cc50d028a0044063405f82c6026200bc05f002d026630e81ba805b02641274023804600b2021c0430059015e02b802c81cb04040164087810e00b2063c0c70059030e061802c81c703e401640df81ca00b202ac0550059023e047802c8093012401640dd85e600b206dc1510059035e13b802c81a70f8c01640c592d200b205fc6df005902f6816802c81773b1401640b99d8e00b205bc3b9005902ce905802c81631abc01640ad8c7200b2055c6370059029e316802c813f1a74016409d8cf600b204dc8cb005902562db802c812723040164091919e00b2046c6b70059022635a802c81031acc016407f8d0200b203ec67d005901ee321802c80f318fc016405d8b8600b2027d2cd005900d6362802c804b01740128016805b00b400f8035021a013a038c8c3021a007c16d8045815a0312012c60900ba01c200dc1d91f21005e03c8017003622f473d8c2f18520094606862d0a0a052c02240258ea6006e60b80b3004a006a03cc05b17f901ae5f388e0809f005c02784c480d3026403a40639f7e3f0c0658062802b45fc00a917a8043005c816817f004101967de81d320c1018e7de917301aa45da030c0cb1f25017e11282311a25017606f80e10119010e0218fea80b33dfc831874720c1010e02185c50b6e1a742ac80eb023e39a2029cf87019e3e0a01bc053006e036c06c8fc280a745d47e08807230100de7de80c922ed00ce85a80db215d00c685790b30e8e3e5a011c503006e139a009c1c5002603340314013893e004c018839d038a07540118231012100c63dc875f093e131c3618013006200cc00f807a806718240198e751fb900ce0e480d500661ec485c8e7f233d00ce8ce8e7f216d00c6009849f073a1d7c4cc87b903a600c2009c1c500261ad435980bc806303fc7ef4027911238d200ac7471f950026923886e800b02e401388c30172005c00f80e880030014000801f00ea009c00b80e9118604541b6400180ea1a2402d801f000a017c013801701d2230c297811501a601d408580dd00010016330807480030cfc124800080070e940304001801200042918f9b0006020400a90e7000a439401880950c82172403a40058006002400085231f36001486e829d21aa274c38b8117203d00c600480010a463e6c0018081000a437414e90d50a2a435c01886e70a12436402c870d01ea27bc4f691f524c203bc07685370c1a01d40f3907c802b002400085231f36001486e829d10d64352001c009000217040008009017e148c7cd800521ba0a7486a89d3002e190435a85d300ea439c03881cd0f4a41f439390e08003002431f8009000243642888f9b0006001486e89d3053a435400a901f023602c200ac003061a0abc02f886b0fe5000600a90d70006002400284d10106014c01980011fda191409b4001800a43742a3805d061a0abc000405d800a43741f4898524c21c3400490c300ca038a029c63100110056004800521ba14747cd8015053a435200ac015001214747cd850321b2016400290dd0e1a000c42c863110ca21ac87290e321ce1b943dd80f513da4984076860d20fa286c4e940158c8a002600290dd0012017486b80150006033c06490d909563e6a00ac0090c86017486b80530abe15841728fed0aba002400290dd00d2436406a8f9b03de07ac97490d52096081487183b5002a0e44055406980a6017486b85611fda01a47cd81230b76005a034c05d21ae010403680270139017600486330012001486e88071f36032c86c81ef21aa10642a24053800a43740298f9b00ba435c06590d9001207bc86a806d1c1e1cb42a2406188320f9a02ec00900a63e6c31e849e80a7002400290dd01aa201c06490d921ae000c02986330d71) (q (ReplayFast.packedGroup 5 0x1ec03a800700f2000c01980b5011200e407580810162022405380ab0ae600ac061815f18ba0022001c00f000a01e403d80ab00da000c05a809900d1000e03c800f014e01b48de8003074a004420c801521520364855401581b601e40558093002a005c06c909b217a42ec1df88891c2200a47064017a16a0a1c84c4015a172036485f401180f2029c0078419000e429484b8011050e42ba008c0a700f601d4500801a801f015c007807b00ea001c03c80170022005400c801f003a429a00fc07503aa008a00ac031002a07640308f90802b429c06a8f8e802301ec03a800f0022005401c4017800a029c05a827900f601d40e381cf039a005c42a801f0042183400c906280430064835401f9f7e18347e4401780f601d40e681cf038e001c03c80170032018a00bc01720c5006605a807900f602ac736806b007a006402a401da14a032c8554017a0ce032c830400f80f6003c05380ab255e016c0d4401590c20072007c00f0022001405a808900f601d400380790156007c4308855002a07540ec8f8d1f023e2c24280c51b56012400b80db1f1200a40134015801e004403d807500f2001c00f88610116022400a80b5000a029402c8855010202c4055806503a617a401085750cd602a406240219f92036c7e28889186608c471a401f8082074c0ea8062802301ec03c80ec801f01ec03c80a7240e03340078079000e020c430807b0022017c00ec07b0156016c05c81968023001c041886701bd003e003808310c20312006c0c101c201ca003c00700f202ac0c34007800a01ec066802c800b01e405380ab019a007400280bb0d7201f497f91cd237a004405b802f000e003a002c005019a011c021802100f201140194005803a007c04880cd008e010c010807b014e001403c80ab10aa0c6c4f58cd3001a00d45f3400d819a02f4379800d004901168828091019a011c021802100f6001403c80ab0176016c43080370396074402286f31f0203647c34045803e065c2ea8044803b03340238021003a012c041401d803a012e43080ba803b01e40558705012203340238043004201ec0538005003a012c480934110de013474b819d049501360cb9281088e0de2006c00d135a033406e80b7015a36cc4698490808f01e403d80a0808701ec03c80ef00f6021c010809100f2029c055808f003e010c066819700be01f40de9083089203f404b80b2804311340108091014e01ec84181bc80870244053807b0f1e06f2010c0b500f601e4050809100f6001405180b50072011c0f98071004217540214047815601ec002803900b6065a020c039007e01640ec8f871f02032c7c1403f8a62) (ReplayFast.packedGroup 3 0x15c0008865017202d403d802d0002219405d400180060254001800110ce02fa000c003000e01e403d80ab0012020c0058033000a0002005c53114261854071400180f60002004c00900da000c03380d2801301ec03c803b000601f40039248800b073c01b4003814e0024001807b00ea001406681a304f1002603c807b001e00fc26c80128007003c03d807500f2029c0558003140227ac006800903e62f9c005400d80f2029c007841910aa0f9c4f58a0100f601d400280ab00fe02045f380cd04b6003437940098006219c04f808d001e01e40538a0100f601d401c857300ba1af40614003801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35019 : (runProg 6 (evenMask 217) (s35019,get4 s35019 0) p35019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h79 h80 h103 h108 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s35019 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2939 113),Z6971,(R u1 Z3 1)⟩,⟨Z715,Z3824,Z715,Z715⟩,⟨Z1440,Z4832,Z1440,Z1440⟩,⟨(R u108 Z2176 108),Z5666,(R u108 Z2176 108),(R u108 Z2176 108)⟩⟩,⟨⟨(R u20 Z158 20),(R u126 (R Z3207 u125 125) 126),Z7310,(R u20 Z158 20)⟩,⟨(R u20 Z995 20),Z4047,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u16 Z1623 16),Z4984,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2359 109),Z6038,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z332,Z3382,Z7529,Z332⟩,⟨Z1175,Z4351,Z1175,Z1175⟩,⟨(R Z1840 u44 44),Z5126,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2556 113),Z6399,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z492,Z3619,Z7706,Z492⟩,⟨Z1304,Z4654,Z1304,Z1304⟩,⟨(R u103 Z2016 103),Z5502,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2819 103),Z6754,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3017,Z7084,(R u65 Z29 65)⟩,⟨(R u16 (R u15 Z786 15) 16),Z3861,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u29 Z1481 29),Z4858,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2241,Z5713,Z2241,Z2241⟩⟩,⟨⟨(R Z192 u84 84),Z3274,Z7341,(R Z192 u84 84)⟩,⟨(R u20 Z1015 20),Z4094,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R Z1658 u80 80),Z5008,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6115,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z363,Z3463,Z7560,Z363⟩,⟨Z1199,Z4450,Z1199,Z1199⟩,⟨(R u108 Z1861 108),Z5151,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2605 113),Z6462,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3671,Z7789,(R u15 Z518 15)⟩,⟨Z1343,Z4718,Z1343,Z1343⟩,⟨Z2046,Z5535,Z2046,Z2046⟩,⟨Z2843,Z6800,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3037,Z7178,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3978,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),Z4906,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 Z2286 108),Z5756,(R u108 Z2286 108),(R u108 Z2286 108)⟩⟩,⟨⟨Z268,(R u126 (R u124 Z3302 124) 126),Z7390,Z268⟩,⟨Z1117,Z4143,Z1117,Z1117⟩,⟨Z1737,Z5046,Z1737,Z1737⟩,⟨(R u49 Z2505 49),Z6194,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z389,Z3531,Z7611,Z389⟩,⟨Z1215,Z4520,Z1215,Z1215⟩,⟨Z1931,Z5186,Z1931,Z1931⟩,⟨(R u124 Z2671 124),Z6538,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z563 u79 79),Z3718,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1370,Z4753,Z1370,Z1370⟩,⟨(R u103 Z2063 103),Z5593,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2860,Z6831,Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u124 (R u108 Z3092 108) 124),Z7238,(R u1 Z102 1)⟩,⟨(R u20 Z941 20),Z4010,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z4960,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2319 109),Z5966,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z291,Z3326,Z7508,Z291⟩,⟨Z1142,Z4174,Z1142,Z1142⟩,⟨(R u103 Z1808 103),Z5104,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2522,Z6278,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z446 65),Z3575,Z7651,(R u65 Z446 65)⟩,⟨Z1247,Z4553,Z1247,Z1247⟩,⟨Z1963,Z5455,Z1963,Z1963⟩,⟨(R u126 Z2769 126),Z6658,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u108 Z595 108),Z3765,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1407,Z4806,Z1407,Z1407⟩,⟨(R u109 Z2121 109),Z5632,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2880,Z6873,Z2880,Z2880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2970 u60 60),Z6988,(R u1 Z15 1)⟩,⟨(R Z721 u80 80),Z3830,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u124 Z1446 124),Z4838,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2187,Z5675,Z2187,Z2187⟩⟩,⟨⟨Z163,Z3216,Z7315,Z163⟩,⟨(R u20 Z999 20),Z4052,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1628,Z4990,Z1628,Z1628⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6054,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u103 Z345 103),Z3417,Z7540,(R u103 Z345 103)⟩,⟨Z1180,Z4366,Z1180,Z1180⟩,⟨(R u108 Z1849 108),Z5132,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2576 49),Z6410,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z499,Z3635,Z7729,Z499⟩,⟨Z1316,Z4659,Z1316,Z1316⟩,⟨(R u103 Z2024 103),Z5512,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2823 103),Z6760,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3022 u60 60),Z7089,(R u65 Z34 65)⟩,⟨(R u16 Z790 16),Z3880,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1486 93),Z4869,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2272 108),Z5720,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3290 u60 60) u62 62),Z7345,(R u65 Z221 65)⟩,⟨(R u29 Z1051 29),Z4103,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5016,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u16 Z2451 16),Z6130,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R u16 Z367 16),Z3472,Z7572,(R u16 Z367 16)⟩,⟨Z1203,Z4471,Z1203,Z1203⟩,⟨Z1867,Z5158,Z1867,Z1867⟩,⟨(R u113 Z2615 113),Z6482,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3677,Z7808,(R u15 Z525 15)⟩,⟨Z1348,Z4736,Z1348,Z1348⟩,⟨Z2050,Z5546,Z2050,Z2050⟩,⟨Z2847,Z6807,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3080 124),Z7202,(R u65 Z69 65)⟩,⟨(R u20 Z894 20),Z3991,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1528 93),Z4910,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2298 45),Z5798,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z275,(R u126 Z3306 126),Z7492,Z275⟩,⟨Z1121,Z4148,Z1121,Z1121⟩,⟨Z1760,Z5088,Z1760,Z1760⟩,⟨(R u113 Z2509 113),Z6214,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z398,Z3538,Z7629,Z398⟩,⟨(R u20 Z1219 20),Z4531,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1940,Z5422,Z1940,Z1940⟩,⟨Z2705,Z6554,Z2705,Z2705⟩⟩,⟨⟨Z567,Z3724,Z567,Z567⟩,⟨Z1382,Z4757,Z1382,Z1382⟩,⟨Z2067,Z5601,Z2067,Z2067⟩,⟨Z2865,Z6837,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z3096 124),Z7245,(R u65 Z116 65)⟩,⟨Z981,Z4016,Z981,Z981⟩,⟨(R u29 Z1566 29),Z4966,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2326 109),Z5986,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z295,Z3335,Z7512,Z295⟩,⟨Z1146,Z4187,Z1146,Z1146⟩,⟨Z1818,Z5109,Z1818,Z1818⟩,⟨(R u49 Z2528 49),Z6354,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z462,Z3582,Z7675,Z462⟩,⟨Z1251,Z4576,Z1251,Z1251⟩,⟨Z1972,Z5464,Z1972,Z1972⟩,⟨(R u126 Z2775 126),Z6674,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z605,Z3774,Z605,Z605⟩,⟨Z1411,Z4812,Z1411,Z1411⟩,⟨Z2156,Z5638,Z2156,Z2156⟩,⟨Z2884,Z6918,Z2884,Z2884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 (R u124 Z2983 124) 126),Z7015,(R u65 Z21 65)⟩,⟨(R u16 (R u15 Z778 15) 16),Z3848,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u124 Z1455 124),Z4844,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2212 u44 44),Z5692,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨Z178,(R Z3258 u125 125),Z7319,Z178⟩,⟨(R u20 Z1003 20),Z4074,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1643,Z4997,Z1643,Z1643⟩,⟨(R u45 Z2383 45),Z6070,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u16 Z355 16),Z3432,Z7544,(R u16 Z355 16)⟩,⟨Z1184,Z4402,Z1184,Z1184⟩,⟨(R u108 Z1853 108),Z5138,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2586 49),Z6430,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z504,Z3642,Z7743,Z504⟩,⟨Z1323,Z4679,Z1323,Z1323⟩,⟨(R u103 Z2028 103),Z5520,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2830 103),Z6769,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3028 124),Z7094,(R u1 Z39 1)⟩,⟨(R u16 Z794 16),Z3884,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1491 93),Z4885,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5733,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩⟩,⟨⟨Z244,(R u126 Z3294 126),Z7358,Z244⟩,⟨Z1091,Z4117,Z1091,Z1091⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5023,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u108 Z2467 108),Z6146,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u16 Z371 16),Z3500,Z7578,(R u16 Z371 16)⟩,⟨(R u20 Z1207 20),Z4495,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u109 Z1906 109),Z5164,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,Z6494,Z2628,Z2628⟩⟩,⟨⟨Z536,Z3691,Z7836,Z536⟩,⟨Z1355,Z4740,Z1355,Z1355⟩,⟨(R Z2055 u39 39),Z5554,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2851,Z6818,Z2851,Z2851⟩⟩⟩,⟨⟨⟨Z88,(R u124 (R u108 Z3084 108) 124),Z7207,Z88⟩,⟨Z926,Z3996,Z926,Z926⟩,⟨(R u93 Z1532 93),Z4915,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2306 45),Z5810,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z282,Z3310,Z7497,Z282⟩,⟨Z1131,Z4162,Z1131,Z1131⟩,⟨Z1765,Z5092,Z1765,Z1765⟩,⟨(R u113 Z2513 113),Z6239,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3563,Z7637,(R Z403 u80 80)⟩,⟨Z1230,Z4535,Z1230,Z1230⟩,⟨Z1947,Z5434,Z1947,Z1947⟩,⟨(R u113 Z2720 113),Z6582,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z573,Z3738,Z573,Z573⟩,⟨Z1386,Z4762,Z1386,Z1386⟩,⟨Z2072,Z5608,Z2072,Z2072⟩,⟨Z2869,Z6842,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u45 (R u29 Z3121 29) 45),Z7251,(R u65 Z126 65)⟩,⟨(R Z985 u84 84),Z4027,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1580 93),Z4970,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2331 45),Z6006,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z299,Z3352,Z7517,Z299⟩,⟨Z1155,Z4326,Z1155,Z1155⟩,⟨Z1824,Z5115,Z1824,Z1824⟩,⟨Z2548,Z6362,Z2548,Z2548⟩⟩,⟨⟨Z472,Z3593,Z7684,Z472⟩,⟨(R u29 Z1255 29),Z4599,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z5472,Z1976,Z1976⟩,⟨Z2783,Z6719,Z2783,Z2783⟩⟩,⟨⟨(R Z612 u80 80),Z3799,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u20 Z1415 20),Z4820,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2160 u44 44),Z5649,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2890,Z6949,Z2890,Z2890⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z2990 126),Z7054,(R u65 Z25 65)⟩,⟨(R u16 (R u15 Z782 15) 16),Z3854,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u29 Z1473 29),Z4852,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2223 108),Z5708,(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨(R Z188 u84 84),(R Z3263 u125 125),Z7324,(R Z188 u84 84)⟩,⟨(R u20 Z1007 20),Z4082,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1654,Z5003,Z1654,Z1654⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6090,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩⟩,⟨⟨Z359,Z3454,Z7554,Z359⟩,⟨Z1195,Z4426,Z1195,Z1195⟩,⟨Z1857,Z5143,Z1857,Z1857⟩,⟨(R u49 Z2591 49),Z6446,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z509,Z3649,Z7761,Z509⟩,⟨Z1330,Z4695,Z1330,Z1330⟩,⟨Z2042,Z5527,Z2042,Z2042⟩,⟨Z2835,Z6793,Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3032 124),Z7165,(R u1 Z45 1)⟩,⟨(R u16 Z803 16),Z3892,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z4893,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u108 Z2281 108),Z5739,(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨Z262,Z3298,Z7376,Z262⟩,⟨Z1108,Z4134,Z1108,Z1108⟩,⟨Z1730,Z5037,Z1730,Z1730⟩,⟨(R u49 Z2490 49),Z6178,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z382,Z3512,Z7587,Z382⟩,⟨Z1211,Z4514,Z1211,Z1211⟩,⟨Z1925,Z5178,Z1925,Z1925⟩,⟨(R u124 Z2659 124),Z6514,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z559 u79 79),Z3710,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1359,Z4745,Z1359,Z1359⟩,⟨(R u103 Z2059 103),Z5577,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2856,Z6823,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u124 (R u108 Z3088 108) 124),Z7221,(R u1 Z92 1)⟩,⟨(R Z932 u84 84),Z4003,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z4954,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2314 109),Z5865,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z287,Z3320,Z7503,Z287⟩,⟨Z1135,Z4168,Z1135,Z1135⟩,⟨(R Z1791 u39 39),Z5097,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2517 113),Z6254,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3569,Z7643,(R u1 Z408 1)⟩,⟨Z1237,Z4540,Z1237,Z1237⟩,⟨Z1954,Z5445,Z1954,Z1954⟩,⟨Z2757,Z6618,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z582 16),Z3759,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1395,Z4799,Z1395,Z1395⟩,⟨Z2076,Z5613,Z2076,Z2076⟩,⟨Z2874,Z6857,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u126 Z3201 126),Z7285,(R u65 Z130 65)⟩,⟨(R u20 Z991 20),Z4034,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1592 93),Z4975,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2338 45),Z6022,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u15 Z317 15),Z3373,Z7522,(R u15 Z317 15)⟩,⟨Z1170,Z4334,Z1170,Z1170⟩,⟨Z1831,Z5120,Z1831,Z1831⟩,⟨(R u113 Z2552 113),Z6382,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z480,Z3613,Z7695,Z480⟩,⟨(R u93 Z1286 93),Z4606,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2009 103),Z5477,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2810 u39 39),Z6748,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z671,Z3816,Z671,Z671⟩,⟨(R u20 Z1424 20),Z4827,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u108 Z2165 108),Z5658,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2921 113),Z6958,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2942 u125 125),Z6974,(R u1 Z4 1)⟩,⟨(R Z718 u80 80),Z3826,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1442,Z4833,Z1442,Z1442⟩,⟨(R u108 Z2177 108),Z5667,(R u108 Z2177 108),(R u108 Z2177 108)⟩⟩,⟨⟨Z159,(R u126 (R Z3208 u125 125) 126),Z7311,Z159⟩,⟨(R u20 Z996 20),Z4048,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1624,Z4985,Z1624,Z1624⟩,⟨(R u109 Z2360 109),Z6046,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u103 Z333 103),Z3384,Z7530,(R u103 Z333 103)⟩,⟨Z1177,Z4352,Z1177,Z1177⟩,⟨(R u108 Z1846 108),Z5127,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2557 113),Z6402,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z496,Z3620,Z7722,Z496⟩,⟨Z1307,Z4655,Z1307,Z1307⟩,⟨(R u103 Z2021 103),Z5509,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2820,Z6755,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3018,Z7085,(R u65 Z30 65)⟩,⟨(R u16 (R u15 Z787 15) 16),Z3866,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4863,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u108 Z2269 108),Z5716,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨(R Z193 u84 84),Z3284,Z7342,(R Z193 u84 84)⟩,⟨Z1042,Z4095,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5011,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2420 109),Z6118,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u16 Z364 16),Z3464,Z7563,(R u16 Z364 16)⟩,⟨Z1200,Z4452,Z1200,Z1200⟩,⟨(R u108 Z1862 108),Z5152,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2612 113),Z6470,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3672,Z7803,(R u15 Z519 15)⟩,⟨Z1344,Z4719,Z1344,Z1344⟩,⟨Z2047,Z5537,Z2047,Z2047⟩,⟨Z2844,Z6802,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3042,Z7179,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3979,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),Z4907,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5775,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨Z269,(R u126 (R u124 Z3303 124) 126),Z7489,Z269⟩,⟨Z1118,Z4144,Z1118,Z1118⟩,⟨Z1751,Z5047,Z1751,Z1751⟩,⟨(R u113 Z2506 113),Z6198,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z391,Z3533,Z7622,Z391⟩,⟨Z1216,Z4526,Z1216,Z1216⟩,⟨Z1934,Z5189,Z1934,Z1934⟩,⟨(R Z2677 u84 84),Z6539,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z564 u79 79),Z3719,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1375,Z4754,Z1375,Z1375⟩,⟨(R u103 Z2064 103),Z5594,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2862,Z6833,Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u124 Z3093 124),Z7239,(R u1 Z103 1)⟩,⟨Z962,Z4012,Z962,Z962⟩,⟨(R u29 Z1557 29),Z4961,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2321 109),Z5974,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z292,Z3327,Z7509,Z292⟩,⟨Z1143,Z4175,Z1143,Z1143⟩,⟨(R u103 Z1809 103),Z5105,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2523 49),Z6286,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3577,Z7654,(R u65 Z447 65)⟩,⟨(R Z1248 u84 84),Z4554,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1966,Z5457,Z1966,Z1966⟩,⟨(R u126 Z2771 126),Z6662,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z599,Z3767,Z599,Z599⟩,⟨Z1408,Z4807,Z1408,Z1408⟩,⟨(R u109 Z2122 109),Z5633,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2881,Z6876,Z2881,Z2881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 (R u124 Z2973 124) 126),Z6993,(R u1 Z18 1)⟩,⟨Z722,Z3842,Z722,Z722⟩,⟨(R u124 Z1449 124),Z4839,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2189,Z5676,Z2189,Z2189⟩⟩,⟨⟨Z172,Z3234,Z7316,Z172⟩,⟨(R u20 Z1000 20),Z4062,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1637,Z4991,Z1637,Z1637⟩,⟨(R u109 Z2364 109),Z6058,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z347 u79 79),Z3424,Z7541,(R Z347 u79 79)⟩,⟨Z1181,Z4378,Z1181,Z1181⟩,⟨Z1850,Z5133,Z1850,Z1850⟩,⟨(R u49 Z2577 49),Z6414,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z501,Z3637,Z7733,Z501⟩,⟨Z1317,Z4671,Z1317,Z1317⟩,⟨(R u103 Z2025 103),Z5515,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2827 103),Z6762,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨Z35,(R Z3023 u60 60),Z7090,Z35⟩,⟨(R u16 Z791 16),Z3881,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1487 93),Z4871,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2273 108),Z5721,(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨(R u65 Z226 65),(R u126 (R u124 Z3291 124) 126),Z7347,(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),Z4104,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5017,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u16 Z2455 16),Z6131,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u16 Z368 16),Z3475,Z7574,(R u16 Z368 16)⟩,⟨Z1204,Z4491,Z1204,Z1204⟩,⟨Z1871,Z5159,Z1871,Z1871⟩,⟨(R u113 Z2616 113),Z6486,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u15 Z529 15),Z3679,Z7810,(R u15 Z529 15)⟩,⟨Z1349,Z4737,Z1349,Z1349⟩,⟨(R Z2051 u39 39),Z5547,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2848,Z6810,Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 (R u108 Z3081 108) 124),Z7203,(R u65 Z70 65)⟩,⟨(R u20 Z897 20),Z3992,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u93 Z1529 93),Z4911,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2299 45),Z5802,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z276,(R u124 Z3307 124),Z7493,Z276⟩,⟨Z1122,Z4150,Z1122,Z1122⟩,⟨Z1761,Z5089,Z1761,Z1761⟩,⟨(R u113 Z2510 113),Z6218,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3539,Z7633,(R Z400 u80 80)⟩,⟨(R u20 Z1220 20),Z4532,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1943,Z5426,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6562,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z568,Z3733,Z568,Z568⟩,⟨Z1383,Z4758,Z1383,Z1383⟩,⟨Z2069,Z5603,Z2069,Z2069⟩,⟨Z2866,Z6838,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 (R u108 Z3097 108) 124),Z7246,(R u65 Z117 65)⟩,⟨Z982,Z4022,Z982,Z982⟩,⟨(R u29 (R u15 Z1567 15) 29),Z4967,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5990,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z296,Z3337,Z7513,Z296⟩,⟨Z1147,Z4188,Z1147,Z1147⟩,⟨Z1819,Z5110,Z1819,Z1819⟩,⟨(R u49 Z2529 49),Z6355,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z465,Z3585,Z7677,Z465⟩,⟨(R Z1252 u84 84),Z4587,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z1973,Z5467,Z1973,Z1973⟩,⟨(R u126 Z2777 126),Z6678,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u108 Z606 108),Z3778,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1412,Z4813,Z1412,Z1412⟩,⟨(R Z2157 u44 44),Z5639,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2885,Z6946,Z2885,Z2885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 (R u124 Z2984 124) 126),Z7026,(R u65 Z22 65)⟩,⟨(R u16 (R u15 Z779 15) 16),Z3850,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u124 Z1458 124),Z4845,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u108 Z2217 108),Z5693,(R u108 Z2217 108),(R u108 Z2217 108)⟩⟩,⟨⟨Z180,(R Z3259 u125 125),Z7320,Z180⟩,⟨(R u20 Z1004 20),Z4078,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1647,Z4998,Z1647,Z1647⟩,⟨(R u45 Z2385 45),Z6078,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z356,Z3437,Z7545,Z356⟩,⟨Z1187,Z4404,Z1187,Z1187⟩,⟨Z1854,Z5139,Z1854,Z1854⟩,⟨(R u49 Z2587 49),Z6434,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z506,Z3644,Z7744,Z506⟩,⟨Z1327,Z4691,Z1327,Z1327⟩,⟨(R u103 Z2029 103),Z5521,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2831,Z6770,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3029 124),Z7114,(R u1 Z40 1)⟩,⟨(R u16 Z795 16),Z3885,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1493 93),Z4888,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5734,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩⟩,⟨⟨Z247,(R u124 Z3295 124),Z7364,Z247⟩,⟨Z1095,Z4119,Z1095,Z1095⟩,⟨Z1712,Z5024,Z1712,Z1712⟩,⟨(R u108 Z2472 108),Z6150,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z372,Z3501,Z7580,Z372⟩,⟨(R u20 Z1208 20),Z4496,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5173,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u20 Z2641 20),Z6498,(R u20 Z2641 20),(R u20 Z2641 20)⟩⟩,⟨⟨Z541,Z3696,Z7844,Z541⟩,⟨Z1356,Z4741,Z1356,Z1356⟩,⟨Z2056,Z5567,Z2056,Z2056⟩,⟨Z2852,Z6819,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3085 124),Z7209,(R u1 Z89 1)⟩,⟨Z927,Z3998,Z927,Z927⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4916,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2309 45),Z5813,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z284,Z3317,Z7500,Z284⟩,⟨Z1132,Z4163,Z1132,Z1132⟩,⟨(R Z1787 u39 39),Z5093,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2514 113),Z6242,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3564,Z7638,(R Z404 u80 80)⟩,⟨Z1231,Z4536,Z1231,Z1231⟩,⟨Z1948,Z5436,Z1948,Z1948⟩,⟨(R Z2731 u125 125),Z6606,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u16 Z576 16),Z3739,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1388,Z4763,Z1388,Z1388⟩,⟨Z2073,Z5610,Z2073,Z2073⟩,⟨Z2870,Z6847,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u45 (R u29 Z3125 29) 45),Z7257,(R u65 Z127 65)⟩,⟨(R Z986 u84 84),Z4030,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1581 93),Z4972,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2333 45),Z6010,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z300,Z3353,Z7518,Z300⟩,⟨Z1158,Z4328,Z1158,Z1158⟩,⟨Z1825,Z5116,Z1825,Z1825⟩,⟨(R u113 Z2549 113),Z6366,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z475,Z3594,Z7688,Z475⟩,⟨(R u29 Z1260 29),Z4602,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2004 103),Z5474,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2787,Z6720,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3800,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1416,Z4821,Z1416,Z1416⟩,⟨Z2161,Z5653,Z2161,Z2161⟩,⟨Z2891,Z6950,Z2891,Z2891⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 Z2991 126),Z7056,(R u65 Z26 65)⟩,⟨(R u16 (R u15 Z783 15) 16),Z3855,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 Z1474 29),Z4853,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2224 108),Z5710,(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨Z189,Z3264,Z7326,Z189⟩,⟨(R u20 Z1008 20),Z4084,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1655 u80 80),Z5005,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6098,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩⟩,⟨⟨Z360,Z3455,Z7555,Z360⟩,⟨Z1196,Z4427,Z1196,Z1196⟩,⟨(R u108 Z1858 108),Z5144,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2602 113),Z6450,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z510,Z3651,Z7770,Z510⟩,⟨Z1333,Z4696,Z1333,Z1333⟩,⟨Z2043,Z5528,Z2043,Z2043⟩,⟨Z2840,Z6794,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3033 124),Z7174,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3974,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),Z4894,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5742,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩⟩,⟨⟨Z263,Z3299,Z7384,Z263⟩,⟨Z1111,Z4135,Z1111,Z1111⟩,⟨Z1734,Z5038,Z1734,Z1734⟩,⟨(R u49 Z2496 49),Z6182,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z383,Z3527,Z7589,Z383⟩,⟨(R u20 Z1212 20),Z4515,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1927,Z5179,Z1927,Z1927⟩,⟨Z2660,Z6518,Z2660,Z2660⟩⟩,⟨⟨(R Z560 u79 79),Z3712,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1360,Z4746,Z1360,Z1360⟩,⟨(R u103 Z2060 103),Z5580,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2857,Z6828,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u124 Z3089 124),Z7227,(R u1 Z99 1)⟩,⟨(R Z933 u84 84),Z4006,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1553,Z4955,Z1553,Z1553⟩,⟨(R u109 Z2315 109),Z5954,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z288,Z3321,Z7504,Z288⟩,⟨Z1137,Z4170,Z1137,Z1137⟩,⟨(R u103 Z1796 103),Z5098,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2518 113),Z6258,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3570,Z7644,(R u65 Z434 65)⟩,⟨Z1241,Z4550,Z1241,Z1241⟩,⟨Z1957,Z5449,Z1957,Z1957⟩,⟨(R u126 Z2762 126),Z6622,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z589 u44 44),Z3761,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1400,Z4802,Z1400,Z1400⟩,⟨Z2082,Z5616,Z2082,Z2082⟩,⟨Z2877,Z6858,Z2877,Z2877⟩⟩⟩,⟨⟨⟨Z139,(R u126 Z3202 126),Z7307,Z139⟩,⟨(R u20 Z992 20),Z4035,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u93 Z1594 93),Z4978,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2356 109),Z6026,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3375,Z7523,(R Z323 u39 39)⟩,⟨Z1171,Z4336,Z1171,Z1171⟩,⟨Z1834,Z5121,Z1834,Z1834⟩,⟨(R u113 Z2553 113),Z6386,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z486,Z3614,Z7696,Z486⟩,⟨(R u93 Z1287 93),Z4608,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2010 103),Z5489,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2816 103),Z6750,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u16 Z682 16),Z3817,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u20 Z1427 20),Z4828,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u108 Z2166 108),Z5659,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2927 113),Z6960,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2946,Z6982,(R u1 Z5 1)⟩,⟨(R Z719 u80 80),Z3827,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u124 Z1443 124),Z4834,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2178 108),Z5668,(R u108 Z2178 108),(R u108 Z2178 108)⟩⟩,⟨⟨(R u20 Z160 20),(R u126 (R Z3209 u125 125) 126),Z7312,(R u20 Z160 20)⟩,⟨(R u20 Z997 20),Z4050,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u16 Z1625 16),Z4986,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6047,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u103 Z336 103),Z3385,Z7531,(R u103 Z336 103)⟩,⟨Z1178,Z4354,Z1178,Z1178⟩,⟨Z1847,Z5128,Z1847,Z1847⟩,⟨(R u113 Z2558 113),Z6403,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z497,Z3632,Z7723,Z497⟩,⟨Z1309,Z4656,Z1309,Z1309⟩,⟨(R u103 Z2022 103),Z5510,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2821 103),Z6756,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3020 u60 60),Z7086,(R u65 Z31 65)⟩,⟨(R u16 Z788 16),Z3868,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1484 93),Z4864,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2270 108),Z5718,(R u108 Z2270 108),(R u108 Z2270 108)⟩⟩,⟨⟨Z194,(R (R Z3287 u60 60) u62 62),Z7343,Z194⟩,⟨(R u29 Z1044 29),Z4100,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5012,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6122,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z365,Z3465,Z7567,Z365⟩,⟨Z1201,Z4466,Z1201,Z1201⟩,⟨Z1863,Z5153,Z1863,Z1863⟩,⟨(R u113 Z2613 113),Z6474,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z522,Z3674,Z7804,Z522⟩,⟨Z1345,Z4720,Z1345,Z1345⟩,⟨Z2048,Z5538,Z2048,Z2048⟩,⟨Z2845,Z6805,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3044,Z7180,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3980,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1508 29),Z4908,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z5779,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩⟩,⟨⟨Z270,(R u126 Z3304 126),Z7490,Z270⟩,⟨Z1119,Z4146,Z1119,Z1119⟩,⟨Z1756,Z5050,Z1756,Z1756⟩,⟨(R u113 Z2507 113),Z6202,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z392,Z3534,Z7625,Z392⟩,⟨Z1217,Z4527,Z1217,Z1217⟩,⟨Z1936,Z5420,Z1936,Z1936⟩,⟨Z2681,Z6546,Z2681,Z2681⟩⟩,⟨⟨Z565,Z3721,Z565,Z565⟩,⟨Z1380,Z4755,Z1380,Z1380⟩,⟨(R u103 Z2065 103),Z5598,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2863,Z6835,Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 (R u108 Z3094 108) 124),Z7240,(R u1 Z104 1)⟩,⟨Z979,Z4014,Z979,Z979⟩,⟨(R u29 Z1564 29),Z4962,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2322 109),Z5978,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z293,Z3328,Z7510,Z293⟩,⟨Z1144,Z4176,Z1144,Z1144⟩,⟨(R u103 Z1810 103),Z5106,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2524 49),Z6350,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z455,Z3578,Z7661,Z455⟩,⟨(R Z1249 u84 84),Z4556,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1969,Z5459,Z1969,Z1969⟩,⟨Z2773,Z6666,Z2773,Z2773⟩⟩,⟨⟨(R u108 Z600 108),Z3771,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1409,Z4808,Z1409,Z1409⟩,⟨Z2133,Z5634,Z2133,Z2133⟩,⟨Z2882,Z6887,Z2882,Z2882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z2976 124),Z7010,(R u65 Z19 65)⟩,⟨(R u16 (R u15 Z729 15) 16),Z3843,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1451,Z4840,Z1451,Z1451⟩,⟨Z2209,Z5679,Z2209,Z2209⟩⟩,⟨⟨Z174,Z3235,Z7317,Z174⟩,⟨(R u20 Z1001 20),Z4066,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1639,Z4992,Z1639,Z1639⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6062,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z353,Z3427,Z7542,Z353⟩,⟨Z1182,Z4380,Z1182,Z1182⟩,⟨Z1851,Z5134,Z1851,Z1851⟩,⟨(R u49 Z2578 49),Z6418,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z502,Z3639,Z7735,Z502⟩,⟨Z1321,Z4674,Z1321,Z1321⟩,⟨(R u103 Z2026 103),Z5516,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2828,Z6763,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3024 u60 60),Z7092,(R u1 Z36 1)⟩,⟨(R u16 Z792 16),Z3882,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1489 93),Z4872,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5724,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩⟩,⟨⟨(R u65 Z227 65),(R u126 Z3292 126),Z7354,(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),Z4106,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5020,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2456 u44 44),Z6134,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z369,Z3495,Z7575,Z369⟩,⟨Z1205,Z4493,Z1205,Z1205⟩,⟨(R u45 Z1879 45),Z5160,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2617 113),Z6490,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3689,Z7811,(R u15 Z530 15)⟩,⟨Z1353,Z4738,Z1353,Z1353⟩,⟨(R Z2052 u39 39),Z5550,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2849,Z6812,Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 Z3082 124),Z7204,(R u65 Z71 65)⟩,⟨(R u20 Z898 20),Z3994,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4912,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2302 45),Z5803,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z277,(R u124 Z3308 124),Z7495,Z277⟩,⟨Z1124,Z4152,Z1124,Z1124⟩,⟨Z1762,Z5090,Z1762,Z1762⟩,⟨(R u113 Z2511 113),Z6226,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3540,Z7634,(R Z401 u80 80)⟩,⟨Z1221,Z4533,Z1221,Z1221⟩,⟨Z1945,Z5427,Z1945,Z1945⟩,⟨(R u113 Z2713 113),Z6566,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3735,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1384,Z4759,Z1384,Z1384⟩,⟨Z2070,Z5604,Z2070,Z2070⟩,⟨Z2867,Z6839,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 (R u108 Z3098 108) 124),Z7248,(R u65 Z118 65)⟩,⟨(R Z983 u84 84),Z4023,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1568 29),Z4968,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2329,Z5994,Z2329,Z2329⟩⟩,⟨⟨Z297,Z3339,Z7514,Z297⟩,⟨Z1148,Z4314,Z1148,Z1148⟩,⟨Z1821,Z5111,Z1821,Z1821⟩,⟨(R u49 Z2530 49),Z6358,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z466,Z3589,Z7680,Z466⟩,⟨(R Z1253 u84 84),Z4595,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z1974,Z5468,Z1974,Z1974⟩,⟨(R u126 Z2778 126),Z6682,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u108 Z607 108),Z3793,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1413,Z4815,Z1413,Z1413⟩,⟨(R Z2158 u44 44),Z5643,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2887,Z6947,Z2887,Z2887⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 (R u124 Z2985 124) 126),Z7029,(R u65 Z23 65)⟩,⟨(R u16 (R u15 Z780 15) 16),Z3852,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u29 Z1469 29),Z4849,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2219 108),Z5698,(R u108 Z2219 108),(R u108 Z2219 108)⟩⟩,⟨⟨Z182,(R Z3260 u125 125),Z7321,Z182⟩,⟨(R u20 Z1005 20),Z4079,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1650,Z5001,Z1650,Z1650⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6082,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩⟩,⟨⟨Z357,Z3451,Z7552,Z357⟩,⟨Z1192,Z4418,Z1192,Z1192⟩,⟨(R u108 Z1855 108),Z5141,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2589 49),Z6438,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z507,Z3645,Z7747,Z507⟩,⟨Z1328,Z4692,Z1328,Z1328⟩,⟨Z2030,Z5522,Z2030,Z2030⟩,⟨(R u103 Z2832 103),Z6771,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3030 124),Z7129,(R u1 Z42 1)⟩,⟨(R u16 Z796 16),Z3886,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1494 93),Z4889,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u108 Z2279 108),Z5737,(R u108 Z2279 108),(R u108 Z2279 108)⟩⟩,⟨⟨Z255,(R u124 Z3296 124),Z7371,Z255⟩,⟨Z1105,Z4130,Z1105,Z1105⟩,⟨Z1723,Z5025,Z1723,Z1723⟩,⟨(R u108 Z2478 108),Z6154,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u16 Z373 16),Z3503,Z7582,(R u16 Z373 16)⟩,⟨Z1209,Z4510,Z1209,Z1209⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5174,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u20 Z2647 20),Z6502,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z546,Z3707,Z7846,Z546⟩,⟨Z1357,Z4742,Z1357,Z1357⟩,⟨(R u103 Z2057 103),Z5572,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2854,Z6820,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u124 (R u108 Z3086 108) 124),Z7215,(R u1 Z90 1)⟩,⟨(R Z930 u84 84),Z3999,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1534 93),Z4917,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5846,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨Z285,Z3318,Z7501,Z285⟩,⟨Z1133,Z4164,Z1133,Z1133⟩,⟨(R Z1788 u39 39),Z5095,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2515 113),Z6246,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3566,Z7640,(R Z405 u80 80)⟩,⟨Z1235,Z4538,Z1235,Z1235⟩,⟨Z1949,Z5438,Z1949,Z1949⟩,⟨Z2734,Z6610,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z577 16),Z3756,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1391,Z4764,Z1391,Z1391⟩,⟨Z2074,Z5611,Z2074,Z2074⟩,⟨Z2872,Z6848,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u126 Z3195 126),Z7259,(R u65 Z128 65)⟩,⟨Z988,Z4031,Z988,Z988⟩,⟨(R u93 Z1583 93),Z4973,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2334 45),Z6014,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u15 Z308 15),Z3359,Z7520,(R u15 Z308 15)⟩,⟨Z1167,Z4332,Z1167,Z1167⟩,⟨Z1828,Z5117,Z1828,Z1828⟩,⟨(R u113 Z2550 113),Z6370,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z476,Z3595,Z7689,Z476⟩,⟨(R u29 Z1261 29),Z4603,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2006 103),Z5475,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2796,Z6723,Z2796,Z2796⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3801,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u20 Z1418 20),Z4822,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2162 u44 44),Z5654,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2893,Z6951,Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2999,Z7082,(R u65 Z27 65)⟩,⟨(R u16 (R u15 Z784 15) 16),Z3856,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 Z1477 29),Z4854,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2230,Z5711,Z2230,Z2230⟩⟩,⟨⟨(R Z190 u84 84),Z3272,Z7330,(R Z190 u84 84)⟩,⟨(R u20 Z1009 20),Z4087,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1656 u80 80),Z5006,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6106,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u16 Z361 16),Z3456,Z7556,(R u16 Z361 16)⟩,⟨Z1197,Z4428,Z1197,Z1197⟩,⟨(R u108 Z1859 108),Z5147,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2603 113),Z6454,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z511,Z3652,Z7771,Z511⟩,⟨Z1335,Z4706,Z1335,Z1335⟩,⟨Z2044,Z5532,Z2044,Z2044⟩,⟨Z2841,Z6795,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3034 124),Z7175,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3975,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),Z4897,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5743,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨Z264,Z3300,Z7386,Z264⟩,⟨Z1114,Z4136,Z1114,Z1114⟩,⟨Z1735,Z5042,Z1735,Z1735⟩,⟨(R u49 Z2498 49),Z6186,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z385,Z3528,Z7597,Z385⟩,⟨(R u20 Z1213 20),Z4516,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1928,Z5182,Z1928,Z1928⟩,⟨(R u124 Z2662 124),Z6534,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z561 u79 79),Z3715,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1368,Z4747,Z1368,Z1368⟩,⟨(R u103 Z2061 103),Z5588,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2858,Z6829,Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 (R u108 Z3090 108) 124),Z7232,(R u1 Z100 1)⟩,⟨Z934,Z4007,Z934,Z934⟩,⟨(R u29 Z1554 29),Z4956,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2317 109),Z5958,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z289,Z3323,Z7506,Z289⟩,⟨Z1138,Z4171,Z1138,Z1138⟩,⟨(R u103 Z1797 103),Z5101,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2519 113),Z6270,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3572,Z7646,(R u65 Z440 65)⟩,⟨Z1242,Z4551,Z1242,Z1242⟩,⟨Z1961,Z5450,Z1961,Z1961⟩,⟨Z2764,Z6626,Z2764,Z2764⟩⟩,⟨⟨Z593,Z3762,Z593,Z593⟩,⟨Z1403,Z4803,Z1403,Z1403⟩,⟨(R u45 Z2084 45),Z5618,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2878,Z6862,Z2878,Z2878⟩⟩⟩,⟨⟨⟨Z141,(R u126 (R Z3205 u125 125) 126),Z7308,Z141⟩,⟨(R u20 Z993 20),Z4036,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1604 u79 79),Z4980,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2357 109),Z6030,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z329,Z3376,Z7525,Z329⟩,⟨Z1172,Z4347,Z1172,Z1172⟩,⟨Z1837,Z5122,Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z6394,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z488,Z3615,Z7699,Z488⟩,⟨(R u93 Z1292 93),Z4619,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2011 103),Z5494,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2817,Z6751,Z2817,Z2817⟩⟩,⟨⟨(R Z696 u13 13),Z3818,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u20 Z1430 20),Z4829,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u108 Z2173 108),Z5662,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2928 113),Z6963,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z2968 u60 60) u62 62),Z6984,(R u1 Z8 1)⟩,⟨(R Z720 u80 80),Z3829,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1445,Z4837,Z1445,Z1445⟩,⟨Z2182,Z5671,Z2182,Z2182⟩⟩,⟨⟨(R u20 Z161 20),Z3211,Z7314,(R u20 Z161 20)⟩,⟨(R u20 Z998 20),Z4051,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u16 Z1626 16),Z4987,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2362 109),Z6050,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3390,Z7533,(R u103 Z342 103)⟩,⟨Z1179,Z4356,Z1179,Z1179⟩,⟨Z1848,Z5129,Z1848,Z1848⟩,⟨Z2575,Z6406,Z2575,Z2575⟩⟩,⟨⟨Z498,Z3633,Z7725,Z498⟩,⟨Z1310,Z4658,Z1310,Z1310⟩,⟨(R u103 Z2023 103),Z5511,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2822,Z6758,Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3021 u60 60),Z7087,(R u65 Z32 65)⟩,⟨(R u16 Z789 16),Z3875,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1485 93),Z4867,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5719,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3289 u60 60),Z7344,(R u1 Z195 1)⟩,⟨(R u29 Z1050 29),Z4102,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5015,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,Z6126,Z2435,Z2435⟩⟩,⟨⟨Z366,Z3467,Z7570,Z366⟩,⟨(R u20 Z1202 20),Z4470,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u108 Z1864 108),Z5156,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2614 113),Z6478,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3675,Z7807,(R u15 Z524 15)⟩,⟨Z1347,Z4733,Z1347,Z1347⟩,⟨Z2049,Z5545,Z2049,Z2049⟩,⟨Z2846,Z6806,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3051,Z7182,(R u65 Z68 65)⟩,⟨Z883,Z3990,Z883,Z883⟩,⟨(R u93 Z1527 93),Z4909,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u108 Z2290 108),Z5782,(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨Z273,(R u126 Z3305 126),Z7491,Z273⟩,⟨Z1120,Z4147,Z1120,Z1120⟩,⟨Z1759,Z5053,Z1759,Z1759⟩,⟨(R u113 Z2508 113),Z6210,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z395,Z3536,Z7626,Z395⟩,⟨(R u20 Z1218 20),Z4528,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1937,Z5421,Z1937,Z1937⟩,⟨(R u49 Z2682 49),Z6550,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z566 16),Z3722,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1381,Z4756,Z1381,Z1381⟩,⟨(R u103 Z2066 103),Z5599,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2864,Z6836,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 (R u108 Z3095 108) 124),Z7242,(R u65 Z115 65)⟩,⟨Z980,Z4015,Z980,Z980⟩,⟨(R u29 (R u15 Z1565 15) 29),Z4965,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2324 109),Z5982,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z294,Z3333,Z7511,Z294⟩,⟨Z1145,Z4186,Z1145,Z1145⟩,⟨Z1815,Z5108,Z1815,Z1815⟩,⟨(R u49 Z2525 49),Z6351,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z459,Z3579,Z7662,Z459⟩,⟨(R Z1250 u84 84),Z4572,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z1971,Z5460,Z1971,Z1971⟩,⟨(R u126 Z2774 126),Z6670,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u108 Z601 108),Z3773,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1410,Z4809,Z1410,Z1410⟩,⟨Z2136,Z5637,Z2136,Z2136⟩,⟨Z2883,Z6903,Z2883,Z2883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 Z2979 126),Z7011,(R u65 Z20 65)⟩,⟨(R u15 (R Z750 u13 13) 15),Z3847,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u124 Z1452 124),Z4843,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2211 u44 44),Z5688,(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨Z176,Z3237,Z7318,Z176⟩,⟨(R u20 Z1002 20),Z4070,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1641,Z4993,Z1641,Z1641⟩,⟨Z2382,Z6066,Z2382,Z2382⟩⟩,⟨⟨Z354,Z3430,Z7543,Z354⟩,⟨Z1183,Z4396,Z1183,Z1183⟩,⟨(R u108 Z1852 108),Z5137,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2579 49),Z6426,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z503,Z3641,Z7742,Z503⟩,⟨Z1322,Z4675,Z1322,Z1322⟩,⟨(R u103 Z2027 103),Z5517,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2829 103),Z6768,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3026 124),Z7093,(R u1 Z37 1)⟩,⟨(R u16 Z793 16),Z3883,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1490 93),Z4875,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2275 108),Z5732,(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨(R u65 Z233 65),(R u126 Z3293 126),Z7356,(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),Z4107,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5022,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u108 Z2466 108),Z6138,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u16 Z370 16),Z3496,Z7577,(R u16 Z370 16)⟩,⟨(R u20 Z1206 20),Z4494,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5161,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2626,Z6491,Z2626,Z2626⟩⟩,⟨⟨(R u15 Z531 15),Z3690,Z7835,(R u15 Z531 15)⟩,⟨Z1354,Z4739,Z1354,Z1354⟩,⟨(R Z2053 u39 39),Z5552,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2850,Z6817,Z2850,Z2850⟩⟩⟩,⟨⟨⟨Z87,(R u124 Z3083 124),Z7205,Z87⟩,⟨Z908,Z3995,Z908,Z908⟩,⟨(R u93 Z1531 93),Z4914,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2303 45),Z5807,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z281,(R u124 Z3309 124),Z7496,Z281⟩,⟨Z1125,Z4156,Z1125,Z1125⟩,⟨Z1763,Z5091,Z1763,Z1763⟩,⟨(R u113 Z2512 113),Z6238,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z402,Z3542,Z7635,Z402⟩,⟨Z1229,Z4534,Z1229,Z1229⟩,⟨Z1946,Z5433,Z1946,Z1946⟩,⟨(R u113 Z2714 113),Z6578,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z571 16),Z3737,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1385,Z4761,Z1385,Z1385⟩,⟨Z2071,Z5607,Z2071,Z2071⟩,⟨Z2868,Z6840,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3100 124),Z7249,(R u65 Z125 65)⟩,⟨(R Z984 u84 84),Z4024,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z4969,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u45 Z2330 45),Z5998,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z298,Z3351,Z7516,Z298⟩,⟨Z1154,Z4316,Z1154,Z1154⟩,⟨Z1822,Z5114,Z1822,Z1822⟩,⟨(R u49 Z2532 49),Z6359,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z471,Z3591,Z7681,Z471⟩,⟨Z1254,Z4596,Z1254,Z1254⟩,⟨Z1975,Z5469,Z1975,Z1975⟩,⟨(R u126 Z2780 126),Z6714,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u108 Z611 108),Z3794,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1414,Z4816,Z1414,Z1414⟩,⟨(R Z2159 u44 44),Z5646,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2889,Z6948,Z2889,Z2889⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z2987 124),Z7039,(R u65 Z24 65)⟩,⟨(R u16 (R u15 Z781 15) 16),Z3853,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u29 Z1470 29),Z4850,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2220 108),Z5701,(R u108 Z2220 108),(R u108 Z2220 108)⟩⟩,⟨⟨Z185,(R Z3261 u125 125),Z7322,Z185⟩,⟨(R u20 Z1006 20),Z4080,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1653 u80 80),Z5002,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2394 45),Z6086,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u16 Z358 16),Z3452,Z7553,(R u16 Z358 16)⟩,⟨Z1193,Z4422,Z1193,Z1193⟩,⟨Z1856,Z5142,Z1856,Z1856⟩,⟨(R u49 Z2590 49),Z6442,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z508,Z3647,Z7758,Z508⟩,⟨Z1329,Z4694,Z1329,Z1329⟩,⟨Z2041,Z5526,Z2041,Z2041⟩,⟨(R u103 Z2833 103),Z6773,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3031 124),Z7151,(R u1 Z44 1)⟩,⟨(R u16 Z797 16),Z3889,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1496 93),Z4890,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5738,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩⟩,⟨⟨Z261,(R u124 Z3297 124),Z7372,Z261⟩,⟨Z1107,Z4132,Z1107,Z1107⟩,⟨Z1729,Z5028,Z1729,Z1729⟩,⟨(R Z2485 u80 80),Z6170,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z380,Z3506,Z7583,Z380⟩,⟨Z1210,Z4511,Z1210,Z1210⟩,⟨Z1924,Z5177,Z1924,Z1924⟩,⟨(R Z2649 u60 60),Z6510,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z548,Z3708,Z7848,Z548⟩,⟨Z1358,Z4744,Z1358,Z1358⟩,⟨(R u103 Z2058 103),Z5573,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2855,Z6821,Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 Z3087 124),Z7216,(R u1 Z91 1)⟩,⟨(R Z931 u84 84),Z4002,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4920,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2313 109),Z5859,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z286,Z3319,Z7502,Z286⟩,⟨Z1134,Z4167,Z1134,Z1134⟩,⟨Z1789,Z5096,Z1789,Z1789⟩,⟨(R u113 Z2516 113),Z6250,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z406,Z3568,Z7642,Z406⟩,⟨Z1236,Z4539,Z1236,Z1236⟩,⟨Z1950,Z5444,Z1950,Z1950⟩,⟨Z2750,Z6614,Z2750,Z2750⟩⟩,⟨⟨Z579,Z3758,Z579,Z579⟩,⟨Z1394,Z4767,Z1394,Z1394⟩,⟨Z2075,Z5612,Z2075,Z2075⟩,⟨Z2873,Z6850,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u126 Z3199 126),Z7266,(R u65 Z129 65)⟩,⟨(R u20 Z990 20),Z4032,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1590 93),Z4974,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2336 45),Z6018,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u15 Z314 15),Z3372,Z7521,(R u15 Z314 15)⟩,⟨Z1169,Z4333,Z1169,Z1169⟩,⟨Z1830,Z5118,Z1830,Z1830⟩,⟨(R u113 Z2551 113),Z6378,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z478,Z3596,Z7691,Z478⟩,⟨(R u93 Z1281 93),Z4604,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2008 103),Z5476,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2805,Z6725,Z2805,Z2805⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3810,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u20 Z1421 20),Z4826,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u108 Z2164 108),Z5656,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u49 Z2895 49),Z6953,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3012,Z7083,(R u65 Z28 65)⟩,⟨(R u16 (R u15 Z785 15) 16),Z3857,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u29 Z1479 29),Z4855,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2235,Z5712,Z2235,Z2235⟩⟩,⟨⟨(R Z191 u84 84),Z3273,Z7339,(R Z191 u84 84)⟩,⟨(R u20 Z1011 20),Z4088,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R Z1657 u80 80),Z5007,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 Z2411 109),Z6114,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u16 Z362 16),Z3460,Z7559,(R u16 Z362 16)⟩,⟨Z1198,Z4447,Z1198,Z1198⟩,⟨Z1860,Z5148,Z1860,Z1860⟩,⟨(R u113 Z2604 113),Z6458,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3656,Z7775,(R u15 Z517 15)⟩,⟨Z1336,Z4707,Z1336,Z1336⟩,⟨Z2045,Z5533,Z2045,Z2045⟩,⟨Z2842,Z6798,Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3035 124),Z7177,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3976,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1503 29),Z4900,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5746,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩⟩,⟨⟨Z267,(R u126 (R u124 Z3301 124) 126),Z7387,Z267⟩,⟨Z1116,Z4138,Z1116,Z1116⟩,⟨Z1736,Z5043,Z1736,Z1736⟩,⟨(R u49 Z2503 49),Z6190,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z386,Z3530,Z7607,Z386⟩,⟨(R u20 Z1214 20),Z4519,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1930,Z5183,Z1930,Z1930⟩,⟨(R u124 Z2668 124),Z6535,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z562,Z3716,Z562,Z562⟩,⟨Z1369,Z4750,Z1369,Z1369⟩,⟨(R u103 Z2062 103),Z5591,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2859,Z6830,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u124 Z3091 124),Z7234,(R u1 Z101 1)⟩,⟨Z936,Z4008,Z936,Z936⟩,⟨(R u29 Z1555 29),Z4957,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2318 109),Z5962,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z290,Z3325,Z7507,Z290⟩,⟨Z1140,Z4172,Z1140,Z1140⟩,⟨(R u103 Z1798 103),Z5102,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2521 113),Z6274,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3574,Z7650,(R u65 Z441 65)⟩,⟨Z1243,Z4552,Z1243,Z1243⟩,⟨Z1962,Z5454,Z1962,Z1962⟩,⟨(R u126 Z2768 126),Z6654,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z594,Z3763,Z594,Z594⟩,⟨Z1406,Z4804,Z1406,Z1406⟩,⟨(R u109 Z2110 109),Z5620,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2879,Z6869,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),(R u126 (R Z3206 u125 125) 126),Z7309,(R u20 Z153 20)⟩,⟨(R u20 Z994 20),Z4046,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1606,Z4981,Z1606,Z1606⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6034,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u103 Z330 103),Z3378,Z7527,(R u103 Z330 103)⟩,⟨Z1173,Z4350,Z1173,Z1173⟩,⟨(R Z1839 u44 44),Z5123,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2555 113),Z6398,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z491,Z3617,Z7704,Z491⟩,⟨(R u93 Z1293 93),Z4651,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2013 103),Z5499,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2818,Z6753,Z2818,Z2818⟩⟩,⟨⟨Z714,Z3823,Z714,Z714⟩,⟨(R Z1436 u60 60),Z4831,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u108 Z2175 108),Z5663,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2933 113),Z6970,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35019 ok35019)
