import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s38072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 65427854778423) (lf 135253218738246) (lf 57349)) (node (lf 84122774184073) (lf 918841536568459288) (lf 84122774184073) (lf 84122774184073)) (node (lf 516157) (lf 105563585773596) (lf 516157) (lf 516157)) (node (lf 16577650899) (lf 8559919828922833928200) (lf 16577650899) (lf 16577650899))) (node (node (lf 13745036271623) (lf 3227907) (lf 1071971072335528016) (lf 13745036271623)) (node (lf 56628540203047) (lf 1008905283517022260) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620231151800) (lf 117658348077086) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 70925010329681) (lf 78074720927756) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 25839664226315) (lf 3457327) (lf 25839664226315) (lf 25839664226315)) (node (lf 130304812884133) (lf 83572547584016) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399365) (lf 7896071253637961613364) (lf 14027399365) (lf 14027399365)) (node (lf 16040927463) (lf 90169885884436) (lf 16040927463) (lf 16040927463))) (node (node (lf 46732801187861) (lf 3539297) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864357) (lf 86871619387416) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418185) (lf 123158993305676) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974511) (lf 8560172038198548529174) (lf 1974511) (lf 1974511)))) (node (node (node (lf 1597579) (lf 17249001717) (lf 135255903092846) (lf 1597579)) (node (lf 1286173) (lf 918841536836894748) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 6715389548831227346974) (lf 1564843) (lf 1564843)) (node (lf 14430052505) (lf 8707538817509052563464) (lf 14430052505) (lf 14430052505))) (node (node (lf 110511187370117) (lf 3244303) (lf 9002947957855609290808) (lf 110511187370117)) (node (lf 11208532105) (lf 900827140743299136) (lf 11208532105) (lf 11208532105)) (node (lf 97926681115943859833552900) (lf 100067101294636) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843843) (lf 135249326424076) (lf 843843) (lf 843843))) (node (node (lf 96217938911371) (lf 3473723) (lf 96217938911371) (lf 96217938911371)) (node (lf 11142328850567594819598) (lf 7822131135164449013776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1679437) (lf 123157382692916) (lf 1679437) (lf 1679437)) (node (lf 1621357445551800392) (lf 1062946279015677972) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 117110136283269) (lf 3482023) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772796967) (lf 8855301930079440338968) (lf 31339772796967) (lf 31339772796967)) (node (lf 16175079633) (lf 96766553710606) (lf 16175079633) (lf 16175079633)) (node (lf 70926084186217) (lf 114360215797796) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 10000343173) (lf 2105529) (lf 1107982276363206692) (lf 10000343173)) (node (lf 10551960982613777399822) (lf 900827138461597726) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058205) (lf 6715425577628246376478) (lf 12685058205) (lf 12685058205)) (node (lf 1007709) (lf 882802293115224072) (lf 1007709) (lf 1007709))) (node (node (lf 15944059559941) (lf 3522841) (lf 9445777908613570691140) (lf 15944059559941)) (node (lf 828759099600830600) (lf 13423370312) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12027664485213765386246) (lf 8264952088618760306734) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8929278100447367282850) (lf 9445795892225754628108) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1225023080250834952) (lf 3211591) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12953460911) (lf 98965710602256) (lf 12953460911) (lf 12953460911)) (node (lf 130305886871749) (lf 131953610063926) (lf 130305886871749) (lf 130305886871749)) (node (lf 1071986469458493610) (lf 101165136543766) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 87421443301523) (lf 3416479) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076626847213796245654) (lf 7084261378811794538524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916691) (lf 1441915) (lf 14295916691) (lf 14295916691)) (node (lf 132507057660081) (lf 135251071254566) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 4764852231) (lf 211114890494048) (lf 8707800042780114944038) (lf 4764852231)) (node (lf 10773348923200854310916) (lf 819750800632234030) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564855) (lf 7896071241543333707806) (lf 1564855) (lf 1564855)) (node (lf 6510321741) (lf 9076680864566774104072) (lf 6510321741) (lf 6510321741))) (node (node (lf 95117487743109) (lf 3260709) (lf 8781713156148537688168) (lf 95117487743109)) (node (lf 59926403964965) (lf 14362632278) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 109962840309806) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 135249460641806) (lf 15906676901) (lf 15906676901))) (node (node (lf 936845489248239752) (lf 3359063) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1466419) (lf 112159850332176) (lf 1466419) (lf 1466419)) (node (lf 16040730827) (lf 8855446067257749012544) (lf 16040730827) (lf 16040730827)) (node (lf 1080994218402152652) (lf 8707601875600417259542) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 6715326495144419672198) (lf 13087408144) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639157) (lf 7084360458003596869660) (lf 12416639157) (lf 12416639157)) (node (lf 16443482325) (lf 17180917787) (lf 16443482325) (lf 16443482325)) (node (lf 2007157) (lf 129754720993336) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13798700558169410289718) (lf 130855843250256) (lf 77978150488493595035746308)) (node (lf 12416393367) (lf 1080947480969371672) (lf 12416393367) (lf 12416393367)) (node (lf 1007677) (lf 7896125283639350624284) (lf 1007677) (lf 1007677)) (node (lf 16577650839) (lf 81372987424776) (lf 16577650839) (lf 16577650839))) (node (node (lf 9740205138888510980100) (lf 3350935) (lf 1099008063262589036) (lf 9740205138888510980100)) (node (lf 10847144912192639614982) (lf 13087703092) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565315) (lf 6715398563727063498796) (lf 565315) (lf 565315)) (node (lf 12987084341976450695248) (lf 6051207673089068548108) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 25840603750407) (lf 3424567) (lf 25840603750407) (lf 25840603750407)) (node (lf 8707709976289488486540) (lf 6641530507245635469328) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638077641) (lf 7822320306140008218676) (lf 15638077641) (lf 15638077641)) (node (lf 16577847527) (lf 107762072190996) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108257235091) (lf 3211625) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 7084333434206809341976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843418129) (lf 131955623329876) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040943791) (lf 8707754997987748134934) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1089541) (lf 17249001705) (lf 140753998184566) (lf 1089541)) (node (lf 10478164998020038606860) (lf 1080971123422527516) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 855787295240175770) (lf 7822194193255813709854) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101239449) (lf 101164197019656) (lf 15101239449) (lf 15101239449))) (node (node (lf 13490069641) (lf 3457297) (lf 7674737355146901635140) (lf 13490069641)) (node (lf 15637815463) (lf 963877535526600768) (lf 15637815463) (lf 15637815463)) (node (lf 125908377247941) (lf 105564659515436) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 6789140486433576091660) (lf 1925349) (lf 1925349))) (node (node (lf 10671480967) (lf 3375425) (lf 10671480967) (lf 10671480967)) (node (lf 131403519221903) (lf 7822194185559232315408) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551710733) (lf 8265006136212335362102) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908967) (lf 7674728321559367811092) (lf 1908967) (lf 1908967))) (node (node (lf 7822230218758660702340) (lf 3277173) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 30239992635415) (lf 109961363914776) (lf 30239992635415) (lf 30239992635415)) (node (lf 132506252353741) (lf 96766956363796) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577380161132323242088) (lf 134151425392676) (lf 13577380161132323242088) (lf 13577380161132323242088)))) (node (node (node (lf 11074117765) (lf 1007723) (lf 8560118002699601379364) (lf 11074117765)) (node (lf 104464276209806) (lf 1080950779504255006) (lf 104464276209806) (lf 104464276209806)) (node (lf 4362592311) (lf 8855247890182446678046) (lf 4362592311) (lf 4362592311)) (node (lf 680011) (lf 7231952413996934955016) (lf 680011) (lf 680011))) (node (node (lf 42334217707533) (lf 3473693) (lf 9002947965552190685254) (lf 42334217707533)) (node (lf 1044936280432230536) (lf 1080976073842098252) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14430052551) (lf 7379517380278345973806) (lf 14430052551) (lf 14430052551)) (node (lf 7047258181) (lf 6051207674188580175886) (lf 7047258181) (lf 7047258181))) (node (node (lf 97316511015049) (lf 3342663) (lf 97316511015049) (lf 97316511015049)) (node (lf 132503030849681) (lf 7379562399781945344016) (lf 132503030849681) (lf 132503030849681)) (node (lf 114912724033677) (lf 8265042170506912530496) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722662989) (lf 127553416003606) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 100615985504407) (lf 734170311808974864) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558581) (lf 8855148809891132719132) (lf 35737953558581) (lf 35737953558581)) (node (lf 8929188018558074372242) (lf 13154607172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445818464107210014928) (lf 13288996934) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 9597689991) (lf 2105537) (lf 1071957878195994680) (lf 9597689991)) (node (lf 11611185285) (lf 963877534318641198) (lf 11611185285) (lf 11611185285)) (node (lf 1581121) (lf 7822320294045380313118) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 9076689871766028861448) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552868493) (lf 3211559) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068532865973856059428) (lf 15033720928) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729796874249) (lf 8265096203806836424750) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 6789140487533087719438) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10134659219) (lf 3490135) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 123154966773776) (lf 12148170899) (lf 12148170899)) (node (lf 16040730767) (lf 8265060189303468556360) (lf 16040730767) (lf 16040730767)) (node (lf 1067481769849749676) (lf 792724803948953622) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7896026205551489900678) (lf 878288798956634136) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1515703) (lf 8264952078723155656732) (lf 1515703) (lf 1515703)) (node (lf 134705007206597) (lf 1062939680268189732) (lf 134705007206597) (lf 134705007206597)) (node (lf 1675403390463279156) (lf 140749837434936) (lf 1675403390463279156) (lf 1675403390463279156))))) (node (node (node (node (lf 1335429) (lf 16577880247) (lf 129757942218856) (lf 1335429)) (node (lf 828746454143238280) (lf 13087473688) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1007679) (lf 8855392004271011168284) (lf 1007679) (lf 1007679)) (node (lf 1108003719927611542) (lf 8559955857719852957704) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 84122371432583) (lf 3547567) (lf 8560172056890246201400) (lf 84122371432583)) (node (lf 15503581351) (lf 954870335600754742) (lf 15503581351) (lf 15503581351)) (node (lf 1614019) (lf 6715425585324827770924) (lf 1614019) (lf 1614019)) (node (lf 17248821469) (lf 11812306956) (lf 17248821469) (lf 17248821469))) (node (node (lf 96216999387275) (lf 3178809) (lf 96216999387275) (lf 96216999387275)) (node (lf 25841409253391) (lf 8855139796094808195088) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560226109437932765320) (lf 8265060178308352278580) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 129752305074196) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321931657349) (lf 3359083) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322458773) (lf 7527082313574408159256) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192721) (lf 10402988040) (lf 62128917192721) (lf 62128917192721)) (node (lf 1958063) (lf 9445669796933746163734) (lf 1958063) (lf 1958063)))) (node (node (node (lf 4630585349) (lf 16577798329) (lf 7305658340891777351716) (lf 4630585349)) (node (lf 990878240020267148) (lf 774708756708950046) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575901) (lf 6715398556030482104350) (lf 4362575901) (lf 4362575901)) (node (lf 1843401) (lf 127552476479496) (lf 1843401) (lf 1843401))) (node (node (lf 9597722763) (lf 3277077) (lf 9076689904751377694788) (lf 9597722763)) (node (lf 11879620745) (lf 12886237248) (lf 11879620745) (lf 11879620745)) (node (lf 8412670172896167502018) (lf 112161729380396) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 936845488912203788) (lf 1925351) (lf 1925351))) (node (node (lf 1187857) (lf 3506497) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 7084333429808762830864) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 112162400469046) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974505) (lf 8560181044298291658772) (lf 1974505) (lf 1974505))) (node (node (lf 30238650343447) (lf 3228023) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107859607) (lf 116558433779736) (lf 101717107859607) (lf 101717107859607)) (node (lf 132506252353681) (lf 828744798566572054) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107241) (lf 101166210285606) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 13221798021) (lf 16577847487) (lf 8560181053094384680996) (lf 13221798021)) (node (lf 1368227) (lf 13087522846) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 7527091324072197799966) (lf 4228309023) (lf 4228309023)) (node (lf 1810643) (lf 8707691939896383438856) (lf 1810643) (lf 1810643))) (node (node (lf 81000834017453136398098436) (lf 3408159) (lf 9003056051943247773766) (lf 81000834017453136398098436)) (node (lf 7181033515) (lf 1080980466318344259) (lf 7181033515) (lf 7181033515)) (node (lf 14430036103) (lf 7379562416274619760686) (lf 14430036103) (lf 14430036103)) (node (lf 7852564517) (lf 101164599672846) (lf 7852564517) (lf 7852564517))) (node (node (lf 114908697043081) (lf 3539273) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751766673) (lf 8855301925681393827856) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886822541) (lf 7896125303430559924288) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429720636300764741676) (lf 135249997512726) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118209782161559) (lf 900827137522073616) (lf 118209782161559) (lf 118209782161559)) (node (lf 1405158271937331252) (lf 7527046286976412385308) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 12544200348022960848916) (lf 13959913552) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1990771) (lf 15973351534) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10134610055) (lf 17248952545) (lf 891820490170613828) (lf 10134610055)) (node (lf 15369281669) (lf 11677491246) (lf 15369281669) (lf 15369281669)) (node (lf 1441222253865320508) (lf 7896125284738862252062) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 14832804045) (lf 9002947931467330224136) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552966797) (lf 3326247) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 16107044931) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512069) (lf 8855446057362144362542) (lf 13490512069) (lf 13490512069)) (node (lf 7047274567) (lf 8781388847497343172622) (lf 7047274567) (lf 7047274567))) (node (node (lf 7748434236364146507923) (lf 3440987) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308920467) (lf 7895909108658213191704) (lf 16308920467) (lf 16308920467)) (node (lf 16040648847) (lf 8855392028460266979400) (lf 16040648847) (lf 16040648847)) (node (lf 1648379043718709350) (lf 936845489583292438) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 31337759301653) (lf 878300893584719896) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526453) (lf 7896026204447548293148) (lf 12953526453) (lf 12953526453)) (node (lf 1761367) (lf 129754184245356) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 129755526299716) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1335431) (lf 16577781943) (lf 130857722298476) (lf 1335431)) (node (lf 1286299) (lf 900805692213452828) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 123155772080156) (lf 1548467) (lf 1548467)) (node (lf 15101255881) (lf 7231799291609604079624) (lf 15101255881) (lf 15101255881))) (node (node (lf 13490004103) (lf 3260681) (lf 8560181064089500958776) (lf 13490004103)) (node (lf 127005875364007) (lf 1080971125167358006) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 8855247897879028072492) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 114358605185036) (lf 876645) (lf 876645))) (node (node (lf 9731956871) (lf 3326265) (lf 9731956871) (lf 9731956871)) (node (lf 11142112669538808283150) (lf 6715326490739862650896) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15772262603) (lf 8855392017465150701620) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040712) (lf 792723704303091732) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117110136316053) (lf 3285391) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 7084369463003828371480) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16174948557) (lf 9396248588) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946257) (lf 11812503588) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 2483200005) (lf 2007273) (lf 891809494249029668) (lf 2483200005)) (node (lf 1302559) (lf 878301993499017246) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 7895990176750040891422) (lf 12953559221) (lf 12953559221)) (node (lf 1008923978503880856) (lf 140746616209416) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 13624270987) (lf 3375385) (lf 9002947964452679057476) (lf 13624270987)) (node (lf 12416589961) (lf 954873077803057219) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172895966150788) (lf 117659287601196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 9445615748240659480588) (lf 1925315) (lf 1925315))) (node (node (lf 44531361882121) (lf 3195205) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879702701) (lf 6715425569931664982032) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114947084) (lf 8855401025763917086774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288176133265261412394) (lf 8707908119275567382548) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 84022336846697872777953286) (lf 3342711) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968320663) (lf 131951596797976) (lf 135801968320663) (lf 135801968320663)) (node (lf 7718215763) (lf 11007123492) (lf 7718215763) (lf 7718215763)) (node (lf 132507191877809) (lf 127554489745446) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 2617319431) (lf 17181819070) (lf 1062946280223637542) (lf 2617319431)) (node (lf 29140078338053) (lf 11544059948) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575583) (lf 100066161770526) (lf 12953575583) (lf 12953575583)) (node (lf 1663131) (lf 7674728314962298044424) (lf 1663131) (lf 1663131))) (node (node (lf 95118293049483) (lf 3522847) (lf 9003056057440805912656) (lf 95118293049483)) (node (lf 11745452171) (lf 14228676692) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 8855301942174068244526) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 127552879132686) (lf 15638241477) (lf 15638241477))) (node (node (lf 936828446616682632) (lf 3539277) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16174817457) (lf 8265042144118633463824) (lf 16174817457) (lf 16174817457)) (node (lf 8707854109071898132620) (lf 8855392024062220468288) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823949) (lf 6789140491931134230550) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 100615985488007) (lf 1080953530431176720) (lf 100615985488007) (lf 100615985488007)) (node (lf 1405158271937314840) (lf 7822203199355556839452) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 14295916693) (lf 16375832692) (lf 14295916693) (lf 14295916693)) (node (lf 16577880275) (lf 107764488110136) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13355901063) (lf 3162371) (lf 1153029268558577732) (lf 13355901063)) (node (lf 125906229436549) (lf 878307492533633076) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744817) (lf 8855392005370522796062) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338135) (lf 9445777875628221857800) (lf 6510338135) (lf 6510338135))) (node (node (lf 7527046286980976582794) (lf 3506477) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304007577765) (lf 6641512492847125954576) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614601) (lf 8264961099116549947444) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 8707908115977032499214) (lf 7449927719) (lf 7449927719))) (node (node (lf 46731190542357) (lf 3440993) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140480991253) (lf 6715326495137909162008) (lf 29140480991253) (lf 29140480991253)) (node (lf 130855843971214) (lf 123158724870216) (lf 130855843971214) (lf 130855843971214)) (node (lf 16175194347) (lf 7674674279463350894614) (lf 16175194347) (lf 16175194347))) (node (node (lf 1261021641035644936) (lf 878307490654584856) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953526425) (lf 7822284264148849655836) (lf 12953526425) (lf 12953526425)) (node (lf 12618104422856248672278) (lf 1062977063663534184) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443416757) (lf 114362497499206) (lf 16443416757) (lf 16443416757)))))) (node (node (node (node (node (lf 155655) (lf 1684411689229664342) (lf 140750776959046) (lf 155655)) (node (lf 101715094462613) (lf 954852741401444376) (lf 101715094462613) (lf 101715094462613)) (node (lf 499763) (lf 7822320292945868685340) (lf 499763) (lf 499763)) (node (lf 14430134423) (lf 78074452492296) (lf 14430134423) (lf 14430134423))) (node (node (lf 40133315338247) (lf 3285391) (lf 1062977067220303976) (lf 40133315338247)) (node (lf 10846928735012479320070) (lf 1080971125033140276) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1153027620231151792) (lf 8855446048566051340318) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 12987084341976450695248) (lf 81373255860236) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 25839664226311) (lf 3506479) (lf 25839664226311) (lf 25839664226311)) (node (lf 6936768500368374268044) (lf 5829873768000938803216) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035269) (lf 8265006135112823734324) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 91269397528596) (lf 16577798375) (lf 16577798375))) (node (node (lf 83418980840614172431630340) (lf 3162467) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 6641602569237720039448) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535388905489) (lf 131955086458956) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194287) (lf 8707745990788493377558) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 1335443) (lf 16577896681) (lf 140753461313646) (lf 1335443)) (node (lf 10478020865789331144716) (lf 954870333855924252) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564827) (lf 7084324430306089467934) (lf 1564827) (lf 1564827)) (node (lf 1761433) (lf 90169080578056) (lf 1761433) (lf 1761433))) (node (node (lf 13490004101) (lf 3375377) (lf 9445669815625443835960) (lf 13490004101)) (node (lf 15637733541) (lf 918839888039215168) (lf 15637733541) (lf 15637733541)) (node (lf 117111747322053) (lf 7527136367765052981292) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 140746884644876) (lf 942187) (lf 942187))) (node (node (lf 10671480971) (lf 3506491) (lf 10671480971) (lf 10671480971)) (node (lf 97318524477583) (lf 86871082516496) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388921925) (lf 131953475846196) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621357445551784008) (lf 7674674278363839266836) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 6641530511650192507012) (lf 3539315) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772698647) (lf 105563317338136) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206673) (lf 10403086356) (lf 15101206673) (lf 15101206673)) (node (lf 62129722695761) (lf 127554355527716) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 11074084997) (lf 1908921) (lf 1153018272636993572) (lf 11074084997)) (node (lf 855771350710796430) (lf 918841536971112478) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12684992669) (lf 7084360459103108497438) (lf 12684992669) (lf 12684992669)) (node (lf 761883) (lf 891809492369981448) (lf 761883) (lf 761883))) (node (node (lf 24740152582149) (lf 3375389) (lf 9445795923012080205892) (lf 24740152582149)) (node (lf 1044936280432230564) (lf 954875276826345539) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12027736542807803314182) (lf 8855247898978539700270) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876069) (lf 81373390077966) (lf 1876069) (lf 1876069))) (node (node (lf 79724190736521) (lf 3227975) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879702673) (lf 7084369458605781860368) (lf 11879702673) (lf 11879702673)) (node (lf 112713566560397) (lf 7527172407557188288576) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 107762206408726) (lf 1941613) (lf 1941613))) (node (node (lf 100615582834835) (lf 3383707) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 7526983236581629083676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16309215443) (lf 12348489755) (lf 16309215443) (lf 16309215443)) (node (lf 141303419314385) (lf 140748629475366) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 2617434119) (lf 211114890494016) (lf 8707908129171172032550) (lf 2617434119)) (node (lf 10773348927598900822020) (lf 878301994572759086) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819226783) (lf 8855301933377975222302) (lf 12819226783) (lf 12819226783)) (node (lf 6510321693) (lf 9445615746041636225032) (lf 6510321693) (lf 6510321693))) (node (node (lf 112709673787525) (lf 3309861) (lf 9003074085033454960744) (lf 112709673787525)) (node (lf 59927477723173) (lf 14362001475) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874309) (lf 7822338317239982850094) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 140747018862606) (lf 16443547845) (lf 16443547845))) (node (node (lf 1204243) (lf 3408215) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 8855391997673941401616) (lf 3691421747) (lf 3691421747)) (node (lf 14027415695) (lf 123158187999296) (lf 14027415695) (lf 14027415695)) (node (lf 1080994218402152620) (lf 8781388851895389683734) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7895918115861830975622) (lf 734172511369134104) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526455) (lf 7379508363183486566428) (lf 12953526455) (lf 12953526455)) (node (lf 14832803989) (lf 17181139072) (lf 14832803989) (lf 14832803989)) (node (lf 64329148440629) (lf 130854232637496) (lf 64329148440629) (lf 64329148440629))))) (node (node (node (node (lf 1106053) (lf 1684411688424226870) (lf 134154378182736) (lf 1106053)) (node (lf 10268876937) (lf 1080971123154092056) (lf 10268876937) (lf 10268876937)) (node (lf 516147) (lf 8855355975473992138780) (lf 516147) (lf 516147)) (node (lf 118211661586583) (lf 7231790284410349322248) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 9740205143286557491204) (lf 3449251) (lf 1153051258791133292) (lf 9740205143286557491204)) (node (lf 88859811120685952352403462) (lf 864791194952532022) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 7084333445201925619756) (lf 581699) (lf 581699)) (node (lf 1585337444088922192) (lf 8707538819708075819020) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 9961376916589078724614) (lf 3473719) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8707709974640019669132) (lf 7084252365015470014480) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399305) (lf 8855337974269622157364) (lf 14027399305) (lf 14027399305)) (node (lf 16040911047) (lf 108861583835156) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339626131) (lf 3260777) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 95667712540696) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192777) (lf 123159664394326) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 8560226081394077073430) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 872488965) (lf 2105591) (lf 792724804888477732) (lf 872488965)) (node (lf 85837127663780156267462668) (lf 10940022812) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 7895981169550786134046) (lf 1548349) (lf 1548349)) (node (lf 1745097) (lf 107761266884616) (lf 1745097) (lf 1745097))) (node (node (lf 13490135177) (lf 3522833) (lf 8560181070686570725444) (lf 13490135177)) (node (lf 12416508041) (lf 1008911880586788928) (lf 12416508041) (lf 12416508041)) (node (lf 117111747289221) (lf 8855337969871575646252) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 7231862344203410636812) (lf 1990885) (lf 1990885))) (node (node (lf 11745222791) (lf 3408193) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971407) (lf 8855211853688846254096) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 105565330604086) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145189) (lf 8560172037099036901396) (lf 16175145189) (lf 16175145189))) (node (node (lf 7822230220957683957892) (lf 3342709) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 8855355973274968883224) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709085556881) (lf 936833944576983060) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992464) (lf 135250937036836) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 13221601413) (lf 17249001711) (lf 8781478931584518651940) (lf 13221601413)) (node (lf 303139) (lf 1080971123556745246) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 98966650126366) (lf 4362592303) (lf 4362592303)) (node (lf 1007699) (lf 7305739390291907379208) (lf 1007699) (lf 1007699))) (node (node (lf 42334217805837) (lf 3490077) (lf 9076734941847163109446) (lf 42334217805837)) (node (lf 1044936280432214152) (lf 13691543628) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15503794375) (lf 8264961095818015064110) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 90169483231246) (lf 7047258149) (lf 7047258149))) (node (node (lf 114908697059465) (lf 3408201) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953460909) (lf 7527136352371890192400) (lf 12953460909) (lf 12953460909)) (node (lf 121510062301325) (lf 8855337980866691924032) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129722466349) (lf 129752439291926) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118208171548823) (lf 878285499884830736) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813337) (lf 86871887822876) (lf 31339772813337) (lf 31339772813337)) (node (lf 1744981) (lf 13154345028) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014896) (lf 13960085584) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 10134560903) (lf 17248952545) (lf 1098979475960266808) (lf 10134560903)) (node (lf 15369347237) (lf 1008901984982138926) (lf 15369347237) (lf 15369347237)) (node (lf 1441187619047702584) (lf 8855337962174994251806) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305045) (lf 9445624753240890982408) (lf 15101305045) (lf 15101305045))) (node (node (lf 95118293049477) (lf 3227943) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532865973856059404) (lf 15033172035) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12101424440460528091144) (lf 8855392014166615818286) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1892455) (lf 7231862345302922264590) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 3539287) (lf 14161191059) (lf 14161191059)) (node (lf 16308936883) (lf 131951059927056) (lf 16308936883) (lf 16308936883)) (node (lf 16040681671) (lf 8855355999663247949896) (lf 16040681671) (lf 16040681671)) (node (lf 1080994217999302828) (lf 7674593214670058078230) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7896026205551422750854) (lf 774708756306296856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639129) (lf 98966515908636) (lf 12416639129) (lf 12416639129)) (node (lf 121510330671253) (lf 1062940779779817510) (lf 121510330671253) (lf 121510330671253)) (node (lf 1675403390463148084) (lf 108864805060676) (lf 1675403390463148084) (lf 1675403390463148084))))) (node (node (node (node (lf 1597573) (lf 2023655) (lf 134155988795496) (lf 1597573)) (node (lf 237595) (lf 878288799225069596) (lf 237595) (lf 237595)) (node (lf 417835) (lf 116558702215196) (lf 417835) (lf 417835)) (node (lf 15101255893) (lf 8707529810309797806088) (lf 15101255893) (lf 15101255893))) (node (node (lf 9731907719) (lf 3383707) (lf 8707746009480191049784) (lf 9731907719)) (node (lf 12282290311) (lf 963877534855512118) (lf 12282290311) (lf 12282290311)) (node (lf 1630403) (lf 7084360466799689891884) (lf 1630403) (lf 1630403)) (node (lf 17248821457) (lf 101164465455116) (lf 17248821457) (lf 17248821457))) (node (node (lf 9731956875) (lf 3211577) (lf 9731956875) (lf 9731956875)) (node (lf 61026049810471) (lf 85771570872336) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663051) (lf 112162266251316) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 134150351650836) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339658901) (lf 3244397) (lf 99516339658901) (lf 99516339658901)) (node (lf 6936804533563976614036) (lf 7896017195049270280216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716473473078722576) (lf 936833943771676680) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1974385) (lf 8707908120375079010326) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1409392645) (lf 2023609) (lf 8560036937906308562980) (lf 1409392645)) (node (lf 990895282651873428) (lf 878297595452440606) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074925) (lf 7084333437505344225310) (lf 4094074925) (lf 4094074925)) (node (lf 15101141145) (lf 129751499767816) (lf 15101141145) (lf 15101141145))) (node (node (lf 11476770955) (lf 3162391) (lf 9445624786226239815748) (lf 11476770955)) (node (lf 15637815461) (lf 12885450816) (lf 15637815461) (lf 15637815461)) (node (lf 7822338331541218279556) (lf 8265096202707324796972) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 7674674273965792755724) (lf 1990887) (lf 1990887))) (node (node (lf 9346855575561) (lf 3522881) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781442908838841073806) (lf 7527055287578597376016) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 7896161326730020814902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145161) (lf 8560226080294565445652) (lf 16175145161) (lf 16175145161))) (node (node (lf 47830836387863) (lf 3252619) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669463) (lf 8265105198911463276568) (lf 135802102669463) (lf 135802102669463)) (node (lf 8855446076609772716176) (lf 828744803063103510) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419363565) (lf 107763280150566) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 1105927) (lf 17181884654) (lf 9002902910864219226148) (lf 1105927)) (node (lf 1400995) (lf 783720904101576748) (lf 1400995) (lf 1400995)) (node (lf 4228243487) (lf 7822239229252087496734) (lf 4228243487) (lf 4228243487)) (node (lf 1810635) (lf 9076626821371245559816) (lf 1810635) (lf 1810635))) (node (node (lf 86321394720907) (lf 3440927) (lf 9445777909713082318918) (lf 86321394720907)) (node (lf 11745468587) (lf 1080980471888609364) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 7527136368864564609070) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 107761669537806) (lf 6778560549) (lf 6778560549))) (node (node (lf 114910844559501) (lf 3391821) (lf 114910844559501) (lf 114910844559501)) (node (lf 132504104607917) (lf 105562780467216) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898132676) (lf 8265060184905422045248) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873101) (lf 140747555733526) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 100615985488019) (lf 918841536031588368) (lf 100615985488019) (lf 100615985488019)) (node (lf 11511056563710617616408) (lf 7822194192156302082076) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 12544308438262509879316) (lf 15570526312) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986913395) (lf 16376004724) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11208351879) (lf 17248952513) (lf 936856486444400708) (lf 11208351879)) (node (lf 99517413499013) (lf 13087653934) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441222253865320504) (lf 8855355976573503766558) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 14832803997) (lf 9076734907762302648328) (lf 14832803997) (lf 14832803997))) (node (node (lf 6346382602072256233604) (lf 3375405) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125925) (lf 16107724912) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 123156980039726) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 9002749776382260445198) (lf 7047274535) (lf 7047274535))) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (node (lf 8929043885775664726162) (lf 8264843990133075312664) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130855844004038) (lf 116561655005256) (lf 130855844004038) (lf 130855844004038)) (node (lf 13503521126143666995246) (lf 1062946279149895702) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 31337759301641) (lf 819744752580083736) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416622745) (lf 8264961085922410414108) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 1062950675384467512) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662517) (lf 134153572876356) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1597575) (lf 16577650871) (lf 134156257230956) (lf 1597575)) (node (lf 1302683) (lf 900827138327379996) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 131951865233436) (lf 1548459) (lf 1548459)) (node (lf 1843415) (lf 7305586267904576503816) (lf 1843415) (lf 1843415))) (node (node (lf 84122371432581) (lf 3293449) (lf 8707755016679445807160) (lf 84122371432581)) (node (lf 8486322024707295297670) (lf 12215148598) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 98967589650476) (lf 46734412161093) (lf 46734412161093)) (node (lf 942181) (lf 127552744914956) (lf 942181) (lf 942181))) (node (node (lf 96217938927759) (lf 3359035) (lf 96217938927759) (lf 96217938927759)) (node (lf 11142328850567594852390) (lf 7084261372214724771856) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13758980235) (lf 116560312827956) (lf 13758980235) (lf 13758980235)) (node (lf 1621357445551800420) (lf 6789140490831622602772) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 99516339626117) (lf 3342703) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 8264961083723387158552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432081) (lf 882790748511567884) (lf 14027432081) (lf 14027432081)) (node (lf 70926084202601) (lf 101166076067876) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 4630683653) (lf 2007225) (lf 1044931881579905060) (lf 4630683653)) (node (lf 10551816850382935736334) (lf 864780749256523806) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559213) (lf 8264925058224903012382) (lf 12953559213) (lf 12953559213)) (node (lf 778333) (lf 8707601867903835865096) (lf 778333) (lf 778333))) (node (node (lf 7453250302387237781643) (lf 3408153) (lf 9076734940747651481668) (lf 7453250302387237781643)) (node (lf 15637881009) (lf 1080973874818842696) (lf 15637881009) (lf 15637881009)) (node (lf 1630279) (lf 8855446056262632734764) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 8560226075896518934540) (lf 1925283) (lf 1925283))) (node (node (lf 1224988445433233416) (lf 3260741) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 106114751783085) (lf 7084360451406527102992) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114897932) (lf 117659958689846) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 90170020102166) (lf 16040960235) (lf 16040960235))) (node (node (lf 84023517546408279848181778) (lf 3449251) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 7010591510958326464662) (lf 6346391615862070296604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7718232147) (lf 11006861348) (lf 7718232147) (lf 7718232147)) (node (lf 141303419347177) (lf 129753513033766) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 4764803079) (lf 16510730430) (lf 1107982276497424422) (lf 4764803079)) (node (lf 55528894341157) (lf 11543273516) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581247) (lf 7379562407478526738462) (lf 1581247) (lf 1581247)) (node (lf 120960373571738) (lf 8560172030501967134728) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 112710479093899) (lf 3178789) (lf 8781713142954398154832) (lf 112710479093899)) (node (lf 15772016811) (lf 1008923975214694486) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 105564793733166) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 129751902421006) (lf 15638241445) (lf 15638241445))) (node (node (lf 7674638247921714299016) (lf 3178833) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16174686353) (lf 8855337954478412857360) (lf 16174686353) (lf 16174686353)) (node (lf 8707854107422429315212) (lf 116561118134336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823917) (lf 7231862349700968775702) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118208171532423) (lf 1080971122617221136) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719541) (lf 8264925057125391384604) (lf 106115288719541) (lf 106115288719541)) (node (lf 134704470319301) (lf 16509747227) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 108863999754296) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 936857585956028486) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 918833290969448500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197695665) (lf 116558836432926) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338079) (lf 8781713103371979554824) (lf 6510338079) (lf 6510338079))) (node (node (lf 7527046286980775231620) (lf 3522861) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511117) (lf 7084234350616960499728) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012103) (lf 100067638165556) (lf 15638012103) (lf 15638012103)) (node (lf 7986798663) (lf 82473304375316) (lf 7986798663) (lf 7986798663))) (node (node (lf 29138736029701) (lf 3473761) (lf 29138736029701) (lf 29138736029701)) (node (lf 64324987412517) (lf 7084261376612771282968) (lf 64324987412517) (lf 64324987412517)) (node (lf 130855441318030) (lf 131954818023496) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194343) (lf 9445561710542689075222) (lf 16175194343) (lf 16175194343))) (node (node (lf 1261038683667218452) (lf 900803493190197272) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1581241) (lf 7896071240443822080028) (lf 1581241) (lf 1581241)) (node (lf 12618104422856248573974) (lf 1099008059705819244) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1103514964915290292) (lf 127556637229126) (lf 1103514964915290292) (lf 1103514964915290292)))))) (node (node (node (node (node (lf 286727) (lf 1684411689229664310) (lf 127557308317776) (lf 286727)) (node (lf 10268893333) (lf 963877532842246168) (lf 10268893333) (lf 10268893333)) (node (lf 499755) (lf 109961632350236) (lf 499755) (lf 499755)) (node (lf 16577650887) (lf 8707502788712033533960) (lf 16577650887) (lf 16577650887))) (node (node (lf 40133852274697) (lf 3293443) (lf 1071984266475061352) (lf 40133852274697)) (node (lf 10847144912193109418018) (lf 12080930868) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1153027620231119024) (lf 123155906297886) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1585320401457348688) (lf 8707529812508821061644) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 25840603766799) (lf 3391797) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707709976289488486564) (lf 6346382602065745772560) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012101) (lf 8855301945472603127860) (lf 15638012101) (lf 15638012101)) (node (lf 15638257863) (lf 11812372500) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321931657363) (lf 3309923) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987297813) (lf 6715389545532692463640) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192781) (lf 117661971955796) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 7674737329858134196246) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 1597587) (lf 2023669) (lf 135256305746036) (lf 1597587)) (node (lf 10478164980977407000588) (lf 963877533110681628) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1466539) (lf 7379472335485979164702) (lf 1466539) (lf 1466539)) (node (lf 15101239497) (lf 91268592222216) (lf 15101239497) (lf 15101239497))) (node (node (lf 10268844169) (lf 3408145) (lf 8707908139066776682552) (lf 10268844169)) (node (lf 12416589991) (lf 954870336271843392) (lf 12416589991) (lf 12416589991)) (node (lf 125907840344261) (lf 7822284272944942678060) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 6125057699778824273932) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11745222795) (lf 3522875) (lf 11745222795) (lf 11745222795)) (node (lf 131403519221927) (lf 6641602564839673528336) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921869) (lf 7527136373262611120182) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145191) (lf 8707691946493453205524) (lf 16175145191) (lf 16175145191))) (node (node (lf 7822122132367603810436) (lf 3178869) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424767508519) (lf 7822320290746845429784) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948497) (lf 9933119508) (lf 16174948497) (lf 16174948497)) (node (lf 70926084186193) (lf 129753378816036) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 13221568645) (lf 1153056760913526968) (lf 7231952429390097743908) (lf 13221568645)) (node (lf 87421510402190) (lf 963877533244899358) (lf 87421510402190) (lf 87421510402190)) (node (lf 864795044384964764) (lf 7527082316872943042590) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 778315) (lf 936845488643768328) (lf 778315) (lf 778315))) (node (node (lf 24740957921293) (lf 3391773) (lf 8560226107782356140102) (lf 24740957921293)) (node (lf 1044931881714614408) (lf 954875284275494988) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 98531217821732469624815622) (lf 98967723868206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 6051198666989325418510) (lf 7315726437) (lf 7315726437))) (node (node (lf 97316511015053) (lf 3260743) (lf 97316511015053) (lf 97316511015053)) (node (lf 16174686383) (lf 7822239221555506102288) (lf 16174686383) (lf 16174686383)) (node (lf 121510062301381) (lf 7822320312737077985344) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129722712141) (lf 108861718052886) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 118207768879251) (lf 3211649) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 7822131141761518780444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134419) (lf 12349300792) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314353) (lf 12349472824) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 4764917767) (lf 2105585) (lf 1044936280431722552) (lf 4764917767)) (node (lf 88255274414894044026257412) (lf 878307492130979886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564847) (lf 105563719991326) (lf 1564847) (lf 1564847)) (node (lf 6241820749) (lf 7674737322161552801800) (lf 6241820749) (lf 6241820749))) (node (node (lf 95118293082253) (lf 3326245) (lf 9445795942803289505896) (lf 95118293082253)) (node (lf 59926403915789) (lf 14362894422) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120437257) (lf 8855355985369596788782) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 6125057700878335901710) (lf 16443547813) (lf 16443547813))) (node (node (lf 1543675923) (lf 3424599) (lf 1543675923) (lf 1543675923)) (node (lf 7717953587) (lf 116557896908816) (lf 7717953587) (lf 7717953587)) (node (lf 16040730823) (lf 131954281152576) (lf 16040730823) (lf 16040730823)) (node (lf 8855504637150434525356) (lf 9002749780780306956310) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7896026205551489900690) (lf 702645109250031640) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953526455) (lf 7527082315773431414812) (lf 12953526455) (lf 12953526455)) (node (lf 16443416773) (lf 17180917883) (lf 16443416773) (lf 16443416773)) (node (lf 64328208916533) (lf 134152767569976) (lf 64328208916533) (lf 64328208916533))))) (node (node (node (node (lf 1138821) (lf 2023667) (lf 135253889826896) (lf 1138821)) (node (lf 12416393365) (lf 10939990040) (lf 12416393365) (lf 12416393365)) (node (lf 516139) (lf 112160655638556) (lf 516139) (lf 516139)) (node (lf 135804116164759) (lf 7305577260705321746440) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 9740205143287027277830) (lf 3482023) (lf 7305793459875714990136) (lf 9740205143287027277830)) (node (lf 12282355879) (lf 864791188510081078) (lf 12282355879) (lf 12282355879)) (node (lf 614467) (lf 7822203208151649861676) (lf 614467) (lf 614467)) (node (lf 1585337444088905808) (lf 90169349013516) (lf 1585337444088905808) (lf 1585337444088905808))) (node (node (lf 9961448974183116652550) (lf 3506487) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707709976289488437388) (lf 7526974222785304559632) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035209) (lf 109963242962996) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 114359142055956) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670547) (lf 3309929) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702322573477) (lf 6715425574329711493144) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750363153) (lf 131955757547606) (lf 53331750363153) (lf 53331750363153)) (node (lf 1958119) (lf 8707800033984021921814) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1409359877) (lf 17249001657) (lf 6789149506826970382372) (lf 1409359877)) (node (lf 103914386137229) (lf 10469531676) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575925) (lf 8855211861385427648542) (lf 4362575925) (lf 4362575925)) (node (lf 14295834777) (lf 108860778528776) (lf 14295834777) (lf 14295834777))) (node (node (lf 7379382255801213173892) (lf 3358995) (lf 8707755023276515573828) (lf 7379382255801213173892)) (node (lf 15637733513) (lf 1080971125838446656) (lf 15637733513) (lf 15637733513)) (node (lf 125907840311429) (lf 109962706092076) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876163) (lf 7305649320498383061004) (lf 1876163) (lf 1876163))) (node (node (lf 11745353871) (lf 3440961) (lf 11745353871) (lf 11745353871)) (node (lf 131403384938639) (lf 94567664025616) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 109963377180726) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908965) (lf 9076680871163843870740) (lf 1908965) (lf 1908965))) (node (node (lf 7822230220957885309060) (lf 3162487) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93694038668630720082395158) (lf 112160387203096) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178579089) (lf 10403102742) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577380161132323242064) (lf 140748495257636) (lf 13577380161132323242064) (lf 13577380161132323242064)))) (node (node (node (lf 11074183301) (lf 17249001663) (lf 9445561718239270469668) (lf 11074183301)) (node (lf 319523) (lf 10940039198) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 7084369466302363254814) (lf 4362592287) (lf 4362592287)) (node (lf 1007691) (lf 7674674271766769500168) (lf 1007691) (lf 1007691))) (node (node (lf 81000834017446539126980612) (lf 3522845) (lf 9445669823322025230406) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 13690830915) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 8855256906177794457646) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 91268994875406) (lf 7315693605) (lf 7315693605))) (node (node (lf 114910844559503) (lf 3424585) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879686289) (lf 7822284257551779889168) (lf 11879686289) (lf 11879686289)) (node (lf 130306960629957) (lf 109964048269376) (lf 130306960629957) (lf 130306960629957)) (node (lf 59930162339885) (lf 130851950936086) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 100615582834823) (lf 878301992559493136) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558553) (lf 6641602571436743295004) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327135043605) (lf 13288824902) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464106941382832) (lf 15570698344) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 11208302727) (lf 17248952513) (lf 1107986675215024184) (lf 11208302727)) (node (lf 12148056197) (lf 11677319203) (lf 12148056197) (lf 12148056197)) (node (lf 11806492703664705601592) (lf 109961766567966) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101305037) (lf 8560226073697495678984) (lf 15101305037) (lf 15101305037))) (node (node (lf 112710479093893) (lf 3260711) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 15033983072) (lf 97318390292645) (lf 97318390292645)) (node (lf 12101532530700077006856) (lf 116559910174766) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7449944167) (lf 7305649321597894688782) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013723795) (lf 3359067) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 5829873772398985314328) (lf 12282388627) (lf 12282388627)) (node (lf 13624729743) (lf 112163608428616) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 8707610882799672016918) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 878297595049787416) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 7084369465202851627036) (lf 12953526453) (lf 12953526453)) (node (lf 134704470204565) (lf 101166881923128) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724904574675183108148) (lf 114362363281476) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1138823) (lf 2023639) (lf 135255500439656) (lf 1138823)) (node (lf 253979) (lf 783715955829489692) (lf 253979) (lf 253979)) (node (lf 94905178124558540946620442) (lf 8855401011470265925660) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1761493) (lf 82472499068936) (lf 1761493) (lf 1761493))) (node (node (lf 10268778631) (lf 3178761) (lf 9076680890955053170744) (lf 10268778631)) (node (lf 15503646887) (lf 1008906383028650038) (lf 15503646887) (lf 15503646887)) (node (lf 1663171) (lf 7527082324569524437036) (lf 1663171) (lf 1663171)) (node (lf 140752589652176) (lf 107761535320076) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 87420906365063) (lf 3277113) (lf 87420906365063) (lf 87420906365063)) (node (lf 34637770711055) (lf 6346391609265000529936) (lf 34637770711055) (lf 34637770711055)) (node (lf 7181279307) (lf 7896161325630509187124) (lf 7181279307) (lf 7181279307)) (node (lf 9076870068535266164902) (lf 135249863294996) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108525703317) (lf 3162479) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759972) (lf 8264952076524132401176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 1062924287105400840) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946281) (lf 9445795897723312766998) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 2483134469) (lf 17248985321) (lf 828759099465728036) (lf 2483134469)) (node (lf 990895282651873420) (lf 878300893987373086) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074909) (lf 7527055295275178770462) (lf 4094074909) (lf 4094074909)) (node (lf 1843353) (lf 134149546344456) (lf 1843353) (lf 1843353))) (node (node (lf 13624254603) (lf 3277079) (lf 8560226106682844512324) (lf 13624254603)) (node (lf 12416491657) (lf 13087801408) (lf 12416491657) (lf 12416491657)) (node (lf 8412634141899923931268) (lf 8855392013067104190508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 8560117989505461846028) (lf 1892515) (lf 1892515))) (node (node (lf 44531361898509) (lf 3547567) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959783715651726) (lf 7822203192758487072784) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344237589254090412032012) (lf 116560447045686) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908937) (lf 8707800032884510294036) (lf 1908937) (lf 1908937))) (node (node (lf 47832447000599) (lf 3277175) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 117657945423896) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728595) (lf 936833944711200790) (lf 1728595) (lf 1728595)) (node (lf 132507192107217) (lf 108862791794726) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1006706695) (lf 140753999085758) (lf 8707908128071660404772) (lf 1006706695)) (node (lf 1466531) (lf 810742501865848876) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 8264961087021922041886) (lf 12953575607) (lf 12953575607)) (node (lf 1810587) (lf 9445561702846107680776) (lf 1810587) (lf 1810587))) (node (node (lf 95117487743115) (lf 3473695) (lf 9445795924111591833670) (lf 95117487743115)) (node (lf 11611234443) (lf 14228414548) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 7822284274044454305838) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 108861181181966) (lf 15906709733) (lf 15906709733))) (node (node (lf 114910844559497) (lf 3457357) (lf 114910844559497) (lf 114910844559497)) (node (lf 132503030833297) (lf 7527172381168909221904) (lf 132503030833297) (lf 132503030833297)) (node (lf 8117504253868195217548) (lf 8855355995265201438784) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873069) (lf 6125057705276382412822) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118208171532435) (lf 963877532305375248) (lf 118208171532435) (lf 118208171532435)) (node (lf 1405154423445291032) (lf 8855211860285916020764) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14295916741) (lf 15838961772) (lf 14295916741) (lf 14295916741)) (node (lf 111830139851395719213236274) (lf 16510222454) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 13355835527) (lf 17248821441) (lf 1062957276011003972) (lf 13355835527)) (node (lf 125906229502117) (lf 819754099167117364) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441222253865304120) (lf 112160789856286) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 14832738461) (lf 9445669789237164769288) (lf 14832738461) (lf 14832738461))) (node (node (lf 7526974222789667537028) (lf 3391789) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511141) (lf 5756068777307456864272) (lf 103915728511141) (lf 103915728511141)) (node (lf 110514274869385) (lf 131953073193006) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986864231) (lf 9076536752677232869390) (lf 7986864231) (lf 7986864231))) (node (node (lf 29139004465171) (lf 3375457) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 85772107743256) (lf 1482805) (lf 1482805)) (node (lf 114362766901390) (lf 8855401035659521736776) (lf 114362766901390) (lf 114362766901390)) (node (lf 1648378493627318318) (lf 1107982275423682582) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 31337759285257) (lf 878301993096364056) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515701) (lf 100066027552796) (lf 1515701) (lf 1515701)) (node (lf 12618104422856248672326) (lf 936856485035114564) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443547861) (lf 135253084520516) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1204363) (lf 16577880279) (lf 135255768875116) (lf 1204363)) (node (lf 1269907) (lf 918823944650850332) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 6420241643651337650206) (lf 1548443) (lf 1548443)) (node (lf 15101255833) (lf 7674521149379438624776) (lf 15101255833) (lf 15101255833))) (node (node (lf 9731907717) (lf 3326217) (lf 8560226100085774745656) (lf 9731907717)) (node (lf 11879637157) (lf 12214362166) (lf 11879637157) (lf 11879637157)) (node (lf 97926681079912863791333380) (lf 7084369473998944649260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 129751768203276) (lf 876647) (lf 876647))) (node (node (lf 10671497359) (lf 3391803) (lf 10671497359) (lf 10671497359)) (node (lf 11142328842320922066958) (lf 7379409277394614468624) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1925323) (lf 117659824472116) (lf 1925323) (lf 1925323)) (node (lf 13282160193960349040712) (lf 7305649324896429572116) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108525670533) (lf 3408241) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 100065759117336) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16174948553) (lf 936833944040112140) (lf 16174948553) (lf 16174948553)) (node (lf 62129856913489) (lf 107763145932836) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 4630814725) (lf 2105577) (lf 1062946280089419812) (lf 4630814725)) (node (lf 10551960965571011592206) (lf 864777994370547742) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559197) (lf 8855220868584682405918) (lf 12953559197) (lf 12953559197)) (node (lf 761939) (lf 6789149491433807593480) (lf 761939) (lf 761939))) (node (node (lf 1155085) (lf 3424537) (lf 8707908145663846449220) (lf 1155085)) (node (lf 15637815433) (lf 13423108168) (lf 15637815433) (lf 15637815433)) (node (lf 47833655336967) (lf 123156845821996) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990851) (lf 9002947933666353479692) (lf 1990851) (lf 1990851))) (node (node (lf 1225023080250851340) (lf 3293509) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 97318524526737) (lf 7527082309176361648144) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912724082885) (lf 8855446061760190873654) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 91269531746326) (lf 15906726091) (lf 15906726091))) (node (node (lf 84023517546404981246148614) (lf 3187075) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 6641539521041959993372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430150867) (lf 1441819) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856689) (lf 130853024677926) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1543626759) (lf 2105473) (lf 7231952430489609371686) (lf 1543626759)) (node (lf 10773132750418740527108) (lf 13087637548) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292335) (lf 7527136360068471586846) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 8707745983091911983112) (lf 1810525) (lf 1810525))) (node (node (lf 112711552835723) (lf 3195173) (lf 9003074071839315427408) (lf 112711552835723)) (node (lf 8633859947400709554314) (lf 1080981565829988419) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874311) (lf 7822320302841473335342) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 130851414065166) (lf 16443613413) (lf 16443613413))) (node (node (lf 936845489248256140) (lf 3391829) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 132504104607889) (lf 109960827043856) (lf 132504104607889) (lf 132504104607889)) (node (lf 8707854109071898083468) (lf 8855401031261475225664) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057627309) (lf 7305649325995941199894) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782210711) (lf 10939924496) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 95667980976156) (lf 12416639157) (lf 12416639157)) (node (lf 117112149942421) (lf 16510050422) (lf 117112149942421) (lf 117112149942421)) (node (lf 16309182643) (lf 114361557975096) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 7305658333200028598407) (lf 3195139) (lf 1044949474571255888) (lf 7305658333200028598407)) (node (lf 1368103) (lf 954862087988478004) (lf 1368103) (lf 1368103)) (node (lf 869299194305118384) (lf 8265105202209998159902) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6376054815) (lf 9003074032256896827400) (lf 6376054815) (lf 6376054815))) (node (node (lf 7527046286980976582788) (lf 3359023) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130304812916909) (lf 7526956208386795044880) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512009) (lf 7379562419573154644020) (lf 13490512009) (lf 13490512009)) (node (lf 7986798631) (lf 7305586274501646270484) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801155093) (lf 3490145) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538930286629) (lf 8264852997332330070040) (lf 33538930286629) (lf 33538930286629)) (node (lf 1712209) (lf 116561923440716) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 7305793441184017317910) (lf 16175194343) (lf 16175194343))) (node (node (lf 1261038683667218440) (lf 918823944382414872) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953526425) (lf 8265006121918684200988) (lf 12953526425) (lf 12953526425)) (node (lf 103367511432038389123694614) (lf 76974940848136) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 129755660517446) (lf 2023543) (lf 2023543)))))) (node (node (node (node (node (lf 548871) (lf 1684411689229533238) (lf 129756331606096) (lf 548871)) (node (lf 10268893321) (lf 1008895936929988632) (lf 10268893321) (lf 10268893321)) (node (lf 499739) (lf 7822338307344378200092) (lf 499739) (lf 499739)) (node (lf 14430036119) (lf 5534689829625983565832) (lf 14430036119) (lf 14430036119))) (node (node (lf 9739988966106397196292) (lf 3326211) (lf 1071986465498316908) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 12080144436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620096901296) (lf 131951999451166) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1585337444088922204) (lf 82472767504396) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 25840603750411) (lf 3359031) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707655931444491223180) (lf 6420169578360718196752) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490495625) (lf 105565196386356) (lf 13490495625) (lf 13490495625)) (node (lf 15638257831) (lf 101165002326036) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516071190675) (lf 3178857) (lf 99516071190675) (lf 99516071190675)) (node (lf 93089501971846011145191444) (lf 94568200896536) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750395921) (lf 123159530176596) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958123) (lf 8560181045397803286550) (lf 1958123) (lf 1958123)))) (node (node (node (lf 7158066364012550996100) (lf 16577896633) (lf 140753863966836) (lf 7158066364012550996100)) (node (lf 10478164998020038606868) (lf 1080949679992627228) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466523) (lf 7527046288075924013086) (lf 1466523) (lf 1466523)) (node (lf 1843413) (lf 11812274184) (lf 1843413) (lf 1843413))) (node (node (lf 110511187435657) (lf 3440913) (lf 9445777902016500924472) (lf 110511187435657)) (node (lf 11879637129) (lf 963875879145463872) (lf 11879637129) (lf 11879637129)) (node (lf 112713432342661) (lf 8855301941074556616748) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 792723703766220812) (lf 1892581) (lf 1892581))) (node (node (lf 96217938911367) (lf 3350935) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458762415) (lf 7084324422609508073488) (lf 131404458762415) (lf 131404458762415)) (node (lf 42336231399437) (lf 7896071254737473241142) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145191) (lf 7305793440084505690132) (lf 16175145191) (lf 16175145191))) (node (node (lf 7822230220957885309074) (lf 3195253) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424767508503) (lf 8855337958876459368472) (lf 65424767508503) (lf 65424767508503)) (node (lf 114912724066449) (lf 96766955577364) (lf 114912724066449) (lf 114912724066449)) (node (lf 70926084153425) (lf 130852890460196) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 10000375941) (lf 1007731) (lf 7305739405685070168100) (lf 10000375941)) (node (lf 104464276209814) (lf 1008895937332641822) (lf 104464276209814) (lf 104464276209814)) (node (lf 1564735) (lf 8264952079822667284510) (lf 1564735) (lf 1564735)) (node (lf 1007711) (lf 1062946278210371592) (lf 1007711) (lf 1007711))) (node (node (lf 42333143965709) (lf 3440925) (lf 8707800060372300988486) (lf 42333143965709)) (node (lf 1044936279761125512) (lf 1080976068271767619) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12027736550504384708614) (lf 7084369475098456277038) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852597349) (lf 82472901722126) (lf 7852597349) (lf 7852597349))) (node (node (lf 114908697059469) (lf 3293511) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751783057) (lf 100065222246416) (lf 106114751783057) (lf 106114751783057)) (node (lf 130306155323589) (lf 7896107289032050409536) (lf 130306155323589) (lf 130306155323589)) (node (lf 59930564993069) (lf 114359276273686) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 87421443301511) (lf 3277185) (lf 87421443301511) (lf 87421443301511)) (node (lf 1515577) (lf 7895918118056491204636) (lf 1515577) (lf 1515577)) (node (lf 16309182611) (lf 12349038648) (lf 16309182611) (lf 16309182611)) (node (lf 132506789224625) (lf 13154779204) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 4765048839) (lf 2105569) (lf 1062950678941237304) (lf 4765048839)) (node (lf 12148121765) (lf 918829992434565166) (lf 12148121765) (lf 12148121765)) (node (lf 1564831) (lf 7527172388865490616350) (lf 1564831) (lf 1564831)) (node (lf 6241820701) (lf 8560181037701221892104) (lf 6241820701) (lf 6241820701))) (node (node (lf 112710479126669) (lf 3162407) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068316684945203691532) (lf 15033172003) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259970569) (lf 112161863598126) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 792723703900438542) (lf 15369543845) (lf 15369543845))) (node (node (lf 82814444134824463330082835) (lf 3473751) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12282405043) (lf 117657408552976) (lf 12282405043) (lf 12282405043)) (node (lf 14027382927) (lf 7822338331533634011208) (lf 14027382927) (lf 14027382927)) (node (lf 1080994218401956012) (lf 9076536757075279380502) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7896026202252887867526) (lf 878287699444989976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 7822230220953321111580) (lf 12416639129) (lf 12416639129)) (node (lf 14295802005) (lf 1044925283906158628) (lf 14295802005) (lf 14295802005)) (node (lf 1675403390463279188) (lf 135252279214136) (lf 1675403390463279188) (lf 1675403390463279188))))) (node (node (node (node (lf 1204357) (lf 16577880279) (lf 140751448047696) (lf 1204357)) (node (lf 12416393353) (lf 10201096216) (lf 12416393353) (lf 12416393353)) (node (lf 516123) (lf 8265096193911231774748) (lf 516123) (lf 516123)) (node (lf 135804116066455) (lf 7674512142180183867400) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 9740205143287027277828) (lf 3514795) (lf 7674728341350577111096) (lf 9740205143287027277828)) (node (lf 11745419399) (lf 878307492667850806) (lf 11745419399) (lf 11745419399)) (node (lf 680003) (lf 95669054717996) (lf 680003) (lf 680003)) (node (lf 15101305041) (lf 91268860657676) (lf 15101305041) (lf 15101305041))) (node (node (lf 87420906365067) (lf 3522871) (lf 87420906365067) (lf 87420906365067)) (node (lf 1433647) (lf 7822122127965194256400) (lf 1433647) (lf 1433647)) (node (lf 15638012041) (lf 7822338320538517733428) (lf 15638012041) (lf 15638012041)) (node (lf 16577781959) (lf 127553281785876) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136283283) (lf 3342697) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447573) (lf 7379508360984463310872) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843385361) (lf 131956428636256) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040911023) (lf 8781587010278994346006) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 2483101701) (lf 2023657) (lf 7231871364596804927524) (lf 2483101701)) (node (lf 846763051944411276) (lf 13087506460) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575917) (lf 94568603549726) (lf 4362575917) (lf 4362575917)) (node (lf 1745049) (lf 114358336749576) (lf 1745049) (lf 1745049))) (node (node (lf 1006739467) (lf 3490067) (lf 9002902928456405270596) (lf 1006739467)) (node (lf 12416589989) (lf 12885426211) (lf 12416589989) (lf 12416589989)) (node (lf 125908377182341) (lf 7896125292435443646508) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876131) (lf 8560027917512914272268) (lf 1876131) (lf 1876131))) (node (node (lf 6420178585566483398790) (lf 3473729) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7010555477762724118670) (lf 6715398548333900709904) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162573) (lf 7896125297933001785398) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145161) (lf 7674737328758622568468) (lf 16175145161) (lf 16175145161))) (node (node (lf 1237015) (lf 3211639) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 8265096191712208519192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178546321) (lf 10067337238) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577380161132323209296) (lf 11812519974) (lf 13577380161132323209296) (lf 13577380161132323209296)))) (node (node (node (lf 13221666949) (lf 17248936127) (lf 7305793448880598712356) (lf 13221666949)) (node (lf 1351843) (lf 10603749406) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 7379517371482252951582) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608356753915930) (lf 8560117987306438590472) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 81000834017453136196747268) (lf 3359007) (lf 8707908146763358076998) (lf 81000834017453136196747268)) (node (lf 3154485291) (lf 13691805772) (lf 3154485291) (lf 3154485291)) (node (lf 15503909063) (lf 100067235512366) (lf 15503909063) (lf 15503909063)) (node (lf 7852564549) (lf 11812323342) (lf 7852564549) (lf 7852564549))) (node (node (lf 97316510998665) (lf 3457353) (lf 97316510998665) (lf 97316510998665)) (node (lf 16174686381) (lf 8265006115321614434320) (lf 16174686381) (lf 16174686381)) (node (lf 121509793800333) (lf 7822338327135587500096) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429734148749317144620) (lf 134150485868566) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 118207768879239) (lf 864780748316999696) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542169) (lf 6715389547731715719196) (lf 35737953542169) (lf 35737953542169)) (node (lf 12544308438262509879364) (lf 13288562758) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9445818463007429755056) (lf 15839133804) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 13355786375) (lf 17248821441) (lf 1153022671488811064) (lf 13355786375)) (node (lf 15369412773) (lf 11678277678) (lf 15369412773) (lf 15369412773)) (node (lf 11806492703664705601592) (lf 7822338308443889827870) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101304989) (lf 8707800026287440527368) (lf 15101304989) (lf 15101304989))) (node (node (lf 112711552835717) (lf 3309863) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 16107462768) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614661) (lf 117659421818926) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986815079) (lf 8560027918612425900046) (lf 7986815079) (lf 7986815079))) (node (node (lf 14161207443) (lf 3391835) (lf 14161207443) (lf 14161207443)) (node (lf 16308953267) (lf 7379400274593406222360) (lf 16308953267) (lf 16308953267)) (node (lf 16040681615) (lf 7896161336625625464904) (lf 16040681615) (lf 16040681615)) (node (lf 62129856929839) (lf 828759098526203926) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 13745439023113) (lf 810737553325326360) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703129) (lf 7527091322972686172188) (lf 106115288703129) (lf 106115288703129)) (node (lf 9003002017000365523092) (lf 127555160989800) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1675403389523623988) (lf 127556503011396) (lf 1675403389523623988) (lf 1675403389523623988))))) (node (node (node (node (lf 1204359) (lf 2023607) (lf 140753058660456) (lf 1204359)) (node (lf 221203) (lf 878301993364799516) (lf 221203) (lf 221203)) (node (lf 1564861) (lf 117658213859356) (lf 1564861) (lf 1564861)) (node (lf 14430150809) (lf 6789077433839769534472) (lf 14430150809) (lf 14430150809))) (node (node (lf 110511187370119) (lf 3211529) (lf 7674737348549831868472) (lf 110511187370119)) (node (lf 100617059360903) (lf 1080963973643788342) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 7822230229749414133804) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 108861046964236) (lf 843877) (lf 843877))) (node (node (lf 96216999387271) (lf 3309881) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049777679) (lf 6641539514444890226704) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679563) (lf 8265096207105371308084) (lf 1679563) (lf 1679563)) (node (lf 1908841) (lf 140747421515796) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190661) (lf 3244399) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 98966247473176) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206733) (lf 10403020812) (lf 15101206733) (lf 15101206733)) (node (lf 70926084202605) (lf 91270471270436) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 4630618117) (lf 2105589) (lf 882802294994272292) (lf 4630618117)) (node (lf 8117414155484147122316) (lf 819744752982736926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 7822203200455068467230) (lf 4094009373) (lf 4094009373)) (node (lf 1646745) (lf 135249057988616) (lf 1646745) (lf 1646745))) (node (node (lf 11476787339) (lf 3326231) (lf 8707800059272789360708) (lf 11476787339)) (node (lf 15637717129) (lf 918844280247222339) (lf 15637717129) (lf 15637717129)) (node (lf 8412670170696942895236) (lf 116559775957036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 8707691942095406694412) (lf 1990891) (lf 1990891))) (node (node (lf 44531361898505) (lf 3178821) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781505959783715618958) (lf 95667175669776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827885064449117683724) (lf 8265105215404137693238) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 9002947938064399990804) (lf 7449976939) (lf 7449976939))) (node (node (lf 47832447049751) (lf 3309943) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418967) (lf 123155503644696) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839167571) (lf 1153003976569872406) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107185) (lf 114360350015526) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1543577607) (lf 17181884606) (lf 828759099599945766) (lf 1543577607)) (node (lf 1351717) (lf 918828892922937388) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 8855256897381701435422) (lf 12953575599) (lf 12953575599)) (node (lf 1728715) (lf 7305793433487435923464) (lf 1728715) (lf 1728715))) (node (node (lf 112709673787531) (lf 3490079) (lf 8707908152260916215888) (lf 112709673787531)) (node (lf 15772000427) (lf 14227767363) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453701) (lf 8265006131814288850990) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 114358739402766) (lf 16443580645) (lf 16443580645))) (node (node (lf 792713258540826760) (lf 3490125) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953460881) (lf 7822320286348798918672) (lf 12953460881) (lf 12953460881)) (node (lf 8707800064226900869260) (lf 112163071557696) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 792723704437309462) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782145171) (lf 1008895936393117712) (lf 118209782145171) (lf 118209782145171)) (node (lf 1405158271937331224) (lf 94568469331996) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 16443416787) (lf 15838699628) (lf 16443416787) (lf 16443416787)) (node (lf 16443662547) (lf 17181311104) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11208417415) (lf 141303419248833) (lf 1107993272284790852) (lf 11208417415)) (node (lf 125905692565637) (lf 864790095440904244) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691389105) (lf 7896161313535881281566) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008927826794610844) (lf 8707908112678497615880) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 7527046280383705464964) (lf 3457325) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 5829855753602429288464) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399367) (lf 7527091336166825705524) (lf 14027399367) (lf 14027399367)) (node (lf 7449927751) (lf 8707800029585975410702) (lf 7449927751) (lf 7449927751))) (node (node (lf 29139004497941) (lf 3408225) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579237) (lf 6641539518842936737816) (lf 31339638579237) (lf 31339638579237)) (node (lf 130855844003982) (lf 117661166649416) (lf 130855844003982) (lf 130855844003982)) (node (lf 16175194347) (lf 7305739397988488773654) (lf 16175194347) (lf 16175194347))) (node (node (lf 10330428896601853558792) (lf 864780748853870616) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416622745) (lf 7527136358968959959068) (lf 12416622745) (lf 12416622745)) (node (lf 12617996332616565440534) (lf 1062957272454234180) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443547829) (lf 140750642741316) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1335435) (lf 16577650871) (lf 140753327095916) (lf 1335435)) (node (lf 1269899) (lf 918820090991370268) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 6641602572536254922782) (lf 1564851) (lf 1564851)) (node (lf 1761481) (lf 8559964864919107715080) (lf 1761481) (lf 1761481))) (node (node (lf 10268778629) (lf 3244301) (lf 8707800052675719594040) (lf 10268778629)) (node (lf 12416508069) (lf 13087719478) (lf 12416508069) (lf 12416508069)) (node (lf 97926681115941660810297348) (lf 7896026213243641315372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 134149814779916) (lf 942183) (lf 942183))) (node (node (lf 11745239183) (lf 3440955) (lf 11745239183) (lf 11745239183)) (node (lf 11142328850567594852366) (lf 7526983229984559317008) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1663115) (lf 8855446060660679245876) (lf 1663115) (lf 1663115)) (node (lf 1621353597059760200) (lf 882802293920530452) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117110136348821) (lf 3457393) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 7527136356769936703512) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 10403037198) (lf 14027399313) (lf 14027399313)) (node (lf 70926084202577) (lf 108862657576996) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 9463472261) (lf 17248886969) (lf 1071953479344177188) (lf 9463472261)) (node (lf 10551960982613777399830) (lf 878307491057238046) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 95668115193886) (lf 12685058221) (lf 12685058221)) (node (lf 761931) (lf 8707610875103090622472) (lf 761931) (lf 761931))) (node (node (lf 15944059559947) (lf 3490073) (lf 9003056050843736145988) (lf 15944059559947)) (node (lf 15637880969) (lf 13422362691) (lf 15637880969) (lf 15637880969)) (node (lf 12027736550504451858498) (lf 131952938975276) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990819) (lf 9445669791436188024844) (lf 1990819) (lf 1990819))) (node (node (lf 1225023080250851336) (lf 3162439) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 132503030849709) (lf 8855247882485865283600) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912724082829) (lf 123157516910646) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 11812388886) (lf 16040943787) (lf 16040943787))) (node (node (lf 84023517546408279848181766) (lf 3219847) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651925142) (lf 6715326497336932417564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16309199059) (lf 1441947) (lf 16309199059) (lf 16309199059)) (node (lf 141303419347121) (lf 134151559610406) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 2617368583) (lf 70926084087873) (lf 9445561719338782097446) (lf 2617368583)) (node (lf 10773348927599370608674) (lf 878300895061114926) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819292319) (lf 7822284265248361283614) (lf 12819292319) (lf 12819292319)) (node (lf 6510321749) (lf 8781532959386884407304) (lf 6510321749) (lf 6510321749))) (node (node (lf 86321394720901) (lf 3227941) (lf 9445795929609149972560) (lf 86321394720901)) (node (lf 1417261) (lf 1080981571400237142) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 8855337970971087274030) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 134149948997646) (lf 15906676933) (lf 15906676933))) (node (node (lf 936845489248256136) (lf 3424597) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8855301943827497320592) (lf 8855355968876922372112) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14027415751) (lf 117660629778496) (lf 14027415751) (lf 14027415751)) (node (lf 130307497500845) (lf 8560027923010472411158) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782145159) (lf 9664225296) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107974297) (lf 6715425576528734748700) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832804037) (lf 16509788278) (lf 14832804037) (lf 14832804037)) (node (lf 1108019665060905138) (lf 127555697705016) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1062963873080770640) (lf 1122313)) (node (lf 30239724199943) (lf 963877534721294388) (lf 30239724199943) (lf 30239724199943)) (node (lf 9445602264933595545776) (lf 8855401012569777553438) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843297) (lf 9445795890026731372552) (lf 1843297) (lf 1843297))) (node (node (lf 1171471) (lf 3408175) (lf 1171471) (lf 1171471)) (node (lf 130304007577741) (lf 8855121781696298680336) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147913) (lf 7527136372163099492404) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 7674521155976508391444) (lf 6912794663) (lf 6912794663))) (node (node (lf 46731190509573) (lf 3514795) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339638464533) (lf 8855148807692109463576) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 117661435084876) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 7674728322658879438870) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1261038683667202056) (lf 918817891968114712) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1515673) (lf 8855301932278463594524) (lf 1515673) (lf 1515673)) (node (lf 14430134471) (lf 7674476113383164837896) (lf 14430134471) (lf 14430134471)) (node (lf 65428660084791) (lf 130855172161606) (lf 65428660084791) (lf 65428660084791)))))))
set_option maxRecDepth 524288 in
private def p38072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8d28efc3fb08f947762a88760a3b702c407a51d98b7e1f7a4dfc989134f26fc4d351d784a60b5401351b980b646e28eac3a50511474e22b847ca3a3225443dc87b127e130a8e7c0190d81473637f84c38916130a8e5c48b00ce13124d4c999135147261b38428a38f013c0d251c584a21c3436051c3a21622528e0c16f0c0617228dfc5d52365237646e91bd937e225a8ddd10b130d256e8d4895aa373122c2618089236f24fc4de889492bf26ec4af51b58f2204bc2ba51b38922141c8d8c045096d24f636087d90cb50996125893d04c946be225846ca35b10c4237449d891212728d5c48b097d46a64de893ea34f195432c8554a34b092c13051a380d602b28d0c4890d92138c24e40d181a2467e44f88dea33b145c2aa47d78fae196a488c37f0d9600e413143d587aa239c4de8910a33705a40d240fd88ce216207cc0f9001a03f28ccc5870279444622f9110a31b463434351978ce2128c2aa5195903e215a8c9c21508a206c411f51918d124636238918592fa25fc49851558436091a29dc2d306760cd229bc5370c7e14ea48ac86f117b116c42c48838cfa08540d9823d10ff17e4243c88b11a506b628e878710b210843a041a7834e003c0d64485890e105c242487d809e12ca29fc00910fe21f205ac0b50a7e03da305c80d10ad0f5e4dd88bc8107119442d40078db212c2002c05700b2016c02a81310106020409c860b000e3fe476a8f451f923ed419183d70dd600121d8c6cb04c100161548ffb000a000414e82a51f3e3f6c36583b087af014c1548ffb04a2001400082a505363f6c14e83b91f3e400436586ef07631c7c4c4898b10fe220c46e891504c20f5c16f82e508d23ff43e0835e800f04e402b8055000e3d1c2b38ec6800f04e402d8055000e0ec476b915720110ec600380550ace159476e40078272020c02c805500a6001400091551f963b5c7db83230552454480283b1053a1bb47ee8fa10d96001c38f8fed131221fc46e826306ea0dfc1c08f0d201605a402785ed040a06a28aac05900aa46148c691550552159c76c518da30a020c02c805522aa124c02987130ace46348c7c60709a546362778ed3000e0a74765518b88c221522f4c60509a5176e2ed85e90cb546261b78428a30f19c42ac518386ce0ef28b8c04f035145b64de89869fff05a40f3470793322452305c05700b20154029839f0e0e182c7638f3d1e7e0c8c8a84707873e04e4041805900b60154029800500023fe476a8fc91f6a0c8c128829b0d4e1ac4375870d0e0e0a747ff8ffb1f3e1b2c003871f22da262443f88dd04c20b7c17291831ff9182e09c805900aa182c7db91558ace3b323b9c5450cb5182e1cf813900aa014c8a8860b1f960c8c76b460b80a60e7c8a8830f0e26124c09c808300b2016c02a918722e213bc269860f0c1645542af85670aca3b8415483450672367c76e8ed90cb615143b98edb0dbe1daa8c3c39f00a645440418055230a0c9419182a9053a3b7476c80071d95461609c805b00aa45522dec5bd0cb5460e2a387c10ec9460636f854d096145fe338865aa2fb45e438f4995930e26f44ca517b8abe182c32d5179a2ea26228bbc6e700a212d23b9c6f50d8a1e5439b871f130e21ec4ca8772a2eb26fc46e48e5868a16ca003c6ed0d92001400080070e3e03244c782611113222447240bb843e02ea8b9c0c701922f528afc66d0a2e165c2aa489191b21a244488980919f457c46751719da63f1c1918fb2a2df0a6c386871110b545b67f591511f6545ae128829aa2d305b40f0516782d20782879c66f21e5459616983390669458e0968334a2c3110c119515f938625d28aec19d031a009a8adc2d3066908ce3398232a2b3217434451578ad215c47fc51559f963b3c2b38fc88493086c0968248a28b08648a251538f2221628a8c2510e260a6a8a7c43d0905453643388691ac5227e4d9889e800f1bb400351438432450a458c9991161264e4d98992a29726fc49c514992ea25864e1896092d323144bb48f5938223d24b2c97f12d1222e4458964a28f25a44bf890ca28b19d48a1c43d046924f649e897311c543d633a90f4800f001c00086c9093a1c7c8a0c939137e262289fc73b0ec544f61a0913a933f0b4c198488d911a267a89dc3f908f944e61f790faa26f100c1d7513584a60954214513385a60c22449c893120e0eba889c449222544c644688a9027944be49588c593822312896c267087e0c0a895c16f048d44a6495890593822412893c495092e196a892c5b70bf1448e1b3911ea24310c4602511f85a610fc214511d82e607ea88dc441032611d288cc43f04ce0c2a88bc235046211040d44cc9889611246645115863e104c1d7511386c60eba888c21b0392091a887c6e3096d443646d910b937a239a499c8911265260e43d89830d4924064d0890091fb270c47e510982d2009a883c21b0491441610a844d08e20904881c9292203270c46748d792fe235a87fc419077943f61f690fb887211f287cc43f060943de3528987137a260a87ac21901e243ce2218234a1e3112c465c431042611c406289310452223e44788caa1df084c062822921db04f446289c1114908ce10c8195046511d610c823288e711d42008472a1d7084c3318431044d1a3610a867b089a08fa345c68d0c761a2a874c3cd089211ca873c51d0ae5) (ReplayFast.packedGroup 6 0x97e125825e84bb092c12e42638496098a114c213045108ae109822a8447084c111422584260892250c489094124d61e49112847f085411f423d842a08f2145c24d05150a0e1268282850f09341434285849a0a12263c48b098d243e49a890e91b324d446c48cd926a2332460c935118122ae49a88aa910325fc440495792fe25f2493c97f12ad22fe4bf88be910f249c4434919924e2462442c9731109251e4b9894692ab26844aa494f9342253a454c9a1115125364dd894c923f270448f48ad938222b24a9c9c112a51ce64e187389243270c49041679386059a483c9c3120d25b64cc89c6924726644da4879937a21e23eac9a30fa91ce64c887388d4b2614352464f92e2193a490c96d0c9d247e4b7864e882b248c20a491d923e1052457c921082922b648e841482cf22b40b34881915e059a004c881001121e643c8008910b22140044887910e002294fc6b70ec5498610c92608d7b01e435e525380ce494a1e1c49307850a6e128829aa40b093c90242618d9a09828e0c4972381473603391cc90fb124443e518189224602003c491000d43ce10c90f282e308740b842dd84a60b72117c219045d08c610c8230846f086411b427b849e09ea259c491096512e624884b889a7124c269437384aa0dca2e4c4970b91091610d82448487086c12144b5892212d2258c4910961183e387860ea32b11848ca515180f645428bbc49122ed4a7603080671dc94a6e2a484b4a46f109421083bc897f1bc42459237097d4a660e08026861b043c01342898de609349468288860f0c1c20d830ca52f194c2bb46998d321c6a92ec4fd092618141e1516d8ca615d2262c6f1098a45b490451238dbe497249fc45d224523c64bb868491cf249c47844c5849a122c473893f051213141cf85f103cd4a560b4919b004e039c33a851b0ab14a4e28b8558a52346ec38e525588d20f6245bd255116d4a3e7ff928da3761c7a8f8c6c90de247c2945c53f12814a2632b8610a50f145c2b947678cea1d9a942c5cf250725dc4aec9c112b94a0612882c6a4ff44bc235527d8a3a1d828fcc7d70cb605bc2e445eb85fe47e22eec5eb0bb949ee1268317050d127e244849ea4bf09341445259849a1bcc92f524f849a496418b924ea3a31bc48e84711826602221dcc07704a20ee438852798de2130a092c125004d47de8a09208913b22748fb871ca4ef47dc44e52758f22020a27dc07909f517662ec865a8c1f124c03c860f09a5486e031921a933726d44cc88ed1ffd1dd612686f9062e1cdc144899b0ee9499602c926487ab07d41c183d4a4e7145c32d49b38d9e17343f643d5874a0f547ff49979366265a45ac3ab0be622d4929499b91e2249c4cd52518db24942938c86b0d2949462f392509237270c48d8414a4df116c4368482a4db249c45b47658daa1cec3d887648983122c260526b8416010405652698e6a02b2933c45b21f94936033924d24a5499637e8fff0fa6202492a88f0a4c7206c1e0524da49a23c225bc491096d49863398230916726f4459525f87460a2292ec491009649728c7c5170aed3ffe1268ffe848f091c8f544fb8e0a124c27d918ea47f170432d522f89160eac9179253247e251a92ec5510969496e2a785430cb517a6249870309f617a292cc6f70985495e40686c0a3ab251c8ea8804a4ab249c4dc51d592e626da4d6c9bd13593ffe37e91d4811f1cec3b2408d811a0004047420384063ffa928c49124a146f646288d092730b6c214480ba37a24e2403c80b0d3e201a928c04f24a1494e12686ff0511494628284b6a49f251c91f8286a49b249c4a491cca497119c8aa5249931a1c7a4c7c98f11e1491e1d1838307aa4872922c00b00361b8c2f284b6a487179c0d242ef85f60bbc2145241a296250291fc97311dd48d64a392350e3121ee43d8936a47b0bfc2a880f6a4771b1438f52398c06196a91bd2330e3d48d64b9898ca46746a44c351b1892613d48d852318dc617948d9510f8922443a4c7c927131e1c6a917c6fb0be61312916d20900b62634915c08b113725cc44d43c38e1e01bc26943c18782107c1e15229807e050c84049118496244290ec24d2439489e0f381e5001e04740565225849a0e9414491bb0e4123ae47588a19366228235ec6bd0d66463a911c00f00160782910c00b03c5487e12682872386022a90ec6f300c60a2290dc24d02ca07c41d18289116b06f4476899911690e7640a881703c90e661ce8419073148662d08694a42f1e04429515388ca454a90acd0703d310b42178c9a83cb07a400b81e4a317205c8c55213a04e3eb41c28f16a423382471a83851c45483e226867b2319483628b85748ed705a40d14767803a036c88b46a98ed61aa43b348f7934223da905c23102d2445a47dc93511f54826378871ea40f0b3c18f52058dce09ea2eec5dd0cb5480e05880f2a403048c01351ff8eda15ca14dc45f08c60a6a8fec45d077547ee0b481e2a3f31b7c2a8876aa3ef249c4c751f58dbe44fa8f9c06723e31c7c43d898684c3092c01a82e504c147be0b481a8a3db067c1cb51eb816204ba840c0b101ed41f683f90810f2a41f2895c21b2256196a0c6c18d23c147a612887118e220a6a29dc4570a75479e3298572a3cb0fec24251e38696120a492c415126a2492484c9bb1211478633984748493118c12442358432)) (q (ReplayFast.packedGroup 6 0x13f4815903912de473482091a9130e20b415f8720813300dc08682c3013202ac26a84fd1dce3d5c815805f0de640e48e6897f0b2646a481f89870e421c7c91d87930d861b2481e90370e76477201bcfa3006e0ae408684d502c63b94774806307460a2436386c91de648c47754163806e04340b18f96841f130c3ce923482c7141c0b182b9208a1b2437984d50e3e261c8d491cd09fa411a0b1c05d09aa49641d188ef128e473427e8879209d00de01b8eca814746a48e64037821a13547d080371ebe3d5437984fd1eba47348d489870146058c4508f5a82c71354390923b0f2617ac7b040a389aa141c7444037821a026405580a90146135401b88b510f6083c6f39051206649341cf81e703ca00740b68162841f083c818902f00c247c2107c20f00be250c0f3839f126e497a4a1c05f003a08740b6893724be0e7c0b181e4926f23bc8858947130e473482788a18d921c7a43dc5070219058e90680f708ce0bba085c66d0aa500de0868099015613547d088b51142141c0b18037206221ec8174037849a042c01b8489209d058e7568ea51d56473436491a9130e482201bc0af00be083c085904f006e058a450d05120663abc085c05f015e04d48e6924d12860e7c45081e50472042a45ac4fd021921e6364828882c70aac49b910b10f2497c0b1839f03cd0436958810c87871b1c38f42ab806e4a82086ccc3021a3b2a0aec9872216497a086cf9902ba043415582b925350afe3d3904282bb043403792af0786057415c8f9882bb26ec7d0410d9f4204340ae8ee500da271c15692aa82bb0aac0868ec91f42057478e894924a23b140b28eed057e3ba40f888b51e3105769558eef249e01bc1e192af0de648c477a8ef11de60eac3ce86c7131e4872086c15d055a0574036922d1f410026004810c8eeb1b6425a415d99860572107c6f30dfe41420aecfa1244e3e841558ea700de0f0c4e192af09a61bac7808f971f424a2c15c820f008a02b40ae91231f4e3eac7d283ab0ee93c068b78f5f1eaa3d8c918805f0f3a0c5c7b286c7131e0a1a753c06f13860b0c03789c3251601bc1e189c3255e134c3758ea70d4e48c48d985e725464a9c0f88f009d4f3d648b78f5f1eaa3d8c753923100be1e7418b828b1eca442c36392a89e3320bc77a420fa0963c64155820f25630a9c7cc420f841e4a6e7cf8f3b1f364a6c7cb52ad887a11d294ec45f04854a6e1d1924c937726ec7cd504b9e3201bc95789c713860f0c7d083ff20953c667d08f1925364a747d052a79f363e8c7cb8f01248e3ea2952c67504614a767cf84d71f394a6e03789c325173e742718fa280132284004516f9ebe138c7ad50538cae1552744ce891ebe3d747ad887b8de2018401b887b2541412e94d8f9a8e470fac1e047218e461a5c39050498dbe4a4a816c5ed221d3c7603789c29e333c7402286d91e313c767d08f1d00de489a7b3c51b01753c767d08f1d0976489a78ecfa11e3a489c4e3820f05853c7602282ab1f420ae41538f6703da3d7482892ad2062082c9188f1d248e414a7b3c4d30d4e3c6631784b69d4f0e8c1d28f6699bf14b424e495b80d6444a4a4ceed09ae3baa155c06b0556003c04f9112910f4504754453f9d521b2401d89892296127a155c2ab0a7e0afc7cd4593a056164c9268f19073e080a2c9d29d09163b9c8158ea7049a473492680af006625241cf888702c6079a155c53f00d63e8410380ad222604c400e816302d205bc9528cdf02ba256c2c982ab2069164e7d082c3254e19fc2c94f1b8de60a1a2c9d02b207247348b785929d531b2438e4cdf85720a9c0a7835b06863ba48248f1b205a3aa4126805f015e00cc66f904b255e411c245928b23994abe38584d299bf1e7418b8cdea54b01ac103911302de05a400e80ad0a7e3e84951815d12b64a9415592ada092137482352a5a2da0b0c95292a6a5573bbc26e8eeca553261c38d52a7a2da18e41f4883b03ca17bc8839123241a105c210830508ea03ea4add11302de05a426989c70d4e1c2c161895b0aee194c952c8410d29493e77784e31dd5256e31c883b0aee194c28b924e8b27256c2c952a385723e6a950c52d234114fe29f8cc3857a3e6229fccc300d63e8410380ad25423e6403582a7029e3b2c8898f9f1f2e3a34030816302d2122c12691cd015e3c044a080330a7d4a8603584d30c1e271c385929b9d9626ee7d18f971f5626ec7d3528f82d2444a661c06b1f42081c0568cc31f314996396882f10721f7c360524f896a17ba917c6570ae948b64e392279f4613747cf4cc3840e0f1c03582bd054e0d6c1a18ecb1f463e5c88984dd09c605a47cf8f9d1e02134c918870b07323ea47d383830f3a0c5c661522581a6009a90fc875090921de43b8484a41719bc2208234a3f319bc11848eb821a23ac143487390e612128b7cee7207601843d186f1098640f48d49123130e40dc3649208a22f119c88349bb80be1e744dd511383c6079c877c45f220d271e38984d293871c142694107820e14fa4e0d12723f11dd602f8774937b01c491349bb8de648924dac059243d268e270922c9343086490549998432445a4c8c43721dd2616379928e92ff1bdc92748b580ce22d24bec25122dd25ce248929a92e30e9493243d580b20f524b7c067245d0ec612583b0844f084c113423b842a08ea120c2150481) (q (ReplayFast.packedGroup 6 0x37229d0c21d043e12440228026a73f1aec3b4539d87e60b029cbc42310b1467e2809396819b467c066539b87c20e5a9a8c04d26a14e5636f9394a73314042a393978bca12c2820c05b20814e562a3808ea727087410c804d03494e461c881aaa71f1cec8e2538d849e094416153838dbe4e0a9c5c21d0436181c0f15389913626349c3c6ef0e3d4e161398302a707151c25a4209843a108c213821b03c607ac10483bc8f2b1e5438d538180ae07bc043537f9b9a13646e9537d8fe60e5a6fac67b26b53676226846e9b373674297852b1b3536766ce85311be94dee37891b8a6f306cc11e5377819608a29bac28d07ce0b223acc7530eb21b029b9c90912594dc633192b0a6df07540ed8026a6a30e449a0474d8e9a1d1c9a8536d88be07748aa536b8cc642d29b4c45f0392090a0e5c1cb22a94d9e22f81d904854d9633190b512d21a1a9b1c663216a25a434453618d1604f49afc8ab13014d760768236a6b709049acc8cf0d0d4d4e1a29352a5134a242bd53578b32463a85ac437018a08a23dad0b51cda136c862408f8f6a023a9aac4d709ca392a9a9c28d06654d4687b871ca69f180432d45d38b6e174a976c0a506b64bb29a6c81708c2215a9a5c19307314d2621792f4a68f02949a2c35b02c14d0e2cd919ca6831b9413d45238c92148c2e8533f89a215ea99ec79106654cee2328337902a215a199c33708420cca99cc19524c14c562209314a66f219440a9216a66b205493a5333851a0f02998c86b265b1e0c9965317903e4c5a997c28d246e0cc2996c46510b14cae337911aa653039c118532788b621bc98e487786b221da1fcc3f926454c962e28170a6470d64439513d88ae44f298fc3fd263d4c861fe92f8a63f21d4240531d88720fbc240531b859e1d2c06582eaa633183c4e383bca62f07441df5315832608ba89cc45722714c4e0b593118fb21722914c66f24524c32987c43909014c364378694a617246c47982e8a61319bc95f530787e21202982c3fb24594c0e40b8856a603235c48152ff8cde48622d4c5a90cda49c297ec86922a54bee29c86450d054be621e8480a5ef0d64242514581ce451289cc34722714bd616782eaa5e719bc97252f18a2e154a977c8650f06462a976c3ff0e620b2a975c66f10ce4afa96dc51f25b54ba644286a4a5cf1d6c3aa86c0a5cb21c490c521f87fa487a971c3e308f949be133836907250d4e1a9926ea5bb038496e52e185a60cf408f879108ca0cd296fc26707254b7606a8026a5b7044c05d52d9869a099c16052d78dbe12da96ac2930775451e8a383aea5a703a40b052d19212234a967c66f08e94b2622192c8a59b1e1419852cb8b8205c2964c66f244d4b1e0c98396a58b099c1ca528b88760cec94552c3899e1b02960c3fd09094afe2d18694a57b05cc1cb52bb80e6009a95cc09505951ade35586b6a56f0fc424252b588b6477a959c45507ca1202958c177044d4aae1cd92a9884a0c12953c42106094a8e22d886f09054a863228538a537067c23a528b88ae120a2ebc5d70cb5496633792aca49f0b84456524986c6246a4aac9550a6908ae219866501960604115523587f248b61ab8484a45321bc22d866f087a08d40a9848292ab2554464522781ca08d245dc8c51175487618191f785ae1d8235bc6b70ec143ee22a83db21f54776146832ea28719bc8a151c38cde08d28ccc0c9020a09048cc91a19152235278ec4ff1e3944260389108a2df1bfc143432d80e60cb28a0c6cb005e225c44a917522160ec41318f1b08660b3c891c6f300b23c6c92f8363089e22be18f8901115d414609891b88d43226c4c681b98de61c7a083c8951166442c44b824d1dd20e8c0b286a10506041c0dc504f86fe0972819c6e72065412e8a385f8a08f012c25950458d8e268e01681f51345410e37380510971410637884e1005e1b2c44e503f8e7e0b7281ec031011540ee32d903982d61722388c02b00aa1c4281bc60709e2271a819c051096d40c601586ed02721e7444ec89d011140be2af902d8bfe196a0c1c18304c540ae44d92489ecb0c5c78d4f638bce21f27afc5df0baa3d762b1865a841f1bb41074f5b8db2140c4b94f59809e40b24b9c04b12e53d5e2b6865a9e330e0478c4f558da6127278cc6d104c5337e3698cde8def1bdc015813923713c0628c874091630d9c1df41839162060a77ac6f9050d3bce37c8059026e0c5c04491c3050d3bc61c181f117193bbe10391a29ddb21ec24e403b80760dfc1314eeb8072098a774c0630746497a773c95f0c9d3b9675589889d9307140b84ec58ce24a4a757c0a311b53ab648886cb22f93aae8ba8262916322c44704ea783263a962208e898cea11d26f3c03d0d961c744c4914b22ea12748d2852105be48a2661c947131a157637988a08aaf155c329855c93771b248fb82aa865b0cb44c7c70d22d50c360b4830d23f525fe01381d3025d221e44382aa8bc7117c1df45d98bc617620dcc16503e206e24b7c687123e25da4a4c16922e1250e1b791d885b70b6c36046598cb215d249bc5ed097123be3588760806f4ac401b40b38e7e02cc16e48b58a46247a3dfc2ff0f7e1aa243dd1410e3121e622c84828bd7116488345938a56468215fc4610851058e46290ea821b018c92c409985fe1aa201bc10d0e6a00dc81d8037058604347d0809909aa) (ReplayFast.packedGroup 6 0x462aa6bc81728cd44c689888d4a9ab1cc43e454d383824b2aa68c1af299f0914900c129240153364329216a997440c11f52b98e620d3c13394c9257247a2a64c731069e099c16154c788a60902095c76d10b504960958124a23f08741b4911ea947049ca5154c584e6065c1cc535d83364d72a61c10508a65162a60d349297f23dc46454bd91ae240449493d0a97703fc12254b9a3d6002c84043138626246aa5bc673224d52d60c5819b004d52ce23083670e5e2194305918b102e52648ca87770ef64ff41de83bf0c6e473c8e2802503c552c6881823aa95f44bc23854ad83925072251c671094552ae8818470a3db11048f654a9a206090261dc44b089a30eaa53c73b06090e2e21f842507160c0a4bec97d00e6441a9c8c67528a12ece3868251279a1b0416b84290616011c9c84b7d976606dc5be54a5884a106c1ca54a38242009aa50c187004d34de8aa912b03cd31565cd8d3703663152a4fc36b0fbd22fe45f8930a93b119409691648e8314743a0549b86d2009aa4cc7f71089525e21f911f226a0dac36043a986320ea411d54958cea08daa49c5b50bf1524628c851b05b9522e23a948b04690b6e89a82db0851523e226844918a9332e2258ccaa91b06d42fc548b808e03daa44c23508ea011c8405487a25e11caa42ce911f9604d4767548390ca4fe2665c4491995520609c8e90a2b711948ad547f86d610a2a3ed437073551ee214913505ae1b02a3cc07712f951de9d49192a8eb440c2355473809612e2a38c01d03cd51be0348244a8db21748a9546b86be3f5a251c4a30aa551a605e9292a8cf119c42d5465833e08daa31c78f0d81509e3399426a8c3205c90b545f90ca454aa2ec2d71e01516e40b9274a8b319f41205457925623149ee54558b2a465aa29d275105a454aa28c5952525513e4169274a89b110c0788308a89704140d8823aa8931e0c19f87caa88f117c214544589464bc294dc4412535510e0db94418cfa08faa1fc43f033e03c411b543d84de0b2a9fbc34f27ed50ee3b6831a894b12943745439879a3fa214cc6c110320a641de5437884a0c2a40cc81110321b02a1ac31f0efb23f449447798ef21df436045e386ce178aa19c26705954f1621f833f04ea0b4c182410780c6041a8ccc45323314eae26e93c491d7017c475463f8de64eaa291c63f0a45083e26e820e937713744dd51f189b247c23b3c00d0ecd4e6e3fc939aa093145c824540388b2500aa18c679224950be3639386a78f1b449e344c380b6130a98bc461262d4de633e9378a70300b49c052c788824b1a958c435256148f621f92c4a09f00e48274f6580b23d9266fc03519bd2206025923c842f085c4404167842e059a39cc8490e711f5642387d4a48f07c4923499f8672267aa16c43726ed4fce33693f29eab00f47aa516f80ce45ba9c5c0792715489e2219226a53719cc94d503780f240da49bc6e3126d271e03d89c6a40b0144902499f88ca1e3c148899ea85719842c28688a6ef19a49bb54298cd249fc9bb542788ea08d4058915c833b067411b539b86ce067c9cd51fd851a47f2a12c5170b2e15daa11c42f08d51d363a5874ca84326249c3541f8cce42d29eec66927b95076231812d048541268248554a8370b4c2218303060a03ac06c8027051e0b0c16087b100d20cca3bfc77f0d820dac88f541981ca4c523bfc2910efe267aa0bc9750d0d50560739338a82706c4346541188be0d9c0e483df281f205c1df540d8cf2198c343540b8f06219407e529d83ba4a7243fc87f047d502612091a1027d501e2208232a80b19f40d9823ea26f44dc235540386a2120aa00c0ff04814ffe08e9106a3bb11748ee53fd88ce215a9fdc1c908be0eea9fcc78101f94aee198833501624aea954c43f25514fde21f83f504ce4aa695492c4a7eb1e3440988528f3f041446188c9118a440447e88a9125608ec09e846b0f3e0e8c19053f38a2e165c2ac53f18b1204f29f7c13d114622948808953254209029f6c86727d7205442953e980e647a29edd3db0aed4f9e02785dd25ad4f9633a8234a7c71e1c36053e188b635329efc59925254f760638228a7b747ac03a8572a7b31cc43e553d788ca1e0c42a53d58fe61b0292bc81324ad4f4e23380fd10ae1dec92b53cf882611249e7846aa7a31124167846b082a4f3e1d083188a9b145c32d85450aed15062a0854d0cb54f3636e938e9e37016478d4937809e24da24fc03d0da6127a9e5c6710a2e16f29e4d17504c1082603c860f04114f1e1c28262a7331b7c9cc53c580ce083a104c60704114a469488286a7871e9c39053c18b2a48329dfc3a305114ef603881eaa45700f436991a4a39f006c8e74b09807607d491588e280771b4c01d4af595ea2be40bc8b0895eb06040be8af4a777236c45981bca70745e41d8449d8d921272277c4ef2705490e0279242878b207c1e253b9829236fa9dbc1a507354e8e10e821f27454e4610e821f0d721aec01345ed8bda4e420c1c6d1070a060a9dac8dd1221467e371919ea76744348d244c389b6130a046c1f301194ec602c8088a75f1be43ce888789c6221a9d6c06f008a4e8427a86af096923ae18b86f911d54eae362871ca753440c237503189d21b2c81853a791ee24ba921c21d0432490a37bc4df0ded149e2938920a74b25d434253a38d5a1abc013537fa6fe)))) (q (q (ReplayFast.packedGroup 6 0x1d3c3f4916b20da41a4833906b10224f32a92c1052a49206e40d81dd077d550e0d883aeaa830d9c14a923d07261fcc0cd818b25ce475c182553f81e22182a32c67328c954f61de8777238954ee3c094d8a2c7118440f9162aa7303c4a9bc675252554d64329504aa6711241e6846eaa6306c479f552b920e23f4883915501fe06bc18c84130759020e1fa808310ba4d34a29c13b176e545c09d843f10ba099ca2993f52a56215c429841f0f0e48f4a7287f315d22bb4360552b976e0e747a08d3f29c706c4642545388ce4ff48aa9107102a04a45f9d51903cd020ea71945329c611945f9836729d6205c041832507792fcea71813b0492523c5f995299252547e8808bb7190a501499a8d8aa9c70fd4a71497d88ce25f2a71c43f0276538c133951f06ce205c23094e5247a0e4c1df83bd0ff21fcc0b48077034a004c5d9885aaa3f30ec09d8bf32a3b24a4880944b976e33cc642944b1a7d538e133821b027610fc2339155226a5464a718367102e10a4a72923d0726519c1de82d70ff21fcc38686c100260692a71c13b1996538c5f9551986d205a41c954e388ce25f48aa81af29c52fce239847108622fcaa71c13b29c62edca8bc3cd1a7d2fce5b983cd17e5538e49683d704ce04ec5db81fd00fe021416387351af153861b48394a22b03f49fe9155220e1db43fe81af01fe4452a5ec81f10b5458e3c0885a8f0b1e148b15497883e0da4a7154698b3251a2a1bd27f04454fbe1968572a7ab10142354f018ea63c029a5c7f9073106663fc819907314ae6a0f8d86911f0314109888f05ce095c1c9839906c21fe448d8d871186507a447c21311e623e448d888f06c2507c1cb87f91b0d4466a6e93d507313bae05e8860938b10fca1b839290c3099c1a783068f3f1d2c803413ba9f204ea3c4c78f0f12525a09dc3f702760d9c6798461262e205c2258d8b077e0ef40e4827d190a0414a6188d5220224044948319064210143b6847110ba462a09dc79f0326110466583f71a7e2ba45768cf31dd632f421782cf223204ec6c7886108e22174a909529190a04141d488a311e604f43d292f490c311040c99119125623d497a8ea70e96360209dc441032632f488c8cf3059e10bc1ba879310ca54ac9fc88a311e624a46428471020a21844e2917502760bac173802f0d9a098a88cc0bd019208dc33a8d809dd7064c22083f7292a5374a8e92b91dd61d8439d951910b13bae0c98441292a36046798ae915da3bac64281052572363c2c48d3f19960fdc9a587f91b0e446405e813d27de228c45495170f2e440447e892f063e08ec190840529c1446622094bd22314ae61fb92b9299954766798ae915da3bac642810503261104a4a8d8107ee537469f8ccb10ba21946c785892a2e04f405e94bd22321d8439d934b1042216ca8cc41f25bd4d2e133934aa97b109496f4eeb88ce4c548aa910701d632ce0e092008f3f332c0988d3f183233cc2189519197a0314167951f1dd6363c1af94bd033232cc6c388c90f3e199c47b8c8505d6119c88387a501fe2642a5ecccb183233cca8c951f10ba32f41678431042634fc1fb9531190a3704082951d075252f446a5531aa4254b2775c85d19e632f41678c19018a10c41ba879310c227148ba952b118623cc11182eb05ce1b34775552b99e632f416783a92a4b4fe464255218fee09bc1cc551f997a0b3c062843107ee11c4878892b0cce231447a8d8719660b9c3fc94f2aa3333cc60c843115da2ba469f8ccb2a32547c05e95251b1e54c40c381972a42231449584710f3e54ac642553198320fdca6e952d190a547446888c50452199ca97c62f1b0d54b65768ae92a5303f49fe878724ad5496a8c8c192a524fe4a9255298862234446293dd04523604333875d1b0e1fe49fb551f999633cc60c843115da2ba4a948187032e548446191012a3e54ae23394e2aa5354646798c1908622bb457483f729ba54a4642952d2232547446888c527ba36043ab826707321fcca95552da9ba108416b860b2a574fd4360552981fa4ff492b82d70e764462a93c75d060d54966428cf329864cdc6c553d381fa1ddc9e95519983210c41fb885d10ca11c4494892b125e4404462888d27ba3604a909519017a08a43338d870ff2548e1338398aa4305cc0cc82270cce361aa8cccf32a32547e642951da986188c6c5551987ee53746c78aed15d254643a1875724ae519c3b687ad0b1e546e31b8d78aa33537421f8aed15d2446421282d7072e495c3f994670f1a1b02a28c5170ab6514481953ef8b1219949f75517914622a488088fd125e08ec23984710746101418c5515a74e4d221d4d101020a0ea43238240aa2752bc9ee551184da0e4aa87c257072932ce0b98199044e088c33380c51965543693f93dcaa171ff493a50ed818e43b2a84c2d10ede0c7aa83c7fd242d54163c08858aa07065c1c9550188624f72a7fc0ff26ad53f63c093daa9f70a341de54f9a2a620ac93a52c78fe64b1aa7bc49b0a6d53d632886570ab553ce12b8398a9e30954a4d54ef8f0603f2a76c817035e0efaa4ec791293953ae6df893ea9d3197488d54e785ae10a2a72c43f04ea1fdc1ca43a9842a440447e83a912354a660e39298a607217498154e3a402441aa4ac0f1292953861d1846aa9bf119c07f9106a9bb09d43fb8398a9b71f8491e54d990ca) (q (ReplayFast.packedGroup 6 0x112c2178471176e24a447e958b08ce50ec3818d3ea877205c837885b04fa50eaac5c08319e632f4a928d63085e112c23f885d08e224a4880813b190a512c082823b29db0d9c23094ecab03234cab7c3d703f55496434847ea587219423f51ed8fc205cc2e9504d8aee15e428e92c29037117c40d50358ff247b223fc083209a562c09d847f02620d7c7e28bb7269a545a23fd3f908fd1b961c986e5072d11fe23f84410262563c826958b19e604ec61d956f1b02032464295252b0240d4230944aab1f19d411a87810a2e16649ed558d88be0ef2ac5d04d1ac55626220819b07320124117558780f2079a12fc45f04bd511e1b39446ab030b3c46888d511ea22a4480813d063e15f43b694d50e864d246b1504d88fe1104826557f91ae1052abac2c3059601b48b554f3a97e0baa23fc47f1831518642e93f89c7b2174a30488f84de1cb4163447f88fe020c0988213111e11a409d843119e6112c65e956d176e0b3ca7988fd1c7a0d7c6e08fc512360f341b08d3f2afe105cac095749c7b11fc0418cbd2ada223c67982cf29e623f488084690276112cac0831904fa520c642944b0476118471e4ec58b323b12974c3cd08d5223e4478d629c7b06bc71e427f850209fc974558580e20782a79c437118623cc11194f305cd55fe21b8395072e095c0b99584831f063c1cb556b88b655aa447ccf3087211fc041888f06ce0e541cb825702e632f4ab684372b0d543e16782e6a91b21a43bf488faafe33cc991843908fe55bc16795891a7e2edc227888f0c8e190432590b5118625844348459066e4ff46c587fd2919223e06284370426223c0b982231186232448d88f706c2543c1735589859e031421b8c851a7e363c082845307525112ac3c2cf2b0b55c411154f382e653caabfd31d1ac554f632485f8a63b116c901c869263911fe60c847f010604c4abf953d06be33cc7e295811d9e32f40628e912406011c01f8f051c4e07d45db553da90611fcabf813119e6020cac0956f018a56145768bb71ac60f3469f87f70fe60d9ca6c881708c254f2ac2ce931da2560e8f5800b2405560607f8105222e3212abfc13b1ac555e62958f5488ff11fc576821b0872116489a84692af155f63388552aaf7163c0a055798fee1fcc8a69266aaef0c7c47e944488ff11fc21c8cf308b612044368c852ade30641678453020a03146c79445220223f4a25823b063206bc13e8e3ca62f114c47e9069a0d20c7a23fc43908fe1164434848088ff11fcab78c85010633cc167810508a630646c7956d086e511488083a9298634fc6c58367262d511621b88a3118623cc09e941f216a4f7497a857d0b1e361c32e8d810e8651146bc5575a0de09f418c447f88720d6422d886d08fd55ce39887ceaae352fc173556f810632f2ab6ccbd018a3062780c7771e0155a6ab48cf2aad721b4a825569820a3212381c3cd1f891c063808702aacf44bc23755658b66403aab1c5b710ff19f443f48bb917607faaaec6672ab955860e38244aabf199c218955d82f2089a1c6c425071a0c12aadc013004a0692aacc4590901555e0638224aaab036405d55538fc20e52407c5c3101e1fcca4f4741a5ce1d043605551874a3ebaaa7c0fd105a519aaa6cfc3074a3fa2aa5c67d2801394e26c8e649c7b0d9c1dd4e179ca6385c1d58e3caa9301aca37554782f206d47035545a2aa01c48835541887e066c075822eaa333ebc76783171fa153469008242a4fb165493e54538a2e15ea93ec575241a49f2381c70310b550fe01f80aca83719cca1f53e38ae2400a9e6c00d025d4f162e4865aa5ab1db445e5267a7ea4f8c42c51e98b1e04fa88cc9071185429e1398398996745546599106a14710fc139819b072541be1b3906b902e0ef2834c76d10b14196a8c905f80d6079a826c45b090140d6a6183371b15395613a92a893532174240498f801e079a470c457069643f2041c0831ac60d2c933489f89aa1c7a3c4c2cb058601b48f4469d80da263a067c0410731020e1fa846915da2ba40418219087e033c42e878906ce1184a72860b0d391e262349453019f11a45768ae902762edc0418219087e033c1e68d3f06ce48f4a7287f308c21a76a7386c110320a541de425f83b24b52067c46904ce2bb409d8bb70106086421f80cf06ce0e4c0cd818b04be01fc0428d790e6a0b1c14991d7057d097e133843f019e0d9c1c9817308d211cc49683d7027607fc5db40cf88d211cc49491010f1233cc225826702762edca2580cf00fe02146bc873503ef25f416340cf88d21a746c78473125a0f5c49788a904ce020c11082df06ea04c40fb906f1caa413415e82a7214e417c36586f304be237c8ba889f13121c7c26a858f028204fc85180af006a16cc29080ce83ef11a41338aed15d204ec5db808303ee0e6441094670f1a1e1c88c41f795da2ba40b9819b031653440fb478988d204ec5db808304320ce47e283cd127e34fa3c2c4650f111dfe40b93fc8eab12642e8469d8106086421f869d05a60cfc5748aed0f0a099c18287550efe107c1fa941b03160e4a3a7c33f05a61d3a3c2c75b27891d3e23187848d3f03ac181469d8f26020c21f82df02760dd45db8ae915da099c1a783f50e625324165806d0d3a0f34aa08d3e8d3b40d483286cb04be237c4709175132626a44c4871b0d3a1a7c37586ef0dda) (ReplayFast.packedGroup 6 0x363c3a8950919e502fea2b885d018210ac20b84192baa1df443295d51a7e363c05f8cf28efb445c07f885d0106205c1f49467077a1db413e8d6319e656943be91aea8af020c69080c12baa105c42b9155035e1ff4215877f28ae358aa8ec20722a9515e6658d3f26e70f249b9427f8f363f320dfc569222d030660c80831a4233cc060944b04fe06fca2b885d2b8a569a0dfccf3187610c46df951d10ba11c4494892b2202231464294c32b3a06faa8ecc3b0862571469f83c908d64ddca8e55c587123f5a13fd44b010609fc6908cf328ae2174ae25457889610c4a2b8470ab8b1dfcad3c44b086234fc1e4846b28af515c6c0427f84fe020c690427f99e6569ca2595db018209fa189cdc1123509fe2188ccb10ba11c449588c51252020c47e897d042634fcae28dc11f5e0d8c189827eab4f33cca2595db0106569aae1c3ff0e620b22ad3cccb086234fcaef8929125623f448388c52b3a578c6c3552b8f02519aa25d5d51ac54c0e00f8019025d441623095d30f0e216a060cc192baa030404191051a42358c69f843518760f2423589291256440446287df2896567430b8d86a20b5754060808308c234846798d63190a10d461d8105071211c488289290c765744ade83e7176d241640b885a8713118498140c18182306213fc67108ce086cad39116842f248c40240c181063484aed83a9069e575421a95e119e6358c6c78d3f089e11c449588c52b3a361c31780bf9ac610d42278471125624144628929120e23f449883c906c62bac573846701062edcae1911722aa54ac0bb92b1017e030407f81af2b920e2431e9509126a1b4410b87d304fd578e338844f08ce086c07e93fd0eda1ff449a81af048a569e07f831f059a10a4ad39272abc310d4233885d19e6358c69f844b079211ac49488fd120e4452aefc3c908d5576e0418d212baa10d43bf885d07d2205ca33876d19e6358c2258471125223f4aed81c92bbb0914adad5b50781576eaea8d63086a112c238892d07ae119c04195a5176e45540bb81af03f5478e21d91e2abb30f2c1d755d790d24acaaeac3a9256b10ec1a592b4a493113c92455d38d8220643c6885aaba3114c082910111fa530c11d8d8b035e207c1e0885b2b9f09f43b6831cab9b217494555cb86de0ef23efcc852886362a27cc4f90159171e2e387deab8f20acae355c9920a0d8cad28386ab8f20dc3ef5269a4d20b02ae2d59d1b0d570e21a822302ee2edaa89c33923bd4b8e22a92e2837f362c9e58d86837710c4a894003837e000c0dd55c1918a5674a974c0f82fa303aadfc3c91a7d1df63be831cab7b0f3cab392b0ab7709a404f82caab6b03fcada55b98ad2090aad2cd21176e0f3c6b1441388260d84ad2513b88b244eaadbc36d077d56d613e831caadb1ff449a54bd903e49d2a22c1b303f54dde1ff8fc4a5ef0604741417581fa0ca488b416782ea059a6d4c4612979369e6d38da911594ae6a6f831e91e74bd4a5f93768753020c09892f72ada306465e8c851a425114ab58d63089a0ea467983451d2236fc07c878311e634fc1e49423125224ac88088c528864ae4aa5d3cb1b1523ce232844d01063484146954b0662440416688f28753321422684370106348416788f32202530c6c583a922c634fa479c437118623cc494822305ce0dfc235437986f20b9aa22ccbd183210dc97b8c85288a358c22695b522a6516c99a885d1a7e362c2389103288556d60988c852ada33cc1af81051d22560c7675445997a363c97b8c85183255b4a228cf308d245348a9554ba4ea1e4440f83332a96362aa22c437059e04142299445220223f41d494c3063e34fc6c5876d08aa52f2ad9c735059156c642e9504ab5f118440b956f90d2215a999d56f118d4bde65e92f71ac63064ab684370426020c69093331a7e0d8c1e484492b4250a4494892b1b02231485a864112360b3cac98cf2a66710dc0418d2107d21dfc40b885d2b5e11cc23883cf08962edc67981c9266556be21b80831a4224ac46292b9044605dc3178bb6ab5b21943bf55ab87960f3c69455a986da47f2ad3c5c10b7e0dcaad0c44928450cae10d8467222e03f419b91552a8a079c0b68429016f0cac05b557787c6121297bcc192ada523469f886907f64bdcabb95a119e555de65e82cf089e03f488b876d01fe55da97bd2f71b1d56961de95a384fa0c6aad0c341090947661b783218fe2476218ec321081a0c72acfc7430aad4dce49a937308d5567621a86670302089aacdc44908dd510e2289442ab33231411352d1836e19f41d792d1047d565e3fa86c08fdf04dc71347eb8fde1a6c3f55595885e0ba24c7c47f131e03daa94c73d0af5540e00581a488ff005400580f6827709b4a81408388fe092423f945b2b2a358c09d8bb7190a11340418cbd085e11fc69f83cd2a5211aaacac3f108fe115c21c834108f9468e91191a2a3170c948c55593825a507428b879124ea56462bb94530b2a183aac7c44908d531f60da81b118f946868d0823aab17094c1288330a8c70d9c3fb87f305311e2e3c5946283b307640e98026aa4b01dc1975515808e01241cc503f8ce216f205bc0b7207d11fe1fa847eaa23545438154bb835e52ea9aec67508824d72a1dc5c50cb54b0e220819b2a211c0e217847088ff11fc42e808302624b0c679952506be32f46b182cf0276))) (q (ReplayFast.packedGroup 6 0x1abc9cf4ec986d23b229acc67b26b208f2b12c6630cc230322f0c66116c10036006800b025d175e2f085d6ac4715fc2c68b60ac43161c6a1561f96ba161c6b6561da8ce119c3079154a8f710fca3d561b8cc6197c6095619882e216ab0bcd2b2886357aa50c0472941585612882c0ac272314a164d9b9b363752b08cf9b05ca3f82955c43f2555583e36f84b0a8e71b7ca39560d886210bc5eb560b9da23f7409a8e92ac1304d409b8dfcac0f233c11f47ef9d9e1fbc7e556058cf64d6411f5603819203145e153bf889a52a215fc367057d018e03193beabf7065c0c39200a8fb10fc025804f28f952067e594811c4d221e3798886abf3198463a55f78cc2355aaf8d101232557be2208219293744d4a4d8428abd7107c42d539d84ce4e729f2c0e727c9579e33d844d2b8b1a24acbc8cf048156162298df4aad31be490d555188961c0c617552d8cc2197c6be535b8cf611349ad54e3885e2cb2a38c0850b1a13aa9e6c6790be94ef600a9470a70719cc9135377869a02940ab856902c14dceace91bd28850c46229821506211fc63f89596a3e7145c074859b230d3cf6a16912f0e053cee22f93fe9d6b047488b4e17882e215a479c0cb0e9623ca701c453280935a60d38f04875b0fec1d6491b88b24ffa1d6cd6909090c468808907123608ec18883ac9ad30d5c04a8b6898fb073414b83c098ab1b5436e884496fb065411b432b86563152584c4512b89264e0188b088fbf4c0caf886c08e6b01a49e680ac812b454c04a416d87d20a3491b91dc817f1b8413d4095812a05b4ab48ecf02da0254ab48c7d269a34fc05f8853065a3f54aa89376817f04c47ea8ecf2a42214c79f832d07563eba04ad15302da55a463e885316fa0ffc9a680951dc640a4196954d1a7d025605f899302620d7c0b68c7d10a6215c210878716fa43d4221934d1b1e025439a82b30e5a35a445191010c461f7a04ac16d13264d345be83ff02620d7c05f8c7d10a6215c69f8d8f19e610843c3876d21ea110c42286230c6e1f7c46a88a912020c7404a8ee1074a3b4204ac27d026216cc70180950ec235a415882f71c2e0e941d18f50812b09ac36e82c7061602548f543b7876e10a26b4c761061602f409e93f11ad1385eafb8e1702723ad23efc7df1a7d380eaf993bc98fb20549a6816d1a7e362c63e81b7190931f64c9934d1a7e1ff4041937296fb264c9a6816d18fa2df415282af05760ae4098835f01060b7c69f8bb72ad254b470185712a42538c79d8f491c2a3d4479e8f450dde1b2c04291f29c073b847668ecb1db2380c37e802f0d9602149c1552d902a57e25bec16d16fa04c404195e71a7e3f9cab48ed1065a54847d883ab1e815486af9958498fb31f4419885298fb214c5bec16d01062054af395ee932702fc43cc43d08b6264a195cc7d16f9080e1fa952082db05b4101877f01fa445c196846722aa04c4af5872d2a590bc61e48d2082db119c19b80bf01fa080c43c8aed222e1dfc19691552a8a4ff410c81e7004605b40b4832b0886539c214822f24ae0b4c178872d05860fd4afd432b8efe454c05f820310f20cac220846722aa06bc9fe87fd26e634fa34fc2690d3d57ee69f81af0ffa4dcaaf4c2cf115d579eaac8bb68407080c23380bf043204c4af395e9222e455422195fb226a2bb4900960181d657fe0c8822eabcf119c05f95e72a8a4554afd95fd88ce1dfc19b81e6abf7110c10c816d02d20bbc1175383a7061c7aafcc7fd176e34fc6c581b526e734846798d63089610b49b955e7840604c4af443b7876e579aad5c7a11cdd5566ad595171a053ad675b87a11d690ece2249372840702fc21e955907e24ff421e955908ce45541d99545222e03f410c95e7085202dc177822f066e080aafbd09f0f424272aface911c4e04cc76755f3803a005c09755f1a39e008409755ef9a7e07945db8c7d1e8157b62b288bcabd70ffc1648637013e3bbaaf4c17506bd579e0b683728fb70fcc136809f05810e861d088ae86e71f6c1b955a9813e09c416352d186c6114496842318cea0644118530f838656a21f6c3ed261d52562219494833b19cc22180eb0339579622c9154a8130414a0455e388764aca607c177181d57868248762846303b4118551f86da547aaefc2491909576e17f835eab7f56fc6904d698b1e35a2aeac47f287d55869009561004d24f6387893caba3160c0a055c982fa174aae2c8d31212550aad3c2cf086622b243cc43d10f151363ae944ca3cb0d648f2554386c60f2caa155a58a1649aaaa5c6a70dc255d2a8fc3e923f954263239192a8af187c2d9437b91ea22b41bd82e8a89710f422c899387f6120246fcd81197a1d2c6c743a9879e521c95840bfa896264c42e80bf07520ce4041945b1a7e45346908c8508a2237c1e4846f1f8a24a41ff951ea8970ea4a4e80be9327454c05f48df885a10c45f4477d879251d23a8d1032b3502fe05f8c1885f715a494940c187d20ef205fc0831a4202fc06082fb289630ec42e841d085611c4494892b220223149ee959d19e632146c394c32a96360217dc0c1017e512c20b842b269a30ec69f83c9066e11ac88187de817f020c690945710ca02fc888911701fe515c42e83a9018210acaea82df07fe358c6658471125224ac47e88c52b7e4f747e282fb05ea0bf47498f9b1fc2098436688df1326) (q (ReplayFast.packedGroup 6 0x59aa9a9c78326a54cb623296f68af74cb4249801b092a00842bd56c5a30a11bab09d61312ed15ee3c0857b2d8a4fe409757158436449ab89d0eb142205dc544571188ce0cdab62c5a52d895c3e3318990ae1b1984567570b88a6298ab84c17d2d255c1e34289690b8d233e4678684ae0b086433a9126ae07114cb405701836a5a62b62c493092a5b12b7fc8250c3e078c1e0540988a65022b7ec49b1e115bee0128013088603949c181a9045d489e35c86ad092a124433a80e70ab6489c3b156f981ce5192b7bc78306693ade1e68eb6a56f0d5c95b56d58cea039c11b4eb988723ae20e5c46703954ca633a9328a81f0d9c230940ea6e33f6c71484e11fbd4aae26d8e30a25f44bc1134eb986ce0f6c1cb459d8cd619c432a84950bb2197435c86ad14222b3c5768eb925561d84b6a80c713c2167434589771302231449985c715124dc49968a72a6e310fc24984952dee2ad49b88a5108a637d407f85a50ae95bde218844b08de0f1c1e6839706ce2a7ab6acea3159e004c01080f50b3a1694807459d95da15fc2ce8ac0a557407c5678491255614c47fb52ab9d72284432e801300423a8c07a92ab118a25dc343868b0cf615f4b658a50a557197411485c708622a2455a835104ce4aaa760c36707b611541dd4eb9959e1ae435680130922008407d876914ba032ca168eb91d82231429596d4adeb1164983552387ea548a562c9690d15274e2c889d294032b140bc8a00ade72b640bc8a10ade3279c51281b314255bbe2c886888aa71ae435684950922154c2aa82ff0ec55bb6133828d05b941be230906eadd706bc34656e98e963a72b73c2190cde449a1f7c3ef23a523b616f87628f2b1bb43ca435388760d4a10bc21711d95a7637d969cadcb217c55a56e3951e217c54c56e1953e06c40da8a4484cb00f413256df85520accb2c9182adbb2b6424d8aceacc719ec2289662adb706cc77d56d988c6441ab6bc49309225b5c7f584dd1fdd5b5e26b84e31ff5394e2738e52adab25dc3454a3394c628cc4349443066e29a2b61d6c31ba25b3c80756d3869a099c183459d892612542ce96c492ab031c4aa56d19b92449ab67c691224d5b2e24984952d955b36463895f0ba15b2e08e8574890710e424156c7ad8e1a1ab64c52f1fe15b1e33c867b0afa124c24a8a450ae615d43c0811d15be16444ea56c58f0215cab61c6931bc61a3c89353d19f424f4478c487b8556138c43d56c18266021ab5fc055026e13a404456bb80ae5aeab5ec6cb0e395aee01781f301155ae64e38574ad6f0164948527980c249e2261c9872352130ab5ad1490d09130e37884c2ad67016c01681f501155ac602b81f320795abe0188592a7631c7493b93b0ad5b012417b96ab828a420249ec4931279495692a835e8bdb01442f6402b805604e404456a98bca40ca81ec4e720795a9e2f390328f2b1b143ca48eb815e23aab52c6c70e355a8e347902cad432dac3a58b60ad3f1b2426c9208ad3b01942f984c6a0a719c482985eea5231bcc948569b889a10b41b1846b062224a2b4cc17926665572b4bc44b08e2101418f5695889a19ec8c8520388ce480aab7c45b2add5a4e0d89193079656028bfc51722fd0996369826491bb237478c5691884e108c1dd568f80d202b2b46c02f011157a622795e8a3971bfc8e550a19f424284b45c3851e455a26a5790ea9ad7271c1dd4b5f8b023602250c4a116b615fc5af44a18b1a161c6b5426584ca12825aac58b0b222d52a81c0172a055a1e4b48684ad0b197c33c85d325074a0c342568383621144b025681a56246f4a02567f88c6445c8aa81c1294559f63d6888d12f559ee8c2868aacdf119442a558b8f1a15ca837c3e120dd555e3349556a9670f84a5954c987ea53223b3c2190ecd534e218966ea61f0f9c98754038312534a9cdc44127354f1e01c93c6a6e310eca0145c7886a4dc21b8c3710b8d4f460178fa09207240c9e844c580ce131295dd58b25750c36038830c92ff01c44bf52658e524992a14c43728514c6603c9318acf304740af56778dae3952b3ac6072ccd59ce1ca8f59072559c621b8228acdf10dc654566d8c6e188c269419987ee0662764c1871d9156160829584acd71134a0251ad889a46b2b34c105298d599e03c84d2accb005400580f2acc7581c3445661a0660b1aa39c55128e526564ca871aacbf1fdcb2f547da8fa12cab2fc2750dd11d0636082d70e81597635384d2acb710dc1135659883e105c1ca56578d1659568c28472aca714c474c565182d60692b23c24f2c8d474e21c91d284e7198c58941a18cc630120c7c43f031e0e541cc82550342525a0c7c43f0252048c1278273240253c40c7546588825192b27c08503f9511e10d9446ac9b03bca3e855692e338bc4b88fb6ac9752d423a438d887e09cca62838d072559262188228ac8f094c18256458cc2197c6a75643a066155ab11c05b23e15456a8a9080ac3f588cb0f4ec98b8a3b22b20d177096221f43718398ac7f1b5c36d8394ac7b1b6425b563b84ce0fd416556398cbe356ab1bc42f185d58d68818702ac67454416356318cc6198432f8c06a8fb0144a3e438d887e0e32b17c83707314f161b4836b278958b622094f1072e0e5412794b4ac5706bcb025281849e4a02b0ac24f2c292eee0638bba81c7038c013562986ce589e23083baa73f) (ReplayFast.packedGroup 6 0x27c4336868f13d2401a4f8c6b90d5a1d8c24a8491224e156c4f48dd493db18d4afe49e995e629743a58ace93ab2754b73827a93ab09ec4ea85a3069a3f2a4e8c35113a1275613d89d513c321bc22d91e293ab28bc012801b00265b0c42e89e113aa4d3431a86310c4e186c54781e713f2556c0568aa1154a2aa4042954693ab2174218934d0c6a18c43138a9f14222b0456c8085079a22ea4e9c44b08e1274621d92a2939b3fb4b299006939759f434549bb837246ec14248f382e602f41124751887a44f22ebc43711e5125e898824088fb10f423e427b95da009400d8a7304f6119c24b88692e2d125e55a827b1d6a125a2cec11b222d125e13d8a732d0e5c6c4ed97150cba125c42f90c512f622a42ce867f0ce618e4b8285d713c2445c249849101fe04fc03f85690a21175e2c289d28b3b09ec24b96872e2a119c539859d04f65c5432e885f218a25dc4628a730ea1167632e885f218a25dc10d84950bae28bc2ce9155106e210400d802503ce197424a88c5137617643388a2f08625c4c1148acf06ce032c1cb843f14b9125eb43885f14e6185430f84971582162c3458977137723143a8ca2f2de643aa24bc57b04f6187c3a8849709262054308971b0cfe5c140098eb51dde16cc5aa47518afa5b2c4e8427b94e615ec012801b139627b44dd827b03c228cc4f4867b0ea2282c5568a99150627341e6842d220224a4534959a8ea327a44ea89f910be1d424eac9e90cf615ec2498495139a23548808901125225d44ea85750ae603fc08f876d13ea27c454796e32d2e298a4faca7914be217cb4b49f187962ad442f842d2b3527a62bd8a4b13d228e451a8a3f148a0f2c216885f0cf2566c4958931118a255c2e3942b14265c14521475193ea27c450283c9085a1d44a21427b84f64d321dac6632e0d0b76b3591031b3909ee5288a7304f60b7450881b315c90b7633d89ed28b629cc012801b04f6078c40b846105ba44044ba885d10821a1c1df865d084e449a16ec67b0d1a08fc2298a6484f7125c24988170c2226ec5398615107a210430f885d13da272c5208a890cba06bc230945b04f6166c50b427b8cfe004c01281a9151206bc356970d142e19dc16e822f2df60ed40a8815304f60b02544c4930922449c9bf8ac085bb1ae401086550cee10a4b7d82dc9483125c2498611035e125420e92390cba285c2be868b12ea4404528868d1569285e24984950aea285c07f93591481285eb6b849309223fb47fc84d9200926ee53989cb0cfe009400d8013092a285c20b841d088226ec40b83e1281e460c0f191950c2a187c91c883d106e069433b8ac107325b5c150859b2e3126ee53989ed142215ec012801b03c228cc4dd8ab52dc229a47a94a1794e6285c54489bb14212a2635c802500360084230881707c2503c8c1836703c6185441b8397072a4e4cb7682be937729cc4e58493004a006c24881e114665b8441e89bb15823d147a184d91e9126ee24984950922167c288857502863a1c7a28f431e9226ec7a34a1787ea285a53fc4312d3128ce249849714fd285e53989ed142e11845088a33156929fe40a86109467006c539802503c215ec5348a33287228e2534c85f15e528ce54f81b1079a3dea50bc337003629cc01281e3281e27b42bd8a112dc2285cb728af2942f009400d81e31ea527368c989cd089a2a3a4f6ca5110d2454cad78a73142227b4228970a93db19ecab787fd10d2116c19b89cd11a6242444583ed13da06cc2fc94310c7a2a24b409543142e2a4410c94b693db2a4caa18a7e93ab15f42cd970d0d0927368c994051525272e5398a510cf65b1c8da94ed08b621a445e95af2ade0cdc2b487fd13da114cb6889cb139a27548c981b110fe440431e93a493db53b4ab787fd10d2454c22d83372b5e5b1c528867b14e628cc4f68a6914c644040d9845112ea1a1431e887eada35b1c33d810508a6090488089751b3e449c32e8684a9db5b1ca768ab4ad8f15f48da54eda9da5a1e2bd8af2a9db217c528959729da28baacbc66308625a52a76ca7314a2217c508844d0432565c216842f1512297487a970d2d0658141fa94ed153d565e42f96950cba449a990d6872b3928ce22d934d22a628ca862d6c70d1529ce311857b09261244317863714e63ad48629321246a5c345288ae5156a2bcc56096dd10be11347f58ff72c0a17cc4158ff4a643431431b862f0cfe4c82a8ec1b72ac54c862488ad915822b3c33b849b2da148d622d9320a44f21a491a50c58af629cc9138eb5218a18dc560858b15e54316317951d14e6188c24984950b3615cc2ba879101fe431433c868512ea440452894430482114c2268a632b5e2992862ca4514d219ec22995970d0929ce31b862f0c4615ec33f89d1218a46d42d997052a3a2b9433c8a730d095476331865f144529ce4ba910114a2510c53989e0a36b124c00d8495004246d42b94a7392ea440453994c314a129ce539882b102e454c5314a73a4ea29ca862c637222e276c2b4971b0af62744233951d16ab431456049db81fa20aca3349d193a2276c2c68aba93a316442c589d0894312842c28b54a18b124c24890c50f6a1364b8ec4e11cb15c6e41e882f27f94c864349320ae33124c2488ff91fda136c717457b90ca15ea862c493092242a472990c4ae2f57f48aa48bbaaba05e445d56f7919e))))) (q (q (q (ReplayFast.packedGroup 6 0x4e345348fbb2022401c3658a4b0f724062534c7930f821edc7db900514d24022769c45f08ba4c0c22a8251002200641278ecb1d9a0b9476d8ecf06be57643e087b725023b6476b8edd015a1b2c9d793ab1da613d476a5591818a564451555d988aa1174981835f0f7a3b6aae9cd911c6644d43de845508ba0d7aac8c0c9078e02f41288255049e2b2c33a9587046a0b1c20b882f0181561e12882550cea4a9411a8201082e0eeaac0c455087a44d24f5c9e3018a27aa968c3632bb1460e1e492d084d3027c13482c09ef30a348c14f2380e201e48b64effad422cb2572cae51c3a3de40fa8efe95cb2b9470781f31e452b960f881ef1c990cd619a8ae5065d4f0626493c0a7534ea411f55798cf60ed2ab0c36707be0e5aaadc5350c921742aa3c44b1e7952ae22694ab2cd1461633d8473230a4882a78c59b252553b62c6868aa9a319842c39694a99f06ccb0254b7823a0912a5ac4630236090a409c8130f1e59ba29dc7910a75528e22b834121f94d7e9af813ea943165c34a549b821e004aa13c43d0cde470ca138474a92f441caa28b54a90f19e4910547b803a005c89e5463817a44b2a1cd05f001e3bbaa13d5e524ee17aa9f3c67b2cd14f4e06294f326d54ece1e792e6942f0b4c1979133142e0c0a9d2c5172b214e4e437845b10ad456e3c8915a83ff07fc45f846ea71f126c299537fa2021a329b7d10700264552666d15319994b9e22692dfab0208fa96ec41f10ad4aee0d99562a5471e343c386c0860300bc02c93b324bd0bce179830108514a6641882c0a0b73c643e988db135a202218ec453074e0e9411d930106393da61d383a320b5297e7ba83a51ed102861bf8a5e812f028404b8026a52b0bf489a52918de21b2426c8718a51b1b2402c86a1207949de05880470025499e883841704694996034814324d50a6635883e106ce1acc3538298a4af521c85a453f80721c7429f898902fa3aaa912d00d1dc204dc71b52218cbe1a1a253c4a701da15522acc5970432145c33686310c3618d42ac865b220e4834122816f08be561a900c5b70cf217da8ebc66d0b561a528e2c67b2c0e1a128ddc85f2c09147628e87870aed44260459277285d1f8e36784892456098c3f1874c8027004c88451b5802659fa8aec0132c9544f6009962ca277004ca3d474180261d02895c01329e1063e009818ea24f004cafd51058026526a862c0132bdd413600994a0a057004ca5a47f180261fc20ecc01303b13e7e00995609dcb004c94c4e978026574a73cc013220939ae00994ce9cc7004ca31478b80261e2a72bc01320991de600987789b5f004c9334d9d80265342659c0131965337e0099496824b004c0924bb3802648025c9c01329451e160098784971b004c5d942db80260b6a5bbc01327a52d56009942695e7004c95d4aed8026495a572c013271d2b7e00992e68533004c14c48198026206256cc01326dd1d66009875895a7004c8ae4acf80264b72186c013061925fe009897e9593004c9324ac180264a5255dc01323ad2ad600991c48d83004c36040278026009a556c4e52af12aa637980590d9600bc554925f155a022c1e58ee503712ab6365902a95531bcc365928c954b0bfcb554aa180b2450452e433386920cca54fc04500de13d426991b1279612d254cc13723712a4e0b482050c0e561c03c91fb08be40dc4a48a9187c2460a547c6ef2d4925262f3820512912a262f391709507051411a4a79808a12ca539c6c5149529a63658a4a94cb0f24acd4a639a26326c3a58d228f771b543dd876294bf07c45c68b77036e2e4a405ccdf101600aa52ec0592d1929460568041046d292e18b805f25212916ad3892a94870544a1f4a41808201ac10080ac8ab3004c2cb85170cde086432d855901da480451fc16b2256105c23a45598cde08642ac855527ce47e2517c66f0432039c5179328947311342188663146b52bc1144a33879e0b72112c179044928be28b859b145315649f3919c944b16448c84a23884a106c1c940e38026035c0714a218026037c9124a1b9e8238a40f78f06942f004c370938e9427003c9104a11ab3a30a2505c19325bd28162c8965694031644345416382c625da4fcc2d3067a0cd24fac42d079e11ba4f6c5f31f9127a621d834b2275189622a862493cf0f6c8c149d59f82408418b8ee08b5f039418145538b5e154a45ac1b12cc51ae69af86848d5b10dcaae462587b622c230cc085028115ee74b8f9f05ca3ff22a9c72f0f9914ae172907e8a4713742748e56892b117c8aa44938b6e05e4291892089232174982427ba8ea59aa012cac50b8d008673186b91cd5004e2bd801304f5006e296852b1d39004e009857d0926009400d849509225b9c2a980210d5a28a45108a130b02085450d85750c66189430c80ff13ce288cb7881e3144a4de43328daf1e8619f42db88b511a11ab631880130aa61ab431a96e70926124456085810c4e2804aad8f0909ae3c2a356cac90d5a2aec313863514165b9c2488ad32ab605e4b7e46ad94965b9c012801b0c66189430c955b14162b4c0f18adf02f25b6a2a9c0250036086c23391552d9e27b207dc8670d29008633685531b7e449a009c6ad13aa004c24a8491004209ecb7389e901e603ec2d5810a93e3113438146ad93aa1ab235cc4d91cf11ab635c86ad0ec527a635c86ad0ec6) (ReplayFast.packedGroup 6 0x3f5c7e98f99105a20fc3688fd5058a3f343e980ad0fce13544d39420862728c45338a07143a29645068a8515d23f141f48a9b146e0d8cacd89292202504c526832f14de0b3c6de831294c329cc7484a378892112c51b832f14c1369e80f883f1fc12b6e55e8adb1082008c00881a9049e484c5424adb804600440d487b126522b6a060c25104aa11840604adb8d761abc9c687310ec6004401181a9049e3f3c7828fc51f320dfc5314abd90764e3441ac8351fad2a8e33d919294bf086c52f4a8b8862559caaf43c588be094412a81dd078928de2268449146d0cbe128825308c60cba52ac17d1b4d281e216842f14a90c465408a95140e523c523842d13ea0d8c51981b112522b6c9d488150c8e0c4493a8a6a94eb20cc9fe4a5f88ce44d24f9c44b231905760ae8a7515160f3c4f94a5394a62a8c52f8f6e95470eac7b4905694a741b47b48f74942b285452c4a3187f6280a50acaef0e962b2a501c869090927be0bb8a0c865f046c19749eb89c63bb24f1c66d294127265338aa3142a299c31a86af0022006401186bf14a610f40d186270c621fec0568abd096e28c44e4808513b92726008801f01e6008c0d189ef1392278c4f592f71405294e31a80110046189c52981a9259d285653388751bb24b2450a4dd99bb2294e01186350022068c35780190d7e189c31887fb157a12dc0568a3114a627726ecca67154721d49824a7d84a20064011825503c656340f34a6794ce27745518627004618d400881a3143a2a145068a2b02ee3c1c53389dd14fa21048eb4aa38c6a0044011862703524ca453ecacb150a18d450686af002212e456a817d1e1218c424d8abc94ef21c49844a678c621abc00886350c4e12dc01181a90d7e1fec0988019015a2af45188a53810a2832518c24f1c5638249088e350b9a29f250ac66f0c36086431a801100461afc3138695035226642e48475088602d432d49fd8c6a28324ddc6bb0d5e43d422187612c8d1ee61ff80a52c291ec612880110032093c934938c8e67219cb88457b8cfa06cc973450f8a1e15ec79784e51e4d15ee26d84df1e51143e7068e0b09ae383a27fc731271907460e89262845b10d4ade415d82ba0f2c1e489f682bb27bc1e68a76818700440118255049e0e541c987f90349001609882510022006412a824f003e0e7c00283e901861f840ae822d08c20eec27f8395227a0e6421c80f304023a3474780ad0da213542878e91057a0d7c74d830f0de626ea287c4d50da21e4c3998e9b0e420a244c480011d5513fe542822d8262093c00283e9018613fc0ae822d003e004407b859501e619d435d86af0a0e13f428792f1271a1d8c3db928689ff3a341c08e92845b057409880111dde0fa412882552c4d05761f48131049e094416082c704aa1cc4116835f08ba0572116c25104aa11540aec82f0779030e1f4813104a2093c0ae845508ba030c16082c70e620d7a061c22d07d2030c09884fe8a1b004400f80f31d1203da27fc2510022209477783c0845b0fa4061815d08aa117c22e813104a20064011822d01565bfa116c251049e0b04163873306bd0576061825107d2095441283bc81873f4c00f801107d2006409880051d3e03cc89e80c304a23efc1278fa91fca37641298255073e13fc1af815d0e62117c9fd9281202610a405686f3045a13547568f1289ff093c7d48dd904a6095422e8429045a3c4c1bf8a8482bb09447df824f1f524c0c1af8edf0f261cc402f90130d961bcc0ae871a81870864ac04005a8b604c427f82392606001406280c9018602f4008801907d23b44b058133020a38a45338a150a1a561c056450d8192165453344ff949a086c8888005018a030c05e850d09fe28aa286c24f273e0fa4b0844ff8a2e1aec3578675254a27f42ee919d0ab616643b144c59d960b9476d4285a77e11ca002c3e9018604c40028a53050a117c518930306630414768428584a209548354005849e030c7cd82511f621aec3578255073e0c3c22e91fd077a0014474917504c20cc47f04005a4a60a141418fdb0de600143078fdf09fe38a2198c76304a2094c1a2938d0f620cc2061ca59078e094412a839f2b2214341de83bb098a093c06180bd0262004400c87b9015a183c2bd8aa305ca388c506808515792a8e1e38251049e3e947dd925311d245d478c901b10724a023dcc25304aa093c53487b9085129ee7e78a7385ca3e62534cdb905ca37523dcc0c5019202f43dc9391145528765068a85079e2ac24fec011004619d44cc47b9943a27f4220843d14f60f3c55144c5ab220f1c286825104aa0eec1de86bb0d5e13143dc87630262004400c80ad078e1aec3578733271a1edc3b4857d24ba4a1a3dcd591078e14341288255077613142be80bd0d761abca408a730ec513161e380bd098a1ee4534948114e71ef49404a69878e094412787c105811ee635d86af0ec5131606180c902621aec3578011003202b43b184d5078e094400c8023049e1e4c399938d0f823edc7d090050d961bcc7768fed098a13d47fc450d817a04c412880110032093c20b845508be11749818ed3026a04cc3dc835f05824e34a42850d01591ee612880110032093c3c98a691f323e5c7118fa1057a02b43e087b91f4613547d28a731f4d29a61728251002200641278a69015a5854ae982c694d31e4c12884d50e66)) (q (ReplayFast.packedGroup 6 0x92c7e0830185523f52125cfd50496400427989c30ae217c481086f905763f9c90d86071ea1092e7ea82bd1c6e016401c824b0db2377424586ff0a0a40343e3814d1eb6140c75085692042210c7f38547203a1b3417282610e6e0c0446d8983073e0e8c8d487d11ea2158c26384b50be241ac31f84b123821dca31fc4ab0c5216ca2a3c5030a8e3d7c00345058dfe3f5415e8e370c7e137c82841839faa0af471b802f0db2002c0388f510a0a494492284b71e2a40942e581ef02ca060a31fcfd505c6405415e8e3705763f9c31f84d509be40044e1857124a2181c2f890211e2a55a47a8463f85c640547ea82bd1c6e0aec7f38477005e01640458897112a45d478c90250c7e3c547ac84f30a9d18fe17190151faa0aec7f382bd1c6e00bc02c847701162264383889722ea0dfc827826305be1a5c36689b5203a0c3c3de92548a9f028c800447783ea494478a42e39faa2a84750804b01620514440901d0f460b8c71b847709aa0ae49188eef24ca47f47f3447780d23f540a2804b0de61b2c38e8989130e45d488580a3200213d405682b91fce244477491a485c72a847508fd5028a02c4440901d0f46012c37986cb01fe376c6ee8ddf00b200bc2748aa90c7e5adc7f38989130e263418791752216226c1d8826324be022c16f82e305c20d8c2279081123a22b489185430a9e242449593ab25a211ac80081af036a01d4123847709e240b46a34aa181fe376c6ef92531c6e0164274813920622a82929cfd500d2052428380451faa0ae47f392311dde49ac8fed0251ea2491c78a51a59e2a08047a851998ace40028aec5711dc145062b2900ca27b15948104ea99e3220e481249eb8dda1e742718ea91312452c36489eb1eaa00c47d58e3722630ac47ea5115a4ee3c52876c81106de0efa2dfc5bf22fd12d625a84b70a8a14f4836c5d50cb541ae007800b03cd415e0b283a703e206f2811c34d25a540662e3896928193ac6218918c8a5714ac7584e6387c2398a061c0c31391129e33a84a6946710b451942258cce08927f1c4392de9394e2718e529f7b19ec8cc4e1786aa385a060c81701813ec6007947a93cf11544f34fa787c2503a7cbc4dd24f13de6433934c9eeb1d5ca2e4f69889e44521bdc43306f534deaa28d36920724c4481441380b24502205c40b08253d3620193ce931f4ef44c74e6388ba398a776c44b2a210e360cb838c9dbf583ca3e4779888245723a0c7790e813b7621393c4876710b41d94e9788c23a5a76cc6d52a953b5636a96769da71144aa1413b87e604ea66fc25519bd2dde4328b769d9b166c9e58659043e087426880e3004e12ac8d34ecb8a2e166c2bb4ead832a5252755c45b10d20cda74dd1552936445a747c2d328993a363fe956e9d135b143434e1781d2549a6ecc41727fd2b6e129825508b610a256ac67b0d0d2af623284288b5f110c2d7485190ae214c3b6831c909b06dc7a9431d882e0c74426885115de408c12a824f1562217c3d88ae913920e54412885290a30c74426845908ae29bc5269305260627740828edc909b0c741288fbd0032008c2338461109a408454d83a507563f8c7a683ff03c10c9e1948ab0863b116c427832708ca119c230885115361ec45588aef10be28dc574866f257e4c0c5378a4d13ba0414768831d1dc11ec65778ab110be0fd44e48ae8864f094419390171fae118442882bb0f610c9e7eb824f1f5a09447e1832708b6119c230885120522b6c71c802f157a2b54098835f26060b7c77183b1026e236c80780a30aca400a56dc25105721ec63d88a9a95ab093c7d686cb00b200bc55e938901112af627084e92006159480740cd806a03348d24aab889a1df4a2141358862113433d959708e204d4a54428582624c0c12982550cf60414a558d9f1d9e3b8c2158429050a0d7a54ac43103025a221e2c25104a60f12540c3c9285129ee218968894d723144bb942a948f10d49ee447981924d22198c58921da5402188c5d523810a162308479109e0d3442e831108ca21345588019003e04bc52682510cf6277453789d5020a3b3414283a515350c465558a9513ae020c54083c906220ce44eb8a470032007c0978a6b07fe0cc2539d3e714cf04148984a0d886219a411343c588ca4b320e8ca67145610c41288a370cc62b54542959d118a24ac4bb940d15c20f14ade846f141a0f1c1e481d11535299e1948ae914ce2174515885f15c22b545428aef14e64fe45264a73ab3a230c880825104aa59ac9b9868d141a2a6c0d783eb2c4d299e42e8a3710be205490b8aee946f2ba4194c61b06510f162268449149a0f1454d40c390ce18d451b8e17018529864339504946f0044011824f0c6a189c0d28a068187030c008802304aa093c313883b276d28761cd883b0725281e419882507310ca62348a67065210fc52f8a4d089a2b84515843104a600640118635141a078cb3581b3220236b449482bf08d60f3454d49fd87ba3de2194c86713fa07b45708a2b0032008c9a681e715360ca40da8f3e86534d3454d83cd08922964218846908d650a44948acb220259ac52680fd048a475c194948306bd20fe43593f8906b16c493847e787fe13fa3d8d54d20511b467eb8841107a4e32197ca7b14c23a72189c0110032007c18983f5271a20d489e431386262b6c2e58abd0f6209440088019049e) (q (ReplayFast.packedGroup 6 0xddc1be81b9201a023c2b3820fa39a4002047d0250dae0b7c0198ff51eaa148424f91a922160c047e086d3049a12246ed8ddf1dc20804047901d05c21d1c2b290010dfe45bc8e58983062a16dc49287d484033f0481089d51de906e60198ff51eaa14841808fc11faa0164018880b155a3a8480e80470eca2a948108ef31dc104e60198ff5020e00c4b5d8f5109f640041808fc11d5e3aa2083c3011f8201640198ff50062136c2729001201a13ec2b38f5110720e8c8128f1911b6442c141856513a9023626d96b2810f1734132403991ba5aea019c039202a00cc02dce37057a3f5201cc0390066141c71b40338066016c928901480b7041c7e08087200200e426a807f027240340dc8fab00b60a7c03980771fce3b849128f511f2e46dc04641b9820e3f0404390010de200bc1258ee100e6016a09cc5010071041e01c8501020e04e42818faa827340340dc8139112a442c78d830f1136263444b9175020e1bcc01c84d500fe00bc1d896bd05c63f5416f87930f4e1e8c814901d08f615440ac835e837304e444d898d007213540198937204a1b1c0dc41398072135403f81391f562974280900d05c6489209cc503020f1bcc01c84d500663f9c5548fd51f5604e40838ea105ee4d4481283c3130e46a426a91cd09e2400209cc6f30072135401988951136442c4c6810d07863d448128169126e4d4487a85ec820f016426a802b0a02403202dcfd5010e40043788251007213540198ddd00b640843868325053a3eac0178501201a092c7708107026204e47509277048e0a6c8f54107805e4dea02dc0872002016c01c80330bce1404806820f0dee1b1475094732039021e27880398066013c7ac90250d8e00e40438e37020e3eac0178f1922ea262410092d7203a1e54810838f0e4248243d18286871f13842748287a2824002100c5e70065041eb538032810f021c051c2a71fa9021e0198f59204a00e43638fc10bce40cc7d580a300c62aa47a88e370402021a051c0330bce40cc7d58fc100723d6481280a31c6e138401790011e322a4c46d8f5122160432051cfc10066179c01c820b010e3d4408688e922ea028a043c04f096e1abc0b4806b010e009a051c0330416179c8198fab1faa013c96b901d10fa00e47ac902504c2028c75080ad0a9211da051c2b1029e3eac75080351e3100e601980392d4e3eaa01ccfe700723f041528fd4810f013c43e8767233500e67f38fd50572041c019804f1bba08342f3887d25ae407404380a30071041e0198ddd1faa0ae471b84e9201a08342f3803910fa028e0b5853d0ee5021e71b80590de600bc0198f59204a1b1c80682e30f46489444e4039809e179c544887d034a0e3c2a48545046900ce0439001020e028c7a8828700723f9c7ea8033202a3c5420990251346491c0de8e368827041c043900100723f9c01990151e2a48c42f28e3720661384b5993b51f55041e043900100723f9c01990151e2a13542838e3700b6041a051c0a3050f00cc80a86cb0d8e3eacb5490248147021c80080391fce00cc80a8f15050e3eac48888e31136028c81292311c6e1384b5940a380723f9c01990151e2a0a1c7d5891122ea2624043900101463f544d183c31c6e13740228eef02aa4032143c087200200e47f38fd50066405478a89a3056238da043cddd09e2021c7d5903322ee02d62ea917e810f13c405180391fce3f5401990151e2a1b2c48891751312021c71b80452462409438d80b51ea2491c0dec2a71f8102d6777967502aa1c2c806879d2041021e05180391fce00cc80a80871f820a1c554408780723f9c78a81f500fe00cc80a891111c6226c46d88b309e23f546ee9037138e3d442f885ff00ae0594b5d9381037a021c0989225073e15942af96a322a2153447240a380723f9c7ea8033202a3c5437886f30dda40047e0902109e20a7481b89c7054e0c947d58f510be238dc8a8891100ae07bc0b2839f277500e67ea8033202a09747ea81831e2a140c7d584ef0a0a38dc02c803900963a8441d9025278e236c471889b00561c448068ee10146466201cc5031f5600cc80a84ef0a0a38dc02c8f150072376c6ef85471d4202d481286e30bca12dc27885012002403437b824b082600aa05ac0591e2a4f1c46d88e3113600ac8068501016a153a2a3c5031f5600cc80a84ef0a0a38dc3658f150a8e40948be93c68a8f00cc80a8f1500721b8c2f284b9096e1524278900d20020b8c1258ee08a0b0ae47ea44ef8a063eac7ea8287057238da143c4d50066405413e805909c213a4800900d016a012c2b28ea109de236c8858505050d13be78a93c704c240949cc901c816b3f546ee84ef203a151c16f82e51d4225cc2a481530d4e411c23f80b50bbe40b426945478066405478a803904fa0ec446d910b050e1594282c56713a9140e1578fd488ef01bc80684dd200109763798183854a3f02083d1d12d65021e2748567201900ce7ea825d1e2a060c019900d1dc204dc016805505760acc1548fe71f563f0423b837f010e225c08391751ea2098c27d86972002092e26f8a9880673d6c4218ea11fce00cc15e8e3708ee0acc1548fab06fe092a12ec2bd1c6d092e7e08ee100aa3d6c75096c1112e22548ba910b04ba098c13082df0d2e4074143939513a9060e125818309e5092e12584f39f560acc7ea424b9e2a) (ReplayFast.packedGroup 6 0x39c33a811d24cd04e60578107000a1aec3578761203e0d3450a40cd8b36039ca9b40af815e20f44209280815f041c35d86af02721d8409c8005029e052408381310d761abc127852102ba36e46cf8d97057a02bc6e986cb11da03320aec139000a053c0a48155020e1aec357920d02ba467494b8763109e4a520aec6b50d5e2a7a09cc005029e05240aa86b50d5e04e494985570caa2a7c8b64139800a053c0a4815504a6093c09c841d0cb24eb41858d9b1b2e29a452b4139800a0d3409c8005029e041c50a818302ba3a745158a5901962b2a0aec417000a05240aa86b500321104054815d0af2216c40a84d282bb001405282b904a2095442583bd02ba3f820c1c005029e0524083813104a244d474e831d1f7623ac76d413986ae0012093c9cd00365b22083c35b0009028e87481b129610266558885f15dd022e3c09356811304145264005800a21948a9800513ba29bc35d86b50d5e006401186bf27f24cdc9a68a4d0fbe07ac5708a9b020a06dc763401f887e0afa002caef13ba0224558809908ca028c0028a2b146e10c433185912d2a022a002c0891562026423280a313ba1aec357801104a60064127801f0432431489a8a850856110c3b18a59000a2a6c2248363079211b44958107289e3f847cd8dc31b8e493a083cde11f5a3794927901e814700441298019003e217c5748a37218a272204cc08915620954127835f0132217442f87b115d228dc4e4844310a220941ca409981122ac4537844b06be277435a86af0d7e095404c80a30436119c52f911724960bbc89d844305fa06bc0e88a85145606ec0838acb0ce20bea083cab128ce1ff41d980c11535028e5748a6f15620a14526409981120d7c5378ab113ba1aec35a86af0d7e0ca42218a5f149a1f7c08288671dc5022e1248a4c811327740448ae90b221aec35a86af0d7e093c1a0834b14de1d8c52c808b0fbe293453981050989022e10d8adb222e10f407f970f145502260448219087a2b6a044ca2b011221741a0834b14de29642eb89e3159502264ee8875069628ac008801f14b203cc0628ea280b7470432d40598882064c286931480ab4f749b58cb0807b049c090802703b2547a019c3c322f23c62004c05d015e0022015c05b202a00cc7fa802b09ce38dc09c803d1fce00ac0198ff500b64054271900d09b240040de84e71c6e0154103820b1ea23c5448888db22163ba40518fc080ab00f47f3802b09aa00cc7fa805b202a138c80684d9200206f42738e3700de3f5415381551f8249ac0568f15001e244446d910b1dd23d443038567222500f602d901500663fd401584e70a0a38da015c0331fea016c80a80991c6e00c47ea8107201a00ac44b889b2296263424e96af05564f0c290901d1d421efc814402b81123f9c02d8033013200f40838511201a3f547fa8e370062405436496bf2d623b847a8802b00b23f041288055053a40847d586ed13d61e74296871d1d42262493b917512223c52015c05b007a00cc04c81070a2238dc0448fe71fea4054b588f510c0e00c480696bf1dc2022c01581ed03ea3a8453e91148113016c0198099020e40347ea8ff51c6e00c480a81b9030608044c4898d2296226c24e96af05560224290901d1d42162413292248403016c0198fd503723fd44509014820f00f427b80331fea026471b805b0496405202ac05522b902667ea82a71f82041c01e84fd041d00f60198ff500b640543648099007a1c7c12e8fd4807b098c800809900663fd401e8e370062016c80a8989131a452c44d849d0a42091c7508201201a164cb5f901d1dc215c481086ed0f3a3f54132c0331fea016c80a86c903065ab4552903d1f56011c29f8f14840300f471b89872216098c80080991faa060c2b38565054a0802123c05b202a00cc7fa803d1c6e26248a5898d1136098c80082ab0e22091c806426380663fd401e8e3700b6588c80a4099807a38dc02d901500663fd404c82630497588c8004099849640340198ff5007a38dc018805b202a225c44d914b131a127415585930e421484750901d0f2602647ea4263849640347f380331fea00f471b803100b6405436496bf2d623b847a8857120421bb43ce887b1d4200f471b805b202a00cc7fa86072cea271c35a8fc124ee4a340fa8f1484973f9c0198ff5007a38dc02d90150496261c4c684c32216400444d96b11ea215942b38ee100aa080430389c6849700cc7fa805b202a1b24904871f037a4002123c5671dc106f602d90150dda44f20c1c059030506e602d825d202900f67ea81bd007a04e68988faa807b016c80a803d131204e201ec0331fea00f402d9015229645d424e83b10a420b7c0dc82470d524072123c1b900b640540198ff50d9200f48ba82630762452c24f849d1faa1bcc126807f0912164c3a685310e961f8c80685b906ca1f540aa88ab02822d6a0dcc05b202a00cc7fa803d22ea0ec436482632296127c24e8fd50de6093403f8489037240742c9874d0a621f8c80685b906ca1f540aa88ab02822d720dcc7931faa016c80a86f300663fd436487b70f82408480693af14963a846f38ee0827300cc2ae8ff4820f00cc7fa805b19864052047c2072871016e02d808f1fce0aec7ea408f89e60c047e0805900663fd401886d3020e264c78a8139112e22548a59175235248ac1318f1905be)))) (q (q (ReplayFast.packedGroup 6 0x1ad609f88750c622afc2be86950cda2b342c0813f2ad62bc234bc66f255a086448a85610bb119663138ad68bdb06cc43f44ef8a32008a23cc875027f04fc5594315891e122c27741ff810a07fa187d1170ae25872141c10f01a24ca20aec4ab003104fe31a813f02ba0c520c6c1b72886121c2fb415d850606340ae8acc827f063409f830f10e218d431389ff158617b497f8a1e861f16a409fc13f0c6a0a0e30d8696827f11e44ef8635031a18c41878ab713fe163c04286270d6a0a0c5618951017a17b44558a1f027e19bc07f9266861f11e44ef86350a2e19b410d865b061e18c431386bb0b1e1b1c32c89e48d771aec55c46c78b2e19b40428283017a457c82491bf1c5d1b06233825088f318d40c68ac714121b045248627061e11e2360c61b0a6e2b7235dca190bda27ea0c6c635062a219c979866f0c36063456e934d0c6a282429b8a4913b6119c2c985611a6d1ad6244848b010a13aa34bca0f15c614dc527447988f2289a2aec4b30962002cb2e45519dce174223cca090bda2b42141c0850912122c0a084eb129a229a0c6c18d08f215442ae869710ba0a0c9a68a9d089a06c48a98a712612277c0428105234204fa34bc18d0506219c9a68a9d079a11cc494910128861b1a2aec631157d154631886b48a6f19f42a84479850607b418ac6270d2d0a0e31a8a0e831b15745168a4f062a1b043328ad70c622afc2c0866f091611e452d844321e64b2406c9161033a11d40c689df01a2283c141806b010a01e4716447989121d2c29b80c90d750c56527855d145a19bc4ac88fb062a296c3a5842f0d9a499c124811d14e211e44ef46cd94b602f497a824914e10c56337844321e6036423a80eb08ce0c52363c61b15c51b063188abf0b02122424685330a6a1d2c05e90f314b51ad62c08abe8abb15742338a4e8abb157435a8a4e8d7f293c35dc4670d6b4ffc4ef46af92ca24c234bca2d0cb32b5c2f68a0e8c7f06d41d9455d8b1215722f6c489091e17a633381792d9a557a2e6c7430f9116e61b3881a89df13bc4b185f68b2719bc34a455d89121234a80866912a9156649989f08aa359ac469888b0a7d153e0bc85d08a8f19f429f896b11b208542778411280914fe247848b036617da286c36707c21b940f588b08a0b020c5b445038a06430426d90d28a07139c27090b289ff031c533966889fb25a452344f7869e099c3c444f3a562446496844ef891a123c48f44c588ba4cba261c78d2ccd049e03a89c28037049c00d449f8672477224ec1d922a911ee394826721f23b5495482d70fe6008a23bc42f08d9104e28b8675049e086451f865a878b165c90643c3a1ea16ca1d8c44304690e8e4338852871f16449b1437d86fa0e3c5b7818117490e3e0bb817d18050df65f18b8f02f234221b2c73b2a5100f636387ec800b001401e432f800a3b32194c0051d350c9e0029276812f001404b431d800a4a8a18ac00526dd0a66002829886270014a4b430f800a1562186c005284d0c2e0028a2081c700140714013800a004a182c00523690c06002877885fb00143a042ef800a449a171c00520990b86002902a858b00143f842ab800a24f20ecc00503b10a7e0028f9e853700147724287800a3a5a142c0051cf10a0e0028e6a84cb00147314263800a1e2a12ec0051cad09560028dae84a700146ce4251800a32ca092c0050249093e0028bb2849700145c94247800a2dda107c00516a9082e0028aec8403001456f41eb800a20620f0c005274106f60028ad8834700143ac40d1800a2b4a060c005159d0266002830c811300144bf4059800a2b22013c0051581008e00286c0803300140134011902a519a002c0050022068c11c867f037a0802008c01100462ba2002c00504a600441278059003216bc35d86af01121d8c3b493e50b5a026420b87bb2a09022602c8011000a094c12780190b5e09440688a59018202240f040d180b200440028fcf04a6093c00c85af1f96034407381eb01322852068c0051f9e093c7cc801100b2006409882211d22030401a82610a5e03420f5c00504a6093c00c85af01ce1cc450a41e182a20b12044c00504a6093c2d782510182039c0a8808905810306002824f065d026600288650f021f32044c731078e068c35d86af0ec61ec450a8da680330064011c867000a1aec35792ff13c626ec3b18a151f9d00660d180050032008c1e2809880474c0c53780051d9e0944a8c8089139e275c42f878113b10066002825104a6093c00c844313760c141e28a6f1fae1ecc98195188033068c00280190046030418981e1153628eca9889f680b300440d180050f7207ac4dd80591392026436841a3800a28c2008c0051462004451540c39f323c141c28fd280230804193809901860014008802309fe0fd40d18a8513de001478240c38416030c558420b800a0ffc27f80990403001436841eb800a1f9a0e8c66b257d06f642e8a4d27f202620dcc44127c9060e8c9910321d1030e4e4932b065102be2168aaa800b00141ad80ae8037006c74a40af815e00141ab80c282731e9c44340c390ba026498480c281330264574410781965304a1640af815e04e44f18517000a166c08381310d761abc128824f069a1d8c7e18fad201e407c5748aef0f46162c80b82bd1c72060c52e8145112e4f247514183803221442f4857482bb) (q (ReplayFast.packedGroup 6 0x83618595fe831b0c54a334137831a0c141068815026d083624587fd041a121c35d8ae30a8e2b5a245c305026e0632106c71d060a06341068ab309162a7440b8137a8ce04dc1068ab30862121c3c889d314e1122e09b8431090e54ca182c305141e24ac46281370d76122c87581731262255c0c684870cc650349588ae3102a519c54386d7901e123e101831c89170834559448984ea1292182c93112ae0c1218ac57104890c1624381370d765034182423d84ce4bb20c6c18d149d08ce36b8022841b0634527845b220e121c245886927c603f20c6c487026e1aec331867b04661a1c208897512ee581488088c5035e0834559818d141e06cc958919315c62a1c54e881f0c490636317818c841b04dc35d8663090e08cc0c684090cf61a1c4bb88c5044e1044b02823d03e21c720c6c1370d76198c2438233081219ec208918d026e1aec3318487046619ec3438977118a102456b895d091e12242e787e1062a2a1c113817315663ae454e818d04191c1e37184b08cb3099c0cc44878e0e083442e8707090e196438f8a4f031a4d3454e465995664ff43fe82390e3e1aec10687370b22196239bc1370d76198c247848b2d6a4f3238fc6bb0cf20832243caf10e3e1c1c42e9483266e55ac90b8aa7147a1ff435d8679091e122c243471f90ba4d3438f4721858a211439591d900451c7e3838a8d2ad62a5a383c6bb10be1c1c42e86bb10be2bc45718679269a2a740c69483149d0c5635d81372b3a0604463895f06291c763178a0e8e0f4cdc57843e587ca21ca37fc44915011bde21881b70cfa4ea2376c51728a91b5e2e1949e8da712a4255831d0506094c9d294668d7f112c0dd45a78992145c2ca8572894f19d42d382190a2e4f04253865b022604642e280188c9f08642ca85172782196c25385c5049d0b9622c82e50bd517f6221853f81ca08da246d3d70129090e0de8242890f06dca2184870bf90c56244848f0cbe1742182c62315c50b961939154827f116c436864e826f04dc09f820c8467123c24682150cf625ba106cae31d562aca09fc13f15d62b8c40a933715e2217c106819512ea260488088fd126608cc52794670eda49d4538969701fe188c94e8a0f21d22a72119c13f0dda2baa106c13f15d6217c35f867b0c2a2b5c32f83150812483a0aed3cb065e087c10e8dc9023205720cac85f140104de5168137041a08cc09f8489091e277c5668aeb0b0e19e433082e502e6065456b92830ba10b9609f8aeb0cc219e42c38489091a0b94342897712a614d40648a5b088608ba172c13f15d6198433c85870912123429f4233826e0b940ca82332672106420b80df01a60c1409f8aeb149e19e40c68a9d07d60ca4278c0a504210ca60e181cd06150c16a0186f10536090a172c13705ca0c140c88185149e1bc488b4305949e0ca406f80d306090ca66ec822e860b0a6ca5b42e5826e48d410681370d760ca433e82150912122c1728a5b088603941178ad702e6064418286d28653197c3308ac285cb083435d867d05ca25d4559818d0d0e2a7423086d685cb19f410a848f091a248419484890916372c6e78d99208613c46dd960f05ca375a194c4890916037c182cdcb1b9e13c4259420d826e04fc33a8305282a039c88d8235265208c420c841715d6083419446f1822a043c00c43298652293a106c67902e617c4244848b042a2b5c3698dcb1b9e06342788949041a35ac54e4305860a04da36bc85d10be541457843058c5e1aec33c86d7149e2b5c753865f21ea08c45438a5b0866444454e86f1156611241e4918d2b4221744948467060a23f44838f6914e11bc6118845904a11b5e35d867915ae277c0c686d715390636247848b03191b5e40b865f0cf2118436b897522021bb69f3927514e11b5e343885d10ad1b4e244848f091a197c2a84137826e283a368c43d2bad14de08a9366862b123c246821512dd08f6247848d0d0e08f44ba8409080e248209bc137036606bc9258a4e85070a0c8bf423d891e1234744840f082225ba09bc6bb047a0c545168137149e11e642e944a862b08f423c86bb145a04dc18a447d9e9a0eba18ac85d0916123c33c85f712d6243c5598ad7149e4a6c9a693fd150e55b454e423d8d76122c24786790bee222c4bc868b0afa1a1c3308479145a086409b8967129e122456b8a4f159a08f44ef94710b222afc57887810a2e45fc8c784a705071704127423d8506445a09bc48b091e19e42fb888b12f225ac46088d9042a14dc11f8411062a1974516823f08a6111c11e813715664ab40b981fb078e11f4538834713bd04de55992ad087a05cc0fc81fb026e0f1c4d4868a8d9b034493046c78ade48fc1274283822a0a0a35dc13f15d51ad6037965d23611966527891b13bd14fe05e853512a623c223cc4790a7d193e1ae914e8a8f123c24593cd2292521a29fc13f091e122c5758a4f0cf214fc910897512c217dc0d7924a8a7f04fc575865f0912123c245885d27fa1ff49e6896312ba17440b9817d150e3f8c559885f15e2080c1234479827e123c24682150cfa06cc29f896b1116236411f84110c9e197c575413f88f204fc9c9845b0a8e20cc97c4547945a186c57186b50cfa1964333813f0912123c24593930ffa17d44b1895d0a8e283c2e8932703022a1a35aca4f027e17ac3188915061e15a435a848b1ff1) (ReplayFast.packedGroup 6 0x1cac1054457990219ec19f8b671d1e35fc330858722b2454a1f7cd8b16ce357c051804719de0fbc64093e711a2231422b8d7f0eba14ec60b86632c9202f44308d1d2b3a18bc6c2453b96ce362c67783ef1902115c87a8d7e88af4f9c88089750cf61a5a1f7d483014714ec21d80a308ae544a051cd8b16ce0fbc29d90f5182e198c6c6859119de116c35f8c810cf64f9c880897501461a22244c2550e5a1d7c3fb84888d7f011c44c853b87de362c5b38d8d0b22357c42f853b0d7e148416f87888a77362c29d83ee8d7f3204acb90f5182d14ee6c68d5f10be2d9c2c88cef089643d460b84312cf611c227fc31d0fbd0fbe6c58b671b1a16440238d7f0d7e1ee464084ff19de0fbc68e88b3182e031c52388c9115214ec09e48b396ce011c6bf92350d7d13fe33d859109fe22ae91a8c168f73011c5b38d7f13d21afe6c586611b1a16446af885f0d7e3204af380ff020a33bc19c915a8d7f1ee442f86bf110a305a453c6ab253d221623382510e6f110cb0046d3a2fe17042df84670da50fbe19d83ee8d4b22143524413846219d420982450e6e499a286c43f04360d9c0e4845f26d2539c177850c913b46f49b5489987fa1164888889790d225f412a82510e5a56a2428c8290e5a0c74a3347c190e255ca0dfc6ad1b09011e0df804713c604820dfc867024104de0b59170808f011c42e8897037e32045da8b67026e357c0238121020a113442e885108c234ec1e6847d836208ee23e823b0ffa23548808853120224a43b687c090a3041442e88570ffa1f8c23ec44d079a06c411d88d511a644044808909125211f20dfc121176a2d9c09b8d5f1afe06fc60b9501018e2324454884b11390c362e68106837f011c42e81210b26119c0df8858826f011c42e8d7f02422d9c09b8c81061a33bc22b8898861b116c0588851182d04de1248d7f02420c3460b8b67018e011c6778137197203e42eb8e9106b2363209bc459014721748f14047826e357c0238bb516ce04842458c8119de041405187e39ef234ea051c44d0145011e5b38121176a35fc09b8d5f0f721afc60b866f008e4b946c640478d7e305c02387e3197122963a58eec808f110c8798047017a34ec874892f1152206444ec6311aed04de6bf81371139228607c86a92dd12276640812116ce116c43788998162305c4288897a2a633ba428c0c7020a21449f895051b19214608288a3114a4c5c462840527b904de5da8121061a214460b4009826e0022352c1370d49225609b8982910b04dc4424887889a112c61c4881824e1f3243dc08523d121ce9f992d722bd006e00d89cc90a321d47f18627034e3c5c0bb81791a29212e04295d0903704dc40c87d30f5e1bbc87b942e90330214abd480b88c229823f8d04710fa47e23f3c105027a228c452910112a64a84b3441218242362a3eac44306251e26a4e9593195d129622792d0824312943c48b67176a357ca418d8d024252743c89593283a516c65c954f1afe1aa469d898f0e96032475b41218f122d9c0908bb5094a357ca418d8d10be33bc22587d50f8e1f9a28fc51f2aa91fb605e84990a691f9e233821b21d211cc4fa8d3b078e347400f881711620d9c16a92c303b11f562528d5f19de112c5b387892906363442f87d519711f8e3a580c91dd91f7e41094668fab1c0c3e3c93112ae06523e0d3d5063d1efe22582cf286a508a0c7d11f127e079a090c4a516ce1e2410d8bb51abe305c33194831b1a164442f83a91a3a119c92591172a8a03fcb878cb9087e063c67782d3024224fc8359104831f16443318431222e03fcb878cb908ce2ed442f83a91a3a112c35f96891afe05e46c285170ff219c40c783e11a6d12966c592fd0f1221a4a258cef291a34ec227956f0ffa2d9c5da956b1b1a164460b8663094a347427981af048a03fc4c892b519711296434948d12fa55ac22c83f1256a305c6c68b6719de164465c82cf086e5c3c2eb825527a603fc6bf872d04de080c3fb8743048a0b1c2528a408f73092467747898f12362a3d8c3cd28ed1e263c48b670f622ed46408d5f0cf61ee46c6885f0306516c69d47b9889a19ec5da946d090e32e4169833f265a03fc1209101125225d44fa87b91a3a11bc1e694eb1a75121e226867b085e1c0ca688929090e35fa3dec0ff01151eeea098d3a8f6f15f42a3c8650a8d1ec65b38bb51902357c677867b089a4f9c08288d52202240449489750f6232e43dc94ab08d621743db47b9886210b460b8d1d21ea4a6c6bf952d0b0e1a123dbc3cd0f674d3469d47b18e060b3ca11885f063e0f346c6876d29b234ea09ac13514711e266c592fd0f1114ee07f853a8f2b19ec60b8d8d19721644a3693628f131e245b3478b88b621a498342f3a2660c0c50b836f05e51e266408cef27ce0414229845b11aa240495a886919720b3c83447798362471234bc5870cc21a1224ec869289502c692c866f043224549c9930d0ac21a5c989865a808f19bc8e18475008e117c24e80b1220d1dce43492c08ed3550488d93150326194406c829b22aa107c0b8829e8ecb1d0c08347599612464a3a6c00f0b91095642b880d04a91d1e1fb94dc8e8321d44f1473781b60a6a38fc44b23211c7639789c28d7721ac2d08547a42e1e0440693f504020bf439587c88917219c8a94487a20250040454315ac2650aa182c8752565))) (q (ReplayFast.packedGroup 6 0x1b6478b8ff71f5a484c04390268043018c05e8549004201fc0a04021834e09ac374883700420df478b40638d861db432894f528a2126425686e3060e238c029807d00fe0ae434e814100c613ac27686fb098e25044a2894722ea248c4c688030e361f4c3d682611f51018e0d3837d1df63c0c78380631e1d01f602981a70c9e01f41be82a526e210a41d39057116e201a214ce871d8e04cc70a42178a2e48349f7821685eb145c99a881522a2133c26885ff042e159c2b293eb10b63dd441e8837083e108c0b888d9205a153447680230a961ba413b88e2842f403c7868fb71e8e20f441b8841200a402c9238fdc80b300c40d382f707860ec4b0d8517266a2054a9092230c0e180c777857528a61e1c3c680590cb6378c6d18dcd1b2220f41be84e11ba501669118eef2a421a2c4c089330056069c32a854b0a8a57d417a80770852193c1be8217107a4b7402c421780a60b1c010937104d620dc8e787d10fb21bf41d282171ffd1f667df8fb91c4a41147da464f8c9e3b0a214c8430fb10bd60d7868b130224cc8b5916900b21f6416382f505da10a4223884f238a55340108c4e8fb30f1c41d8841055e11cc010921319f9193e70481331d050ec640a91172e22519c41e883710820ec21e1c58d0b2235ea1d8c56901fe455c786900520163f7482288e885ef19fc40a802b034e12842d9900f1e1a0df433b82f7107a20dc42083b120163f747a383a71de10ec691184b30c0e3bbc3da42f79ba2445ca33924b0ade48e212dc42d0e3d07de1698abc83b72494a4a40ebac0a11342298b308063185401840d984ce55d2018d337006243d433f85f1102a4cd4015861f078612847a3900f106e20f4420900b200a3f743e986ef074e200c4dc89b711ce251c086969d1f6e3fe4268915108c243b41df828506da09ac12d8fa11d3200d482d404d8cea193a018c61f00624cdc99a80d9035e19fc5208607009a43d42d984a110fa3fe47178fed0d16136c4ba8b4926fe2c7206cc61f0cfe03aca4a84430b663c8c303822f22da03648f540318c2a00c2075c44308e900c6311803080af19ecae240318062187c99a9337088619fc3038057292a16cc11780d908ea3c8c8f5916c80af00c430f93370cfe05a4520805701e20c9c12d85b3094201dc3f7900f05ee20f442082c680af05a4303861f266a4cdc33f805721ea0ec42d98f2322da459c006891f0351015e520804d82d24cd4b8884672e36076c0ee8841009a07da018d335266e2054221867f0c3e0f0c0189495094208bc0758057031a134412d91eb015a224499287ef107a21041b682f72c65015e3ec86108063205430f93370cfe0f0c49284a110fa24dc0158f47112238bc7f68837107a21040188057201640147ee84e7115524de93584d100d248bc3084925843219d407885171451247e1f0891e83b7076c129491f88c2207c22182192a820afc45882d503be075c00c4609805618247a9491d84ce0d3c87c49118b22161c6aa45b987c216e247dc25b076123b63af87570045238e471801891d7197c5b248278736209c1c948e9a6be1a2a1cbc83710820e5a416c821105a0e5a46ec41f07ea53923dac7b51ca65c7485440d981b22372281c277060d0086281802091cb1a9c3fd48e395763d9a46ec0eb037923662e195c691831634b1048b38ca602ea34fc2d306721a7a455c1f322111a7e221869e839f10b453241c5839e071212dc0d904b5225610082fd0e56597a27cc06f09f12246a2b900e90c30b4c19c830290ab02b4777946e8fcf187c6a647df8cbe198463747d98ca211d20e2c1c500311f2e55d84288a3f0c0c18386d523ed076e12781db037a2aec28f47b98886282a3cac67b11224f9a31dc4970c761f9a3c4c017001606a23b5c1f502810f9e14683e72b951d3e1e78177286d132e265958a88fb112c23e46bf912a261a352c01709a51a5e2188a3486f323d4216844b059e0de4ad3425b81d6006212cc25904b61a92322c42f0b221984064874b0d7e50ac322853912b224cc47d86968d7f10bc4bb898111ea24cc34bc2eb081a1c0a2e6c17d03f50bae064874b05d514ee3ec816f0b91121e1ee826706ce511c511825f21460b540c5801888c71dac78344578ede1d143d643ef933e1e0c232873110ca512442a880d04010d4e398886527ea485c3c0880d04021f2a125c4630e6e028c1259106814707048aa4047808e18d41a9956b1b162d9c6c6859106a6028c65c804708ae121c60b866313221e5407f83ee890f011c91a835288af164465c8cef08ae5c3c455445781fe04141f7d11719010d4e6c58d5f06a62d9c0518cb907de11941248c812b62121a1f7c0a319722d9c67783ef182e198c9b5878121e2230c42e910101fa4f9c64043ef814632e467782cf08962d9c02394831902121c7de810527ce21746bf88d111aa440433a88f5120224a418f94230eda536469d83c91a3a064c2208731046e02f453993490afa17321a9c0a316ce011c65c8d8b1abe36341a98cef10be092464087c713e10d4e42f844b0e0624a4495892f2202231445493e726d6320460b8413222e35fc07f80c927e1028e023863501450cfe21a82288147028c1a98d8b16ce028c6af83ef0e9e320433d844d067e0b4c99680ff0482234488088c5125225d422b8c17086254042388d7f10ba1d7478093d72892) (q (ReplayFast.packedGroup 6 0x2e1c30f81cf172e2ec45d483c3093611cc1d3834d20ed000e0218c3f0a66010c5c080030d1630bc4c089330fdd000e001844b0d16260449989f521d211cc2388c4b18b20f1c215834d06ce41bc133923d1b520a543e881bc8a6714cc66d48d9835e3e9a299d5f7008614cc632879516a514ceafb804311b236a48b1876d18ca114c33d868912ea25ec880888d047e355c29988dd9aca1f2c6544533835e187c33d868912ee25744a98ba31a9a18547d38461103e46546838d5b2af205f424d8c010ba2110c07286490a6621043a183bf084a0d3418448d991ba2362471cb9f2326349246ed5f70cf61a244ba91011746464c69548d980863192467c27521f122de6738b37191e1914459d48319e922ae0bc8a7a912b50b49588c92912343a45fa47f788621c7a3f7c44b0e051fa6218959a8f971d2c3d647c3885e46ba021d36d2e223ad402146dd8882066c117464f8c2a54b22a5c4490896333a264c1bd2cb1128688384211166499a0dec80f0fee008a075c841107a0b0a021c61f00861b7426493370a8a19fc2d984a10f96193c2a286a90246492c0de85f1107a03aa264d337222e010c36e85450cfe16cc25087cb245e1fbc8d1854a861f534c11440438086159c26884c922a21b742a2830f10822242187c4a10f960c3c327d4b90c9d010e26884c922a21b7433f87e90b661f0c42080428fd31b743f448918e62010a3f4c4d10992151499b84a10f961fbca1f94848fb3139c946404385860b2402180ac8f971aa477f907e897f3e6c9028fd881d740148038ff901d612fa36ec545266e0d7a1b9c3730f9512fe36284be87371b741cd47d185ae529a3bec3812d151cd6511912c83ab45540ea824e8e371b7436447198b22360a375c59511da128a370d2411ea91b6e0f98e088d9f1a9c47746c9a43a0c1a32ac267294a44b2327c735290118463308bac8c1319d407895390c0b4b5c8ce4603906e48f2181c3090dc20c0a2e2c66119cd152e41586108a8b3aac00144eb886a30021d8c6632641021e30a8d5a80074cdc0018087021b2d4c42f8b6a810f000c42e83b1010e5c4419b842321ea187c9e5961b021a13aa1d8c6150762021cb22891109d7000c42e915319b631941e9d3e70cf6233a043c3d3101e000c42e808687a70ec4001885f10ba46548a983371a82111c67a8d23190e4f9c216877c8763000c1bec85d2e2109de13b9016834b33649f38c62821b16442c68d4a8063107c1cb4021a7ce336a001d3350042000c018810d0b321d74260410d8eba20dc9fb4021800600c43c9880f0c2a187c1e188950dd61c9426788651fee405c80186c909b21c6491980208063000c018880f010f2054429885711ba0c72018c0031082205440783b106fa021c001883d108220dc40a86230c2a203c018810d2be600340d2410d8c3e188c30a880f09d60f4c2a292890c22043418e965129b9151626785651eea216c01182752cb10f4e3118615101e181c1e9945329ba0c72275d20d231e1344086831d015a09d4b19437d86fa021e00183750be219fc30a861f010e16cc25083c3105620dc420883d20163fb40158fdd200a1f4c37784eb134a269c4d689892d3e20247fc83a70c0e3d1a275c6cf0fd113061a79572885311242258b2e87630d9c1d843d3a446466a1d8d4e5050906960d283b0878712c43718ede876310fc1fa826704060e4c18e95ea86fb000c4078815222e519c09185690f1a0c7447687f7249659340de42f78d16163460242f58cc6300216fc6630cbe2fe213bc4d9200509ae819830684c32194b88418d8c0a063210bc5170b3215ca0efcac52b39075e2c3879480074cdc00140eb9ff2401426c84e11fda011471740878cfe021a001c61500050376585959d1675021e25095648007188c001407d80fa021c26c92aa810f3fec2738e2c80fb3fac7f784e11c550196127807c80c70874a1d405d8a2e15cc824831c804317c48d584c10df6019430440038c3e00c4010881f005611849b68da9232a52f41cf81a70be2201cb0d89b7128e20f441b88410006018c02c8b2301d606bcb4e90ed077e3c2c086836d09a215c403e4003804246540188841106e20f440f802b0be20e7c40389b9123249b4b0d8da90f1a11849b694bd034e021c87683c1077e0db400188ed021a01742b8856900e618448f5865125250176149807c800719fc25085b31e1a3d1c8058fdd03e20e0c82b800307a601749ad4087a32a210441b883d103e00ac2f8839f100e26dc4a389af22ea586c6d4878d26da06bc303860303be075c043821711da0434777801900fa037407f856926b2155c8198c6d0b1a4dc480593d11c5d085e1b795c6821b1e3418e88ed095a09dc37440878cfe12842d986771ba240147fc865b0dde15bc26380611dad01f647180dd0031008630f8031034e17c440a93350056008413980591e2e20f441b88411e1e3c4c78386ef0fa6200c4dc89b711ce251c03e8efb2d3a043478591511e0501f62f881af0c0e03ac7858b23098e25f40338f0280c7069c33f84a10b663c3402ccaf516c9008699a88150062069c17b961b07860ec4345897b1152253c446805905ea085c01080ff0e6a15a49f5885b1082111c02b8b81189631641e58a1a8043069c17a8217102a18442e285c30a4200ac99a82df0be24a243c6831d11da008441e88390db6) (ReplayFast.packedGroup 6 0xc4c5308661116a063c1898a6928b614ca45ac18f062629c219dc11f11690c4e24e800304e22d9c59192fd067509c64349304831f063c330800304e22d9c33c868712ee23144d489f884e33ad4189417b82f646e2131c27104c522563a592a08627063c0018313112922d61a1828d267922563308d5f0cf21a1c4bb88c5112a3002189c18f06250f6e0da85cc86271984001956b062619e43438977118a0f6c518895125fa2f72189c6611902363433d942b12ee23144a88c168133492c88b906b013208ba179c6610a65063e17983130f162d4c00188b524960d340c742ed85da288a0c7c467043626bc169811b031d26be21f897d04ce0fd44d74a4f8eda276a4d7d065058122d600192e1135e29a433088b50b0a35724d7c1e50cc226bc53781b510ca3d4a4d7c6610f6e22d2189c2f30cc2000c95a8a4f0886296c33c868712f20f5c4d78b43167606d4b4185cd16362d342338312935f26bc9708a6894df331c5188c4c94b7293c5b38a5b135f0394221924b270641ac4d74a5b9a4e1984b418c60949f19845378d5e931b348c2e38c1a87b7198433c868712ee231452d858513190bce1798a4f07b62d4c19e94ea947328c4632433b8cc228c459b42f38cc2293c51c833b14e219e4343897522022d4c17980ff02364de46324a718006357a19dc44306764b8a537c6790d0e25dc4628a5e949f000cad78a4f14c33ad45a94a4f94d229846af4a398cc228e433c868712ee2314ad78a5e9473000c51c8a4e94d31984533cc651462336a530ca5916cd297e68385c71801149e10985b72aba08940bc8526947328e45b34a5b97924ac46244a4f96ce293c52d867b2b5e318252dc6610d1250ac2be8a590a8e3572527c66112ee23145278a5988760d449714a57982e4ac468e4a4f97f64ac46804a4d879e11ca3f6c3cf12e517be33982370fda17ba34fc36707ba099c1c991ed24791956072834d07ba099c8968a2305aa0b84049829325b1127e1a683f50ca9001634f8005093d1f5622f87d48a4f17442048526949709bc0f54a4980ee078a520d5532d0928fe4fe8bd691e7000c0234081810247c245acc61116a349a32ac2670caa23cc1cc418faa4a063a51ecd3b2d06320251dd29b1ab528e648d8d5e946f50b465c4a35a32634ea518c453299d28b61e689729457162c3454a17879e285a513c449089a3142510d5f72d0634920b1c4310cc619ec22686871d12058cb024a1fa56233fa50cc58b1a85285e1e68cf6942b1134507c42f0f61282e58692b11679282667b85c717dd28165e192b1188926ee4dd8bd0868b0d149ec45cd879617324e6c74b139927fe3a58d6493fb03244ea8e9c93f73afc0638bd693f32c149588b24939b10bc79e840d1399000e99a800293ef11748e449ef8b0e2c8a4f5cb0301962c524f2cc59079a58dcacd42f388ba086422182d301ca0cf417989f893bf2f2ca168c2e93bb27c45e649cf82f2273a4ecc67b2e112546958942d19350f6e1ed895093af1d2c2c289d711f24bd24ebc66112ae249c97d40039d56000a478c8f1285927563a58c1a939f06c496f49cda85a032ca79484b8afe4712312c625034d1ae635c884a91e323142bf88f0939335ccace8d0c93774ac464a49b58c3e2d724d7d1ef045d26a6a168b12934703245dd499f877e1064240402597160094662499386ae55da4c7c09302bd1c6e38d8654931b2e046258025179525fe3a58b8692331d2c61748ef8e963282474c11922d51f468b98b11285a2caa1e1c5850b0e2bfa001c8e90fa2000c42f93371b05010e2178cb08007000c3e888e912fe010c47793370c3e263430a952d131e24641e7839f0786581248cc9191b05263ea96898d2d0634c24c6cc730b16319a0b1c1f102c5260e42f8d8292ff23a45d646eb8a2e1baa243c443090d25ce42f8a048def114437b420d801e083223dc3f508f523a629088e8831b181c0c646d384361b4a1f3c45d07cd259e21f926e8f730fcc3dc4353869e0d4a01cc02f007113ae21684ea8d6b151402344f589ea1ad23c5c4390f15127e169849e92ab11744fe49518676474a14cc45d0531253e2338f68929b0f24b4d4949811649f2481c42f1205250622693a8927b10dc9e94937889a46ea492c67d2ded247e33186848ee31bd43b849198b16319c8c28d6691df112c2268c3491d3000c30f93370b0a15fc6bd48918896113461e47f7879a34c23f4c3cd0fd11f466ab80030c3e15fc6a6453398ca5a0c695400380061f44299885f266e33d23e8c003008614cc225885f10ba193c3e89337232a360c6a086610ef11f4699b8c868c9f4cdc5dc4533abee010c0018ba318ca217419b8447232a1de46954295a5b60b82001c533000619ec22682950b8a1a244ba8981220224cc11f81af1716504c4fa842b999e3e9c6624295800614cc14a8bad0c9e113433d868912ea26048808933047e504c4fa83c3835e34c47d38d12852b14cc00182950cf619843448981126611344fa89752202504c11f81af0c2a1e541e18da90eda1a244ba88fd0e3e0fa420295a324c50f0e30f86610d12260449987ef194233ec5a38d351a5a1fdc1e1849b069a0fd4133889120f216bc41b94a4852b113433d86610d1225d4880823f035e0a545ce8fa704b62e5a14ac44d0cf619843448975220208fc30a8815130224cc3ca8b010fde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x305c65c80cb2ce1206e42e88c322024d343dd47e59902011c42e866106a2578c24187bb237a295a3ddc67b14691c860bb93328e2f10e495946cd8c56362235cc02510ba4fe435c46c79066485a35cc0252ad638f463286b92ad6000c0238603004a21743309505242e111c3fe884b238a558c9f085870c562d322f7c7f90bdd1b16a828417242e16943c0857921ce479c105872b15061f3235cc02510ba1e042d29217105e0d6c3e64603836a06cc6264539902e5364a5983e10eee1dec3908638841f14dc877810f041e1b34068841901be0c2c0ec92ca8a530a5c8fd450b87820ef41b681e289e705f469a449392be084c249425faa7a14e212dc1732a4502060da84f2804b19840018081004a096c12f893112ae14240238eb51262255c33085090d89097ea7c850b01020094001825b04be3ad4330850912ea23f433c847321d20f3c2948585116e112c38f84050c061fbc6504603902e519c3b689cb14c6568c837452999ea1fbc65f450b8006020401286610a5214244ba91012cd62794a2d850a8a5332e44f88c8084b7520c43286612a0a517c9a6844704b624c44ab85091479096e330825b299e142e61783dd8fde30fa12dccb90fde33ba012c6610006096c012893112ae142412fceb5008d00960018081004a096ca4182391d6a5274023825f07ba115c59b8487945a333a1eed49d29063ad4023825f12fa08e433c86610d0e0f744bd888d12ea23f4233844308e643a41e38d4119f6161413384870eda03f4a33882910420b1c2858fb120be094a243c473078e5a5c3d780ff0e2e091483282c684bf08e475a949d0cf2198434383dd12f622344ba88fd073e1f5440b848728ce1db46628d1b1a462d042db85850e3e5a5c4e587af0812101c081825f12de14a435c43dd879e27d4225845712e62cda12dc0250102198400183dd0cf21a1c4ba8977130244044ae89332cd653e412d8c3e87bb19841ee804725c2180c49889570d89180e44389f50c061b166c6942b0cf63202301cc8112ea4404a09868d035e34747d38d3a87bb21941f785472a0a4d342d2844703ca011ca678f5307ba06d4618425b889627d412d90e918b10f7633c868712ea4404b3589811266219422583dd03ca3d4c293c1b518b1142633c868687bb19e4343897712ba27d412dc25b18950a2688087bb1901097e2259191080a1eb418d86c50511026622180e50131096e22183dd1169063e2c288950629009601280810cc2000cb06818f182e19e4343897513024404499966b179654cc5fa881728ce1e444f98bdc831f0094040960d0006063c33c940d12ee26044628933285a54cc12d8c8f28b6328212dc66113e5063eb06818f19de516c12d892b2a6634ea12dc8c5146d063eaa38cb8804b02043308003031e180c33c868712ea25dc88088c512ba59ac012825f0a12527412d45098cf219845ee852721d60fd41338ced02e64d2a22bcc87293a33d212fc43f0cc219e434389811266112c22b84670a12161438f843108e643a45fa83c706ce099c298906f102e539412f83930fe62e34a3345099d62306a012c6610d0e25dc462898d0a121614a2d80248c0719840238c1725c233bc225822d14f634740b9817903f236120c7c661031e19e4343897513024404499966b290654d45e58461086254cc62c418fa906063a2fac5a50a8d096e1698bcb2a02592459180bd067a44b2012c02517ba096c5f5402588621c7c01245318436007c1f08267294914264c089330a122fd40e78bea8a1326044998977118a10c4958953319f5115e33086790d0e25d4880966b12ee25744628bcb0a4e43ac9588c7b02e6312c0fcc7f92a45063e6408163182d02063308003031e04c42c3808103f2115c02386790d0a25ec44694830b0e293c46e445783f202040c7800310d204c424e80f90b0e198433f80470cf21a144ba8977118a2574a4186a908ae28fc4fd85270b6618ac65b44578b0e4d8c4fe41f9a56a19840c781310d6a161c33c868512f20f5c4bd888d115202040019483293a14244be853108ae34ac6b281b504ce0fd42fa876d0f5e1eb438b8743058e01fc0a081f9017a05cc4e245f587ea519c07e8821247a337c285c19b214d115ea4e866102621ad42c386790d0a25e41eb897b111a086c2fa87fd28ce1db42858673033a1b1c12281af155e336c6958d651a0e0f2c40087ff08ae593c3d787ad24761b1435f45f58cc2161c33c868512ea241c66d8d2b094a341a298c50902621ad433c86610b0e1a144bb88c508ce086c52f91172496551421f812320d64414009826707ea288a284d49d02621ad4a41881728ce1db428487d5090e142e33085870cf21a144bd888d115225dc4ae897512c22abc66d8d651ab6341c22b85b72b9205f43f285d10f5e1eb429893611036040c8f885f48a131dfc09886b50cf219842c3868512ee231452f83e106ce180a252c1b5094902060c78131010223cca7c8a6885d7111ca9a4081a56a161c09880030cfe011cab586a910d20bac643891921be16ccaf685090a16140486a90e51cfe020486142eb8cc2161c33c868512ee23d44ba91012986533c206840125fa33d41758c8e916b099c1b3869f0726067c63d4313906655ba179c585190d063e1898a610626063c33080031abe0bcc40b895514cd14ce0da81b316310c4e3c5818f831e) (ReplayFast.packedGroup 6 0xf2c1898f7a805b02040128539000619fc09096250a1225dc4c088c51266282c2f7802d222e520c09685508bdf58942848977118a19e42f78be526ca4ad44dd45efa032303229cceb5075f00f400181e5004a35fc689859d075e14dc5138a170a7116760da81b318a114e633c8a33085a57e47444537944231721d7c8691ea5020601e8025000658946bf850912ee23145029683141100f6001803d075e167429b804725360094a968509130224cc0408539004a355a29bd24b0a6e445c0e9830b0b771b74378459d8a720ebc01e80250006205cad694670eda35fc2f7952d0a1225d44c088fd1266355c2dd859d222e03fcb4b8ce68bdf56b41078d570b77344c6c187ed16c1154668983cf13ea112c599897319c914e6a4683af875e0d9c01e84410006205c7d3906f07c201dc0f191fb1f621b943f982848a63142434587190bc10ebe01e802500061b446bf83af2bf257dc5198d128a4b14945f2817d180d14960bb81791a1d127e6a8816318e100f60128c0d2c4a000c01295af1afe14244c08933093e00f46ab8081902e007c4aa8080807b589400180251afe14244bb88c50079127eb1283af80060094ad78d7f0a1225d488083ae88f3219429c43af98ea59ac6ab401f87c20d9c10d8531003e0b5ca7287f3050d0bce42e92b2810332c43f78ce6807b4ac4689402d943e2fda012c0030cc2009442e803d08d2217c1798081005a4ff43fe8d8d0efe19e46a083cd036a11e4342897512ee25e4483896112a60f5c49a91250bf207ec6918d890c9216d40b984410bdd00b6012803d05e6000c040885d10be36342348661190e1134b3589250366234c880857f0b0e0f5c4458929021a454c9a68cf51a820f342bd81fd08fa05cc0168cbf0886039411b86731b124aec900880123710206012803d05e6217c42e83af093e020442e877f0cf2217c3308c1b1a8210c41e681b52d32362429286850afe14d63158d7a8a4b10c41e696991b121fe44bb88c5141a50b40b99523197d02069fe87fd0cc21dfc60d8d231a821124040449f804a000c01e82f30927217c6c643af8006009401e82f310be36343308c1b190e59ac49288d10afe23146bd955f0d990c5e1e7842d08d50bce012885d27f20bca186c3cd08f90bce1798025007a2174001867f061a161c34087b7075e124c6178b23062e485c8a9934d0d8a1ff461f8c59097611f40da86af0bf5124e001802510ba00f4179830d0f6e0ebc340857d2cd606cc469888b017354143c09217082e1ff42fd84bb0d8a15cc2bc91e70172522a1d7cc811972454c9a68cef1a760f34a098361a20611f2186c6610cfe0d4c1868679124a1a1461789751302241c4b08933062e11f461f878327ae53643fe8c59089206d49689125075e312c63d836107ea40d223ec42f089611aa18bc3cf079a312c29c8c58861b19840238c81089a0c343c1834929b2154c69d8d770362212a186cc81008e33bc3c09217269a1b142d2839d1a7645441e681b108fa3dac18b8f8e85e7009401e885d00064fe442e82f3092658341868bcb089a59ac8808929269a4ba45fa430d8cc2127c2be857f2a0a1e0490b9153083e105c186966b11a223144128833141a4af44a8430d985e31b461f872f0619127e33c8661124a1a14b098c2e892719842498bcb0f6e2492249c7b70cf219844928685076a25dc62588c5141a557c0b981f918f50bce3308c81182e1134179857d0afe35dc397878122a6151c3e48cef0eca32e2179c67b0cfe0ed48e28d1d036214e469d425f879a5c0201ec003004a1ae401e8d5f10ba0bcc3bf8d2b036a097c23c93fd0ffa19e407e821b0cc21a144ba8961224a17e46ad85b50ce6196c2b7911688f3161c75a810c880714b4292855084bf00f435c86610006357c33c8c0104be32a4a1688c512ee1a142c28d6484bf009442e82f3007a1ae407e80030efe097c08691172496161c83591db1802031c2b48e9884bf009442e82f3007a4ff43fe80031abe19e43bf866104be16143428c011a5625d44bb83b5036a25844628d07224a356c3fc849e84bf00f435c8d6480ab230c24988c6807b0bcc012847905e6009442e866100064ff43fe803d0b0a4ad42dd86790d0a25d44bb896112a61dfc48d805516262fd45eb80c9036a1d2c12f40558cc219e4342897b115225dc4628975120e50b45968ca100aa555c06381b50802100c29a45bb808e32e460b859d0bae33ba29ac76b075d00f617986b9004a217400192b50fca00f42c3891b16d500f63bf867927fa1ff407e821b0cc219fc342897512ee258446289531a8206d42fd85f9286219242da85bb123603e43e8853507f600f42d985610cb618ac33b403d9d665c6c41283cb1d763af494889bf00791f9648d804685e70bcc012885d0cc2000c40d8d5f18ca06cc3f286b905e6359440dc02510ba21e21a3d305008d0bce35c82f318ca000c01286b905e6357c42e866103660d1c3f2c585238a11449a68d2a868f1ae46b282f3a56a000c01287e50cf219841a382f313bd0d1e3f2885d068e1e2c2c2857f036619e49a6956f10361ff4469888b1a8250c43ac8d190c56342a1a3c1b30cf2116c42e86610d0a47144bb840108a6231441493dd285a25445968c8f068e120a414d15317b90bce462897705e61a1240dd193280a114c66647e588b632043f2881b0cc2)) (q (ReplayFast.packedGroup 6 0x70413441bb83760d347e7426388f650ca0ddc44d069a33cc1ff816d1a7e3b643b082d704c6306421884711f8a24ac1e488c51a42518c0dd42638886506407285af045e348412b8173085a0f241b18387225246ba0b6c44d014a0d34230881702da306421884711256231442d81bb017a4dda0b6c0e502ae05842b4885a820f363c08388df0d520d0c7e7410987d6205c63e80a5068605b4146930f05820f9c262811104c60062083ccf301ea237c65e8eb5190a041c0848d21280e4c546c380bd269223e449387192a35041e0838d3f079203d435488df07fe3f82084c2390d75041e9a688df020e237c35480f502123064690812ba62a0ca47d3410981ea444464280f510ba205c1f5873319e603d442e8817203a118439a812b07d632f42268215085a0b3c1bb88ff133a481c18d840b0f5a1ea4084930b0b021b2c4c24377885a23d445683772b291cd61ba80f5014a36546f887351bd24814159829d1bee37e43ec8dea8e6b0e0441b8dfa8e6737cc679844d042a10b423091af125224ac47e8cbd2b4e04ac205426984d20062390c0a50686055a38cc58129ed1bde724960f1ca1061e0c3819700311b7621883c908d624ac462959d0c2a361a35dcd6311be306408386bb22a5041e36e8cbb020e33c236eccbd0bae33ca35dc85d0d76516ca478f3d19791aee35d8cbc8a2b0d3413383f30e690b5616a92da85a314543b7874505a21ce2363c67d299611c235dc6bb19ae273467846bb8bae551c6b046b9a2da3c8c95745319ef214c2357d2f5274e1f0a340c119131d193e99a9275073a205c354832b06863dca31dc1ad0415125e40b828481eb125cab580f4892f2edc07a86bb092d17bea218b9c892f2edc07a9331092d15beb0780070f9d125e5db80f50ade2eb45d18b8b107e2e1c22587930c622c045c08ba9019204142c184970c9e19f4023456f976e03d45d18b8717162eb42d88a7716ea041c3a1835b0f8115460659571285914de22583c906c6291423e4405a53a0774ada427f84fe3f421cdc3c90ded06ee334964881eb2edc07a8bb9175a06ec58080b116ea031c4f080f90d5225fc74e40b1a726245410c866f01624c342b0934e837721bc9148b7513a22e1c2eb8141a2a62e2a07ac1bb176e21745d68bb917463de41cd8b8101fa14c45ba80f5170e175c3c88b8a81eb3de42988b7508625c442338b9d08922ee45d68eb516021624a8080c70662232446280ff115224ac122814108d641ac9de807f078e0f2407a8b9704ce10fc430897d058e1cb412a439b974606ec5db8bb91ef22e742248bad10ba0e6c5c3897f080a2c042c480c909162e2c082863a880b4c242458b750bae2e2a1cdcba3176e2ee47bc8b9d08922eb41cd8b010b12122c5c5810506622dd433784430c622ea430d80470cfa510c057849711a22e5c05e895d046e51940b98bb10cca16dc24d85d087374b245ba8431175a19a47bc8b9d177210142c08ba90c3e2ed4a2180af11a22e5c4628229044e02f40b9839a880b168c7bc861b04722e745da81e5036e0d347b841bb976e3de45d18bb90376101475a8b80880b2ee45d684050d5225fc2a8440597722e8c0dd8b9d08924b245ba84310a6e11c21cdc43f069a099c89696d30d9210941cd41bb973a11245d68b0103762dd42028531170110165808bad080a2e1c4bf80c91dda122c5c54405973a122c202853792524404a218536880b2eb45c5886727ea112458081bb16ea04142c489d3039e11cc2028b97078e099c87980bd27e2125c451867d262e2ed4264878727d914c643380fd0e6619bc298455190ce407a29fc077058d14de30d8bb4862702e41d7803d004a14e41898d310a6e1e2c68945378a72127463a867b1d1a1d62179c43d05e502e601e885d27f202e2298c467222e15bc69b40b98626000c012803d2ad635fc33c83af10ba31d42ce853711a6440444589750a62344c94d952d0d0a15f42a380b88a63009401e956b18ea0c4c69880031afe19e429b91011252234c48483d70b3a0ebc42e85cd1da65a4c1e587fd02e64f5c298844323c235f2298cd5719ce11f465843af807a00941d785310a73260c6ab4531807a21749fc83af2a76000c0f2803d004a35fc2ce85308a6f59ac47145318a623d043fb8d568a632174363448388a2558a1d7c78b075e19fc00184830242589401e885d004a1dfc6898d31079606d429b43af8f1619fc00184830242589401283130b3a14c41d7453780863032241c45b007a217429b8357090514de00180251afe58941d781b50a633034689849f8796010a1d7c0251a620c4e1c4803c80871c84958403d807a009401680811a62010c5b08d57079a25cca418d828133119c925954517e5010e33f8003005a0484012803d010234c40da81e50a6e3d4c1e688411e8100b6016803d004a000c04083130882010c22084670132492caa29117277a41ac89590c505c202dc07e882d28cd010e6bf86790a6e289c69883cd18ea5a0c3d8857b0cba010c0b9853e86270c4cb128081004a14244c08933075e30343f48d56875f009401e8d3086270204012800318123ad424f40818f1600b60018539007a009401683af1a26011c33c8d31036a0f2c6ab842d0892073c7448929126218f44b089570bf214c43fe952a805b00b424e80030a72011c01e802503ca167468988691a62) (q (ReplayFast.packedGroup 6 0x53b2026c04d29062ee2149c75d27ed013602680d1009a56b433f8d2319ea16e422581210cf20a1460d939b0882362432f9221231a25dc217895d0d3e32fa142c6631d6109ee3ae953e809b0134102d48316d506ee3158b5c809b520c10d867f06263504224804d10ba0df49fe81210ffa19e40dd85b50b6e45fc6c4404da1d224ac49888c512ae53b46bd804d290e1b32026c0470d6a32fc9b5804d183506ee1e681b50bf225ac499890f226d05ee62a913e829b113413d40d190ba1dfa019c21b08ce03f49fe91170066492a017c357005e358a05bd1f30b7e23b204ec5170ce2461c8fa919c805f00bc69040398f463f7a017c03901a20f2469f8f3b079e2edc1e48d3f190a0d0c679834d197a00bc2308817016e306404e8205265102de40b8215085a1fbc49588c506f20b5cace80bd0f1a1e1c6c382c50ce202da068ceb5069a0d6c017814d0cea039c10c859b0a2e03348ce88a70cb647d48c7811902264ca406884a72071053e2cd92db070e05620a6c039190a0d6c0178c19029a0d0c679414d885a1134236892b118a56746c38671197a08541bc80bd0b36145c09cd4f1233a4124376849923ea1d8c2b9815d231e1ac4083c11909a502de4a18696813b0fac1df841927c900e6690885d069a0d0c01c924b01fa4ff43bf81af0eda1ff46658cbd19e634fc16789351216240495c403990ba00bc6428039089a02bc6c583370dba105c60c80938cea1aea01cd34d1a7d00d62ab9187095213ba019c0b7076d00be75a802f10d200bc1ae83ac805f0d6c083834d0e66237c01782bb0e5a0aa404e8038805f0d6c1a688df0e66041c0f68035029e054c01782af053a012401c934108c2205c422814d1af2187c26a402f86b60d3446f8733020e00d40a78153012600e440b901d027205ec0a688371c663e94808901b005e1bbc019417ba69a00e209cc8df1fc1024e399835b069a237c1a1810703da00d40a7815302620a941f4809307d20f1c46f861f1af206ec86b8e6f09ce185482390b681271bcc3654035806a18ec399834d05761cb41548093013b118440b95cb0509024e46f8107007355647f04035869a18ec083803511be07b43274035806a18ec46f81070e6600e40aa80931fc2556439d82d68127167c6bc4039806a18ec46f81070e6604e401c814d01260a9c04e8fe12ab2118440b9237077a0db496d8018829b237c083814d229a0f3c690414da14a427c2748e50807335e4054861f0e6618ec46f8107006a04e40a68817203a11841cf81ed106e18ac26a829d0526056401c8a1323de078c1b8849705ae1b0c2b8817b0a161bbc9c38987135a20143e9901a80733f847198f4b203600e47d2450b9cee07d479c417b826242947928e5121363484377817a89ab0b1c1e083bd240a0db4288807903c505366bc861f0e5504e601a863b020e07b43998139029a024c15384d508c2205c8ca850a89ab237c0f68711102a211491890072022138c7f8414d827200d431d8733269a135446f810703da1bcc9f58815108a0534163934126a2488c57281bb2a2e1cd20a6c32d02b104e601a863b11be041c0f68733269a35e405481311af20534902829d0c3e0cac0f28f6d1d163e0c7ca8f8d02723e4a0a6c2c722a2187c19581e51ec23e247ca8f8d1f2638843d39040806b18ec39982a5055e0ae401a814d07d2210446f81070d4235e439593eb0e7715948088e3309c23ff2395c1ed0e230cac0f28f4a8d43135476d90111f4a38cc74e8fbb0d421c42365c32b03ca3db47b08e211f262974350c6cb0d4100d6420863b07d20ae41e388df020e07b439980351af21bcc0dd8e6f21ae13842738615218e42dc303887d1f1a07bc79a41bb9af21cd45af81bb19051bce19581e51f1a3e4c2748e20806b0a9415782b907d204c426a861f065607947c68f6d1f263a2c7ca8f611c421b2c3d386f3006a4ec231dc73b0f8a1ccc395863b242d1cee2d287330f0221943e4473990ca1f2441888528e6b354c6b085811a911cce1a6835b0d511c860b491c68de303fc0ec824485c707340e180c082e30a6c3289155048a107c08a86f105c605c20c4c36d03124b2a38cc43726351aee25396d4895712ac2aa417f81fe22ba0b2c3ff1b8d00260b2817f00110de64629671044619041bc46afa602481a1bbc11f06ed129e07382190a2e166c2538a288d2f166c824828486ef1e4476543618b024e3a178c42f0d5d06ee65d8cf106c208546a095090375026e1bb809b05e10cd6212836b06690d261a480a50e624dd22d7c25725d913161ad80a52b85041e0838d8086530294194447b81ca110c11781850e6e02941f3c34d02ae0b541c3c11900310dde9ff94b7084207040e3829b01824b6a194c34d05e352dc08e81c1038e03040ab427f8cd21a5a0ddccf11976347c29b8d3c820f041c6b1416d828a054c94b410781ea041c0dd816d1b1d098e1fb834d014a098a0b6c74302da21743d0934d1a7e0d341ff8fcd1f8a11ec178416d8e8605b469f834d014a0ffc7e283c904c63482134c2cd2b4648da0b6d11102da321208dd4b5023607040e380c10e4106ee6c792e1069a06ec42e83ff1f9e09a4642934d1db234fc3b0873b10ba4fac6c583ff069a0954429841f04fe02bc411923d1a4106ee0dd83ff04d2321216bc461120909a61a69117249644444be8115021e) (ReplayFast.packedGroup 6 0x89c21486150c5633bc0f28ce1124a3d040fe84e910863d2213acc3f19b619fc1288ccf1546440449483cd089a02e487a9423191d08d62038cda82432e2c00f8121046a19fc01e8c3f04a243d466d844d0cf6323c5078cce84a321948ca84788243007c0908235987e336c0b18bdc841b336c4f88c8e824300f400f81212df2066461f867b2d061a1c4ba910119b65bac2154121807a19d487a929b0ece0d7c0cc8301187e19ec0298fd70d0e5a0c4c0883d106e20ac4998fcd1fa600ac37787d3100a26e4473828b1f5e01dc7d38121198d07560db96628333197c6764197885e197c907412193e23222026c5f30055007e026801f198902264b4936a809b013448d8120809b065c044801f009a27a46834197803e065c5a040298cc600a20cbc089009a007ca4181971132324c5f08d050cc61644a6f8990832f022400f804d246a341a044c089256a048600f804d1a0d022600f8b41003e2e5c00f804d032e0754233885d066e19fc1d7948302422fac64d86630cf214841678199018a10dc9b587431192231c46288a911ee257c4bb808905ce1a142be87a51a16083428b84a31a31065e00f8b41003e01340ea867f046a19e40cb423582423aac68341d5893a341a0cbcbeb26ca326a044c6190b16163459f4067887a08d200fc46727fe019c0cb801e80cf007c901801f29060d7ca08897d08ce1f6c12840298b22264200fceb50f16119c92595450052151421f801f03ce0da40b4806710ba4ff412a8275104d019e925854508ce551400f81e702d210fc10d9117024641ac882806706d20e5c7eb406787ea0bb2014c4672a8a492c014885d04aa57f40b482028053520c1af8067222e048c925804d1fae00a40ea859e80530e7c1f080891f8a09b401483d11f32244c8ba8f1904f320dc7e941d58a2e119caa2924b1a6e079c328836902d2276cae3848e80cf445c23385f1000616e4008880f102a0754290897d063a15c42b4802b095a09e47d78fc91f963f1c7cc86fd00ce131c26b86e08b3f00f45d1450d81fe090a285c58b16b913fe31b8d4c8943197c51d42e58b6e1d5211ac675255a0b9411a44459a9a0a7e2c68684841b05e42db85d11eaa218c4b6893a838f1644562936a80671114019411d823a4ffca5b84170382071c185820d09420a7a277c5ad01d24d1a26acd13004a2e5a0adc34d02b5121e074875d2c86385a214cb8b02f233b2204c6230005101e42f8cf4809b3ad402643bf90be2ee20dfc43108e224ac46282850cf232e40df8bb4877b10bca874171a2364c5406f80d302e10ede3318bea85df3bacb2442698b22161c5d5420592ae1a120cbd11708ce0fdc0cb825105de53143a387f309fd0666167893c809b0134102819904d21ad45a08cc50cf2112c15d888517d509a6026820503322d04102804d03323314234921510be274c49588c5193619149b58d1308262faa0ccc2690d6a151428687690cf2217c0cc8b1308520a120ccc50d12fa19e40cc8bdd199e0e8622482ba833306641aec62f2c35066633c844b0576065c2c883f710be19fc51286890812101c4ba82670332304c2db835d12420dac1b4851310a23b7416386772a92027c03242bb90be198c2188a2484d3217c3c9846906be09a415d8b37191e2f742c8809926c50aee3c984690896217c1af82692c1a11c4498895705762c4c0e58371a81a011a15dc85f0f2611a41af8269057502660e5809884d30fdc1344205916608141b842af90224762102c04d040a0abc42e819788ce065c12a42af809a08143b486b508960e8433c82ae8743091c0cbc747032e1b02157c2851835081610282af06e3520c69142af8896013423483f729060d7c157885d01a203f44be8d41197e1db421782cf222e37046de8fc51f5e03fc1d042af87ee0abc134cfd7222e20dc13442afa90658344e9892b118a32fc9b58c1a84d33a9ca8a931481675834b0d918c813319e4023404d81662c0402680b317162e5c2c8885f04d21ad42a2843f0cf20abc30886891302007c4998473078e02621aec267087e0e4c91e81730fc25a120cfc7f9033e548a157c5910cf2217c28b82af0e3e1a24218898116ea24cc33a9495283611cc0b98bb11dba0f1ca6d9684855f198c32f8b7528362ec2134cb8710be1f1c3f741bb885e2e1a04cc267013102ce026885f007a086c0598b41198a1644225851703761ad42a286790d1625cc1428975078e0f345f588fd19f619d4a4a844308be1f5440b82d70cb61db40b58269231217220ddcb41198a164442f8469242a0aba059c04d10be00f40598b37089606ec35a801f0cf22d1c14283cd21d206d4589892d292a0f5c88e41bb90be00f4225867f29c62cb42388929126223f44ab835d02421a2c284858b037623aa1aec0110eda481c34580ff0b164f045ae42c58c2a011a059c04d058a02cc00f848681670134162859110be00f410d8c8f06ba110433a8973032a0f1c1e6897b199e10ac44683670b720afc9cd82d7292202cc3b689c10f5a0e543a1945086bb2f7488b80ff2e1d0b162c8885f007a112c16286b50a8a10fc00f867912e60a141e383cd17ea145c33a94952836099c76e8173148234d2162c44b0b22217c10d82bb08821a2c4ba898111fa24cc38190e908e632841e382bf102e0b5c3b682688577164442f960d055f59ec4e942a592ae)))) (q (q (ReplayFast.packedGroup 6 0x2e4253850912ee26044628933037643d463d955f179506eeaa881a198ca28c425082f48167014c0ea801f037602cc1df8ba30342112c33c828516e906865d1929b17022ee45d8865f126e06bc0db830a81670c4c0d0840908a6501446888c50452217c0598c1b21d6557c0b981f91b1102ce42f840908a60e2405942298812501446881b3062617c411482f5238a359442e87a50f4e1344244838903ca3cfc7a58f4910720be4421965884532574204929b01e219d4a4a963902e60b948e241a18626155411485f91462058cb35961b2202306c4ba868b032a15f42c58b130a2e068407491968bf319e422582851795155611482f5147108a687a83128377014c33c81d5003e06ec11483bf1746112cb068471125244045c09443047e06bc185cfa7173908a60dd830b0812114c0d9940511a2440446289290452217c65f847d079a154e1c48d408453102442e831318020bd4a69822704524714aae8173017a15f46ad87f920a602749cb80b489a335342c58d6486170c2c331840705ea2f5c22996352cd50c2e518830a8377154c0dd83bf877e2e8a0ddc4d108a62e8c0dd929b176106ee33c865f037646322a9c4d108a61104189929b0a820e242a9885f016702cc6a0455383660c4c2f881e50aa60d7c79f45538366114cb1c91c5280a23444ae86752daa039c0b982e58afa58e46ad82e5233915062299405220225d44948a31290e58e43f78cb689a31024185929b094d1026643885f18c90c2e28489811266554463241c58cf21a1cb028981036e24cc5cc89f11709014e3c5805281233b240c9931501a6037c18581c501220842197cb1304f2306a11ec5170b32085c9ed84cf03464f7a0e3cc87164630bc0e38bca82bb166c28b867102ba0cbc9e580630932046407191a680a7075400f805309a210240238d5f0a8232042aa8553047a583465c82cf182e16bc2a845538aaa506465c8555262a446c330842f241e21742d286c50f024a5c0b68553110115560128bb48a8313442048d7e89a3014c2048047099b21942d6851701161e0490b93f5023215cc406871d0947068c3e444798cea03340738604885316341e94423970e058c5eb4409a66e014a203c6631795024e331865f1789014e0ea801f00a6024c6c6840910ba465419b8423088e4f2c6438d651a82101c60d86231b1219ec5dc83cd139d101e31180b38cf62ee41e681b128264b7c88081731252525423e8cbe8127217c6af840910be21748ca833718ca34ac2118447279658e404987790b161f9a049c6231745014e0298d8d00a6075400f80931902101c6af80b3182d101e0238d5f05c2506498a80bd08510b8601e8bb48167114c33d82848127014c02381d5003e32042298d5f09461104b7c867526ba5b54073818b0126166c066860905aa41241708119099a2522049c0e70cea086428b859b019a155445385c90a81014e204801f03aa02cc6b28c8700a61854049867b1262255c2034093889611c42188c1a80a7024c311805288eb197c6c440538a8a185402940b383aa007c23a80b308110f462c28b608167188c1e8861501661ad4049961b089619ec142893716ea06bc0d88fa717e902ce22583d10cf611e405980532c365834b4a858b1ae502ce2e580b300a7024c1af805309a10f4631183d08b7330bc0628b2289a31514a3543d18c2a0f4435a809318f6112c5c088ab17950f4630a9551125624c4462895707a2024cb068b811796557463d43d18c2a0d7c7eb80530d160f4457b8b212abe2c0a253c65f18f511d600f81d518ca188c30a84532c722e8cb029683035e3e9c69540938882024a13cc5910f29014e40a802b088219d423a876705c2014c2688fc90df6131c4a2892310061f4c13c44a38cf60a1460b447988a64f042d380ff0eda090446a9101120224a4b4b442b8b0a2862214ccb9114a35fa203d2211b110f462c88c63185a31e45e4865f21e10da663c85911641083621794aa83ab3314004c78b001104862c881d480130484203820d19b6002411e82348013048400f8c3f0cb233b4a0c8bdd0cc619ec53681310d0e198c226867b12ea25dc88088c50d1a090400490ea841b04843178121003e30fc66d8ced089a083442e82350c4633bc1b482eda69a333a106c01f07a230fc2038bdd19da0bb40988cdb089a29b433d820d125224ac88088c514f61a341208009801259221e8c4070242007c61f8cdb19da11343118cef07a2217411a812b06d2333a1e8c4070242007c61f8cdb089a06640c983f707a25812203c1210c5e101c00f842905da30fc2158cdb0f6e11e2215cc3f19b62cdc5ee8235026910a620386b50242007c0c99495187e336c59b819919ce11342c391c5035e06dc2154407824218bc00f8c3f0cf610a4176840719b62cdc6478ced17ba1134a0f88c308f244042c382410f0253fc673448f826a2f72203c23505da101c6474429803e30fc0908441032610a459b8cdb033211e42be858719ce19d428b94fd046d11e622691c508f206bc2154479889a47140db933719dd10a611a8ced191e197c203c67b19b62cdc67a844d085e28921e8c1af09e10da60db8301aa0e558a176c6630cbe2f62090c12119890a2e253949484eb198ca0b41218f16007c0908b8b046a19fc1288cdb187e333c0d883cd1546234446988c507ae09d45ee86630862) (q (ReplayFast.packedGroup 6 0x2c8c89c8c65139a0ddc63a4309ac3619ec343898112660b6406b8309162644e44f88c008613586c33d8687130224cc16c830913e2528c5a943098cf61a1c4bb88c5285a260449989f106110c4ea218d408613035c89c83771aad0b6616c961b061219ec3438975220204c499a80472886516c5fa430985b204d4184867b2c361a1c4ba910102624cd4023944325fa516c64e430b8c46035a184c46505b219ecb0d8687130224cc4f8936512ea44040989335008e3004a21843910d2477c5fa918b20dd0b6609882491796035c16c93650cf20c0e311804685b3092461742d3a66a011a14bc791252d096e4d19603184d09460db8940845311446954207840e492a090c42508360e5a08bc65f290e16dc94240b3968e02cc9b18ca081af035c1ba803525c203be07780bb01ae0dd401a95cd07de0efa077c0d706ea00d407794eb20de0c9416b40ef81ae03bc1ba83ef006903be06b86b50cf202ec11480ef04b618443448975220217bc5c040ef86ea00d406b88e10d6a19e405d822921ea060c077811717322bec0908ba083ef1644b314117960204d45ba40ef96fe2dec57b8b7907422db205dc0d706ea00d40fb885d062602ec9a680d7062608a42a281e501ae0dd401a82d3052e07dc42e80d704a208a435a8375006a1024232860b036636b419c8465223e0b4c08b80ef15e61e3c16c878484a307dc42e80d706ea4a2c01a41f781ae0dd401a803d0176151421f822903ee0d9c49f8de31f4e41bc294839683ef0dd401a80d7007a02ec87a82508177119488f843f067a02ec6df81f684a30dd401a80d7067208a406b854503ca1ad41ba803511c2119488f803d087e0b4c08b80bd01de2bcc3c78251036636b47a9947f0f0a20dc42088ed1ca90946203850912ee231463296491795045e169912c817710fc169833d01d202ec12883090606045c00c42d991da233a14bc75d1239035e1ba803528be035a132c65f176106fe0d1834481af08a406b830b02230c4c1df81110cf218445dc8b81170e2e8c5d6842f089a16148c840d786ea00d4a3681bf06164a6c19a829709122ec432f8ea503164d742208219176a099406b4297891206fc1858ea503164a6c19a935d088208641e1826586ea00d422e836707c224e413289f7072a0b6400c829714962a421e1c50b2d0634ac1e18d348a1719ec32f9639196e285469a44a98b22142a19ac1bf04520c2c752818b2536129c1ba803518ca30bc2178489095646342248c591f4e2924837430b86ea528c01a41bf86ea00d4a3681bf177206fc3c5830b1836058c6b2430b8452321a0dfc78b04520cd41858b8117462dd42269597037e162c3158ba886170cd43c5822906ea00d45c08ba316ea04d458095970616162c5d44335895212243c585191802305c19a8bd68a330dd401a878b0cc6058cb4184a11a5512a63c58489095112ae33c8377008d12a61148375006a32045e58c650cf20a142248c590943205c4aa448986ea4cd401a44238c2a36221e1c44d0cf6197c91094cf1302156464f4335acd6071688189f082230c4c0018bb481af07142268451173102ee16c81110a36035c05d4117822e0cd2186cc1728862fd2185c11f27810be69e580468113022448f42e5ab3225da16dc84114e90a46148872905910b363f982da852720e41cc427b83e21b6a136c7010e29033e13680ce84d310dc331822684b70f0c1348afc84a30cf4169843f270908a61ba8249006907e632f83d28307198c5ba40e38ce2145c08c811301c612ac00c40358f1600d2059cd410b222d1a01ac05303aa007c33f80b3006a060c22581f910ba2e041288b9d288606dc46888c504521fe413d8b8725362dd412d90ea84f71fe433f8251173a510c880892911a6222c46b81b7042a112c33c847d078e1cc442287fd10fe17ec325863d0976240c8e280ff0afa1e042bc422986022ec20fcc0b3003e014c01a81f90cfe094443285f103ca21345ce41f9806a06ee00f8b80834354ec5ce4183974600d6059805303aa007c05c8183034206ec3fc8293003e075402980b3030606840dd929b10ba07e402981d508965014880892911a223140d980b90ff2172c3c985f1003e19fc12881e504523d3c33190eb2c921fac4928173017a269c2be9053131212a42ea80350ea6082c015949f03461c945478f4883f319fc2f8825103ca31640da83cd07ea3d020ddc44b0cfe07e4a0288d12202231449481bb2c3624942be854704a208a4aaf8d35061a32da114cbd7061a2fd20ddc44b03f202e442e8ea502e615ec1e6867f0452197c0dd422984a234d20ddd40511a60f5c468895d037507e605c867f18f6094462c81b5079a07e453f8bca83f33a9487a8173185e07ec45f847c834302e463281a125360bd411481f8806b461c28c86570ff2082c429949f0ef600d2114c75d0c56353421491f316a507e605c929b08a6501446888c50be232a4600936b099a2d4a0d0cc650342060a0ddd2bb0ffa17c433f94450ba60f1c3f088450e5e18e20d0c4531ab64aec3fe885d242d060e05c86790342112c0dd81b3146250140b1863d11aa234c8808901111624a44ba85f70fde07e494d84230eba099c48e8e17059a2c4ca7681050306493418c41f99462150413d961a8377068405c81f92536101c28489771302231449981bb0eba0bbc5e541f98342) (ReplayFast.packedGroup 6 0x10c44659257032e103417383811d3e208493a41df897213f4049808b026a02640468195185a307c2c885190cf2011c30b81df1851146609a8c2d0b2210c433182bb0e3e112460e945b1841065609a8663216a23144bb819489fb12e427e850b8862198c90744fd8132024c59144b997ae0d74069845c895702645914489918656745b2440786c655fca2143d5994e50b46aa437b813230ba1b0c099130224cc1ee40938c5e024a199c62d18d50b7e04c8c64851b2f046118c6318ba175c619418f9846318c62e80cb031d08ae11594bf0e3109461e4825084d3312460f8c45139a2ef20e5c44b187d04262258a948127026404680932c62042413481cb0cf61a1c4bb88c5049d072e62181cb118a25dc311940d18c109a60848c00849f093c652959d1925093ea1682691a9e060467f41758e9625744a9836109361924326837b0b9d04260499631021205d433d868712ee26044628933049e073c16f959d051a32dc06f942d19c50a363c18333051a34d216fc2df17ba1fbca9d8bce85bf4bbc5fa424fac6219ec046824f05be0da60468c9a85bf1a1c4bb88c5285a344a127c08d17d505d6084809906d211740ba940d18f60264ace88c51256517c61f87ef097105d64bb8489118a2842084c0932c62042433d844d040e0f52084c093013205d422e8109068a1a2a0cbc7ef186a273461e4175811a31240cb8c1f139a3112049c09305be0264632867b0d0e25dc4628407049e05d2203cc010127101c049961b040d024e203808b012512264bb8981118a24ccace81cf0fde314c9a98c3681270264049845d02125034343868b0956122425cc623185512ae63c8c770b1618846344489ab3a231449587ef0c4612ac61c410992ee260446289332b3a073c6298c290fde042461b445d81322f2a203c397089a19ec1eac099050a065a1cbc09906d30234625424fab3a356a103c42d241d065e0468be7179a065c5de41cb9782567462f4175811a341a0b2c4fd0d1104763168d4c81bf112c14240998c5e026206ec3c902ca14da04cc09903964444209811d01ba011c33c952d093a520c65b8d5b1a6a362422480de823b092400f865f0132104c88881cb093a0374023867902ea520c08e81911952355c6b284330192275a0c8c08d03d227ca08ec65f199e323c66d811d19e905d604c80dd093a492c8888467049251e420981c1222e520c127835f0d523bfc0c8905921163c8410382db105620dc7239067203a0f54844411d8866122206ec11d01333ad404c80dd04920da42338175194a44441fe889682eb3ad406e8249003e0da40ba936501ba304a0bacb29161e2d342198213222221a45a28de506c605d21b4c1cb0492007c21680dd1d6a011c33c836916522f4c646866308962894a418cb486d319e41b483970cc60e3c878948319d50e5e00f842d17b2112ca418c112c3628921b4c67904e62cd4225948301be2d8a06ec1cb08ce3ad406e8397008e19e4a43897512ee2584462959d06d211721cbc4671d6a101c8aa8047035e0e5ca4344079802037606e865f1d6a011c33c948712ee2314203959d08624d9400f808d295a502c6488c990913112451244079d6a011ca4389811266101c00f842d13a62f72203ceb5008e521c4c08933080e073ca568bf4880f3ad40239487130224cc0468bcd0e061124a568bde81bb119c75a808d16ce521c4ba897712c2231420380dd06d345540d78368880f3ad45b39487130224cc4bb88c50912007cace840689133ad45b39487130224cc4bb88c5011a2c4cace8b25091252b459c448988921c0a22ec08d16764d946494407960a1fbc5834175a2222d1488b80ff10d24b0407e81750eda57a459a43d9849222621e1cc1b0b222c4a1cbc97512c20da67469430868b321c2c28c74805b00b45c0432581c6463a114c21d0b8249ca046c32504520dd4046801f01ae57e47538406864b1e2c1ba808d00120c9411480530cf2007c343898112661fbc632432584520dd4046801f185d08a606b832529d208a2192c0d706ba08a61a2832506ea0234004845300a619e42f896050d0e06bc4c08fa712661fbc1144345a63a035a192c375011a00242298324867b145c31696b92c510c2ea74961a85b32274a61429986720a5e5918195832a321a114c2290523357c0db8d2a845319ec4ba91010d1a08a411f408d81ae18bc04640b381662fd2046c249011a035c16c82990616446c1488c2f06721a2c2be811f052d0c2ea2f82910492023406b82d9094e0a64617830b008e19e419c948706d21a2219cc98112661c0c166c44918b10a46124808d29463192147d62b0421023606b82d9011a0c2c14c911b0cba034c65c8ca101ae446c32e844d024306dcb0240df885e28945b240d3885e483a046c0d705b2064c2208219059a4c54994862301a6037c23283f7014a0d0c046883d02420b241479104811b0fdc7f48f1703da0dd40528343040618dc1ec82111c720a4425c9667122e3fdc801889b01190b3606b82d929d248d43118047053219ec34389752202510c695429988ca0fdc0c9844104320d9c14c95610dca0b32184c65f196d0b66124830905b230ba19ac72d28790b6618480d705b22cb489c8ca9089a586c192c67b01ae1a1cb028975035e44047d38ca12886188c65c430984920c245e5945f06120b6412480d7190e))) (q (ReplayFast.packedGroup 6 0x8406a81cd06ba04820e6cfa7039a0b8c0c38514824311340908bf4847b4b84010411b8042046c5e5423180421cdc0728443045e061405283e7004108a6226846a843f219436241df886e15420e7c3bf176d025e1f48096838f16b424341c38b4659e20d5c671045102060f68080817307b405c41998c2203d20cbc1d5198102ee0f680ba806b0dd401a405386ea014a004c375001100f60f6803c804b148401240d581aa0b520c7c1ed075d059642f871e829f086c14141398a0212d2097c85f1449046e08d801e816714ac7d040999d56011a010c62f0041015e28b86710b3604e2010c021196e04bc010809906d22f5c21a814e8043008491a8056813302cc04c8c7a80af02cc02b809916ca31ec33d93651825053e32f8181023902ce059812fa46a0082059c0b307f20082059c0211d56015c0108099008e19e443481c7290e25d48809443269a02ca08ec67b05ca1a1a08bc6791901015e91380218c46015c04f80210cc2015c04c808d18ca341c6af948712ea4404a218d2b07d6045c24d84fe822f521c4bb895d0b6e023408b85d107060e1425f40d38cf219ec630409f8c5e356a010c0570042355a02bc63700ae027c0698cad011a07a4330857f2d29034e02b80211961027e04c8057185d024e4a9895d2ab5015e3118056811705945a040578c5e015c010952d01a5015e010809918ea320401080990fbe023433c805713de1a244c08b2312661c0c32282eb190d015e02b857f0c6e31b202bc6790d12260462589330fde073c02b81df187d015e21786831896321c4bd89810e96223449987ad0eda299416b8c588043024c02b86750432026408e809f00ae0474010808b01260264097862d16a653b49f09534825f19d410c812f24e5047602b8219023a4f2c04c8093011604745a980210c4258e40a7867b0889053e6318a2b18b50476010808b0126011c33c948716a653b408e96392dde356204fd2730f02170ca2f823c804325d4880808b0132053c04f9335004231920a7c9752202022c0498099008e19e404f8c652cd2510c66d945b1a55027e045809316a5022e317809f0126015c04c818f011619d410c814f032d022e0458c29290e011c30f9337184a28ac616408b92ea4404617867b089a090407f808d03d20c24512808b197d065e226867b011a07a41848a25197d063e04f80931659047ea2d8cf4813f027c2178093023e27c449489312202255c317867b2956063c02393350c3e066414f8ce0831f510ca438d3528b633b208fc09f0126047a0b2c251168d047e317842f11d6483a04fc5170126015c33a8099013e1664a2f886529fa485c9ef90490ea6082a04fc11f013e02640b285910b1a0ccc63c41658132024c345829928b60d820a7d273266e04bea2f808b10ca57cc9889216823f024c04c83030cbe19e4a4383390322516c61f409f812612aa04bc465102e53ea049c05700eb4f9420d9329030a08c407394150b364b6c0a7809708f1015e04980ff013e059402b807504d218bc33d808d049e230c88082eb048101d602b8165013e024c04c85170b32063c08f86710c2e1e0410b8075032e560c0978ec52092087c3a982ab2999065e3c0821700ea49d4387862d09a5047e046886528be0034af995831a0e06ac08f418f8156015a08fcea31e2e06040cb405782ca027c04980ff0132070c0c7811f051a19ec14784530482234446283d50126026404f81650386063c08f828d0cf603fc14784530cc6015c2c28d56851f334c645831519b1070e04f8d6502ca027c04980ff038632a40148b5283870264049809f02ca070c338822901c509a604c809f18c9070e0468c65195203fc01481c3023e2d4a0e1c67b1a0e356cace88c319b64404a6340e38b36038a0cbcb4d018a32920cac1d52b3a33520c4c66103ad0596600809f813e05940ca867b012603fc2268241220223444628975026a065c0468b252b3a2ca430b8370813f06540cb81650cc619ec04980ff089a09048808929235a0f1c46888c521d605cc1478135011a1fbc5a08489039e027c5a38b37031204920cac099185e065c04c81c302ca198c0ca8269125623142dc964884d31c0c3f784492a7630c20e1c099185e517c04c819702ca06560ca8b22832f0594331809301fe4d6c1bd809902ca065c049811f187e551c63a4189838606220efc34918b1065e0b280930132023408f8197183e30742258a7b0302166c61486710452038a0cbc397023e02641ee892b126223144ab959d18f60574a068c8082cb024c07f808d08ba19ec2268241220224a44ee842d08e102ae99b84cc812702640468093032e077c33182690156308c5938ca3192619ec2c3816481570264049819703be09a407c8c650cf62d4c06293631d0223040559608831f02340c78c23164e328c6498ca70cf629ac523418f831e19ec16f891126c50b7e5a5831516a1063e331818f1636256446690b484d3022c0ef8663032e0264049808d04d2308c5938c93194e19ec2c8868912ee2314ace862f194909a60ef8197012609a433d8b53071e3592134c19705bd077e6008197812612e427e81df032e04d404c825b01f22194751419789fa026404984b90862198c09a81df04b65924462892b13a603e40468269039e065c28c8c1d184219e4a5e8046832f198cb2488c51256232447b8ea3026a) (q (ReplayFast.packedGroup 6 0xf2c0d185990e723d02102cba30eb234aa0c2c009010e0dd442e8781269a485c9fa93370ffa2034023873101be061405c81cc830b2e0431f8c58810f21748a9808681bf1664251408790ba188c9fc800910ba011c0439505269a485c31b84470ffa4f840c28c3f198e2cc406f81b70b1a47120c2c009008e319406f842916a5037e31e829110fd021e004804710ba4d3490b93f50ffa203431b82310cf2021c62c8c6d079203742c6862f1262129c10240878462037c1ba818523061634214808714e619740d194688463002402991831645037e61f9183199d0376216958e810f316402983d30cc234c2029cb470013124406e800910ba037c99d808700a6041e691885f1a0d021e06e800901be0df4204885d232a077c043885f020e0efc4ec8422810f037400480df06fa102442e919503be041c1df89d9010d041e06e80090c46037e2498d5e81bb21748a9933701ba00245da802501bd037606e800900a64cdc68e40df815635fa06ed4610012217406f9337190233bc2fa87b31972085406e40df80124cdc6af40d1970200cc62c4071a642356a02bd14728610026a3680088067198c08340098922015c00481c70cc600cc01a83bf013e217c67a8d23020e5c0c0388d40813f198c66d8d07020e5c0c695807181a21022019c38900ae3ad420481df2886234446281b708a200cc00481c70cc64714038885f21d6592405e862f01bd01c602b863709a100ce1c48057043e2174004803303be027c0ea82cf0812071ca69866328862344462822702e60c3c05e910112ea23544808451046214e405283ff0cf21a142be8159042203fc038831f27ea145cb3691fe813f002402b8409038e4dcc057809e84631024a1688c32202510c1c481de843f32a442f8cbe83bf350442f8d2a838f300442f8c1a838306cc29340578922015a0bac2572066567c17440578156015c0ba80090382035c0c781c6838302ac0c78ba282eb02ac004805710ba063c9fc8b80820f06d424f40c18e1e041a02bc0ab00ad00ce019801e80af18bc2fa805700120304226863710ba0e24b1292170ffa04fc0ba8d312a3a35f20bac67902ea06dc65088f11a5905d68e295630afe35ca09fcc132a3a2fd2060c057001218dc42e83892c4a541490b84470ffa0304692951d1a9d03062f88291238a558c2bf8d4480af21748a985f510ba002402b8389001203040ea8bcb18ea30bc16785af03bd03066328bcb18ea30bc37f8c5880af007c060803386ea00ca004c13f02ea039c00480b700ad027604e81ab06490026004813f02ea45141df946d006a19e42f8885d038210240d9821f10be356c683838913b234aa10fcd891a4605f46b293b31a450706925877f265241ac8f74175827e00240b8885d08b60d5c8a741718a7200941df400980ea48d409f946d0a7219840ba9315253605c409594190c6e00241fb96410812114c0e0885f1a8235ec0db884a83831aa429c8d5b195207046a689ff093642dc0a9907482eb18bc31b813f0a721984a368eb5081205d442f88911af615fc8e28389036e35020bac13f1d6a1024a368d07071235340ba847b195105d629c89ff1ab6070410a86610be2217424d8cdb1aca0a4469582cf08a605d447f8963133a4804a1887fd10a61db418d87ab074a138405283ff0ded04fe055813e839b2e740578b96830b34b40578d0c827f51b40c280351d6a02e45c0813f038f13543c094d9015e2e7209fc185027e02e45d14185a8da0e240c2821e8343260449989f508962f720cacbeb02c6312a06ac0ab005b09c4053803d1746029c06b803d172e00b433d842d014e0354128803d173a516c01e80a7032a035c5cb4195832a029c01e802d17162eb433d842d007a066408d8bb8832b029c001803d176a029c06b803d172e029c01e802d0cf610b412881a082b7029c5d1411b8b0a059208ac42d02ca2ee2016ceb5014e00b206ac00305c1029e04d81eb0041026e11e811b0136045406a80a7004206542cd80e90cc6336c2298df501fe056a06ac021032a18bc08a809b023613bc06a867b0cc6336c6ad84d108a60ec468391c50c46073414841958c6e045404d867b0236008431781950be2014c2fa81c11ab60ec46834195822a00840ca85f50381065608d809b0cf6045431782752202198c3448977118a0654229823f052218bc01080d5022a026c33d811b1ab60ec40e68d06838310ac6aa857f1a95045e7648018822b026c285811a821f36240c08d2281bf05cc6c481810a2a348a05bc0e90b3619c48f981ab20921d5c071820b231e1e3418e80b7084e0c8204dc021069a08f4010809b18ca008404d811b021e045408d80df187d045633c8053187e31ec0848c4a821f046c01081c101d236fc04d86ed2796045408b8c3f18da321c2c5810e8383008404d8c650236008404d862f038230fc1a28c7b0896043c33c8a7b00a6060462541c18bea00820c2d1510989043e218866302ca321a00ec01d021d04563ae91f3038d043e1f9818712cd03061aa8247222e492c08a810f0eb6070414d80c10a05055e0ab8185040f03541c3411b8042046c0f5c3510ee504862cd9022823708c4600811b085a0084090844d040e1974b0d962501d211c4494859b02ba47cc88090490eae0c340f591d9050d093e0b28bdc824300841948bca82372fac08d823d00a6) (ReplayFast.packedGroup 6 0x4d34755803300120084046800d172d00ce00480211715003600480211702002401081e508a62e1c5da8b9d059e10cc0db8db702cd0026004803301a2003442e80fd0811002642e9153001200cc029800d0146312c0778623008e19e431784a707ee2c8c42e81d5011231d42c3868512ee231447a9501179611040c99505242e4fd420f880d07261b9412b82fd185e03241de4089801200cc0518b23001a312c0778623008e19e431784a701be1a14044897b179622a422081930cea08dc05e87bd02790226029800d001200cc0518c4b01de188c02386790c5e129c59180890d0a1d744bb88c505dd03762cc80be80a7028c01980d118c900ce004805300660344006810701de03742c685910c6e35ea029c0dd00a600cc068885d0a7219848a9817081bb00cc06880090219014e01980d1001a002442e8053021a03bc08180d10066003442e81c70cc6037400480d100660f4c0864103888219d40c98237017a29cc06e4053806603440068106806721748a980330206002402980ef0c6e587a0b8c00d07a60752081c03301bf15f442e80bf8f02485c9fa94d5101a068a019c00d03aa00cc004805301de18bc18583d280a700cc0298587017e003468940bf8066014c2c6800d10ba34343c0921727ea1cbc40680de80a7003442e80dd00a600cc0068d130cc20f4a029c033001a014c1f781d5017e07e468d40bf8066003402983ef03aa1d74338946914e5014e006885d00a607549eb8783102620340df405380660f4c01993e711ae041410a80d1001a19046838c9b049a240c3b694d919f500ce05f800d00122174077862f0c46011c081803302e207549eb92ef0ffa120c0294171801202fc0778623008e18bc019810310ba114c180413f88c25364837860b0eee1cc4a4c8ab4820706bc0db8fa700a5022633c808881a31e2c068410192ea440418940d181a2003442e8c4b01fb03f43c8801e81a34ad4006885d01ba034405f885d017103768a981d481a3003464d40bf801a00245a040a3801a2174a77801e813f0f2406e4087810a502202bd665287d00ce0048b64801b21748a98009006619fc043805706fa011c42e93fd0ffa1dfc00681cf013e217c31f8d40813f00cc04382350cfe00340e7800900ae0df4023867910ba4ff43fe877f043605c41ba809f038e19d46959273036a113c2da904b25a1015e42e91530066021c11a8033010e102410a867f001200340e78171021a21749f3845311a2235c46285c7038e43d410f835f08660b3c6e08415269a0d8c0ef400d810e00cc1ba800d00ae21749fe84670efe028c0e380090d6a19e408680bf10be01c62c8862f0cc601c2051c21b0886551439b80a306e502fe0438033038e13ac42e80570efe35046b28449079211ac49588c52b3a18bc6c4405790ba454c019808708120024006810d00ae217c2c88cdb14e602f405f844301a258e41e940d18ce62df205fc033010e1024004800d0d6a015c42f8cdb021a164433c93e7220225d448f81c680af00cc04384090012003435a8d65015e154a006c85d22a600cc02b885f10ba00343bf8d2b06c60024043821f01fa1db4219835f19b6113c16791171b8202fa02bc85d22a6021c42e800d0efe00cc6a080fd0eda4ff43fe8057043d02fe6de817e80af359467a83c9076652ec3df400d810e00cc10f843306ea217402b838903be0d8c8a9840903be1144004810d043e164442f867b042a21741af8cdb27ce0414a0482cf049a235c03f84150eda1e6c3cb8da110a637bc6f8800d27d202fc94c40578066021c204885d0712077c8a980870066087c004810d10ba015c02393eb0eda093467a40578066021c0578d6480674ad442e9153030a217406880fd0eda4ff43fe877f093a086c75580870012011c33c8033027e1644080818f02062fd45ee8363089e06d41e592d100ae24346098965292645fa080cb9d17162dd40808b86806700245898b0100662d1a0c2c3d901a34ad442e91531d56034491a823103ca0024023818507f6091c61f8c59170230bc16781b5079610cc6d88db3249222e42e6964f18f618ac636424781a20614755923504620024023867910ba22f4ab7876d0ffa091c1268ccf0eb22e2a126d3e7020a114c357424799421d645c3423185e6034695a885d22a6034209fcc1b177200cc6a040d1801204fc7558047030a091c2c8838903ca03445ba8bcb17ea06cc1e583fb1e810346068810317160b645c3413f90ba454c0c2824d0b22002475580470cf20e2409f8bcb01130224617413f8b2218bcb0d956f0ffa08c45ee8453027d08c61188ced05b232da126c85d22a6091e0048eab008e06140438cbf190e306c16c8cf4804b43d45b080251601061642e9153030a48d4004885d047901ae03581e2847b3aac5b38b23166e2c0422981b3280a234c9a689092ade2d1c3fe92d0830b21748a98184846319e49904185801209cc42e8eab16ce2c8c5898b372e062c049a6862f168e4dcc5b24167842a101a081c679076904062278363086a084c9b580c5059e230c464924911fa23dc32588471092481c18d82e701fe0404081824d0502091412c81af02cd02e69f3810508a6235448092d5240d021eab59483030a021c42e934d242e4cdc3fe80d3040a002499b8047010e217490b839d101a4fd49a68781030a2e0462680b90c06))))) (q (q (q (ReplayFast.packedGroup 6 0x10b44e98165125e190432188a9111a1b4c28b853701b62e72032c08b010e00240018005170e19145d6842d00ca011c04b80b7ab262e2a04bc00913a624c44ab861f14562ea2032c08b010e09945d88009000600145c38645175a19d42c8842d043217c433c94870b6e06448c889751716103c208844912422e7428980970cb60dbc1b685c8804b022c043800300122dac58083cf08e624c44ab802500121a2c31584a8804b000c0458b6b0012021c58083cf08e624c44ab8b65290e28ac4da8046800b022ca4180b7011600240648025016e1ad433c808b010e000c0328bb90b2210b40cc8165000a04ba064c065007902de04594830116009404380030d6a19e487a842d001200f4a968bb9175a04bc08d800588922e2c0028b9c804b022c04380248117022c43280c90006002405b802101a62e0459183cf08e618ac49882a518d9034e0048021085a19ec06e8b012956050205bc08b0192000c216800921ea0fbc35a80d10cf202dcafc8b2318ea161c8c840b78cf2002401e8865085a094405b94ab05d902de3178b008117003400180c9011602dc004802101a604da06eca330589034e33d8003085a086400493cb008e28cc1288b01173a52aca2d8b8a816f0024010811081171514023867921ea000c216808b190e0d14afc8b2302ca04bc61f945b01bd022e33c8003085a0dd4004844d04a2022ca5580b7025e53442e2945b1a6102de08f8d408117113433c800916d6022c2f0945b016d0326069933701a6000c216933500120344238893112ae032433d82968193002406884711262255c064868681a7034c001842d10ca011ca82844701ba002433c952d2319034e02380030012034c0108101026f2e0459183cf12e6321a080c009004219e42168a33089a09948c640d3808e43d4a968679000610b41ba800901a6516c06f80fd025e321c1288d4081fb022c59140d3aa5a19e400480d1016e321c5b594ab19e902de0978b6102362cda001c0b70c2a0024001802d015602dc40a8009000600b4053837501a603c633a80e70432033407193432daa47d4b0c40d3816e0024001802d0cea0a2a05bc0031d6a0024001802d01ce034c04ec59b016e02ac04e40d3801a000c00480a72c72034c01683750d0e25d4880867501ce086405580cd01c64d0ca4a91f505ae04da019c5692339000e07880030cea00cc0088261010e119c10c8375001a185428b927300c6170c18e8b531aca19d43b680090b221a2c4e5897b0e8622a407e94f505f645c425682370486106c7b340f1801a00cca418d65006604040068047010e2d4c2c8800d02e21b4c28b800917461a2c4bd8979115222341eb80db1a560f2c0da964f0c563532032c6d32b2608642df81ab0a2e19cc23380f10faa06742ad897d00ca094c3af875711da01e4105831d04d904060068033010e011c5a98219290605c433a851724e616d400686791aca05c4b1c80090d0e25e41eb897b111a22a44bb895d1ab62e8c0be85d10932036c1ed8d2a81b719d42c8800929ae1db43d687430ab603b406d40878012221401040338202185400680d30202021c317817f24ea517ca2d87fd174200cc631417f801a059c05f8d6482cf002401e95f7173e2dec57d81d71711021e00680d302ce05c487a808724ea516c3fe820518c9021e3c980d306be2d4c2c88fcb0b2a31945d18cdb010e35320b8c0090b3d059e3178101821a19d410c800d0012145c0809337102a4cd42a2835f00563f5c41b8841107a48e48168fd31f8a3f3479f8fc90fa60e9c37791d52d390406086800d2c72002402380d316a61a1c4ba910102ce05c4a2f945b0202321a0b8c00d034a02fe2cc8865017d059e00694f92c72041e0048106827b00845d1410d801a58e400180d3021a000c0238009290e1a245a685871a9d0436006800312ea44045a9810d2a7604da086c00d2c720434a2d8137ac2e3192086c009034a041e632827919b5036e05e80db0de204f2081c16b035103f605e80ed01b6143409e40ef960625cc5e440e3a68604dc93940038012000c2a2802081bf113416640d1889a072a064c65f001233b447594ab094d02e6afb96391d5a0bd2051c00917462c0409a8b8081332e8c5808b8721e22e2a040c3770059003697e800c80cf0024010808d172d00ce3ac8d40801b00340f680350066019c00f81d5001202048a283b71d5600246258a311a39019e0338009001a0204019914501323aac60b40998b8e230c88088691d56246c9a687bb1901019e004800d20320204019914517ba246c33c80091796114c51881b3280a18f4b0d88d30b3606ac44580e30bee12ec90640338132002400680810066019c00f956b20322f741e188690efe55bc3458bf50ffa25d41b183cb089e06d444940898a2e16fc2ca84cb0dd500ce00681ed006a55ac019805383aa2d04625800927ce44044ba8a011a4500ce95a800d1d56011c434845b001200cc02985910d1625d48808907011230fc9a6885718b21ff42524089a7ce2a8c176405390d200340f6823c806755ac65f8cf5190e02e45b5400da56a0032014c00917960cbc9f38a732c4a586c88080bd0dda25d417b400d801a12740048021001a007cab58bb9170e2e2c5ba802912362c02014c213059e10cc0048029071e4dac07f86470cf2230c1228bb5249207745ce400d90d2) (q (ReplayFast.packedGroup 6 0xc5b44025806a4bcc001802519e500f622594752985009601292f3006900960018025085a2da4642867d295602bc1c48d3e806b000c01a863519e500d6012842d0c6a000c5b48c850cfa000c04a885d295500ce0018d62804b48d4012402d80060eb2012c003004900a60018095169d009631a8d628043000c0588b68803f0724391400986be3c12002c42d13a5000e0048003011a0d4c002400d90ca205c09f40038006003400f940b00090036004800501aa0034a2f8004801b001400181d5004202fc006402180062d02006cc4b001206246894005801a035c0028009011a119488f915324ea1e441fb8821298a04948b2400d8006348c00280090102000c012800d000a00a40109593001206540334029804a003400286b50cf200a4001949d28b62ef458b83a1188100a60018025001a00245a0813517d5009600280090102086400680050006009401086750052564c6254029800600340108005089a019c99a927524e6011c3fe85b50bd900960028003004a43d4625824b09a9009635a90f50cf2001400180091a2650ac4ba910128b6510c67d4021801200f40108b8315f219145c8400d8006003468340058006002400f8025014e00d46258009000a000c0ea8025014e00d401481630cf600b4225800d0066485423889292202090407f8beb0cea039c2cd851d2bc20332019c00902c6000c5f58009005a029c33a9495043203a42cd851701c6465c0ed40298012029c5cb40258006007c01280bb00a50096001801f000a00940ea80090376008435a80330cf2112c04381930e8e548c3dc87f3083e0c7412a882110b5009600181d5000a007c00480250d6a010c024813527ce06248808975290e019487a83c3005101960048135181a067c6be4049800607540028025009243d4139867b08960024142832e8093010c35a800303aa00145b585e108960f4433d80090d1225d48809443047e23645a34043800a000c0ea8009168204d40c48beb21ea344a019c01f1895009633d8009011a00845c1820d15f10016001800d0012001405380351a0d0016001800d000a02ec68340058006007c0068067004a0014632402581722e8a002c00303aa0024ac2800d16a5000e0018009004a02fc01e400380120094002803d06ee000c01280090cc600cc11680051d6a0342019c0051d6a000c012800d02ee10d43318009023a3192001c0330012009401e800506ee000c012806500860014004803d0092057460b4049ac3600245e581a115a9010e0048a33179500ce75a8005804a00141e78071249606bc0198663008500ce0388249001a00940388005079e00cc35a835f05b63f12019c009004a00f40388467000600340f68517222e492c10d80050be219e40458671029e1b4c2df8d37092e535c3fa8569006655f402483272bb6030a045c42d2c36022a038c005004a002404c8025012e0014001807105a5025e00280250012025c04cc6630751025e0128005079e000c006800900e21ad4a35835f10823f12038c3cf001228cc0774005800a0924002821b0006003401281ed001200f41ba851700ca40640bb80470d6a40fc1af8d6880cb000c0068c00800b0094004800500ca40641694065800600340048025000a0bd45e08bff161619ec2c8868912ea4404551945b17d90096012948300ca09240124065804a3ad404d8663001a0194038800916022ee45c580990b22025c08a409b80ca000c5ba407180ca00345d14065804a520c012806500e20024010949d085a003404d86b50cf208e400183750116027422b844b14f618bc087409d80060024006809b00421ad433c842d293a01c4045862f001202742c88b3702122d9204ec42d02ca0ec4676408b98360f0c127407180060d72032c003001a0024010809b0d6a19e46008d6500e22d4a012c00900ca03540124065804a000c006800906a6008404540258006002403280a7005a060c1bb8025085a2dd4068847114f624ac0c088c517620cfc05e809c812f19e435a4065804a000c00680090116008435a842d00060dd4004867900ca516c07e80df010e094409a8bf480cb19e400180d100ca021a045c0a316e9021e5e58b230576321a032c679085a000c00480652956123a032c6790012000c1428b12804b002401280d5004a02fca2f800d02ce18bc0864025804a0034004815b001a002435a813c804b0034004815b0be2000c0068009000a49d440b82f516a631946b28d2b052207da002c003001a0bd45a981071ac9000e0048005005a02ac0048005005a039c04e80051d6a00940328009000a00b433a80e7014e000c10c837506ee0334071934301a252548fa89f501e20b5c4948815051101960018025079e001421680090cf228cc2538e8901a20cec06f40258012001401680e7013a01940048005005a029c1ba8025176a205407840658012001401680a700060dd475a802501e22e0440b81cc804b0024002802d0cea039c053821906ea038c2fe40058116520c0018025000a0f3c032800912e611cc498895729da14d2032c065008e0024239893112ae53b430f89731af50196004897308ea59542844005804a00140458087000608640048b87177219145d6806505f200940458087000a000c5dc8009170e19145d68679016e00940458087000a000c5dc806500122e1c3228bad0b22) (ReplayFast.packedGroup 6 0x36a491b870d0e7e06f404e8394833f3d140f78f0a8333189c259419783561674697418da1061e6484241838cda49ca076ceb5012d038e37c927a81bb348c0bb819e80c719ac2de40018dfa000202ed08f212e136c7264011879a0f3c0874009a906002424e810103aa188c10d809508ce00cc40a8011266a18543b6861f1082063406e85170cea018c91c927304a656e42e180ed00b9037607a80dd0896026a06ec053012a217418b892911fa026c20280c58106014c07e8081085a05f40ff40098222060c08a80c500120d2c0ea80530c46034c0bb8517043640fc6b440c58c464db412481d5018a02f402980d30066152c0d040c58c464db408082490012060c0ea80c5012a04543ae80d300663b14040854b03750316311936d0492060c0ea821b10ba031407180df032e043c06d93cb08960f3454580dc818b060c08a843510ba0924311821b2796034c07e8033013605dc0e8400982020024062808c801302340c18115020206643c981d50c46086c9e581a701a6014c07e8177283e002446188c911fa22a440c80832782169c07f812d0eda026c903844f0212207c1f1840483af05e406e4009820204c412480088333188c0698437020207540eb80951a4621740bb8223118a24ac526819883af0754029843702ee088c462892b2ad64db4084809f0065060e08081d70c4607649b6852101ea0424088808b086a291c06388c9118a22a44958183006617ac07f93f083b3075402941d783aa014c0eb956b0065075e311852101ea0404124936d023e044406381a083ab0124080ceb50069030e0cb80c32b3a04020e8c667225e274a014c11d005107367ee8fdf09c63f620e5c5e70e4106960d287b51ca6148a0e4cf4b1c6607bc78841c79e9207bc78741bf9c16383c2718e10837710c4235892b118a557c07e41ab8b3a06c463841a99c6240142728fee834b1ed40d284e509ae399a0d2ce5b09be42aa0d1c6530d290686218874e833f348c0be8c10833b10f41824199811621d46b2401983b256dc00c41958c4e35ca0c8c6350105063eb07826a83134cac298418590ea3f8a0c1c44925d105c60d8809f129a24a432395f082cf0d0404d834106ae060c0b8834b06b221bc05889e302ce2284673418386960d04647417f8cda4bc20b8c359068233d20b3cb3717ba03146474165943638540fa8efa82c7246463a415b97aa27546054157836606d462b414f9b5607bc6da41479b4636440f78dac828321a4016413f9fc238cc0fa8f10824310c410980c506f2014a070c095006902761378232803b07ac311834d027e02641a680a50c460ffc090843f0c6e099ca19939d1daa271c04e851f04c603843b0801d028e0d9204ec5a5013a00760af8681003a081a09fc737014a03942218157045d04860528120827b0dac1fb937c8277283408a41378dea04dc40286a30d3626543b841378dea26c4491899713161a643b84001874a1f4c82d88090002266a001c003187504d60018c0e805f000c01740f5800603d2099c003065502560018094825f000c46f41258006523a08fc00319950476001914c8237000c573411580063602088c0031831043e0018cf8821b000c6944109800634fa083c003175d04060018ce881fb000c6c340f18006362a077c003188d038e0018d1081bf000c5ca40dd8006345a06dc0031a05035e0018b9a81ab000c5b940d380062eda066c00317f903260018be88187000c5ed40c180062d6205fc3cd03621134082823a814f1ff405340bb8006358c05d861b1abd02ee05d8eb518c902ee05f80c11a5611442f882910186359433e80bb17465014469888b019212ec3c08216817f000c0608d2b08a2358c0618d650b62355c05d886b17465014468895d03a202fa060c003018635944058d62817f03046a68d5b017e16dc24d86650a9e3002061c0031ac618d400180c310ce358a061c003174603046a68d630b4607444f193091ab6355c60080c30b02126c43e8fec8193000c6b185f70b6e189c6ad40c382f23c346d280548183000c3188d6280ab05e433385b70cfa085402a8403044902fe0018d630cde03ea05dc0030be2358c2d8883510d618cc3c09217252e03048f340b98966411c0228dfe816f10c493f955e814f119442b40a380de134a04ec34f087e0fccadd838d02761c9c1b582008137000c679408b8006363a028c0031c523f7c6e284e926e2139c7ee8fd900a2026c4e38565206e3b442ff855f205e1534b5185df22ee467c045964110fa3e6c7f28e93005e3c1c50d8211070a04cc57c40519c523f7c2738fd909d23f746e282c70dce014409c409b9c523f7c27493710ace3f7204cc033000618d475a8d211b16306464280991a7e4dcca97409980061134690842d071211c4ae0892a812f000c642408d800632f2045c549208d021e01283028107000c6bc4081800656fa038c3f706d64b1a012c02526560192012c635000634840388751004901c6001802500662da4aef8067800610b433e945b1a7e460c12887fd10ba1232012c635004a014c032c0030a09014e0018d208093000c04140438cfa52aa012c635000633cc31a80030086009402484131b02520c00191111a7e0f2492581af089610b404a8d8f10ba16242368929125e241c44689350ffa519c3b687cb110a32f2024c003246a358a021c635006b))) (q (ReplayFast.packedGroup 6 0x1e7472f40a7814e022a0c6c83d02f7203c40a93eb066e107c20b831d2c7e52620b1c08b0c4e36241e681b114fd008e011808a827b189c347903a826b127430d819d03c9045e04280828127199404941078e8203d2079c6a9026a3a740b18c8681bf41f40c6907d0f3a1e8c84340a7814e3f32057c43105b9017602e8082812b1604041401b8036360c7e78fcd0f463f2a040c083020e270c2874077809200d41f08fa70be23ad4837807723f602047828fc503ea389c150962e81030a74b17402d810609dc7fb402380461e4c42e8095006a00b41f4810907fe073c1fa8eb50176025c02980af02e203c499d809a80e31b7c8d940238f26217404a803501be007406f80810f262174046946d01360e249fa80f30d5204540d6811700e2064c1018022822f175c08840f3812a00d408481ab014a03cc09e888f04aa045c18e413d8b36145c9fa93eb0aee15cc08c863709a5045e40687f32cb20acc42240f3814a166c28b8117066a48342b982550232044c18e8417030e04f206fc0810f26217404a80351d6a025c01680bb039e037c07881b302f60d0c25080f282f71e4c42e8095006a00b40e780bb1d6a025c06f80f12cd64404494809b02f6023423e8389079a04220bdc02d0f26217404a80351d6a025c0e780bb01be03c40d9834d071203ce08481e5079a3dba06fc02d0f26217404a80350176465408483cd01be0d347e240df81021e4c42e880f102a0cdc9f5817b035a4fd418e826f099102063c9885d012a00d4017802d01763f149a68080805b21743c9802c81af05dc0bc8c96819b4ef483580f280bb01749aa8e4909be4232060c0d70792037a05fc511034a020a055c49b010500f63c9803c814f3f2c3ce8fd08107029c04180c1017e02ac60281850c4e2722060c0c11a1a02fc0558c05010656740ca40c1810621d495b80cd18da02fc0418191015630145d48b5d1ae655740bc86ad044a1004aab8cad017a35b49c989150ffa1c2495d8d77103a0302066c6270105030647693f2817f030468680831186440406680bf030a31b2066c1bf010621d41a340c19186440404181bf018235dc05fd443017d03060c88ba9037e0dd40c880ab180a31b4af2948d1a5a41ac16d83cb03a102fe7bc8d2c815702fc05380ab228a030406681d790d20252066d56b014d02fe05387410157020c0558875014d02ae98480aa814f029c6a640ab8cde086405380b127c22d2434a885910ae021c3c885690ac21ff407a8cd1222e196c62d85b50c0204144418046814f033405f80830156029c3c981dd19c235b42d181d7259232b4354874b1dda02f48fc8f630035075e05380831d6a31b40ee80d1019a448423889292202075c3148ba9280a184c6bb41d78156077467080a71d6a034406680bf1ada30142eb8cad069a09fc05e80830b46063c7e5852d1f8d033605f8083014e3ad40ee885d01a23de431a93090c4e033205fc083014e3ad40ee81d9180a448405f885d01a23de431a86270c3634b40f58ba8817f076489080bf089611c449588c5180a020c0ef8d732aba075a0efc0a71d6a020c0ec9121017e112c2388c6d12524404314815d175250146bb41d9810628bc05340cd819a03d2053c0831ef234b405f844b0c4e186c31a8d73008e2ea41e680a7016e14c460240bf83ba3382055c0ab03ba020c7bc8d2d199202fc602843103b2064407a83cd0c4e186c023825f16ae54346b341d9817e301421880831ef234b405581d90c4e186c31a8d71008e097c5d341d98b52020a05fc1dd19c2020c31a80ab03b202fc2d48ba683b3020c31a8f791a5a219c055853103b203d2055c0830c4e020c05581df0c3635d20efc0ab01063de469681df259218d42988cab174e31ac21783cd0299077e0558d7101063de46968c050862097c0ef40ab83ba020c7bc8cc91a5a219c31a8a77180a448499b81eb015603d20f5c1dd079a02dc2358cdd1ade24a40a688fd120e253c63441df8c6a2e9a0eec48b0105075e31a8ba8837f186c041418193c603d209ac25b13d62c7a083c1bf020e3ca42748f2a820f139c2728f3281ab286c13d81648193032406a80df0302041a064c13503ae03220edc04900a506260988086817f186c0238f791a5a219c05f93fd03121ff431f8d0c817f186c0238627014f3de4696844910ce2d746368d73017e4aec0538ce083b331b405f8b5c819b301469683cd016e35ca04fd53b007901ee03d80db0862032203dc42d086a033201ec08b007a034c03d83f90092014c08481310066021c088809f037724ac462959d0c5e03f203ec1b701e101ee01a803d01a6022c9768731098a0294317807d00f61c4cb36407d8c6e020c819807c80cf017c88580e2807b06ec01e81090066025c0ec806500a6019c045886527fa1ff431f41d9807a03b20ddc08b10da47940454067801203c201ec08b037647940dd808b007a02ec08483cd03b2517c0ed808d085e053403341db87ea1cc41ad94c9286613dc34e885283b300f405d80530212022c99b80af01e1019e99b80f0807b022c0848033006a01941e6803300a610b499b80f1007a019c04d41d183da08840bb8462837721940454117814a0b2438282c104de1f6cad981bb0aee044c08c8117024d06ee3c3831d0416203cb338a528357454428b859b27ea23a42ba41a1888208641b382bf103e) (q (ReplayFast.packedGroup 6 0x445ca33801f01fe573a03bd45b001a000475a80991f4e06bc001c003022210c404b86c701e10036a2d8089078e0004069812100ca0034017802301e201dc7eb41218112034c01980af879e014a044c0892b5a00cc0578053022204340bb8097000215ec0784089815e04440c5911700663ad4925821b006a008c239892d07ae24ac04580ff066206bc04d80d3022a112c0908a8b030e023404480fc831700cc01180af00f6000c2378929220200040c68096815f0444032818b0046000475a803301a6025c05780f0831b026c0698e0301e1062e1f0800c830f045c0fe4181a13a423c053909682f71f5c422417586b20f920b8c0970362042208cc0d300a603f40848111079610d4b80811882db3fe47f680a72009058e35f889e820f041c069415d8b5619b431380da821b034c433818081b74d0c82491b302c10046008810d0796036a0acc37f1e6d043e0779443021d0096012804682ab398404f8e6882a342ec86580c11ce5051680281411fd904ae076812a804f0b2416589c7004d04ae7158e31014e38b2068d25d01a1044e70a85f31c5903b60768fef01823fea076c0cf02823faa068c9c707810296311855c812739b42978e00807b02ac63d402f8686034408a809108d200f40a8802f069a02940498154814b024404d844b02b2034408a803d02a200bc04b8f3d0fde0444494812b22020292048c357017500f6076835701a20544017834d02b2044c229803d011604bc05d809108ee0bc449480bd220204540ae9315014b03d4b358118812300bc0a880d106ae056401e80bb01160f1c08a8109079a034c052815d262a446c0c980910c6e05140a9816d0d7208420aec9cd022105661a6808c81a30d5c75a809701a2044e1a1809a81a30d34046802f02b23a9c08880d10cce02ec0a887ef1256231421b822702e624a4880844b022603c4a209443035e0424017815907be13c2089c0bb02a20d34046802f02b23a9c088859b0a2e034433387ef12562314b2480bd11ea24a447e844b059e10dc2e5862102ea044a0acc02f01a605640dc80bb01a60d3404680d102a20444aaf88c512560d0c3f7809a82b30d3404680d102ce45140888eb50cce05e404b965b118644047018119800203c2089c3f3014a056407f811902260c7c18c81870eda09f4108857309f60b1a068c0fd02c63ad41ab834302a200bc1a6929b0176025c068960d08e205742cd892901e24404b3594412886516406981af021203fc1f9833c82c70d6c045835702a200bc1a680fd2536023405d8111139a04520aac0bb01360234aa3811082a30d6c011409388be455488381d3028a16ea041c0ab0106024c4a540f381f203ca0a5c0c3014e42e206fc6cf01bd0526a2d809a810713b4041414189ce020a09dc583010504162c7808281d7139404140e389c6020a067c4e10105031626f80828187137404140c189b6020a053c4d90105027e26b8082813b12f4041408789d2020a00cc45f00310216ab5814080db411c0c7405f80be038a030c0bb16a500e6306853a806319bc8fc80411331002663f8001182a34e40b18d5c8003186c30a8009006200e401a80011d564cd499b80030046018403d8471125623140618623004601ec238892f1152022c0698097020a21ec30f808280c34cdc0118031266a000c01c80350002021c030861f018a034a030c001007200d40439337011600c4030861f010616cc029858f1f9603d404283cf1c5e0ae47ee4061902a00ac2f8839f100e26dc4a38da9266e022c01c8035266a3aac30f90f501060d7c2c78fcb0ad215947678fc900c21bec26340118022030201cd3351d6a00040178eab0072025c019809b00a6007406983cf02e23f141f4810880a31e4c04f40399d5600cc0468623013600040f48eb500060b3c75a8001005e205404b80d300a608540b883cf04520424494892b08c236a41f488fd0eda37b420588ac80030fd400040319d5600ca000c8150072214c42d8417000200c201cc6d70003187c99a8000804f40cc05f400182f6000430d80650b3620f401386150002186c0ea862302f6219442e808302e63aac2d9887d00720144354812f20ea420c2738e4702a2052c03640519d56186c0b9817b10ba21940ea8039088200042d9802701ca0e2ca7282670d9100e604b8033089a044409d8431295d009e30a80010c3605ec43280830072009c2d9834d0e660554097805080db205430a880f0316066c4cc8653106e01b43c68787063a0274374406d90b64cfc210829480a33fc471984e7202100e643e80278b360192000c61b0c4605ec432808b101e20540c6861500a2213c3c68787063a06f4013826f00da029c36f887d00024544196920c800317c4015803901d600043d1814880033e947dd8001203500e67ee80391fc1029e13780830be2029c01581cd019e03ac27181499f723e8c000901281d73e8480580011f6d033e7ce8fb300023fca053c2a722a202fa036c81520de22c40d082a70c0e072c05f4027902a0634028878d0f0e06f4407831d02f6213c30a8623013a029c374804f10fa03aca1e957500da22c4013926a814f213c76c943d11620684067919a80a320540c686150c3605ec432880f1d56216c20f88372cb240cc04580830be209bc91e825d014e0d7c0a4829d035200ac028819112e2402a0c8c4e909c6) (ReplayFast.packedGroup 6 0x55d203dc07500c210fc0288011006a002438d830680eb01840088035001203a4896842121fa00740f68061087e00640088035001203a4896842504ce53e401980752c760fd400080a9058659cc8a8812280eb018400880350caa0012030c07500220214030407580ea0004046801d03da01440118019012e07140c64075a8b600740f680510046006404693350266022c0c7867d01e10076069807b002200d403a8011006a007400880510d5204bc01a80091f9d01ee03d80d301b2001203dc09b01a6004401a80090ee601f403d80d98022489c01a409b8c46034a045c019012d01f60458019012e01f4084408b80a2008c00c8011006a000c05d407b80a2008c00c8011006a025c05d810901e219f40db92e1031e0232019c83d00a2008c01940499022572a019c011006a00247eb402987ea0362012c9c300161dd200cc0110201004e04f8e1a802301440428011026200a2008c04900a611a4098807b00320424000813100220434012811108620f2401181bb2b3500460088239021d00460eb803303b6004407781310002011ca85863e802304c402481d70022008c239892d07ae03e40c3808b03b624ac009807b003203bc08a80fd013504560f6862b023103f61b1807b0032047c216949506be18ac04682cf14aa03f207cc131035e075c925807a811704c40008047011606d4077c0f9012d022e08a808b0032025a045c04903ae00440ed809b012e008c04584730b1204c40008047125a0f5c0c3892f111a24a41688109023618fc3fe87ff1002519c3b687ad0f5e1d240b1401183da00441e7801901dd043e0eb813100f5004e09881d700f6492c000801903da41ac9de8013222d03e600c810881c302c41ac81d680f701ec01a80490312034c00080470066025c0118a3300a501ee01a804900f6001408880e10002011c011811d024a11c44949101021e025c011839b0211032e2db85e8813302540738b6a810300d43138081168e00d431a809902ce08840d38059006a21d4959843b01f23bfc35480cb1d09026604c8081168d059e0408175168d02061cf82210f16059c0ce8b230b9600d422d89150bd65794aa2863515ea069c000906b0ad218c44de8199010106760ce803482cf00d40b3819d8c4e2d920b3c4510f1600045b3845b006a2d843348b412d0203d490f83fd263e21dc21d8b6b165a08ac0b3418f889a071411f4179aa0649aa065cb611626032c5964161822e389a094c8431c51048e0f281331e8a01967a480a71e850066a46953b00ca001410780e1222e04a409182af102e0b5c1f4849710a200642b48571095e18ac00f40afa87e2942032c2491d6a52340329111021a00cc0578eb500ca014c0288023291a4444086803308e624b41eb892911fa535c3b6881707d203f404d817d03f606bcaee4099813200d2021c9c7008502de71380b71f8d031e36780c682bb3fc480880a71ff905360048160824304840a690cf013e435a0a6c0e3014e431a090d0bd215a030c85b40e7820a04ec6c14091812241ca063c417254d02de0608fc881233914060907a805f039c0ae8009805e189c1ab80bb031e031c75a8c81005e00240a68091031e031c68e4091824202440be83cf089a0c5c49683d703f606c40c780c70fc600ba048c18f018e3612004c343018e063c6778eb5031e031c1ad812106ae00bc0488f79001102460488eb5031e031c443819d02420d340178d85197202dc2eb83cd1ef205e4698419d818e063c60b419b9c56038c71841959c22030c70641939e1a3c3c0438e088323064c0c880eb01c6393a0c9d08f1c9a050484e41919c92021c848418f8c3600ba0c5d005038e03143038ffa82ef03ac7f7416d9f1603ac7c0415381563fb2063c35b018d05164218292818f00bc43391d701220d340bb86a902a617c475a812103da00bc7bc81e5028a05b40d980c71e95054e017814d8cde482c0a980fa818f59ac46888c52c1a031c0a6955f079a34d20bcc02f10ce475a0bbc12102da04c4017834d06ae01840f4814d079a0f3c7bc8cfa82db05b40bb92eb005d05de75a8bca82db0244090834d06ae534c75a802f0c4e31ec12f8f7918b1056e0608f84828b189c0174121805e18d408640d781ae427a07fce331fe203047fe40d79ca203ac84940c9819e38ba063c15b17ae1d2c60640b9828a38ba059cc1302ee024e68d817917d501b629281ed09621b9cb07904714f203fc049811700b201b405c80c701660d6c3cf80dc817307b408b8059012a4d1406e4093812614940f680c90172025443880dc818f035c5eb406d869a01b205cca7901fe38ba049c0ff09621b8c53c86e70a4a07b40498059022e04ec73880b91f42031c1c28bea81271494b078a7909621a9c07f809302da048406e416d812a05b4ad58e7482db07bc06781490f423e44b3a90cc8293431cb3a8f8c812703fc53c90472c1e001c29281ed0126045c02c812101ba0254802412186b615ba07fc1ed0192168c25886e303da03fc53c90470dce14940d380591bfa48440638bea81ff07b406481170b460162049c0931ced026643a871681130f84b6f4077a08e29e40b040439d82183c4f3401f82da007c7f7809f1ff5007e07180c31fd500367ed8fd9014e3f7a002c0330712044421888170002003403b803500ca011c0a48053000a010c494809711fa)))) (q (q (ReplayFast.packedGroup 6 0x69c0c040399e123c2c0608e0880430264242834100f6008406c8001000a02640408067090a00e41dc82a9108a02cc070c0a9233d02ce002812a807302a4010808b000201ec06c80b30bd6116409c8563238200e4ae58d368167036403d8001000a0264010808100ce284c0f284b302c620bc09540938132000403d812f0e2e0792040c485006a0a9c05940218132121401a807b000a043c01082b10696575407c80f3010205cc21c8a1d083e0fb2040c0350132036403d8005020e043c01084850696575407c809301e5008604c8485006a020407080208103026403d8001020e035406c81a7006a011c38b8005021e5794040811703823852040c081162502be081843d0f1202ba079c099090a00d4002807b069603640bc8001008e01ecaf29323020e02a477d81b301e502ce0458eef011e284c0b180390271019e9c580668127024c1ba817d016505560ba801881af035c0aa418ba21e211206bc0d715ca07bc0fa80c51eed05b670f80c31c39035e0aa80d715ca07c470f80c31c3505560aa816d1e620314799406d81ea590403681928303043c05a41778096150c25b93a30d56016a05ac0f5002202d471741718cb6270401c884482db05540c780871e5d03f681b86bd0aba082407e91c100fa3d5a0afc19502bd04de3cd8136828305c40b68141010e3dfa009c0131c31059e05c808702ed052606280cf1f1504fe71880c31c5904e610d8f5d0bd5035e7268e4b0186393a063c0d70301024601a8009018e0242080c03500123f2c7e4809f1f8d03fe2f98e6481af035c04f80e32131039615b8398804f00d4004802681af4244061908c81a74abc3e640c7818e027c0758e42818f39040629070816b3c340fa8fdc814b00240914007800e38cc05280b480bf022c7b1804f0bce152429e81390cb61aac02f816b01a6172205acffd019e4042052c0a5000e03fa052d25100f6210c09f810c80f31b6405484b080c7022c32d818d06221aac258405f809e05ac4cc9650800f001c02f80631c65019e0458079034206bc0f6816680c70504808405f80c6025c02f406380be018c2b2855f1baa046c0d6872d0555018e045805f9c66001c0759006804b20f401140079baa001c001c0a90006145c03e80b5205a036a003c1491baa001c2af8ff1020237540d191770ace15944e3855d004a031c02f4007800e019c0a490bd09f63e0c03d80f503e6210c06b400780ce05246ea80e5034a018c43e8007031602920d2cdd5031a1572072d177029215b42b580e5138e157401285e51ec6017e82a8ef921c2418c8718f3900be44349e340e580ce0524267967501ca3d8c05280071e7207bc7c941498292019e0338e5c83471c1c2af85da818f157c2ee406780ce181c0638f6303920292063c0670bfe375409840679baa068c4e38e3f1baa45dc7b1855d1c76384c06385e50baa3d5c73e865b1c0a4f1c2b588db00ce39ea0a4cdd5010e3fc40d281a9138e06ac8bb8f630aba031c2f285d5035e3cd40f78148835f157c32d4149810e12ec6ea90611f4243740a48f57278e1c2c77b88db21b6442c7b241ab9baa068a0d4c1a5010e181c0d480a9200d06a67b181c8834b375405281a50bfe04c20d2cdd5014a068e05a80db80a604c402584b70d561a9c35285c8814b03d406d80a48343022c35e855f0152196c07a80db238106762838a7880c301bc0304195832a030c0718f26832b3cc404f8f2a82ab0654707415182a2055407580c52161066605580ca831f033c0618e0e830f2dc40c38bf0831b031c83640a79e1e3c2c0538f0883130fa483541839e8e060c7a24187836a06c45e34185815631420c1c09f1e85052e0a5818301c6027c8684183a15e030c85f417f9fba3f7c0718fd882bf057c799417581863e020b8ce1d1c32038c70f414ba1b2052c864416f89f2290c007803082cf05bc2b3917b2225057e79780a71e51049e0048f1d024e057a0b1d2b308aa43fa0accd830156362209ec77d02b1000e0bf8002826b04d400140318062000a099c13d0005042e085800280c7018c00141318306000a097c185000504960d180028247070c001411f8fe2000a058c0b100050476439800282370e8c0014119a612000a07dc0fb000504561e2800282233de4001410f93c6000a084d1d70005040e92c800282035a8c00140fda84a000a07cd143000503c695f800281df47e400140e9a432000a073d15f00050396309800281b718a400140d98c4e000a069c61d0005031e3358002817721c400140a98b2e000a04dc8670005026643a8002812f1a4c001408d8d22000a045c68f00050216337800280fb19b4001407b8c6a000a03ac06100de01d2030c00300c2457c03a8143255e5092017c02f000501d6001866d2686050c1e24061800616ac336800900c20f140a193b9016a036a030c06f09ea078405a4053a7e6000a00dc557003501462d08002806b168c00140338cb6176408140238d2a000a00ec593000500667bf8f85014e3e2a008c0e701322d82002c631000700040308005002200d452c8003003a01440118019012e02ec0298a3301e10016000801d03da00640f28133002200d40048f3e80070fd401994f900c2007402880230032004401a826700f603940028001017605c4001403387e2004401a800921f6014487e807529f201840198267018e) (q (ReplayFast.packedGroup 6 0x3e006807b01ea0084002800f028203546d680298116025c00080d90abe06bc099816b262205ea007c005001a000403792af24ba046a006c0050042003c0068183005220f44178839001e01ec07a8021000a000406c802d008201240178039008e0024048807f00760f040c38031034e0adcb2c8856806310c4018804d03e23c7a026d05d11760eac699403b800a00840008047055a024201cc0d9036631ec0658bca805f01240208029105e003c03d80f50042036401c803b005e178c0d34039800200e2024c0010092001406c8d85015635fa024c07b01ea001406c81b3036a0124017818518f500be0148005004201ec07a800d105e00bc02e815103e617cc048804f1cc900be014807b01ea06d40208839001a003c00280d9056e1cc4a5b8179002203947d0802f19f5012603d80f50366003c24a800501b231ec0558c74808300a4006883d003900ee01885f3211a07c47934031a12a07c4796402d801e00040168031007352dc023403180f6003c016801301ea06d424a8d2a805b01ec07a8013005a06cc632402d802600046af4029801a008400cc005003d005e00c809302aa3df2006c051000200d402380970afa003c03d80f50042001406c8039036600ec095800d01da00b40f880a72b4a05e40208015002e1e240348245006231ec05e80f702224fd4a7c802905fe065c0ab815d0f42020a01dc001006a011c03d80f5007206d4028800f01b220e4417804d005617cc7ed81f103e63c2c716803b055a56947fe83c10f1201a41228d41056e0af40cb92a911dd00e60078021000a3d0c7a280c100ca385415e8f3e801f00840028057001e04ac41780390ac2046a01cc05700a200e40108005001e04ac41c8169011600d403d80f50026000406c8049043200ec32d8133000e1f7402d87892226078c47d812d1dfe0d7c0b0405ba47a56242209489134211fc947404980ae00e40108005001e04ac41c882f02d2000403d80d92a06069c0f38089016d00ee00086d50d6e1d8439e81328073012403d8005004203d402b800f025620e40008035008e00e40fa8e351c5a38ac04e882f00561f4c1c189b3135622244d2910b00f603d40fa803b1ffe388c1518e24809300140108057001e04ac7ec8fdb018204a2007c035000a000403d8eef001e284c4ad821b0092158c0458097000203640b84049800201ec00280351dde284c10d800f12b6023c22f808b01b20ab4024856300b5015e010800500ae018c00f87310022001400f82bd1f95018e01080050201015e0028021017e20f4048873100f6001400080d9016a0444835801d2335013e3988010809705b470d404382923e1c0438f84805f04f4850402180860014000807b01b2008402f802f009602a407a8a7901a9012e0458a13096e12cc019c6ab0a7a016a017c0210116025c021800500020364017845f22aa441c019804b0a7a05c2025c56300c500ce00280d900f100be010800501b201e403d8005004200d4017804510a900be0108097000a0364819800100f60b1c165802f0066091483583b9031500ce04b93e901c22112017c3232db1008600280d900ae047c01780d9000a015c02584b70d56047c021800100f6013c00b80ad023a008400280d9009658f4887807b0002010c08f84b70d56013c7d88017010a150c0bb803301ae0432027c04b010a26642e4925a8097012c02780ee80af015c3988057017601ec00280d900ce0114027810f00d9019e02b80bb00cd015e04d805680d75a3c08a405780f6015c0028067008a013c0c04067800a036408784b280af002400280d900ee01f407d4043808601ec921800501b240cc000805680b3002416140578436079420e8427072636b46d18db901423712026c035008e36b40268dcc8087087410d800501b240cc000807b0086284c03581e32c7a14fa021c07b2486008400280d92d22010c0f081470219010e0058073022a12ca010c00101b200144e384f5206600844e182c68043001406c9033000213d44e3800b2c7a0b1a009c0050002036404c922d00ae004c4e380592cc2016404c922d00ae019c01080050086050202cc82f2add010e04c922d00ce579403d8001020e011c0e080050002004c4e38a0306b20264916805700ce008403d810701b21154368804307820eecb4881a706da2b9498881310021004e04c922d00ae019caf2802100f60004083800501b2016405f882f02a2011c040801303821b44312401380263dfc0ad8e1c8027004c06280eb1ef9020602e8ae5010202bc0fa8012810307cc040405994060d6404c922d00ae019caf2802100f60004083800501b240cc04f882f24a205140818ae5008e016405781c108aa267a057cefd018a381a04fc00501b240cc04c922d00ae019c010807b020e035c7ac80b1034e471c21c94e0810317cc0f88e0c80af280c002807b00ce008404c8001020e03641ac834b057a027c05780570166020492e80a3108a1acc47240b3800a03640ce8045023902be04280ae813f008404c801d000a01ec15880d902f2281cab7409381c6027c7c3405981ba041402c4081834e057c06380dd00b207c4082801880cf008404c807b0002001406c80670102116424280230902002403e8419011e29e498c82bd003d020650981e513263bba033c07b026a008404c800501b24c8c24280930012) (ReplayFast.packedGroup 5 0x29e4090802d14c5006e008800d10860014003802101b200fc00d807d0066003442080f08067001403d806a805b052c1c2815e803729e400f40118042001c0068843017e001406c8029208e05340088ff901924012003c02d004a0084006884110860014000807b01b2006c003855d0066036c9218146800f001c09280b902161e940088d830012048c08c81591b1a362460d8c871b96015200dc2b909ea01bc00d92af004650fc0a192968067130c07e4031a4864e2c0a7402f8aba364c06d402d804200344208843000a000406c802d201e405c07180871fee13d471c402d804200344208843000a403c80b80c3200500a603e802781f6008600688330042159408d4021806a0034421800500f6008400a812b2486017a00ac00d000a01ec06c83f5002900860068833005600d40008021004e0ae402389ed1e7d009e010800d106600ac01a8843000a000403d8047022604340cf80cf038d008601a800d10860014000807b01b2004c0958111011641ac0f284b70966086c0194013801a001400083e9011d003600680a9001a004c41e810e802b1e249354013801a0084002807b01b2004c05f8027028200540124027a7161af48e08130804b01ec0864013802601bc00680690229004e03d800d00420014000801300ea50fa009c00d00fa00848ce400f80de0184a1f80e6801b0084002800100f6036407a800d138e00b4007801301160234017801524ba01bc0518845255e1acc35387fb004e05fc0f880251e11009e935839100b100960f8802b074e0094071900f026e4022012cf0f24d600247e64015832207cc0cd8e2e802700b4007800d00f603d40098005000203640128031004e0054014403181ea00d402381b5036601bc068816f0ace091463d81970c0606645df4029804a00b4007800d00f603d406a8029004f37140f98d90804b00944158022804b00e4012802d001e0014000800d138e01ec07a802101b200c401380a5000a00b4010807b01ea003c0c881f3002238ba013c19103e60f040cb8041004e02540238e59036600f2018c005000200344e3802d078200e4012800f00f603d401080d90076065c0208049001200c2024c06f255e037c051404182ae34e40d88c7e8077028c359821b048a52dc7ab874d2d1d00e605d80e88063011c0d9853318f604ec0a9402d800a003430780010986046a007c00d00f603d4002800101b2003c78e89c3005e00b410c950302c900be0028001001a270c78e807b01b202140459503024e1cc405a402d801e20f40118015801a001400089c3002a3c7441c807b01ea036401a80d50abe06bca81878902661f7422092c52915))) (q (ReplayFast.packedGroup 3 0x34000807b0311003e015801303de03fa005c0d9000a46040134007804200344218005000201ec06c80070022002c96b800f002f02e40b3819a801f028c00786ce80170014000800d1082002c269810f0d9d00460038021001a2104421800501b2004405f91810045004e021804a8023001c010800d1086001406c8071003d001e012800d1082036400380110036004c00b81090339005e0068843000e005601080188027003400282b90042210c00080d9008e004c00a83f507d20ad4183802d008a048400b815f0aae298c0da84f2805b003400282b900f60ad418383f5002a008441d884300020364b47803700a6) (q (ReplayFast.packedGroup 2 0x2c09f80c5010e3fea005c0d9000a0004014855c8007009406c8005001a210c4208021000e0024001810f10f9002615c80710f9d000e010800d108600140c9800700420034420883310860014000807b01b2002c3e78009008e000c00883e90982007425980cd00fa4a4a001c00f0aba00bc01880028023) (ReplayFast.packedGroup 1 0x38001000a000c010800d108621040048017057201bc0694009801a210c00a8003800e008400688411086001406c80090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38072 : (runProg 6 (evenMask 217) (s38072,get4 s38072 0) p38072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 53] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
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
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [51, 53] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h24 h62 h80 h84 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s38072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3019,(R (R Z7459 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z593,Z4088,Z593,Z593⟩,⟨(R u29 Z1468 29),(R (R Z5146 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2218 108),Z6725,(R u108 Z2218 108),(R u108 Z2218 108)⟩⟩,⟨⟨Z146,Z3321,(R Z7663 u24 24),Z146⟩,⟨Z954,Z4450,Z954,Z954⟩,⟨(R Z1655 u80 80),(R (R Z5301 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2443,(R (R Z6886 u16 16) u80 80),Z2443,Z2443⟩⟩,⟨⟨Z303,Z3540,Z303,Z303⟩,⟨Z1139,(R (R Z4749 u62 62) u126 126),Z1139,Z1139⟩,⟨(R u108 Z1855 108),Z5602,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2602 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z478,Z3764,Z478,Z478⟩,⟨Z1322,(R (R Z4935 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2042,(R (R Z5809 u62 62) u126 126),Z2042,Z2042⟩,⟨(R u127 (R u103 Z2821 103) 127),Z7356,(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3079 124),(R (R Z7484 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z671,Z4156,Z671,Z671⟩,⟨(R u93 Z1490 93),Z5210,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2277 108),Z6774,(R u108 Z2277 108),(R u108 Z2277 108)⟩⟩,⟨⟨Z182,Z3385,Z7709,Z182⟩,⟨(R u84 Z1018 84),Z4516,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1737,(R (R Z5452 u62 62) u126 126),Z1737,Z1737⟩,⟨(R u49 Z2497 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z340,Z3594,Z340,Z340⟩,⟨(R Z1173 u24 24),Z4777,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1924,(R (R Z5645 u62 62) u126 126),Z1924,Z1924⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z7233 u24 24),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z505,Z3830,Z505,Z505⟩,⟨Z1362,Z5008,Z1362,Z1362⟩,⟨(R u103 Z2064 103),(R Z6123 u24 24),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2851,(R (R Z7403 u16 16) u80 80),Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 (R u108 Z3097 108) 124),(R Z7510 u24 24),(R u65 Z63 65)⟩,⟨(R Z748 u16 16),Z4216,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1532 93),Z5235,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2300 45),(R Z6819 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z258,Z3439,Z7758,Z258⟩,⟨(R u84 Z1036 84),(R (R Z4584 u62 62) u126 126),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1787 u39 39),Z5516,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2521 113),Z7030,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3644,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u84 Z1232 84),(R (R Z4836 u62 62) u126 126),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1956,(R (R Z5703 u62 62) u126 126),Z1956,Z1956⟩,⟨(R Z2731 u125 125),(R (R Z7296 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z539,Z3875,Z539,Z539⟩,⟨Z1410,Z5062,Z1410,Z1410⟩,⟨(R u109 Z2116 109),(R (R (R Z6303 u16 16) u24 24) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2882,(R (R Z7421 u16 16) u80 80),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z3285 u60 60) u62 62) u63 63),Z7607,(R u1 Z101 1)⟩,⟨(R Z906 u20 20),Z4374,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5262,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2331 45),Z6846,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z285,Z3493,Z7833,Z285⟩,⟨Z1102,(R (R Z4686 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1828,(R (R Z5549 u62 62) u126 126),Z1828,Z1828⟩,⟨(R u113 Z2555 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3716,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1254,(R (R Z4874 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u103 Z2006 103),Z5743,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2781 u126 126),Z7315,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z559,(R (R Z4044 u62 62) u126 126),Z559,Z559⟩,⟨(R u124 Z1443 124),Z5116,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2174 108),(R (R Z6345 u16 16) u80 80),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2946,(R (R Z7439 u16 16) u80 80),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3023 u60 60),(R (R Z7464 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u108 Z601 108),Z4107,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1472 29),Z5159,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 Z2225 108),(R (R Z6749 u16 16) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨(R Z164 u20 20),Z3328,(R Z7679 u24 24),(R Z164 u20 20)⟩,⟨(R Z960 u20 20),(R (R Z4464 u62 62) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5419,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2459 u16 16),Z6918,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z317,Z3575,Z317,Z317⟩,⟨Z1145,Z4755,Z1145,Z1145⟩,⟨(R u108 Z1861 108),Z5610,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2612 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z489,Z3794,Z489,Z489⟩,⟨Z1330,Z4968,Z1330,Z1330⟩,⟨Z2046,(R (R Z5848 u62 62) u126 126),Z2046,Z2046⟩,⟨(R u127 Z2828 127),Z7365,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3083 124),(R (R Z7488 u16 16) u80 80),Z35⟩,⟨(R Z695 u16 16),Z4176,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5215,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u108 Z2281 108),(R (R Z6782 u16 16) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨(R u84 Z186 84),Z3395,Z7733,(R u84 Z186 84)⟩,⟨(R u84 Z1022 84),Z4532,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1755,(R (R Z5462 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z6948,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3614,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1184,Z4806,Z1184,Z1184⟩,⟨Z1934,Z5658,Z1934,Z1934⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7249,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z509,Z3847,Z509,Z509⟩,⟨Z1374,(R (R Z5019 u62 62) u126 126),Z1374,Z1374⟩,⟨Z2070,(R Z6187 u24 24),Z2070,Z2070⟩,⟨(R Z2862 u24 24),(R (R Z7408 u16 16) u80 80),(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u45 (R u29 Z3125 29) 45),Z7516,(R u65 Z67 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4239,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 Z1554 29),Z5243,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2306 45),Z6829,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z263,Z3455,Z7773,Z263⟩,⟨(R u84 Z1040 84),Z4608,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u103 Z1796 103),Z5522,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2525 49),Z7054,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z385,Z3651,Z385,Z385⟩,⟨Z1237,Z4849,Z1237,Z1237⟩,⟨Z1963,Z5712,Z1963,Z1963⟩,⟨Z2746,(R (R Z7301 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z544,Z3974,Z544,Z544⟩,⟨Z1414,Z5069,Z1414,Z1414⟩,⟨Z2133,(R (R Z6310 u16 16) u80 80),Z2133,Z2133⟩,⟨Z2887,(R (R (R Z7425 u16 16) u24 24) u80 80),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 (R u124 Z3297 124) 127),(R Z7639 u24 24),(R u65 Z115 65)⟩,⟨(R u84 Z921 84),Z4400,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1606,Z5270,Z1606,Z1606⟩,⟨(R u45 Z2338 45),Z6854,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z289,Z3500,Z289,Z289⟩,⟨(R Z1117 u24 24),(R (R Z4702 u62 62) u126 126),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1837,Z5567,Z1837,Z1837⟩,⟨Z2574,Z7084,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z434 65),Z3722,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1286 93),(R (R Z4896 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2013 103),Z5756,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2785 u126 126),(R Z7320 u24 24),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z563,Z4056,Z563,Z563⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5122,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2179,Z6383,Z2179,Z2179⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7443 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3029 124),(R (R Z7474 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z612 u80 80),(R (R Z4116 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1476 29),Z5174,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2241 u111 111),Z6758,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z172,Z3339,Z7691,Z172⟩,⟨(R u84 Z969 84),Z4488,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5431,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u108 Z2473 108),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z329,Z3581,Z329,Z329⟩,⟨Z1160,Z4764,Z1160,Z1160⟩,⟨Z1867,Z5620,Z1867,Z1867⟩,⟨(R u113 Z2616 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z496,Z3801,Z496,Z496⟩,⟨Z1353,Z4982,Z1353,Z1353⟩,⟨Z2050,(R (R Z5970 u16 16) u80 80),Z2050,Z2050⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7376,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3087 124),Z7492,(R u1 Z39 1)⟩,⟨(R Z719 u80 80),Z4194,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1503 29),Z5223,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z6787 u16 16) u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3417,Z7739,(R u65 Z221 65)⟩,⟨(R u84 Z1027 84),(R (R Z4546 u62 62) u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1759,(R (R Z5479 u62 62) u126 126),Z1759,Z1759⟩,⟨(R u113 Z2511 113),(R Z6974 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z353,Z3618,Z353,Z353⟩,⟨Z1196,Z4815,Z1196,Z1196⟩,⟨Z1943,(R (R Z5678 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7259,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z518,Z3853,Z518,Z518⟩,⟨Z1394,(R (R Z5040 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2076,Z6249,Z2076,Z2076⟩,⟨Z2867,(R (R Z7412 u16 16) u80 80),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 Z3255 127),Z7533,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4248 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),Z5249,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2314 109),Z6834,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z273,Z3462,Z7784,Z273⟩,⟨(R u29 Z1057 29),Z4659,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1809 103),Z5532,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2531 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z392,Z3660,Z392,Z392⟩,⟨Z1241,Z4855,Z1241,Z1241⟩,⟨Z1969,Z5719,Z1969,Z1969⟩,⟨(R Z2759 u62 62),(R (R Z7305 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z548,Z4012,Z548,Z548⟩,⟨(R (R Z1435 u20 20) u60 60),Z5093,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R Z2158 u44 44),(R (R Z6318 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2893,(R (R (R Z7430 u16 16) u24 24) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3307 124),(R Z7643 u24 24),(R u65 Z125 65)⟩,⟨(R u84 Z925 84),(R (R Z4415 u62 62) u126 126),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1630 u16 16) u24 24),Z5279,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u109 Z2360 109),Z6860,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z293,Z3506,Z293,Z293⟩,⟨Z1127,(R (R Z4715 u62 62) u126 126),Z1127,Z1127⟩,⟨(R u108 Z1846 108),Z5577,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2578 49),Z7091,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z455,Z3737,Z455,Z455⟩,⟨(R u93 Z1299 93),Z4915,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2022 103),Z5770,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2808 u39 39) u63 63),(R Z7335 u24 24),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z568,Z4072,Z568,Z568⟩,⟨(R u124 Z1452 124),Z5132,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2189,(R Z6475 u24 24),Z2189,Z2189⟩,⟨(R u124 Z2975 124),(R (R Z7448 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3034 124),(R (R Z7479 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4151,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5185 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2273 108),Z6769,(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨(R u84 Z177 84),Z3355,Z7699,(R u84 Z177 84)⟩,⟨Z980,Z4500,Z980,Z980⟩,⟨Z1712,Z5439,Z1712,Z1712⟩,⟨(R u49 Z2491 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3587,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1169 u24 24),Z4772,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z1905 109),Z5634,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2649 u60 60),(R Z7203 u24 24),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z501,Z3823,Z501,Z501⟩,⟨Z1357,Z4991,Z1357,Z1357⟩,⟨(R u103 Z2059 103),(R (R Z6043 u16 16) u80 80),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2843,(R (R (R Z7399 u16 16) u24 24) u80 80),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 (R u108 Z3092 108) 124),(R Z7503 u24 24),(R u1 Z43 1)⟩,⟨Z724,Z4208,Z724,Z724⟩,⟨(R u93 Z1527 93),Z5229,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u108 Z2290 108),(R (R Z6792 u16 16) u80 80),(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3432,Z7745,(R u65 Z233 65)⟩,⟨(R u84 Z1032 84),Z4563,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1763,(R (R Z5497 u62 62) u126 126),Z1763,Z1763⟩,⟨(R u113 Z2516 113),Z7000,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z366,Z3633,Z366,Z366⟩,⟨(R u84 Z1228 84),Z4826,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1948,Z5694,Z1948,Z1948⟩,⟨Z2705,Z7278,Z2705,Z2705⟩⟩,⟨⟨Z533,Z3857,Z533,Z533⟩,⟨Z1406,(R (R Z5052 u62 62) u126 126),Z1406,Z1406⟩,⟨(R u45 Z2089 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2876,(R (R Z7417 u16 16) u80 80),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z7573 u24 24),(R u1 Z91 1)⟩,⟨Z900,(R (R Z4362 u62 62) u126 126),Z900,Z900⟩,⟨(R u93 Z1582 93),(R (R Z5256 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2326 109),Z6840,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z281,Z3467,Z7805,Z281⟩,⟨(R u93 Z1082 93),(R (R Z4668 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,Z5538,Z1821,Z1821⟩,⟨(R u113 Z2551 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3679,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u84 Z1245 84),Z4863,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1974,Z5734,Z1974,Z1974⟩,⟨Z2772,Z7309,Z2772,Z2772⟩⟩,⟨⟨Z555,Z4034,Z555,Z555⟩,⟨(R (R Z1439 u20 20) u60 60),Z5108,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u108 Z2166 108),(R (R Z6338 u16 16) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2933 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3317,(R Z7651 u24 24),(R u65 Z129 65)⟩,⟨Z929,Z4428,Z929,Z929⟩,⟨Z1641,Z5294,Z1641,Z1641⟩,⟨(R u45 Z2383 45),Z6873,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z297,Z3533,Z297,Z297⟩,⟨Z1134,Z4738,Z1134,Z1134⟩,⟨Z1851,Z5593,Z1851,Z1851⟩,⟨(R u49 Z2588 49),Z7158,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z472,Z3760,Z472,Z472⟩,⟨Z1315,Z4925,Z1315,Z1315⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z5781 u62 62) u126 126),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u103 Z2816 103),Z7345,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4080,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u84 Z1456 84),Z5141,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2212 u44 44),Z6655,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z2988 124),(R (R Z7453 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3020 u60 60) u63 63),(R (R Z7460 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z594,Z4094,Z594,Z594⟩,⟨(R u29 Z1469 29),Z5150,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2219 108),(R (R Z6733 u16 16) u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩⟩,⟨⟨Z148,Z3324,(R Z7673 u24 24),Z148⟩,⟨(R Z957 u20 20),Z4456,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1656 u80 80),Z5303,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2456 u44 44),(R (R Z6902 u16 16) u80 80),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z306,Z3542,Z306,Z306⟩,⟨Z1142,Z4751,Z1142,Z1142⟩,⟨Z1856,Z5603,Z1856,Z1856⟩,⟨(R u113 Z2603 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z483,Z3765,Z483,Z483⟩,⟨Z1323,Z4953,Z1323,Z1323⟩,⟨Z2043,(R (R Z5812 u62 62) u126 126),Z2043,Z2043⟩,⟨(R u127 Z2822 127),Z7357,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3080 124),(R (R Z7485 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z692 u16 16),Z4164,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1491 93),Z5211,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z6779 u16 16) u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩⟩,⟨⟨(R u84 Z183 84),Z3392,Z7711,(R u84 Z183 84)⟩,⟨(R u84 Z1019 84),Z4518,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1749,Z5455,Z1749,Z1749⟩,⟨(R u49 Z2499 49),(R (R Z6945 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3595,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1180,(R (R Z4782 u62 62) u126 126),Z1180,Z1180⟩,⟨Z1925,(R (R Z5648 u62 62) u126 126),Z1925,Z1925⟩,⟨(R (R Z2654 u20 20) u60 60),Z7240,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z506,Z3841,Z506,Z506⟩,⟨Z1368,(R (R Z5010 u62 62) u126 126),Z1368,Z1368⟩,⟨(R u103 Z2065 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2852,(R (R Z7405 u16 16) u80 80),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 (R u108 Z3098 108) 124),(R Z7511 u24 24),(R u65 Z64 65)⟩,⟨(R Z771 u80 80),Z4220,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1534 93),Z5236,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2301 45),(R Z6820 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z259,Z3451,Z7762,Z259⟩,⟨(R u84 Z1037 84),Z4595,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1788 u39 39),Z5517,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2522,(R (R Z7038 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z380,Z3645,Z380,Z380⟩,⟨(R u84 Z1233 84),Z4838,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1957,Z5708,Z1957,Z1957⟩,⟨Z2734,(R (R Z7297 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z541,Z3881,Z541,Z541⟩,⟨Z1411,Z5064,Z1411,Z1411⟩,⟨(R u109 Z2121 109),(R (R Z6305 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2883,(R (R Z7422 u16 16) u80 80),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z3286 u60 60) u62 62) u63 63),Z7618,(R u1 Z102 1)⟩,⟨(R Z907 u20 20),Z4376,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1593 93),Z5264,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2333 45),Z6847,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z286,Z3495,Z7834,Z286⟩,⟨Z1113,(R (R Z4687 u62 62) u126 126),Z1113,Z1113⟩,⟨Z1830,Z5552,Z1830,Z1830⟩,⟨(R u113 Z2556 113),(R (R Z7081 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z406,Z3718,Z406,Z406⟩,⟨(R u29 Z1255 29),Z4885,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2007 103),(R (R Z5745 u62 62) u126 126),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2782 u126 126),Z7316,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z560,Z4050,Z560,Z560⟩,⟨(R u84 Z1444 84),Z5117,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 Z2175 108),(R (R Z6346 u16 16) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2956,(R (R Z7440 u16 16) u80 80),Z2956,Z2956⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3024 u60 60) u63 63),(R (R Z7465 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u108 Z606 108),Z4108,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1473 29),Z5161,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2230,Z6754,Z2230,Z2230⟩⟩,⟨⟨(R Z165 u20 20),Z3333,(R Z7681 u24 24),(R Z165 u20 20)⟩,⟨Z962,Z4470,Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5420,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6927,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩⟩,⟨⟨(R Z322 u39 39),Z3577,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1146,Z4757,Z1146,Z1146⟩,⟨(R u108 Z1862 108),Z5613,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2613 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z491,Z3797,Z491,Z491⟩,⟨Z1341,(R (R Z4977 u62 62) u126 126),Z1341,Z1341⟩,⟨Z2047,(R (R Z5855 u62 62) u126 126),Z2047,Z2047⟩,⟨(R u103 Z2829 103),Z7371,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 (R u108 Z3084 108) 124),(R Z7489 u24 24),(R u1 Z36 1)⟩,⟨Z696,(R (R Z4182 u62 62) u126 126),Z696,Z696⟩,⟨Z1500,Z5216,Z1500,Z1500⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z6783 u16 16) u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩⟩,⟨⟨(R u84 Z187 84),Z3399,Z7735,(R u84 Z187 84)⟩,⟨(R u84 Z1023 84),Z4534,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1756,Z5469,Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z6949,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3615,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1190,Z4809,Z1190,Z1190⟩,⟨Z1936,(R (R Z5661 u62 62) u126 126),Z1936,Z1936⟩,⟨(R u124 Z2665 124),Z7251,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z510,Z3849,Z510,Z510⟩,⟨Z1380,Z5025,Z1380,Z1380⟩,⟨Z2071,Z6202,Z2071,Z2071⟩,⟨(R Z2863 u24 24),(R (R Z7409 u16 16) u80 80),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z3242 127),Z7518,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4240,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z5245 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2307 45),Z6830,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z267,Z3456,Z7774,Z267⟩,⟨(R u84 Z1041 84),(R (R Z4614 u62 62) u126 126),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u103 Z1797 103),Z5527,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2526 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z386,Z3653,Z386,Z386⟩,⟨(R u84 Z1238 84),Z4850,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1965,Z5713,Z1965,Z1965⟩,⟨Z2750,(R (R Z7302 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z545,Z3976,Z545,Z545⟩,⟨Z1416,(R (R Z5071 u62 62) u126 126),Z1416,Z1416⟩,⟨Z2136,(R (R Z6311 u16 16) u80 80),Z2136,Z2136⟩,⟨Z2888,(R (R (R Z7426 u16 16) u24 24) u80 80),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3298 127),(R Z7640 u24 24),(R u65 Z116 65)⟩,⟨(R u84 Z922 84),Z4402,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5273,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2356 109),Z6855,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z290,Z3501,Z290,Z290⟩,⟨(R Z1119 u24 24),(R (R Z4703 u62 62) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1840 u44 44),Z5568,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2575,Z7085,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z441 65),Z3724,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),(R (R Z4899 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2015 103),Z5757,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2786 u126 126),Z7324,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z564,Z4062,Z564,Z564⟩,⟨(R u124 Z1449 124),(R (R Z5125 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2180,Z6431,Z2180,Z2180⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7444 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R u124 Z3030 124) 127),(R (R Z7476 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4124,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),(R (R Z5176 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2269 108),Z6759,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨(R u84 Z173 84),Z3341,Z7692,(R u84 Z173 84)⟩,⟨(R u84 Z970 84),Z4492,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5432,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u108 Z2478 108),(R (R Z6935 u16 16) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u103 Z330 103),Z3582,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1161,(R (R Z4766 u62 62) u126 126),Z1161,Z1161⟩,⟨Z1871,(R (R Z5623 u62 62) u126 126),Z1871,Z1871⟩,⟨(R u113 Z2617 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z497,Z3813,Z497,Z497⟩,⟨Z1354,Z4985,Z1354,Z1354⟩,⟨(R Z2055 u39 39),Z5998,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2840,Z7383,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 (R u108 Z3088 108) 124),Z7495,(R u1 Z40 1)⟩,⟨(R Z720 u80 80),Z4200,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1505 29),Z5224,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 Z2286 108),(R (R Z6788 u16 16) u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3422,Z7740,(R u65 Z226 65)⟩,⟨(R u84 Z1028 84),(R (R Z4547 u62 62) u126 126),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1760,Z5489,Z1760,Z1760⟩,⟨(R u113 Z2512 113),Z6984,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z354,Z3619,Z354,Z354⟩,⟨Z1197,Z4817,Z1197,Z1197⟩,⟨Z1945,Z5687,Z1945,Z1945⟩,⟨(R u84 Z2673 84),Z7266,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z519,Z3854,Z519,Z519⟩,⟨Z1396,Z5042,Z1396,Z1396⟩,⟨Z2082,Z6251,Z2082,Z2082⟩,⟨Z2868,(R (R Z7413 u16 16) u80 80),Z2868,Z2868⟩⟩⟩,⟨⟨⟨Z88,(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7536,Z88⟩,⟨(R u113 (R u65 Z875 65) 113),Z4314,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1567 29),Z5251,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2315 109),Z6837,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z275,Z3463,Z7786,Z275⟩,⟨(R u93 Z1070 93),Z4660,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1815,Z5533,Z1815,Z1815⟩,⟨(R u49 Z2532 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z395,Z3672,Z395,Z395⟩,⟨Z1242,(R (R Z4857 u62 62) u126 126),Z1242,Z1242⟩,⟨Z1971,Z5720,Z1971,Z1971⟩,⟨Z2763,(R (R Z7306 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z550,Z4016,Z550,Z550⟩,⟨(R Z1436 u60 60),Z5095,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R Z2159 u44 44),(R (R Z6326 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u49 Z2895 49),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 Z3308 124),(R Z7644 u24 24),(R u65 Z126 65)⟩,⟨Z926,(R (R Z4416 u62 62) u126 126),Z926,Z926⟩,⟨(R (R Z1631 u16 16) u24 24),Z5281,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u109 Z2362 109),Z6861,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z294,Z3527,Z294,Z294⟩,⟨Z1128,(R (R Z4716 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1847,(R (R Z5579 u62 62) u126 126),Z1847,Z1847⟩,⟨(R u49 Z2579 49),Z7092,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,⟨Z1304,Z4916,Z1304,Z1304⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z5772 u62 62) u126 126),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R Z2809 u63 63),(R Z7338 u24 24),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z573,Z4074,Z573,Z573⟩,⟨(R u84 Z1453 84),Z5133,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2209,Z6515,Z2209,Z2209⟩,⟨(R u124 Z2976 124),(R (R Z7450 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3035 124),(R (R Z7480 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4152,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z5188 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6770,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩⟩,⟨⟨Z178,Z3357,Z7700,Z178⟩,⟨Z988,(R (R Z4506 u62 62) u126 126),Z988,Z988⟩,⟨Z1723,(R (R Z5441 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u49 Z2492 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z334,Z3589,Z334,Z334⟩,⟨(R Z1170 u24 24),Z4773,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z1906 109),(R (R Z5636 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7204,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z502,Z3825,Z502,Z502⟩,⟨Z1358,Z4997,Z1358,Z1358⟩,⟨(R u103 Z2060 103),Z6062,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2845,(R (R Z7400 u16 16) u80 80),Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 (R u108 Z3094 108) 124),(R Z7506 u24 24),(R u1 Z44 1)⟩,⟨(R Z745 u16 16),Z4210,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1528 93),Z5230,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2297 45),Z6801,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z244,Z3433,Z7746,Z244⟩,⟨(R u84 Z1033 84),Z4576,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1765,Z5499,Z1765,Z1765⟩,⟨(R u113 Z2517 113),Z7010,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3637,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1229,Z4827,Z1229,Z1229⟩,⟨Z1950,(R (R Z5696 u62 62) u126 126),Z1950,Z1950⟩,⟨(R u113 Z2708 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z535,Z3861,Z535,Z535⟩,⟨Z1407,Z5058,Z1407,Z1407⟩,⟨(R u45 Z2095 45),(R (R Z6295 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2877,(R (R Z7418 u16 16) u80 80),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7576 u24 24),(R u1 Z92 1)⟩,⟨Z901,(R (R Z4363 u62 62) u126 126),Z901,Z901⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5258,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6842,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z282,Z3488,Z7808,Z282⟩,⟨(R u93 Z1083 93),Z4674,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,(R (R Z5540 u62 62) u126 126),Z1822,Z1822⟩,⟨(R u113 Z2552 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z402,Z3689,Z402,Z402⟩,⟨(R u84 Z1246 84),Z4864,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z1975,(R (R Z5736 u62 62) u126 126),Z1975,Z1975⟩,⟨Z2773,Z7310,Z2773,Z2773⟩⟩,⟨⟨Z556,Z4036,Z556,Z556⟩,⟨Z1440,Z5110,Z1440,Z1440⟩,⟨Z2170,(R (R Z6341 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u113 Z2934 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3318,(R Z7652 u24 24),(R u65 Z130 65)⟩,⟨Z934,Z4434,Z934,Z934⟩,⟨Z1650,(R (R Z5296 u62 62) u126 126),Z1650,Z1650⟩,⟨(R u45 Z2386 45),Z6874,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z298,Z3534,Z298,Z298⟩,⟨Z1135,Z4740,Z1135,Z1135⟩,⟨(R u108 Z1852 108),(R (R Z5596 u62 62) u126 126),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2589 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z473,Z3761,Z473,Z473⟩,⟨Z1316,Z4926,Z1316,Z1316⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z5784 u62 62) u126 126),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u127 Z2818 127),Z7352,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4083,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5142,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R Z2214 u44 44),Z6679,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2997 u126 126),(R (R Z7455 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3021 u60 60) u63 63),(R (R Z7462 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R u108 Z595 108),Z4100,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1470 29),(R (R Z5155 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2223 108),Z6743,(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨Z159,Z3325,(R Z7674 u24 24),Z159⟩,⟨(R Z958 u20 20),(R (R Z4462 u62 62) u126 126),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1657 u80 80),(R (R Z5305 u62 62) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6912,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z308,Z3564,Z308,Z308⟩,⟨Z1143,Z4753,Z1143,Z1143⟩,⟨(R u108 Z1858 108),Z5604,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2604 113),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z486,Z3773,Z486,Z486⟩,⟨Z1327,Z4954,Z1327,Z1327⟩,⟨Z2044,(R (R Z5841 u62 62) u126 126),Z2044,Z2044⟩,⟨(R u103 Z2823 103),Z7362,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 (R u108 Z3081 108) 124),(R (R Z7486 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z693 u16 16),Z4168,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1493 93),Z5212,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 Z2279 108),(R (R Z6780 u16 16) u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩⟩,⟨⟨(R u84 Z184 84),Z3393,Z7718,(R u84 Z184 84)⟩,⟨(R u84 Z1020 84),Z4528,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1750,Z5457,Z1750,Z1750⟩,⟨(R u49 Z2505 49),Z6946,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3596,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1181,Z4800,Z1181,Z1181⟩,⟨Z1928,Z5654,Z1928,Z1928⟩,⟨(R u124 Z2659 124),Z7243,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z507,Z3842,Z507,Z507⟩,⟨Z1369,Z5014,Z1369,Z1369⟩,⟨(R u103 Z2066 103),(R (R Z6175 u16 16) u80 80),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2854,(R (R Z7406 u16 16) u80 80),Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3100 124),Z7512,(R u65 Z65 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4232,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1552 u126 126),Z5238,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2303 45),(R Z6821 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z261,Z3452,Z7770,Z261⟩,⟨(R u84 Z1038 84),Z4596,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1789,(R (R Z5519 u62 62) u126 126),Z1789,Z1789⟩,⟨(R u49 Z2523 49),Z7039,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z382,Z3647,Z382,Z382⟩,⟨(R u84 Z1234 84),Z4842,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1961,Z5710,Z1961,Z1961⟩,⟨Z2737,(R (R Z7298 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z542,Z3888,Z542,Z542⟩,⟨Z1412,Z5066,Z1412,Z1412⟩,⟨(R u109 Z2122 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2884,(R (R (R Z7423 u16 16) u24 24) u80 80),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 (R u124 Z3295 124) 127),(R Z7637 u24 24),(R u1 Z103 1)⟩,⟨Z908,Z4380,Z908,Z908⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5266 u62 62) u126 126),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2334 45),Z6848,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z287,Z3496,Z7836,Z287⟩,⟨Z1114,(R (R Z4688 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1831,Z5555,Z1831,Z1831⟩,⟨(R u113 Z2557 113),Z7082,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3719,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1261 29),(R (R Z4887 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2009 103),(R (R Z5748 u62 62) u126 126),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2783,Z7317,Z2783,Z2783⟩⟩,⟨⟨Z561,Z4051,Z561,Z561⟩,⟨(R u124 Z1446 124),Z5118,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2176 108),(R (R Z6347 u16 16) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2966,(R (R Z7441 u16 16) u80 80),Z2966,Z2966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R u124 Z3026 124) 127),(R (R Z7466 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u108 Z607 108),(R (R Z4114 u62 62) u126 126),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1474 29),(R (R Z5163 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2231,Z6755,Z2231,Z2231⟩⟩,⟨⟨(R Z166 u20 20),Z3335,Z7688,(R Z166 u20 20)⟩,⟨(R u84 Z967 84),Z4471,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5424,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z6932 u16 16) u80 80),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩⟩,⟨⟨(R Z323 u39 39),Z3578,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1147,Z4759,Z1147,Z1147⟩,⟨Z1863,(R (R Z5615 u62 62) u126 126),Z1863,Z1863⟩,⟨(R u113 Z2614 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z492,Z3799,Z492,Z492⟩,⟨Z1342,Z4979,Z1342,Z1342⟩,⟨Z2048,(R (R Z5858 u62 62) u126 126),Z2048,Z2048⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7372,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3085 124),Z7490,(R u1 Z37 1)⟩,⟨Z714,(R (R Z4183 u62 62) u126 126),Z714,Z714⟩,⟨(R u29 Z1501 29),Z5218,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u108 Z2283 108),(R (R Z6784 u16 16) u80 80),(R u108 Z2283 108),(R u108 Z2283 108)⟩⟩,⟨⟨Z189,Z3401,Z7736,Z189⟩,⟨(R u84 Z1025 84),Z4540,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1757,(R (R Z5471 u62 62) u126 126),Z1757,Z1757⟩,⟨(R u113 Z2509 113),Z6950,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3616,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1193,(R (R Z4811 u62 62) u126 126),Z1193,Z1193⟩,⟨Z1937,(R (R Z5670 u62 62) u126 126),Z1937,Z1937⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7255,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z511,Z3850,Z511,Z511⟩,⟨Z1381,(R (R Z5027 u62 62) u126 126),Z1381,Z1381⟩,⟨Z2072,(R (R Z6234 u16 16) u80 80),Z2072,Z2072⟩,⟨(R Z2864 u24 24),(R (R Z7410 u16 16) u80 80),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z3244 127),Z7521,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4246 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),Z5247,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2309 45),Z6831,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z270,Z3458,Z7775,Z270⟩,⟨Z1042,(R (R Z4615 u62 62) u126 126),Z1042,Z1042⟩,⟨(R u103 Z1798 103),Z5528,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2529 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z389,Z3654,Z389,Z389⟩,⟨(R u84 Z1239 84),Z4852,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1967,(R (R Z5715 u62 62) u126 126),Z1967,Z1967⟩,⟨Z2753,(R (R Z7303 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z546,Z4004,Z546,Z546⟩,⟨Z1419,Z5089,Z1419,Z1419⟩,⟨Z2156,(R (R Z6314 u16 16) u80 80),Z2156,Z2156⟩,⟨Z2891,(R (R (R Z7428 u16 16) u24 24) u80 80),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3299 127),(R Z7641 u24 24),(R u65 Z117 65)⟩,⟨(R u84 Z923 84),(R (R Z4413 u62 62) u126 126),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1628 u24 24),(R (R Z5275 u62 62) u126 126),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u109 Z2357 109),Z6857,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z291,Z3503,Z291,Z291⟩,⟨Z1122,(R (R Z4704 u62 62) u126 126),Z1122,Z1122⟩,⟨(R Z1844 u44 44),(R (R Z5570 u62 62) u126 126),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2576 49),Z7086,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3733,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),Z4904,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2016 103),(R (R Z5759 u62 62) u126 126),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2787,Z7327,Z2787,Z2787⟩⟩,⟨⟨Z565,Z4068,Z565,Z565⟩,⟨(R u84 Z1450 84),Z5127,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2182,(R Z6451 u24 24),Z2182,Z2182⟩,⟨(R Z2970 u60 60),(R (R Z7445 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u124 Z3031 124) 127),(R (R Z7477 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4134,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1483 29),Z5179,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z6764 u16 16) u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩⟩,⟨⟨(R u84 Z175 84),Z3351,Z7695,(R u84 Z175 84)⟩,⟨(R u84 Z971 84),Z4494,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5434,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z6936 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z331,Z3585,Z331,Z331⟩,⟨Z1165,Z4769,Z1165,Z1165⟩,⟨(R u45 Z1879 45),Z5632,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2626,(R (R Z7200 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z498,Z3818,Z498,Z498⟩,⟨Z1355,Z4986,Z1355,Z1355⟩,⟨(R u103 Z2057 103),Z6011,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2841,Z7391,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3089 124),(R Z7501 u24 24),(R u1 Z41 1)⟩,⟨(R Z721 u80 80),Z4204,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1506 29),Z5226,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z6790 u16 16) u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3427,Z7742,(R u65 Z227 65)⟩,⟨(R u84 Z1029 84),(R (R Z4548 u62 62) u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1761,Z5490,Z1761,Z1761⟩,⟨(R u113 Z2514 113),Z6986,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z357,Z3620,Z357,Z357⟩,⟨Z1198,Z4819,Z1198,Z1198⟩,⟨Z1946,(R (R Z5691 u62 62) u126 126),Z1946,Z1946⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7267,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z522,Z3855,Z522,Z522⟩,⟨Z1400,(R (R Z5045 u62 62) u126 126),Z1400,Z1400⟩,⟨Z2083,Z6262,Z2083,Z2083⟩,⟨Z2869,(R (R Z7414 u16 16) u80 80),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 (R Z3259 u125 125) 127),Z7552,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4318,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),Z5253,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2317 109),Z6838,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z276,Z3464,Z7790,Z276⟩,⟨(R u93 Z1076 93),(R (R Z4666 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1818,Z5535,Z1818,Z1818⟩,⟨(R u113 Z2549 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z398,Z3675,Z398,Z398⟩,⟨Z1243,Z4859,Z1243,Z1243⟩,⟨Z1972,Z5721,Z1972,Z1972⟩,⟨Z2764,Z7307,Z2764,Z2764⟩⟩,⟨⟨Z551,Z4028,Z551,Z551⟩,⟨(R (R Z1437 u20 20) u60 60),Z5098,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u108 Z2164 108),(R (R Z6330 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2916,(R (R (R Z7432 u16 16) u24 24) u80 80),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u124 Z3309 124),(R Z7647 u24 24),(R u65 Z127 65)⟩,⟨Z927,Z4422,Z927,Z927⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R Z5283 u62 62) u126 126),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u109 Z2364 109),Z6862,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z295,Z3528,Z295,Z295⟩,⟨Z1132,Z4733,Z1132,Z1132⟩,⟨Z1848,(R (R Z5582 u62 62) u126 126),Z1848,Z1848⟩,⟨(R u49 Z2586 49),Z7093,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z465,Z3758,Z465,Z465⟩,⟨Z1307,(R (R Z4919 u62 62) u126 126),Z1307,Z1307⟩,⟨(R (R u103 Z2025 103) u111 111),Z5775,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R (R Z2813 u39 39) u63 63),(R Z7341 u24 24),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z579,Z4076,Z579,Z579⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5136 u62 62) u126 126),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R Z2210 u44 44),Z6538,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z2986 124),(R (R Z7451 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3037 127),(R (R Z7481 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4154,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z5208,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2275 108),Z6771,(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨(R u84 Z179 84),Z3359,Z7706,(R u84 Z179 84)⟩,⟨(R u84 Z1016 84),(R (R Z4507 u62 62) u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1735,Z5443,Z1735,Z1735⟩,⟨(R u49 Z2495 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3591,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1171 u24 24),Z4774,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5641 u62 62) u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2651 u20 20),Z7206,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z503,Z3827,Z503,Z503⟩,⟨Z1359,(R (R Z5000 u62 62) u126 126),Z1359,Z1359⟩,⟨(R u103 Z2062 103),Z6070,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2846,(R (R Z7401 u16 16) u80 80),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 (R u108 Z3095 108) 124),(R Z7507 u24 24),(R u1 Z45 1)⟩,⟨(R Z746 u16 16),Z4211,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1529 93),Z5231,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2298 45),Z6807,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z247,Z3434,Z7754,Z247⟩,⟨(R u84 Z1034 84),(R (R Z4582 u62 62) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1774,(R (R Z5501 u62 62) u126 126),Z1774,Z1774⟩,⟨(R u113 Z2518 113),Z7013,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3639,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1230,Z4829,Z1230,Z1230⟩,⟨Z1951,Z5698,Z1951,Z1951⟩,⟨(R u113 Z2713 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z536,Z3866,Z536,Z536⟩,⟨Z1408,Z5060,Z1408,Z1408⟩,⟨(R u109 Z2110 109),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2879,(R (R Z7419 u16 16) u80 80),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3264,Z7578,(R u1 Z99 1)⟩,⟨(R Z904 u20 20),(R (R Z4364 u62 62) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1590 93),Z5259,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2329,Z6843,Z2329,Z2329⟩⟩,⟨⟨Z283,Z3489,Z7809,Z283⟩,⟨Z1091,Z4679,Z1091,Z1091⟩,⟨Z1824,Z5544,Z1824,Z1824⟩,⟨(R u113 Z2553 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3708,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1247,(R (R Z4866 u62 62) u126 126),Z1247,Z1247⟩,⟨Z1976,Z5739,Z1976,Z1976⟩,⟨Z2776,Z7311,Z2776,Z2776⟩⟩,⟨⟨Z557,(R (R Z4042 u62 62) u126 126),Z557,Z557⟩,⟨(R u84 Z1441 84),(R (R Z5113 u62 62) u126 126),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2171,(R (R Z6342 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u113 Z2939 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨Z139,Z3319,(R Z7661 u24 24),Z139⟩,⟨Z936,Z4442,Z936,Z936⟩,⟨(R Z1653 u80 80),Z5298,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2395 45),Z6875,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z299,Z3536,Z299,Z299⟩,⟨Z1136,Z4742,Z1136,Z1136⟩,⟨(R u108 Z1853 108),Z5598,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2590 49),Z7179,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z475,Z3762,Z475,Z475⟩,⟨Z1318,Z4932,Z1318,Z1318⟩,⟨Z2030,(R (R Z5800 u62 62) u126 126),Z2030,Z2030⟩,⟨(R u103 Z2819 103),Z7353,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4086,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u124 Z1458 124),Z5143,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2215,(R (R Z6716 u16 16) u80 80),Z2215,Z2215⟩,⟨Z2999,(R (R Z7456 u16 16) u80 80),Z2999,Z2999⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3022 u60 60) u63 63),(R (R Z7463 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u108 Z600 108),Z4102,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1471 29),Z5158,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u108 Z2224 108),Z6748,(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨(R Z162 u20 20),Z3327,(R Z7678 u24 24),(R Z162 u20 20)⟩,⟨(R Z959 u20 20),(R (R Z4463 u62 62) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1658 u80 80),(R (R Z5308 u62 62) u126 126),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z6917 u16 16) u80 80),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨Z314,Z3572,Z314,Z314⟩,⟨Z1144,Z4754,Z1144,Z1144⟩,⟨(R u108 Z1859 108),(R (R Z5606 u62 62) u126 126),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2605 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z488,Z3793,Z488,Z488⟩,⟨Z1328,(R (R Z4964 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2045,(R (R Z5845 u62 62) u126 126),Z2045,Z2045⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7364,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3082 124),(R (R Z7487 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z694 u16 16),Z4175,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1494 93),Z5213,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩⟩,⟨⟨Z185,Z3394,Z7722,Z185⟩,⟨(R u84 Z1021 84),Z4531,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1751,Z5460,Z1751,Z1751⟩,⟨(R u113 Z2506 113),(R Z6947 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z343,Z3613,Z343,Z343⟩,⟨Z1183,Z4802,Z1183,Z1183⟩,⟨Z1931,Z5657,Z1931,Z1931⟩,⟨(R u84 Z2661 84),Z7248,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z508,Z3843,Z508,Z508⟩,⟨Z1370,Z5017,Z1370,Z1370⟩,⟨Z2069,(R Z6185 u24 24),Z2069,Z2069⟩,⟨Z2857,(R (R Z7407 u16 16) u80 80),Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u45 (R u29 Z3124 29) 45),Z7513,(R u65 Z66 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4234,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1553,Z5242,Z1553,Z1553⟩,⟨(R u45 Z2304 45),(R Z6824 u24 24),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z262,Z3454,Z7771,Z262⟩,⟨(R u84 Z1039 84),Z4607,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1791 u39 39),Z5521,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2524 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z383,Z3649,Z383,Z383⟩,⟨Z1235,(R (R Z4847 u62 62) u126 126),Z1235,Z1235⟩,⟨Z1962,Z5711,Z1962,Z1962⟩,⟨Z2744,(R (R Z7299 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z543,Z3890,Z543,Z543⟩,⟨Z1413,Z5067,Z1413,Z1413⟩,⟨(R u109 Z2128 109),(R (R Z6307 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2885,(R (R (R Z7424 u16 16) u24 24) u80 80),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 (R u124 Z3296 124) 127),(R Z7638 u24 24),(R u1 Z104 1)⟩,⟨(R u84 Z920 84),Z4386,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5268,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2336 45),Z6850,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z288,Z3498,Z288,Z288⟩,⟨(R Z1116 u24 24),(R (R Z4701 u62 62) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1834,(R (R Z5557 u62 62) u126 126),Z1834,Z1834⟩,⟨(R u113 Z2558 113),(R Z7083 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z429,Z3721,Z429,Z429⟩,⟨(R u93 Z1281 93),(R (R Z4892 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2010 103),Z5754,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2784 u126 126),Z7318,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z562,Z4052,Z562,Z562⟩,⟨(R u84 Z1447 84),Z5120,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u108 Z2177 108),Z6378,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7442 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3028 124),(R (R Z7467 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u108 Z611 108),(R (R Z4115 u62 62) u126 126),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1475 29),Z5173,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2235,Z6756,Z2235,Z2235⟩⟩,⟨⟨(R Z167 u20 20),Z3337,Z7689,(R Z167 u20 20)⟩,⟨(R u84 Z968 84),Z4472,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5429 u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u108 Z2472 108),(R (R Z6933 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z328,Z3579,Z328,Z328⟩,⟨Z1148,Z4761,Z1148,Z1148⟩,⟨(R u108 Z1864 108),Z5618,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2615 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z495,Z3800,Z495,Z495⟩,⟨Z1345,Z4981,Z1345,Z1345⟩,⟨Z2049,(R (R Z5864 u62 62) u126 126),Z2049,Z2049⟩,⟨(R u127 Z2831 127),Z7373,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 (R u108 Z3086 108) 124),Z7491,(R u1 Z38 1)⟩,⟨(R Z718 u80 80),(R (R Z4184 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5220 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z6785 u16 16) u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3408,Z7738,(R u1 Z195 1)⟩,⟨(R u84 Z1026 84),(R (R Z4545 u62 62) u126 126),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1758,Z5475,Z1758,Z1758⟩,⟨(R u113 Z2510 113),Z6953,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z347,Z3617,Z347,Z347⟩,⟨Z1195,Z4814,Z1195,Z1195⟩,⟨Z1940,Z5674,Z1940,Z1940⟩,⟨(R u124 Z2671 124),Z7257,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z512,Z3852,Z512,Z512⟩,⟨Z1383,Z5037,Z1383,Z1383⟩,⟨Z2075,(R (R Z6235 u16 16) u80 80),Z2075,Z2075⟩,⟨(R Z2865 u24 24),(R (R (R Z7411 u16 16) u24 24) u80 80),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 Z3246 127),Z7522,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4247 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z5248,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2312 45),Z6833,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z272,Z3460,Z7782,Z272⟩,⟨(R u29 Z1044 29),(R (R Z4616 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1808 103),(R (R Z5530 u62 62) u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2530 49),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z391,Z3656,Z391,Z391⟩,⟨(R u84 Z1240 84),Z4854,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1968,Z5718,Z1968,Z1968⟩,⟨(R Z2756 u62 62),(R (R Z7304 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z547,Z4006,Z547,Z547⟩,⟨Z1425,Z5090,Z1425,Z1425⟩,⟨(R Z2157 u44 44),(R (R Z6315 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2892,(R (R (R Z7429 u16 16) u24 24) u80 80),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3300 127),(R Z7642 u24 24),(R u65 Z118 65)⟩,⟨(R u84 Z924 84),(R (R Z4414 u62 62) u126 126),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1629 u16 16),Z5278,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u109 Z2359 109),Z6858,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z292,Z3505,Z292,Z292⟩,⟨Z1124,(R (R Z4714 u62 62) u126 126),Z1124,Z1124⟩,⟨Z1845,(R (R Z5575 u62 62) u126 126),Z1845,Z1845⟩,⟨(R u49 Z2577 49),Z7089,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3735,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),Z4911,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2019 103),Z5768,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2791,(R Z7332 u24 24),Z2791,Z2791⟩⟩,⟨⟨Z567,Z4070,Z567,Z567⟩,⟨Z1451,Z5129,Z1451,Z1451⟩,⟨Z2187,(R Z6471 u24 24),Z2187,Z2187⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7447 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R u124 Z3032 124) 127),(R (R Z7478 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4144,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z5181 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2272 108),Z6768,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨Z176,Z3352,Z7697,Z176⟩,⟨Z979,Z4499,Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5436,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z332,Z3586,Z332,Z332⟩,⟨Z1167,Z4771,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5633,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2628,(R (R Z7201 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z499,Z3821,Z499,Z499⟩,⟨Z1356,(R (R Z4989 u62 62) u126 126),Z1356,Z1356⟩,⟨(R u103 Z2058 103),(R (R Z6042 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2842,(R (R Z7398 u16 16) u80 80),Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 (R u108 Z3090 108) 124),(R Z7502 u24 24),(R u1 Z42 1)⟩,⟨Z722,Z4206,Z722,Z722⟩,⟨(R u29 Z1508 29),Z5228,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z6791 u16 16) u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3430,Z7743,(R u65 Z232 65)⟩,⟨(R u84 Z1031 84),Z4555,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1762,(R (R Z5492 u62 62) u126 126),Z1762,Z1762⟩,⟨(R u113 Z2515 113),Z6987,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z360,Z3632,Z360,Z360⟩,⟨Z1199,(R (R Z4824 u62 62) u126 126),Z1199,Z1199⟩,⟨Z1947,Z5693,Z1947,Z1947⟩,⟨(R u49 Z2682 49),Z7269,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z531,Z3856,Z531,Z531⟩,⟨Z1402,(R (R Z5049 u62 62) u126 126),Z1402,Z1402⟩,⟨(R u45 Z2084 45),Z6291,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2870,(R (R Z7415 u16 16) u80 80),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R Z7567 u24 24),(R u1 Z90 1)⟩,⟨Z883,Z4334,Z883,Z883⟩,⟨(R u93 Z1581 93),Z5254,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2322 109),Z6839,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z277,Z3465,Z7803,Z277⟩,⟨(R u93 Z1077 93),(R (R Z4667 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1819,Z5537,Z1819,Z1819⟩,⟨(R u113 Z2550 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3677,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1244 84),Z4861,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1973,(R (R Z5723 u62 62) u126 126),Z1973,Z1973⟩,⟨Z2770,(R Z7308 u24 24),Z2770,Z2770⟩⟩,⟨⟨Z554,Z4030,Z554,Z554⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5100 u62 62) u126 126),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u108 Z2165 108),(R (R Z6331 u16 16) u80 80),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2927 113),(R (R (R Z7433 u16 16) u24 24) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3310,(R Z7650 u24 24),(R u65 Z128 65)⟩,⟨Z928,Z4426,Z928,Z928⟩,⟨Z1637,Z5292,Z1637,Z1637⟩,⟨(R Z2381 u126 126),Z6869,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z296,Z3531,Z296,Z296⟩,⟨Z1133,Z4734,Z1133,Z1133⟩,⟨(R u108 Z1849 108),Z5589,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2587 49),Z7147,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z471,Z3759,Z471,Z471⟩,⟨Z1309,Z4924,Z1309,Z1309⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z5777 u62 62) u126 126),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u127 Z2815 127),Z7344,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z586 u16 16),Z4078,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u124 Z1455 124),Z5139,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2211 u44 44),Z6551,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z2987 124),(R (R Z7452 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 Z3044 127),(R (R Z7482 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4155,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z5209,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6773,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩⟩,⟨⟨(R u84 Z181 84),Z3375,Z7707,(R u84 Z181 84)⟩,⟨(R u84 Z1017 84),(R (R Z4508 u62 62) u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1736,Z5448,Z1736,Z1736⟩,⟨(R u49 Z2496 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3593,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1172 u24 24),Z4775,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5643,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7228 u24 24),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z504,Z3829,Z504,Z504⟩,⟨Z1360,Z5003,Z1360,Z1360⟩,⟨(R u103 Z2063 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2848,(R (R Z7402 u16 16) u80 80),Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3096 124),(R Z7508 u24 24),(R u65 Z62 65)⟩,⟨(R Z747 u16 16),Z4212,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5233 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2299 45),Z6813,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z249,Z3437,Z7756,Z249⟩,⟨(R u84 Z1035 84),(R (R Z4583 u62 62) u126 126),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1786 u39 39),(R (R Z5504 u62 62) u126 126),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2519 113),Z7015,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3642,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1231,Z4834,Z1231,Z1231⟩,⟨Z1954,(R (R Z5700 u62 62) u126 126),Z1954,Z1954⟩,⟨(R u113 Z2720 113),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z537,Z3868,Z537,Z537⟩,⟨Z1409,Z5061,Z1409,Z1409⟩,⟨(R u109 Z2115 109),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2881,(R (R Z7420 u16 16) u80 80),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3284,Z7587,(R u1 Z100 1)⟩,⟨(R Z905 u20 20),Z4372,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1591 93),Z5261,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2330 45),Z6844,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z284,Z3491,Z7811,Z284⟩,⟨Z1095,Z4680,Z1095,Z1095⟩,⟨Z1825,Z5547,Z1825,Z1825⟩,⟨(R u113 Z2554 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3710,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1251,Z4872,Z1251,Z1251⟩,⟨(R u103 Z2004 103),(R (R Z5741 u62 62) u126 126),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2779,Z7314,Z2779,Z2779⟩⟩,⟨⟨Z558,(R (R Z4043 u62 62) u126 126),Z558,Z558⟩,⟨Z1442,Z5115,Z1442,Z1442⟩,⟨(R u108 Z2173 108),(R (R Z6343 u16 16) u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z2942 u125 125),(R (R Z7438 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨Z141,Z3320,(R Z7662 u24 24),Z141⟩,⟨Z953,Z4448,Z953,Z953⟩,⟨Z1654,Z5299,Z1654,Z1654⟩,⟨Z2435,Z6877,Z2435,Z2435⟩⟩,⟨⟨Z300,Z3538,Z300,Z300⟩,⟨Z1137,Z4747,Z1137,Z1137⟩,⟨Z1854,Z5599,Z1854,Z1854⟩,⟨(R u49 Z2591 49),Z7180,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z477,Z3763,Z477,Z477⟩,⟨Z1321,Z4933,Z1321,Z1321⟩,⟨Z2041,(R (R Z5805 u62 62) u126 126),Z2041,Z2041⟩,⟨Z2820,Z7354,Z2820,Z2820⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4087,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5144,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u108 Z2217 108),Z6723,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3015,(R (R Z7457 u16 16) u80 80),Z3015,Z3015⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38072 ok38072)
