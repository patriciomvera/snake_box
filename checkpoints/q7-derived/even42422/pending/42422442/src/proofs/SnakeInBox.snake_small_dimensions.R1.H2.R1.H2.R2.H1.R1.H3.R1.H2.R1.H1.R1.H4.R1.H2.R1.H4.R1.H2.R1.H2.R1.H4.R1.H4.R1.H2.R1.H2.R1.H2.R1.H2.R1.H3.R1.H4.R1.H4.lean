import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s34561 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440941) (lf 8560027923010472411158) (lf 155653)) (node (lf 999903581552459926) (lf 1144026465739309080) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 138553499238486) (lf 17114325151) (lf 17114325151)) (node (lf 1827031) (lf 6789068426640514777096) (lf 1827031) (lf 1827031))) (node (node (lf 10268778631) (lf 3449251) (lf 1098979471933243424) (lf 10268778631)) (node (lf 1044936280432230536) (lf 7379472335485979164702) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13490512069) (lf 882790748645785614) (lf 13490512069) (lf 13490512069)) (node (lf 16577781927) (lf 8560181037701221892104) (lf 16577781927) (lf 16577781927))) (node (node (lf 5436088333) (lf 139648580476958) (lf 8707691956389057855526) (lf 5436088333)) (node (lf 1450033) (lf 7822338316140471222316) (lf 1450033) (lf 1450033)) (node (lf 1071978771065159878) (lf 138005084799008) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 663601) (lf 9076689873965052117004) (lf 663601) (lf 663601))) (node (node (lf 100615985488019) (lf 954875276826345539) (lf 8781587036667273412678) (lf 100615985488019)) (node (lf 3825639449) (lf 1144031965176578100) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 1130517868833275972) (lf 135804116164807) (lf 135804116164807)) (node (lf 1139548161054572732) (lf 9003074035555431710734) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 8707745990788493377558) (lf 7158066364012550996100)) (node (lf 10773348927599370608674) (lf 6641602571436743295004) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1663171) (lf 747682759421771784) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 8707538817509052563464) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 900827138058944536) (lf 1098992666072973344) (lf 1155085)) (node (lf 59926672416781) (lf 1135007172259135518) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027399305) (lf 1130500273425743892) (lf 14027399305) (lf 14027399305)) (node (lf 1941613) (lf 9003083039456151584776) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 105564793757742) (lf 8560172052492199690288) (lf 14161191059)) (node (lf 16308953267) (lf 1135006073821233198) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 1071946881670430756) (lf 5839167571) (lf 5839167571)) (node (lf 13724904574675183108148) (lf 6493929531958414721038) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31338296188951) (lf 17047486531) (lf 9076861061328427384936) (lf 31338296188951)) (node (lf 516147) (lf 1144030865799151670) (lf 516147) (lf 516147)) (node (lf 123159665344664) (lf 1130534361642156102) (lf 123159665344664) (lf 123159665344664)) (node (lf 3514795) (lf 1062930883167911956) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 828752495148040224) (lf 11074117765)) (node (lf 10847144912193109418018) (lf 1135006072613273628) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412634141899923931268) (lf 1071941932593037320) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 6789140484234552836104) (lf 7315693605) (lf 7315693605))) (node (node (lf 918820095354028164) (lf 105563585798172) (lf 7231916400593078714404) (lf 918820095354028164)) (node (lf 130304007577741) (lf 1144026466141962270) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947084) (lf 792718756635082774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 8707538819708075819020) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86321931657349) (lf 139650056871988) (lf 9002893914660080746552) (lf 86321931657349)) (node (lf 134702591025301) (lf 1135017068937674798) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509764628) (lf 828759098861748272) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 140204310421719) (lf 6125057700878335901710) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12416393365) (lf 1144001176971493400) (lf 12416393365) (lf 12416393365)) (node (lf 2056371) (lf 139651668508748) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 1130537662727225452) (lf 2056413) (lf 2056413)) (node (lf 3277079) (lf 8560117993903508357140) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 1107976775717404704) (lf 9597689991)) (node (lf 15637880999) (lf 1008916278163341340) (lf 15637880999) (lf 15637880999)) (node (lf 8486466154191170060422) (lf 882790748511567884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 8707655911099364409352) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745353871) (lf 139648446259228) (lf 8560181053094384680996) (lf 11745353871)) (node (lf 91277957943850287122169894) (lf 7822230229749414133804) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 138000520839200) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976881) (lf 7674584201973245181964) (lf 7449976881) (lf 7449976881))) (node (node (lf 30238247673875) (lf 15033958563) (lf 8560181070686570725444) (lf 30238247673875)) (node (lf 135802102669491) (lf 900825490670551092) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002017000365523092) (lf 1130538758212337712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974905) (lf 7305739393590442262542) (lf 974905) (lf 974905))) (node (node (lf 85837127663780156267462668) (lf 1008906382290108440) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 1144031966518755400) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 6051171642093026263048) (lf 15101305045) (lf 15101305045)) (node (lf 3473695) (lf 9076861015148939018260) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3408175) (lf 7305703369191469744150) (lf 1204357)) (node (lf 2214846493) (lf 1144031963297529880) (lf 2214846493) (lf 2214846493)) (node (lf 869299194305118384) (lf 698134917183275016) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1826975) (lf 8559955857719852957704) (lf 1826975) (lf 1826975))) (node (node (lf 13490135177) (lf 3383707) (lf 1044942872669356064) (lf 13490135177)) (node (lf 3154468875) (lf 1144008873955655710) (lf 3154468875) (lf 3154468875)) (node (lf 128107132035271) (lf 1044920335231418382) (lf 128107132035271) (lf 128107132035271)) (node (lf 860263) (lf 9076689871766028861448) (lf 860263) (lf 860263))) (node (node (lf 5436219401) (lf 105564660326444) (lf 9002947947960004640806) (lf 5436219401)) (node (lf 401453) (lf 1144026467081486380) (lf 401453) (lf 401453)) (node (lf 1071978771065127054) (lf 138005219033120) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 111830139851395719213236274) (lf 9002947933666353479692) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 118209782210711) (lf 139651667558467) (lf 9003056051943247773766) (lf 118209782210711)) (node (lf 101717107974297) (lf 900825490804768822) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 1062957274601717828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1148555360443547838) (lf 7305586274501646270484) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2483101701) (lf 3473723) (lf 8707754997987748134934) (lf 2483101701)) (node (lf 12148121765) (lf 7895981168451274506268) (lf 12148121765) (lf 12148121765)) (node (lf 42336097181701) (lf 828747552714588168) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990891) (lf 792708304429383688) (lf 1990891) (lf 1990891))) (node (node (lf 3020136461) (lf 963853888912908312) (lf 1099005860212703264) (lf 3020136461)) (node (lf 90673421238059478307651620) (lf 954868684722700318) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679563) (lf 891797948303196180) (lf 1679563) (lf 1679563)) (node (lf 13429720636300764741676) (lf 6051171644292049518604) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1220629) (lf 123156979630115) (lf 7674737344151785357360) (lf 1220629)) (node (lf 29140480991253) (lf 7527091332868290822190) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309199059) (lf 882796796832153638) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461493) (lf 738668406630514702) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31337759285257) (lf 17047716035) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558540946620442) (lf 139653010604086) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 1130531063778312272) (lf 778333) (lf 778333)) (node (lf 3211529) (lf 7231862348601457147924) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 1044925280483049504) (lf 13221798021)) (node (lf 11745419399) (lf 1008906382558543900) (lf 11745419399) (lf 11745419399)) (node (lf 56630687899719) (lf 1130538755527983112) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906709733) (lf 8781388844198808289288) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828892453707908) (lf 918823944650850332) (lf 9002803831672416895012) (lf 918828892453707908)) (node (lf 8707709976289488486564) (lf 1135024764445442078) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 1130511268676403222) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 792710503452639244) (lf 7449927727) (lf 7449927727))) (node (node (lf 117110136316053) (lf 139650191876150) (lf 8707755016679445807160) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 1144026467215704110) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 891809493645049904) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310192311) (lf 7305649321597894688782) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 253979) (lf 1135001674298261528) (lf 253979) (lf 253979)) (node (lf 9224227824150015983770) (lf 123159665180758) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056415) (lf 5239505895649074839560) (lf 2056415) (lf 2056415)) (node (lf 3473689) (lf 9076680871163843870740) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10134610055) (lf 3195235) (lf 936845484885409824) (lf 10134610055)) (node (lf 15637815461) (lf 7896125283639350624284) (lf 15637815461) (lf 15637815461)) (node (lf 40136939708425) (lf 1044920335097200652) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 7305739390291907379208) (lf 7986798663) (lf 7986798663))) (node (node (lf 3288457229) (lf 105563720015902) (lf 8707800041680603316260) (lf 3288457229)) (node (lf 97318524510351) (lf 1144014372453400620) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966988999) (lf 138001057775648) (lf 14966988999) (lf 14966988999)) (node (lf 909393) (lf 8560081960708442816524) (lf 909393) (lf 909393))) (node (node (lf 47832447000599) (lf 16913006659) (lf 8560226106682844512324) (lf 47832447000599)) (node (lf 135802102669463) (lf 138551351476276) (lf 135802102669463) (lf 135802102669463)) (node (lf 12617996332616565440534) (lf 936849887965347896) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7852597305) (lf 7674728318260832927758) (lf 7852597305) (lf 7852597305))) (node (node (lf 990878240020267148) (lf 954868684320047128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309039) (lf 1008922878454431820) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 7305550239107557474312) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 828744798566613014) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 9076590800270807924758) (lf 1204359)) (node (lf 319523) (lf 6346391615862070296604) (lf 319523) (lf 319523)) (node (lf 106115624272048) (lf 698139315229851656) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958095056) (lf 9076464691784659927048) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5033287691) (lf 878288798956634136) (lf 936857579513495584) (lf 5033287691)) (node (lf 15772000427) (lf 864790095105261598) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 1130534357884059662) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108541542600) (lf 9002947931467330224136) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10035389090458612383756) (lf 123156846370860) (lf 9076861025044543668262) (lf 10035389090458612383756)) (node (lf 12953460909) (lf 1008923975818592300) (lf 12953460909) (lf 12953460909)) (node (lf 663629) (lf 882795697320525860) (lf 663629) (lf 663629)) (node (lf 16577880275) (lf 9003074034455920082956) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026202252887867526) (lf 139652204494915) (lf 8707908152260916215888) (lf 7896026202252887867526)) (node (lf 12953526453) (lf 123158188703798) (lf 12953526453) (lf 12953526453)) (node (lf 15101255881) (lf 1130537660042870852) (lf 15101255881) (lf 15101255881)) (node (lf 3187075) (lf 738671705165398036) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 9002947939163911618582) (lf 2483200005)) (node (lf 15369412773) (lf 864786796436111388) (lf 15369412773) (lf 15369412773)) (node (lf 97926681115941660810297348) (lf 891797947497889800) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 936823494652723208) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049483) (lf 139648177823768) (lf 1099009158747635744) (lf 95118293049483)) (node (lf 97318390292645) (lf 139650862923806) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 1130531059751780372) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 7674485122781442850828) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46731190542357) (lf 138550143377454) (lf 9076689893756261417008) (lf 46731190542357)) (node (lf 64325255864341) (lf 1144014372587618350) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309182611) (lf 936839992360697894) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513980596) (lf 882783596853854222) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10330428900450345582600) (lf 7895909108658213191704) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1548443) (lf 963880284305670216) (lf 1548443) (lf 1548443)) (node (lf 778323) (lf 1130538760359821392) (lf 778323) (lf 778323)) (node (lf 3375377) (lf 7305703368091958116372) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1543577607) (lf 3391829) (lf 792724797103849504) (lf 1543577607)) (node (lf 11879637157) (lf 918839887569453084) (lf 11879637157) (lf 11879637157)) (node (lf 98531217821732469624815622) (lf 85221546655756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 7674593206973476683784) (lf 16443613413) (lf 16443613413))) (node (node (lf 3154370575) (lf 954848888547205148) (lf 7674674287159932289060) (lf 3154370575)) (node (lf 8707709976289488437388) (lf 139654889455646) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 1062934734277804054) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 936825693675978764) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136283269) (lf 109964048269379) (lf 8707800052675719594040) (lf 117110136283269)) (node (lf 1499191) (lf 1135024765519183918) (lf 1499191) (lf 1499191)) (node (lf 16443482325) (lf 1044931880975925296) (lf 16443482325) (lf 16443482325)) (node (lf 1144050111280234678) (lf 9076536752677232869390) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1269907) (lf 1008901984243531800) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 17047486656) (lf 4094009373) (lf 4094009373)) (node (lf 1728667) (lf 7674476113383164837896) (lf 1728667) (lf 1728667)) (node (lf 3391773) (lf 9076689878363098628116) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 1098975073886666784) (lf 13355901063)) (node (lf 12416589961) (lf 1008922875233206300) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874309) (lf 1098963530625744908) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 9002839845076273135624) (lf 16040927463) (lf 16040927463))) (node (node (lf 5435940873) (lf 918823944785068062) (lf 8707908128071660404772) (lf 5435940873)) (node (lf 131403384971407) (lf 963875884916981804) (lf 131403384971407) (lf 131403384971407)) (node (lf 14966988943) (lf 138001997414432) (lf 14966988943) (lf 14966988943)) (node (lf 7315726417) (lf 7305739392490930634764) (lf 7315726417) (lf 7315726417))) (node (node (lf 84023517438318590189256710) (lf 17047249088) (lf 9076734940747651481668) (lf 84023517438318590189256710)) (node (lf 9076653869361651925142) (lf 7896107282434980642868) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134471) (lf 1130533261190987832) (lf 14430134471) (lf 14430134471)) (node (lf 2072827) (lf 9076680867865308987406) (lf 2072827) (lf 2072827))) (node (node (lf 1302559) (lf 139650862874648) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 1144031966787190860) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 8781289765007005958152) (lf 14832738461) (lf 14832738461)) (node (lf 3326245) (lf 1044917583901622294) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335435) (lf 3506485) (lf 8560117995003019984918) (lf 1335435)) (node (lf 1466531) (lf 7895918118056491204636) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 85221278220296) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 6789077433839769534472) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 105564056256536) (lf 1098987168514752544) (lf 11476787339)) (node (lf 24741897609229) (lf 1144013272002232350) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012101) (lf 137998641659924) (lf 15638012101) (lf 15638012101)) (node (lf 15906726059) (lf 9076842994153359736840) (lf 15906726059) (lf 15906726059))) (node (node (lf 1543675923) (lf 139649520787500) (lf 8707691961886615994416) (lf 1543675923)) (node (lf 12282405043) (lf 139653010522156) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 1130517866685792292) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 6493920524759159963662) (lf 2007157) (lf 2007157))) (node (node (lf 18143619768341) (lf 16913268899) (lf 9076861048134287851600) (lf 18143619768341)) (node (lf 864792845495992472) (lf 1135017069474545718) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101239449) (lf 1044943975603830854) (lf 15101239449) (lf 15101239449)) (node (lf 3326211) (lf 882786895388737556) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 9076843001849941131286) (lf 10000343173)) (node (lf 1368103) (lf 864790094971043868) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 1044920334828765192) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 1098953083653980168) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093893) (lf 783715955829489692) (lf 7231871364596804927524) (lf 112710479093893)) (node (lf 130303739125901) (lf 1135017067863932958) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 1130537656821645332) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598604) (lf 8559955859918876213260) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 86321931657363) (lf 123157383241780) (lf 7305793459875714990136) (lf 86321931657363)) (node (lf 101716973740181) (lf 963875885051199534) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262509879364) (lf 1062940781927301158) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1135041811574325428) (lf 1062927584633028622) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10268893321) (lf 864778000074522648) (lf 10268893321) (lf 10268893321)) (node (lf 1564827) (lf 954875284074168396) (lf 1564827) (lf 1564827)) (node (lf 104576584825608356753915930) (lf 1130537662458789992) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3358995) (lf 9002803822876323872788) (lf 3358995) (lf 3358995)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 936839987327189024) (lf 4764852231)) (node (lf 12416589991) (lf 138551351279644) (lf 12416589991) (lf 12416589991)) (node (lf 13490512007) (lf 1130494775330652172) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 7231916385199915925512) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222795) (lf 138549405122588) (lf 7674728330355460833316) (lf 11745222795)) (node (lf 61026184060943) (lf 1144009974406823980) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886822541) (lf 90170355646496) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 1098955282677235724) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230218758660702340) (lf 112163273834572) (lf 9076843020541638803512) (lf 7822230218758660702340)) (node (lf 30239992635415) (lf 139654889586734) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443416725) (lf 1071953478740197424) (lf 16443416725) (lf 16443416725)) (node (lf 974965) (lf 7674638246268285353998) (lf 974965) (lf 974965))) (node (node (lf 85835946946058649289785356) (lf 7379508360984463310872) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980123837) (lf 1144026468960534600) (lf 16980123837) (lf 16980123837)) (node (lf 1810525) (lf 9076428662987640897544) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 9076734914359372414996) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1677795335) (lf 3482023) (lf 936849882931986464) (lf 1677795335)) (node (lf 828759099600830600) (lf 1144031963565965340) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12101532530700077023300) (lf 137998239006734) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16577847527) (lf 8707745983091911983112) (lf 16577847527) (lf 16577847527))) (node (node (lf 2214699017) (lf 138549405138974) (lf 8560081975002093977638) (lf 2214699017)) (node (lf 8781442908838841073806) (lf 7527172396562072010796) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040681615) (lf 129752774836256) (lf 16040681615) (lf 16040681615)) (node (lf 7315529777) (lf 8781478918390379118604) (lf 7315529777) (lf 7315529777))) (node (node (lf 87421443301511) (lf 138551888207944) (lf 9076861041537218084932) (lf 87421443301511)) (node (lf 1515577) (lf 1135019268363616308) (lf 1515577) (lf 1515577)) (node (lf 14967038103) (lf 891820488761327684) (lf 14967038103) (lf 14967038103)) (node (lf 139104664527069) (lf 9076689875064563744782) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86441664369572614550798358) (lf 1135017067461279768) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819292319) (lf 1144031967324061780) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 666607513789169672) (lf 15101321431) (lf 15101321431)) (node (lf 3309863) (lf 6493992586751244533782) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 9076536757075279380502) (lf 77978150488493595035746308)) (node (lf 999903581552459918) (lf 1135023664531144728) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9371810785588483047582) (lf 139653010866262) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587351) (lf 7231790284410349322248) (lf 17114587351) (lf 17114587351))) (node (node (lf 13490004103) (lf 3187075) (lf 1107986671322202144) (lf 13490004103)) (node (lf 1044936280432214152) (lf 7527046288075924013086) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128106595147973) (lf 882783600545136654) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 8707754990291166740488) (lf 15503777959) (lf 15503777959))) (node (node (lf 5436219405) (lf 783720904101576748) (lf 7674728331454972461094) (lf 5436219405)) (node (lf 3288719405) (lf 7896125292435443646508) (lf 3288719405) (lf 3288719405)) (node (lf 999913480043151502) (lf 135247849324571) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13577299093589848621104) (lf 8560226075896518934540) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 118208171532435) (lf 138552156643404) (lf 9002947965552190685254) (lf 118208171532435)) (node (lf 1405154423445291032) (lf 138553498959924) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 118211661586583) (lf 1044942876092203076) (lf 118211661586583) (lf 118211661586583)) (node (lf 1139548160517701820) (lf 9076861011850404134926) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1089541) (lf 3277113) (lf 9076680872263355498518) (lf 1089541)) (node (lf 10773348923200854310916) (lf 864785696924467228) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1728707) (lf 1130494775062216712) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 8781325793804024987656) (lf 1990887) (lf 1990887))) (node (node (lf 1946263563) (lf 918817891968114712) (lf 1107999865461932064) (lf 1946263563)) (node (lf 59927477723173) (lf 1144014371513876510) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035209) (lf 1130504671472320532) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742797) (lf 9076870015751124008968) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013723795) (lf 900827139535339566) (lf 8707746005082144538672) (lf 12013723795)) (node (lf 8929043885775664726162) (lf 1144013273075974190) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7718215763) (lf 792724804284579878) (lf 7718215763) (lf 7718215763)) (node (lf 139104664576213) (lf 7231799294908138962958) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759301641) (lf 17047486659) (lf 9003083094431732973676) (lf 31337759301641)) (node (lf 516139) (lf 1135024766056054838) (lf 516139) (lf 516139)) (node (lf 117661972889752) (lf 1130537660177088582) (lf 117661972889752) (lf 117661972889752)) (node (lf 3547567) (lf 1098959680723746836) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3408201) (lf 882795691481792544) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 1144013271868014620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670170696942895236) (lf 1130534357481406472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 7305649318299359805448) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891447050372) (lf 107215269888028) (lf 7305703376888051138596) (lf 918828891447050372)) (node (lf 130304812884133) (lf 1008922875367424030) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114897932) (lf 792716006044074006) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413527748780) (lf 9076473701182937939980) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 99516339658901) (lf 105565330628662) (lf 9076680890955053170744) (lf 99516339658901)) (node (lf 134702322458773) (lf 1144024268192415790) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916741) (lf 1130504673351368752) (lf 14295916741) (lf 14295916741)) (node (lf 140204310421687) (lf 6493992582353198022670) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12416393353) (lf 864785696656031768) (lf 12416393353) (lf 12416393353)) (node (lf 1400987) (lf 123159530963028) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 1108015261108060268) (lf 1810587) (lf 1810587)) (node (lf 3375385) (lf 8707691946493453205524) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 828759092217905184) (lf 10134560903)) (node (lf 15637733513) (lf 1135017067729715228) (lf 15637733513) (lf 15637733513)) (node (lf 1646665) (lf 1130511268005314572) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 9002803816279254106120) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206178758790) (lf 774708756708950046) (lf 8707755005684329529380) (lf 783713206178758790)) (node (lf 91277957880799342247591950) (lf 1008905284120641580) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027415751) (lf 101158828113947) (lf 14027415751) (lf 14027415751)) (node (lf 909417) (lf 8560027917512914272268) (lf 909417) (lf 909417))) (node (node (lf 47830433718291) (lf 15033958467) (lf 8707755023276515573828) (lf 47830433718291)) (node (lf 105015777091735) (lf 954868686199095348) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761367) (lf 882806692436803640) (lf 1761367) (lf 1761367)) (node (lf 7986815033) (lf 7674674275065304383502) (lf 7986815033) (lf 7986815033))) (node (node (lf 103914386137229) (lf 1144014371111223320) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091053) (lf 138553499123784) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 6493893499862860808200) (lf 15101305037) (lf 15101305037)) (node (lf 3490079) (lf 738672804677025814) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3440943) (lf 7674638250666331865110) (lf 1335429)) (node (lf 2214846489) (lf 138553498730520) (lf 2214846489) (lf 2214846489)) (node (lf 869299194305118384) (lf 1130480481410842632) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114587295) (lf 8707529810309797806088) (lf 17114587295) (lf 17114587295))) (node (node (lf 900803497552822404) (lf 734172511369134104) (lf 1062957271447273504) (lf 900803497552822404)) (node (lf 7181033515) (lf 6715398556030482104350) (lf 7181033515) (lf 7181033515)) (node (lf 114912455614601) (lf 1130531059349127182) (lf 114912455614601) (lf 114912455614601)) (node (lf 860233) (lf 8560226073697495678984) (lf 860233) (lf 860233))) (node (node (lf 5436219425) (lf 107215270019116) (lf 8707908129171172032550) (lf 5436219425)) (node (lf 11879702701) (lf 1008922876306948140) (lf 11879702701) (lf 11879702701)) (node (lf 1071978770662473870) (lf 792723704772952100) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577896691) (lf 9076734909961325903884) (lf 16577896691) (lf 16577896691))) (node (node (lf 6715326495144419672198) (lf 123159530725460) (lf 9076843028238220197958) (lf 6715326495144419672198)) (node (lf 12953526455) (lf 918839889314283574) (lf 12953526455) (lf 12953526455)) (node (lf 15101255893) (lf 1130533261996294212) (lf 15101255893) (lf 15101255893)) (node (lf 1148555359906676926) (lf 8559964871516177481748) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 9076689879462610255894) (lf 4630585349)) (node (lf 11611185285) (lf 1008900885000323100) (lf 11611185285) (lf 11611185285)) (node (lf 55531042086981) (lf 1130504670667014152) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 828737101985218568) (lf 1925315) (lf 1925315))) (node (node (lf 5167620109) (lf 138549405089816) (lf 1108013059601661984) (lf 5167620109)) (node (lf 90673421184014633310388236) (lf 963875883977457694) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980235) (lf 1130512368053829652) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 6493893502061884063756) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 15944596496403) (lf 123156980588590) (lf 8560181059691454447664) (lf 15944596496403)) (node (lf 33538930286629) (lf 7896026214343152943150) (lf 33538930286629) (lf 33538930286629)) (node (lf 14295916691) (lf 1130511269750145062) (lf 14295916691) (lf 14295916691)) (node (lf 139104664330421) (lf 747675606019473422) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 31338296188937) (lf 5829873772398985314328) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564861) (lf 139654889652278) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 1062963871671484496) (lf 761939) (lf 761939)) (node (lf 3293449) (lf 7674584206371291693076) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7231862348606289805445) (lf 3440973) (lf 1062939679260966944) (lf 7231862348606289805445)) (node (lf 15503581351) (lf 1135007172124917788) (lf 15503581351) (lf 15503581351)) (node (lf 47833655336967) (lf 698136016963354636) (lf 47833655336967) (lf 47833655336967)) (node (lf 16443580645) (lf 9002749773083725561864) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 918820090991370268) (lf 9076590807967389319204) (lf 1171471)) (node (lf 8707655931444491223180) (lf 1144031963700183070) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 1130512368188047382) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718443) (lf 828739301008474124) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516339626117) (lf 139650191089718) (lf 9002902921859335503928) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 1008922876441165870) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 1130512369932877872) (lf 117112149942421) (lf 117112149942421)) (node (lf 135805189939383) (lf 7674584203072756809742) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 221203) (lf 1144008873553002520) (lf 221203) (lf 221203)) (node (lf 1548349) (lf 138552827969622) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 630578716770140168) (lf 1826971) (lf 1826971)) (node (lf 3490073) (lf 7674737328758622568468) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 1044931877552914464) (lf 11208351879)) (node (lf 12416491657) (lf 1008918477186629660) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874311) (lf 1130531059214909452) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 7674674271766769500168) (lf 7986798631) (lf 7986798631))) (node (node (lf 5435940877) (lf 107215269904414) (lf 8781587017975575740452) (lf 5435940877)) (node (lf 97318524477583) (lf 900825490133680172) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730823) (lf 107762541953056) (lf 16040730823) (lf 16040730823)) (node (lf 909361) (lf 8707655913298387664908) (lf 909361) (lf 909361))) (node (node (lf 30238650327059) (lf 16913031360) (lf 8707800059272789360708) (lf 30238650327059)) (node (lf 135801968320663) (lf 139650863104052) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248672278) (lf 1130517868027969592) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 860217) (lf 8560172033800502018062) (lf 860217) (lf 860217))) (node (node (lf 990895282651873428) (lf 963875883574804504) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309023) (lf 1135023668020805708) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 7674485120582419595272) (lf 16980353237) (lf 16980353237)) (node (lf 3227941) (lf 882787994900365334) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 7231952421693516349462) (lf 1335431)) (node (lf 1351843) (lf 6641539521041959993372) (lf 1351843) (lf 1351843)) (node (lf 106115490054320) (lf 1130484879457419272) (lf 106115490054320) (lf 106115490054320)) (node (lf 942183) (lf 675614713043927048) (lf 942183) (lf 942183))) (node (node (lf 9597722763) (lf 774708756306296856) (lf 1044943972181000224) (lf 9597722763)) (node (lf 15772016811) (lf 7379508364282998194206) (lf 15772016811) (lf 15772016811)) (node (lf 14027399365) (lf 698140415546802196) (lf 14027399365) (lf 14027399365)) (node (lf 7449976939) (lf 9076734907762302648328) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090458612383752) (lf 123158389948460) (lf 7231952435987167510576) (lf 10035389090458612383752)) (node (lf 105564995961004) (lf 1135024765384966188) (lf 105564995961004) (lf 105564995961004)) (node (lf 663625) (lf 891802896575283236) (lf 663625) (lf 663625)) (node (lf 16577880243) (lf 9076861010750892507148) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026205551489900678) (lf 138552827101251) (lf 9003056057440805912656) (lf 7896026205551489900678)) (node (lf 106115288703129) (lf 138551351492662) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101255833) (lf 1130538759554515012) (lf 15101255833) (lf 15101255833)) (node (lf 3195139) (lf 747678904554356756) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 9076734915458884042774) (lf 4630683653)) (node (lf 99517413499013) (lf 1008901984511967260) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 1130512367248523272) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 1044909887320227848) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479093899) (lf 734173611149213724) (lf 1108016358136594464) (lf 112710479093899)) (node (lf 97318390292621) (lf 7527172388865490616350) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162629) (lf 1062934734143586324) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 8707502790911056789516) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801155093) (lf 139649655005230) (lf 9002947953457562779696) (lf 46732801155093)) (node (lf 64324987297813) (lf 900825490267897902) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 1130517866820010022) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513849524) (lf 891790796242812942) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 84122774184073) (lf 1008892088638734360) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056381) (lf 123158725656648) (lf 2056381) (lf 2056381)) (node (lf 778315) (lf 1062977065811017832) (lf 778315) (lf 778315)) (node (lf 3408145) (lf 7674638249566820237332) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 828753594659684384) (lf 2617319431)) (node (lf 12416508069) (lf 954868684588482588) (lf 12416508069) (lf 12416508069)) (node (lf 12027736550504384708614) (lf 137998104789004) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676933) (lf 8707610875103090622472) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961448981879698046982) (lf 963859940924637212) (lf 8560118002699601379364) (lf 9961448981879698046982)) (node (lf 1433647) (lf 864786797509853228) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1130534358420930582) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452463) (lf 1044912086343483404) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6641530511650192507012) (lf 109964250579016) (lf 9002947957855609290808) (lf 6641530511650192507012)) (node (lf 31339772698647) (lf 1144031964773924910) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832803989) (lf 1130531061630828592) (lf 14832803989) (lf 14832803989)) (node (lf 1112522164304265398) (lf 6494001589552452780046) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269899) (lf 1135002773809905688) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 17047716032) (lf 12953559221) (lf 12953559221)) (node (lf 2056395) (lf 8559919828922833928200) (lf 2056395) (lf 2056395)) (node (lf 3440925) (lf 8560226080294565445652) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 1107982273275625504) (lf 13356032135)) (node (lf 15637881009) (lf 1135023664799580188) (lf 15637881009) (lf 15637881009)) (node (lf 44535120437257) (lf 1130538755796418572) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 7305793433487435923464) (lf 16577798375) (lf 16577798375))) (node (node (lf 3288604687) (lf 918841536971112478) (lf 8781695104366632828964) (lf 3288604687)) (node (lf 131403384938639) (lf 123158188621868) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730767) (lf 114359611818016) (lf 16040730767) (lf 16040730767)) (node (lf 7315726385) (lf 7674674273965792755724) (lf 7315726385) (lf 7315726385))) (node (node (lf 84023517546404981246148614) (lf 918844280247222339) (lf 8707908145663846449220) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 1135017069340327988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577650899) (lf 1130534360702631992) (lf 16577650899) (lf 16577650899)) (node (lf 2089211) (lf 7674737325460087685134) (lf 2089211) (lf 2089211))) (node (node (lf 18144022421519) (lf 7527172385566955733016) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575583) (lf 138553499156556) (lf 12953575583) (lf 12953575583)) (node (lf 16980353181) (lf 9002650693891923230728) (lf 16980353181) (lf 16980353181)) (node (lf 3162407) (lf 1062931982679539734) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597579) (lf 3522869) (lf 7305793441184017317910) (lf 1597579)) (node (lf 1351717) (lf 1008893188418813980) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 137997836353544) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 7231799291609604079624) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 105563317362712) (lf 1107994367903711264) (lf 13624270987)) (node (lf 59926403964965) (lf 864791194616905758) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490495625) (lf 738675560972320788) (lf 13490495625) (lf 13490495625)) (node (lf 16040943819) (lf 8781713103371979554824) (lf 16040943819) (lf 16040943819))) (node (node (lf 82814444134824463330082835) (lf 139651064365100) (lf 9002839867066505691184) (lf 82814444134824463330082835)) (node (lf 12148170899) (lf 139654889570348) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556937) (lf 1044925283906158628) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852679221) (lf 7305577264003856629774) (lf 7852679221) (lf 7852679221))) (node (node (lf 13745439023113) (lf 16913268803) (lf 9076897076931306881104) (lf 13745439023113)) (node (lf 516157) (lf 1144024268729286710) (lf 516157) (lf 516157)) (node (lf 15101141145) (lf 1130531063107223622) (lf 15101141145) (lf 15101141145)) (node (lf 3350935) (lf 891794094777696276) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 9076861016248450646038) (lf 11074084997)) (node (lf 30239724199943) (lf 7379508363183486566428) (lf 30239724199943) (lf 30239724199943)) (node (lf 117111747289221) (lf 1130531058946473992) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 1107960283042938888) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835717) (lf 878297595318222876) (lf 7674593222366639472676) (lf 112711552835717)) (node (lf 97318390243469) (lf 1144024267118673950) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947140) (lf 1130538756333289492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598572) (lf 8707529812508821061644) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 99516071190675) (lf 138550546030644) (lf 7674728341350577111096) (lf 99516071190675)) (node (lf 134702322573461) (lf 123158188638254) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544200348022960848916) (lf 1071947981182058534) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023543) (lf 1071934784021987342) (lf 2023543) (lf 2023543))) (node (node (lf 12416393367) (lf 7379409281792660979736) (lf 12416393367) (lf 12416393367)) (node (lf 2056383) (lf 963882483328925772) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 1130538761970434152) (lf 1827037) (lf 1827037)) (node (lf 3195157) (lf 7231952420594004721684) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617434119) (lf 3408215) (lf 1062940778772611104) (lf 2617434119)) (node (lf 11879637129) (lf 139650862907420) (lf 11879637129) (lf 11879637129)) (node (lf 15503909063) (lf 792718755963994124) (lf 15503909063) (lf 15503909063)) (node (lf 15369543845) (lf 7305703361494888349704) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911367) (lf 138548934631452) (lf 8560172045895129923620) (lf 96217938911367)) (node (lf 34637770711055) (lf 864790096044785708) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 137999715434528) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976937) (lf 1107962482066194444) (lf 7449976937) (lf 7449976937))) (node (node (lf 7822230220957683957892) (lf 116561118134339) (lf 9003074058645175894072) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 864791196093300788) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 1098975076504469552) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913385) (lf 8560081961807954444302) (lf 7986913385) (lf 7986913385))) (node (node (lf 85837127537679366701088780) (lf 1135006072344838168) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685058221) (lf 1135023667752370248) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 5460875831733246869512) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 8707908119275567382548) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133852209159) (lf 3539315) (lf 1044936275599491104) (lf 40133852209159)) (node (lf 1044936280432230564) (lf 138553498763292) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12101424440460528091144) (lf 747682759824424974) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040911047) (lf 9002893888271801679880) (lf 16040911047) (lf 16040911047))) (node (node (lf 3288440841) (lf 138549068849182) (lf 9002803832771928522790) (lf 3288440841)) (node (lf 8781505959783715651726) (lf 7822320301741961707564) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966907023) (lf 138004547862560) (lf 14966907023) (lf 14966907023)) (node (lf 860241) (lf 8560172032700990390284) (lf 860241) (lf 860241))) (node (node (lf 100615985504407) (lf 138551887462467) (lf 9003083072441500418116) (lf 100615985504407)) (node (lf 31339772813337) (lf 1135023666410192948) (lf 31339772813337) (lf 31339772813337)) (node (lf 16577650887) (lf 891820486613844036) (lf 16577650887) (lf 16577650887)) (node (lf 139104664527037) (lf 8560226076996030562318) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86441664369572614550798350) (lf 1144024266716020760) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325175) (lf 138553499222100) (lf 17114325175) (lf 17114325175)) (node (lf 1843423) (lf 6051198663690790535176) (lf 1843423) (lf 1843423)) (node (lf 3326247) (lf 6789140491931134230550) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 1106053) (lf 3506477) (lf 7305658333195195957270) (lf 1106053)) (node (lf 8191210140077751713934) (lf 1144030863785885720) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691389105) (lf 139654889914454) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967038111) (lf 7305577260705321746440) (lf 14967038111) (lf 14967038111))) (node (node (lf 10268778629) (lf 3219847) (lf 891820483057057824) (lf 10268778629)) (node (lf 1400875) (lf 1008900885134540830) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 891797947900542990) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 8781541966586139164680) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288604681) (lf 878297596391964716) (lf 7674737338654227218470) (lf 3288604681)) (node (lf 3288719405) (lf 1008918478260371500) (lf 3288719405) (lf 3288719405)) (node (lf 1071971074081079438) (lf 135250333057056) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1990771) (lf 8707800028486463782924) (lf 1990771) (lf 1990771))) (node (node (lf 100615985488007) (lf 138552155930691) (lf 9076734941847163109446) (lf 100615985488007)) (node (lf 106115288719541) (lf 139653010587700) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164759) (lf 1044942873944719428) (lf 135804116164759) (lf 135804116164759)) (node (lf 9335178535360133824700) (lf 675621310113693716) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 872488965) (lf 3359035) (lf 7674737329858134196246) (lf 872488965)) (node (lf 10773348927598900822020) (lf 7379472334386467536924) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613893) (lf 792718755695558664) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 9076473698983914684424) (lf 1892547) (lf 1892547))) (node (node (lf 3020005387) (lf 918841536568459288) (lf 1062977062656868384) (lf 3020005387)) (node (lf 59926403915789) (lf 900825489194156062) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012041) (lf 882790749048438804) (lf 15638012041) (lf 15638012041)) (node (lf 59930564993069) (lf 9076897037348888281096) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 14161207443) (lf 918829992434565166) (lf 9002893910262034235440) (lf 14161207443)) (node (lf 1482805) (lf 864791195690647598) (lf 1482805) (lf 1482805)) (node (lf 5704933395) (lf 1130500274633703462) (lf 5704933395) (lf 5704933395)) (node (lf 139104664576181) (lf 7305586271203111387150) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 18143619751945) (lf 17047716003) (lf 9076870070726705397868) (lf 18143619751945)) (node (lf 1007679) (lf 1144031965310795830) (lf 1007679) (lf 1007679)) (node (lf 123159665246360) (lf 1130538759688732742) (lf 123159665246360) (lf 123159665246360)) (node (lf 3383707) (lf 1107966880112705556) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 891802890870751264) (lf 11074183301)) (node (lf 10847144912192639614982) (lf 864791194482688028) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 1130537656016338952) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 7674584199774221926408) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828892453707914) (lf 900809546141335580) (lf 7674638258362913259556) (lf 918828892453707914)) (node (lf 130303739076749) (lf 1135023664933797918) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 1130500273559961622) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 738667307118886924) (lf 1957999) (lf 1957999))) (node (node (lf 117108525703317) (lf 107215270101046) (lf 7674737348549831868472) (lf 117108525703317)) (node (lf 6936804533563976614036) (lf 1008918478394589230) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416787) (lf 882802294390292528) (lf 16443416787) (lf 16443416787)) (node (lf 140204310323415) (lf 6789140487533087719438) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 828746454143238280) (lf 7379472332187444281368) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056363) (lf 138552693751892) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 1130538762373087342) (lf 1827027) (lf 1827027)) (node (lf 3408153) (lf 9002839851673342902292) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 882802288551657504) (lf 11208302727)) (node (lf 12416589989) (lf 1144024266984456220) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453701) (lf 891797947766325260) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 9076590792574226530312) (lf 7449927751) (lf 7449927751))) (node (node (lf 1006739465) (lf 810737553727979550) (lf 9002902910864219226148) (lf 1006739465)) (node (lf 91277957943850287122169870) (lf 1135006073687015468) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040730827) (lf 101165472088096) (lf 16040730827) (lf 16040730827)) (node (lf 7449944145) (lf 6789194529629104635916) (lf 7449944145) (lf 7449944145))) (node (node (lf 30238650343447) (lf 15033983168) (lf 9002902928456405270596) (lf 30238650343447)) (node (lf 135802505339063) (lf 963875885453852724) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426780905495) (lf 1130511270958104632) (lf 65426780905495) (lf 65426780905495)) (node (lf 958569) (lf 8707691943194918322190) (lf 958569) (lf 958569))) (node (node (lf 121506572181645) (lf 900825488791502872) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091037) (lf 139653010751560) (lf 16980091037) (lf 16980091037)) (node (lf 16980386013) (lf 6789041405042750504968) (lf 16980386013) (lf 16980386013)) (node (lf 3522847) (lf 747680004065984534) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 8560081966206000955414) (lf 1597573)) (node (lf 2214830105) (lf 139653010358296) (lf 2214830105) (lf 2214830105)) (node (lf 106115624304824) (lf 698136016694919176) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321425) (lf 8781316786604770230280) (lf 15101321425) (lf 15101321425))) (node (node (lf 1138699) (lf 702645109250031640) (lf 1098986069003108384) (lf 1138699)) (node (lf 11745468587) (lf 1135002774212558878) (lf 11745468587) (lf 11745468587)) (node (lf 15638012103) (lf 1062934733740933134) (lf 15638012103) (lf 15638012103)) (node (lf 15638257865) (lf 8707800026287440527368) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035244966473235529736) (lf 918828892922937388) (lf 9076843010646034153510) (lf 10035244966473235529736)) (node (lf 106114751783085) (lf 1135023665873322028) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 1130500274499485732) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 8707908114877520871436) (lf 16443662547) (lf 16443662547))) (node (node (lf 7895918115861830975622) (lf 138552693514324) (lf 9003074066341757288518) (lf 7895918115861830975622)) (node (lf 106115288719513) (lf 954868686333313078) (lf 106115288719513) (lf 106115288719513)) (node (lf 14430150857) (lf 1071964473856475204) (lf 14430150857) (lf 14430150857)) (node (lf 9408965512754617893054) (lf 8707538824106122330132) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 8560226081394077073430) (lf 2483134469)) (node (lf 15369347237) (lf 1135001674566696988) (lf 15369347237) (lf 15369347237)) (node (lf 46734412128261) (lf 882790748243132424) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 882780298318970888) (lf 1925283) (lf 1925283))) (node (node (lf 5167751181) (lf 138548666195992) (lf 1099008059235991584) (lf 5167751181)) (node (lf 90673421238059478307651596) (lf 123158188507166) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1925323) (lf 936833944576983060) (lf 1925323) (lf 1925323)) (node (lf 139104127639725) (lf 6789041407241773760524) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 29138736029715) (lf 123156979802158) (lf 8707755012281399296048) (lf 29138736029715)) (node (lf 31339638464533) (lf 1008906383766503470) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 891803996086911014) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 792711602964267022) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330428900450345598996) (lf 864776900562878488) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1548467) (lf 918844288031883336) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 1130533262801600592) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 6789194534027151147028) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3457357) (lf 1098968476816801824) (lf 1105927)) (node (lf 15503646887) (lf 1144014371379658780) (lf 15503646887) (lf 15503646887)) (node (lf 12027664485213765386246) (lf 698139315498287116) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241477) (lf 6789149491433807593480) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154239499) (lf 918841536836894748) (lf 7231952429390097743908) (lf 3154239499)) (node (lf 8707709976289488486540) (lf 138553498779678) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 936833944711200790) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773485231) (lf 882782497342226444) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670533) (lf 139651064447030) (lf 9076689898154307928120) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 1135023666007539758) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319253) (lf 936845489918836784) (lf 134704470319253) (lf 134704470319253)) (node (lf 1144050111280365782) (lf 8560027918612425900046) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1286299) (lf 864786796167675928) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 139652339597398) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 6493884492663606050824) (lf 1728715) (lf 1728715)) (node (lf 3522841) (lf 8560181044298291658772) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 1062946276330831904) (lf 13355835527)) (node (lf 15637880997) (lf 1135019266753003548) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453641) (lf 1062934733606715404) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 8560117987306438590472) (lf 6912794663) (lf 6912794663))) (node (node (lf 2214715401) (lf 900809546275553310) (lf 9002947946860493013028) (lf 2214715401)) (node (lf 131403519221927) (lf 918839888643194924) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027382927) (lf 138001863180320) (lf 14027382927) (lf 14027382927)) (node (lf 7449747505) (lf 9076590794773249785868) (lf 7449747505) (lf 7449747505))) (node (node (lf 47832447049751) (lf 17047224483) (lf 8781587035567761784900) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 7527172400960118521908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104419007622332438) (lf 1130531062167699512) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007731) (lf 8707745986390446866446) (lf 1007731) (lf 1007731))) (node (node (lf 990895282651873420) (lf 123158188458008) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228243487) (lf 1144030867275546700) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 8559928836122088685576) (lf 14832803997) (lf 14832803997)) (node (lf 3260709) (lf 891795194289324054) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 7305739397988488773654) (lf 1597575)) (node (lf 1368227) (lf 864778000342958108) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 698140414741495816) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 6124994647185017716744) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476770955) (lf 810731500307120152) (lf 1062958370958917664) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 1008905283181117470) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035269) (lf 1130485979774369812) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 8707908112678497615880) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090458612367368) (lf 138550009159724) (lf 7674674293757002055728) (lf 10035389090458612367368)) (node (lf 1466419) (lf 1144031964639707180) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 1130512369127571492) (lf 14027432137) (lf 14027432137)) (node (lf 16309182643) (lf 9076870017950147264524) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026205551422750854) (lf 139652338729027) (lf 9076843033735778336848) (lf 7896026205551422750854)) (node (lf 12416622745) (lf 139650863120438) (lf 12416622745) (lf 12416622745)) (node (lf 14430052505) (lf 936857584546742342) (lf 14430052505) (lf 14430052505)) (node (lf 3219847) (lf 792714901499150356) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 8707908120375079010326) (lf 4630814725)) (node (lf 125906229502117) (lf 1135002774078341148) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 936833943771676680) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 1062924286098145288) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835723) (lf 774708756574732316) (lf 1108019656671526944) (lf 112711552835723)) (node (lf 130304007577771) (lf 7822320294045380313118) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 1071941933398343700) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 666609712812425228) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46732801187861) (lf 105565197197364) (lf 9076843016143592292400) (lf 46732801187861)) (node (lf 93089501971846011145191444) (lf 918839888777412654) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 1044926383417786406) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 936826793187606542) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101715094462613) (lf 1134992878205108248) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564851) (lf 138551888445512) (lf 1564851) (lf 1564851)) (node (lf 1007711) (lf 1130533264412213352) (lf 1007711) (lf 1007711)) (node (lf 3440913) (lf 8560081965106489327636) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4764803079) (lf 3473749) (lf 882796790993436704) (lf 4764803079)) (node (lf 11208532105) (lf 963875883843239964) (lf 11208532105) (lf 11208532105)) (node (lf 14430052551) (lf 738675560435449868) (lf 14430052551) (lf 14430052551)) (node (lf 15906676901) (lf 9002758780282980319240) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911371) (lf 123156242333724) (lf 8707691955289546227748) (lf 96217938911371)) (node (lf 26941189316623) (lf 1008901985585709100) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 1130537656955863062) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 1062926485121400844) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822122132367603810436) (lf 112163072270412) (lf 9076734934150581715000) (lf 7822122132367603810436)) (node (lf 65424767508519) (lf 138553498910766) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443416773) (lf 1062946279485440048) (lf 16443416773) (lf 16443416773)) (node (lf 1144050110474928310) (lf 6789194530728616263694) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1286173) (lf 1144009973064646680) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 7822338331533634011208) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 8707493781512778776584) (lf 1663131) (lf 1663131)) (node (lf 3473693) (lf 8707800032884510294036) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7305658333200028598407) (lf 3408241) (lf 882806686598234144) (lf 7305658333200028598407)) (node (lf 15637815433) (lf 1144030864054321180) (lf 15637815433) (lf 15637815433)) (node (lf 57729259970569) (lf 85221680873486) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 7674728314962298044424) (lf 15638257863) (lf 15638257863))) (node (node (lf 5436088335) (lf 123156242350110) (lf 9076843009546522525732) (lf 5436088335)) (node (lf 7010555477762724118670) (lf 138551351410732) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040681671) (lf 127553751547936) (lf 16040681671) (lf 16040681671)) (node (lf 893009) (lf 8560117989505461846028) (lf 893009) (lf 893009))) (node (node (lf 87421443301523) (lf 918844288233209928) (lf 9076843027138708570180) (lf 87421443301523)) (node (lf 9076653869361651826838) (lf 1144024268595068980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134423) (lf 1130537659237564472) (lf 14430134423) (lf 14430134423)) (node (lf 2056435) (lf 8560181040999756775438) (lf 2056435) (lf 2056435))) (node (node (lf 86440483642843358226989070) (lf 7822320290746845429784) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 17114341567) (lf 139653010784332) (lf 17114341567) (lf 17114341567)) (node (lf 1826911) (lf 9076437670186895654920) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 1098960780235374614) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 7674728322658879438870) (lf 1335443)) (node (lf 29140078338053) (lf 1134993977985187868) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 738675560167014408) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 7305586267904576503816) (lf 1876163) (lf 1876163))) (node (node (lf 13624500363) (lf 107215269855256) (lf 1044949469739221024) (lf 13624500363)) (node (lf 26941055082509) (lf 7379517371482252951582) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 1130494775867523092) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 9003074032256896827400) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 810743601377476654) (lf 7305793455477668479024) (lf 10134659219)) (node (lf 16308936883) (lf 864790096179003438) (lf 16308936883) (lf 16308936883)) (node (lf 123159329734856) (lf 1130531060825522212) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852564533) (lf 675618011578810382) (lf 7852564533) (lf 7852564533))) (node (node (lf 31337759301653) (lf 16913268931) (lf 8781713156148537688168) (lf 31337759301653)) (node (lf 499763) (lf 1144026467752575030) (lf 499763) (lf 499763)) (node (lf 123159665344712) (lf 1062958374113345606) (lf 123159665344712) (lf 123159665344712)) (node (lf 3449251) (lf 936830091722489876) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 747687700647411744) (lf 13221568645)) (node (lf 56628540203047) (lf 7527082315773431414812) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172896167502018) (lf 1062934733338279944) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 6125057697579801018376) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552966797) (lf 810737553593761820) (lf 8560036937906308562980) (lf 112711552966797)) (node (lf 130304007577765) (lf 1008918477320847390) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344237589254090412032012) (lf 85222217744406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 9002677717688710758412) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516339626131) (lf 138550545244212) (lf 8560172056890246201400) (lf 99516339626131)) (node (lf 103916265447573) (lf 138551351427118) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879316) (lf 1130537658029604902) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986798647) (lf 1098956382188863502) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715094446217) (lf 1008893188150378520) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466539) (lf 123158994092108) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 1071986464089030764) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 7305739396888977145876) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 1071947978161569824) (lf 4764917767)) (node (lf 15637815463) (lf 7527172387765978988572) (lf 15637815463) (lf 15637815463)) (node (lf 14430036103) (lf 828747552983023628) (lf 14430036103) (lf 14430036103)) (node (lf 1892455) (lf 7674638242969750470664) (lf 1892455) (lf 1892455))) (node (node (lf 10671480967) (lf 138551552606236) (lf 8707745998485074772004) (lf 10671480967)) (node (lf 61026049777679) (lf 7379508371979579588652) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 91269867290656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909421) (lf 6493992581253686394892) (lf 909421) (lf 909421))) (node (node (lf 7822230220957885309060) (lf 117660629778499) (lf 9076861034940148318264) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 1135007173735530548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 1130537658700693552) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913337) (lf 9076590795872761413646) (lf 7986913337) (lf 7986913337))) (node (node (lf 85837127663781805736280084) (lf 864791194214252568) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685058205) (lf 1144030867007111240) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 5534662808028219293704) (lf 6241820701) (lf 6241820701)) (node (lf 3408159) (lf 9003056024455457079316) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4899151881) (lf 3277173) (lf 1062950674377408544) (lf 4899151881)) (node (lf 1044931881714614408) (lf 139653010391068) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12101532530700077006856) (lf 792718756098211854) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040911015) (lf 9076680864566774104072) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435924489) (lf 138551552622622) (lf 9076590809066900946982) (lf 5435924489)) (node (lf 8781505959783715618958) (lf 1135017068803457068) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040648847) (lf 130852286480416) (lf 16040648847) (lf 16040648847)) (node (lf 860209) (lf 9076680866765797359628) (lf 860209) (lf 860209))) (node (node (lf 118208171548823) (lf 138551888470088) (lf 8560226107782356140102) (lf 118208171548823)) (node (lf 3825655861) (lf 1144030865664933940) (lf 3825655861) (lf 3825655861)) (node (lf 14430036119) (lf 1130512371275055172) (lf 14430036119) (lf 14430036119)) (node (lf 1139548161054703836) (lf 8707908115977032499214) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 86441664369572064459407374) (lf 1008918476918194200) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 139653010849876) (lf 12819226783) (lf 12819226783)) (node (lf 17114603743) (lf 6124985639985762959368) (lf 17114603743) (lf 17114603743)) (node (lf 3375405) (lf 7231862349700968775702) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 1138821) (lf 3359023) (lf 7231916392896497319958) (lf 1138821)) (node (lf 18144022470681) (lf 1135024764042788888) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557171377) (lf 17047716064) (lf 106115557171377) (lf 106115557171377)) (node (lf 2089183) (lf 7674512142180183867400) (lf 2089183) (lf 2089183))) (node (node (lf 13490004101) (lf 3416479) (lf 936856480001851424) (lf 13490004101)) (node (lf 3154485291) (lf 1135001674700914718) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 936833944174329870) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 9002902895471056437256) (lf 1908841) (lf 1908841))) (node (node (lf 5436088329) (lf 810742501865848876) (lf 8560226090190170095654) (lf 5436088329)) (node (lf 401455) (lf 1135019267826745388) (lf 401455) (lf 401455)) (node (lf 1071978771065159822) (lf 135248185573408) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7986913395) (lf 8781587004781436207116) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532423) (lf 138552156905548) (lf 8707908146763358076998) (lf 118208171532423)) (node (lf 12416639157) (lf 139654889635892) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 1130531062973005892) (lf 135804116066455) (lf 135804116066455)) (node (lf 1148555360443678942) (lf 6789077440436839301140) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 8560181045397803286550) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 7527046286976412385308) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 1130500272620437512) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 738665108095631368) (lf 1892515) (lf 1892515))) (node (node (lf 3020005381) (lf 954846689523949592) (lf 1071984262045827104) (lf 3020005381)) (node (lf 90671650296583557193433100) (lf 918839887703670814) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8560226109437932765320) (lf 1130511268542185492) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315497005) (lf 639588115048153100) (lf 7315497005) (lf 7315497005))) (node (node (lf 7748434236364146507923) (lf 918841538044854318) (lf 9076680886557006659632) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 7379517380278345973806) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 1130504672680280102) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461525) (lf 9076473702282449567758) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31338296188949) (lf 17047715907) (lf 9076897092324469669996) (lf 31338296188949)) (node (lf 417835) (lf 138553498976310) (lf 417835) (lf 417835)) (node (lf 123159531028632) (lf 1044949473161969744) (lf 123159531028632) (lf 123159531028632)) (node (lf 3178761) (lf 6493992585651732906004) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 936838887815544864) (lf 13221666949)) (node (lf 12282355879) (lf 7896026204447548293148) (lf 12282355879) (lf 12282355879)) (node (lf 1630279) (lf 1107970729612066824) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 8707601867903835865096) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980775231620) (lf 900827138327379996) (lf 8560081973902582349860) (lf 7527046286980775231620)) (node (lf 6936768500368374268044) (lf 1144030864188538910) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323595) (lf 1130504671606538262) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960495) (lf 747674506507845644) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516071190661) (lf 900819991971561526) (lf 8560181064089500958776) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 1135019267960963118) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916693) (lf 1130511270421233712) (lf 14295916693) (lf 14295916693)) (node (lf 140204310323383) (lf 7231862345302922264590) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 237595) (lf 7527046284777389129752) (lf 237595) (lf 237595)) (node (lf 2056347) (lf 139652205379668) (lf 2056347) (lf 2056347)) (node (lf 1827019) (lf 1130538762775740532) (lf 1827019) (lf 1827019)) (node (lf 3424537) (lf 7674728321559367811092) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 891809487940616224) (lf 13355786375)) (node (lf 11879620745) (lf 7822338307344378200092) (lf 11879620745) (lf 11879620745)) (node (lf 57729259987013) (lf 936833944040112140) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 7231952413996934955016) (lf 7449927719) (lf 7449927719))) (node (node (lf 2214715405) (lf 105564056305694) (lf 8560226089090658467876) (lf 2214715405)) (node (lf 91277957943850287122137102) (lf 1144013272941756460) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027415695) (lf 101163324604448) (lf 14027415695) (lf 14027415695)) (node (lf 7449944113) (lf 7674638245168773726220) (lf 7449944113) (lf 7449944113))) (node (node (lf 47830836387863) (lf 16913006755) (lf 9076689904751377694788) (lf 47830836387863)) (node (lf 135802102669479) (lf 123158188687412) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856248672326) (lf 1130512370469748792) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 958521) (lf 7305793436785970806798) (lf 958521) (lf 958521))) (node (node (lf 846763051944411276) (lf 918839887301017624) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 139654889799752) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 7231763262812585050120) (lf 15101304989) (lf 15101304989)) (node (lf 3178789) (lf 792716001010778134) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 8781442895090918227990) (lf 1138823)) (node (lf 303139) (lf 139654889406488) (lf 303139) (lf 303139)) (node (lf 106115624304816) (lf 1130481580922486792) (lf 106115624304816) (lf 106115624304816)) (node (lf 15101305041) (lf 9002677715489687502856) (lf 15101305041) (lf 15101305041))) (node (node (lf 1006739467) (lf 878287699444989976) (lf 1107993268392067104) (lf 1006739467)) (node (lf 11611234443) (lf 1144009973467299870) (lf 11611234443) (lf 11611234443)) (node (lf 13490512009) (lf 1071941932995690510) (lf 13490512009) (lf 13490512009)) (node (lf 15638241481) (lf 8781587002582412951560) (lf 15638241481) (lf 15638241481))) (node (node (lf 10035389081661311385608) (lf 918841537910636588) (lf 9003074048749571244070) (lf 10035389081661311385608)) (node (lf 12953460911) (lf 1144030865128063020) (lf 12953460911) (lf 12953460911)) (node (lf 5436448841) (lf 828752501791981604) (lf 5436448841) (lf 5436448841)) (node (lf 16443662515) (lf 9076842996352382992396) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026205551489900690) (lf 138552692867139) (lf 9076861042636729712710) (lf 7896026205551489900690)) (node (lf 12416639129) (lf 963875885588070454) (lf 12416639129) (lf 12416639129)) (node (lf 14430150809) (lf 1098986071620747332) (lf 14430150809) (lf 14430150809)) (node (lf 3162371) (lf 9076473705580984451092) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 8707800033984021921814) (lf 4630618117)) (node (lf 12148056197) (lf 1144008873821437980) (lf 12148056197) (lf 12148056197)) (node (lf 97926681079912863791333380) (lf 1130511267736879112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 891787497707929608) (lf 1990851) (lf 1990851))) (node (node (lf 42334217805837) (lf 139648916717592) (lf 1108015258624950304) (lf 42334217805837)) (node (lf 90673421238059478307602444) (lf 138551351296030) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663115) (lf 1044920335634071572) (lf 1663115) (lf 1663115)) (node (lf 130307900154029) (lf 7305550241306580729868) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004497941) (lf 123158389964846) (lf 9002902917461288992816) (lf 29139004497941)) (node (lf 64325255864357) (lf 1135007173332877358) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 1130512369261789222) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980628) (lf 828740400520101902) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10330428900450345598984) (lf 7379400274593406222360) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1548459) (lf 954873085050912840) (lf 1548459) (lf 1548459)) (node (lf 1007709) (lf 1071971070926241872) (lf 1007709) (lf 1007709)) (node (lf 3162383) (lf 7231916391796985692180) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006706695) (lf 3375445) (lf 1107975676205760544) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 900825489059938332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736542807803314182) (lf 1130484879725854732) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241445) (lf 7305658325498614562824) (lf 15638241445) (lf 15638241445))) (node (node (lf 3154239495) (lf 954852741669879836) (lf 7305739405685070168100) (lf 3154239495)) (node (lf 8707709974640019669132) (lf 139653010407454) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 1130531059885998102) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943791) (lf 891789696731185164) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136348821) (lf 109964049014856) (lf 8560226100085774745656) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 1144030865262280750) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832804037) (lf 1130517867491098672) (lf 14832804037) (lf 14832804037)) (node (lf 1144050111280365750) (lf 9002749776382260445198) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1302683) (lf 7379481339386699038744) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 16913268928) (lf 4094074909) (lf 4094074909)) (node (lf 2056403) (lf 6789032397843495747592) (lf 2056403) (lf 2056403)) (node (lf 3375389) (lf 8707754996888236507156) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3424615) (lf 1071953475719790624) (lf 11208417415)) (node (lf 15637717129) (lf 1144026466007744540) (lf 15637717129) (lf 15637717129)) (node (lf 57729259986953) (lf 1071941932861472780) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118569510) (lf 8707691939896383438856) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 3288457225) (lf 900827138461597726) (lf 9076734923155465437220) (lf 3288457225)) (node (lf 131403519221903) (lf 954868685662224428) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040845521) (lf 108862053597216) (lf 16040845521) (lf 16040845521)) (node (lf 893033) (lf 7231952416195958210572) (lf 893033) (lf 893033))) (node (node (lf 84022336846697872777953286) (lf 17047224387) (lf 9002947964452679057476) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 7822320306140008218676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248573974) (lf 1062950677531951160) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007723) (lf 9002893891570336563214) (lf 1007723) (lf 1007723))) (node (node (lf 8117414155484147122316) (lf 138551351246872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 1135024767532449868) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 8707502788712033533960) (lf 16980353229) (lf 16980353229)) (node (lf 3309861) (lf 936831191234117654) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204363) (lf 3473717) (lf 7674674279463350894614) (lf 1204363)) (node (lf 1400995) (lf 7526983236581629083676) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 1130485978969063432) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 6493929528659879837704) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 819738699561877528) (lf 1071965570347876384) (lf 13624254603)) (node (lf 1417261) (lf 1135006072747491358) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 85222083526676) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 9003056017858387312648) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 138551552737324) (lf 8560118009296671146032) (lf 1204243)) (node (lf 3691421747) (lf 138553498894380) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 936838892849070116) (lf 15101206733) (lf 15101206733)) (node (lf 9224480056519836713138) (lf 666610812324053006) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 16913268771) (lf 9003074071839315427408) (lf 1253401)) (node (lf 12953526425) (lf 1008916279908171830) (lf 12953526425) (lf 12953526425)) (node (lf 15101239497) (lf 1130517868967493702) (lf 15101239497) (lf 15101239497)) (node (lf 3293443) (lf 828743699054985236) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 8781695096670051434518) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 1144009973333082140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 1130517864806744072) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 1071931485487104008) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049477) (lf 878296495806578716) (lf 6494001601647080685604) (lf 95118293049477)) (node (lf 130303739125925) (lf 1008916278297559070) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 1098963531162615828) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 7231790286609372577804) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 83418980840614172431630340) (lf 963869287243235380) (lf 9076861030542101807152) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 954868685796442158) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 1130531060959739942) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298262528114529304756) (lf 1044913185855111182) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10268893333) (lf 1144000077459849240) (lf 10268893333) (lf 10268893333)) (node (lf 1564843) (lf 139651400073288) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 1130534363923857512) (lf 680011) (lf 680011)) (node (lf 3457297) (lf 8707655917696434176020) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 891803990382395424) (lf 2617368583)) (node (lf 15637733541) (lf 123158188490780) (lf 15637733541) (lf 15637733541)) (node (lf 15503794375) (lf 747682759690207244) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 6789194527430081380360) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480971) (lf 123158389817372) (lf 7305793448880598712356) (lf 10671480971)) (node (lf 61026184060967) (lf 1135002775152082988) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793800333) (lf 1130538756467507222) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718383) (lf 1071933684510359564) (lf 17114718383) (lf 17114718383))) (node (node (lf 7822230220957885309074) (lf 112163071557699) (lf 8707908139066776682552) (lf 7822230220957885309074)) (node (lf 65424767508503) (lf 139653010538542) (lf 65424767508503) (lf 65424767508503)) (node (lf 14295802005) (lf 1130533260654116912) (lf 14295802005) (lf 14295802005)) (node (lf 9372058511608756486326) (lf 7231916388498450808846) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 18143888187405) (lf 864790094702608408) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 1135019269705793608) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956932425629850) (lf 8781280757807751200776) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490077) (lf 9002947938064399990804) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3457393) (lf 891813885987192864) (lf 1122313)) (node (lf 15637880969) (lf 1135024764311224348) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874249) (lf 78073580224526) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 8560172030501967134728) (lf 15638257831) (lf 15638257831))) (node (node (lf 5436219407) (lf 123158389833758) (lf 9076861023945032040484) (lf 5436219407)) (node (lf 8781505959783715651750) (lf 139650863038508) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13624729743) (lf 138004279394336) (lf 13624729743) (lf 13624729743)) (node (lf 892977) (lf 8707691942095406694412) (lf 892977) (lf 892977))) (node (node (lf 100615582834835) (lf 954873077803057219) (lf 9003074065242245660740) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 1008918478797242420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967038151) (lf 1130538758749208632) (lf 14967038151) (lf 14967038151)) (node (lf 2056427) (lf 9002902898769591320590) (lf 2056427) (lf 2056427))) (node (node (lf 86441664234464075638292494) (lf 1008916277894905880) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819292335) (lf 139654889832524) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 5534689829625983565832) (lf 6376054815) (lf 6376054815)) (node (lf 3260711) (lf 1107967979624333334) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597587) (lf 3424567) (lf 8560172038198548529174) (lf 1597587)) (node (lf 55528894341157) (lf 1144001177239928860) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 1130493675550572552) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 8559964864919107715080) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 900809545872900120) (lf 1062963868517138464) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 1008906382692761630) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638077641) (lf 792718756500865044) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023324234301610) (lf 9076861008551869251592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 105564794544174) (lf 7674728336952530599984) (lf 12013707411)) (node (lf 12282388627) (lf 1008905284254859310) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 1062939682415673380) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 6051207674188580175886) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143619768329) (lf 17047486499) (lf 9003074085033454960744) (lf 18143619768329)) (node (lf 499755) (lf 1135023666544410678) (lf 499755) (lf 499755)) (node (lf 1008923978503880856) (lf 1071965573368102982) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3482023) (lf 1044916484389994516) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 792723697592205344) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 1008905283046899740) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7822338331541218279556) (lf 1130533257969762312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 6493992579054663139336) (lf 7315693637) (lf 7315693637))) (node (node (lf 774704907278172292) (lf 105564056289308) (lf 6789194542823244169252) (lf 774704907278172292)) (node (lf 103915728511117) (lf 1135019266887221278) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827885064449117683724) (lf 1130494776001740822) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930401964) (lf 675616912067182604) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 117108525670547) (lf 139650057658420) (lf 8707746009480191049784) (lf 117108525670547)) (node (lf 134702591025317) (lf 139650863054894) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308434414017740820) (lf 1130538757541249062) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986667575) (lf 1107963581577822222) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268876937) (lf 1134993977716752408) (lf 10268876937) (lf 10268876937)) (node (lf 1466523) (lf 138552156880972) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 1099008061853302892) (lf 1810635) (lf 1810635)) (node (lf 3162391) (lf 7674674278363839266836) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4765048839) (lf 3539287) (lf 1098969576328445984) (lf 4765048839)) (node (lf 12416508041) (lf 7822320292945868685340) (lf 12416508041) (lf 12416508041)) (node (lf 15503777927) (lf 1130504670935449612) (lf 15503777927) (lf 15503777927)) (node (lf 7449944167) (lf 8560081958509419560968) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745222791) (lf 139648916750364) (lf 7674737337554715590692) (lf 11745222791)) (node (lf 91276186993368266130636814) (lf 7527082324569524437036) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132620) (lf 96767425511456) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976913) (lf 6789140486433576091660) (lf 7449976913) (lf 7449976913))) (node (node (lf 1237015) (lf 15033958435) (lf 7674737355146901635140) (lf 1237015)) (node (lf 101717107957911) (lf 1144014372990271540) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 1107982275759226928) (lf 134704470204565) (lf 134704470204565)) (node (lf 974953) (lf 7231952417295469838350) (lf 974953) (lf 974953))) (node (node (lf 85837127663781805736280076) (lf 7379517368183718068248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091061) (lf 1135024767264014408) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 639585916024897544) (lf 6241755165) (lf 6241755165)) (node (lf 3440927) (lf 9076843000750429503508) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740205143286557491204) (lf 3252619) (lf 1071957873766367264) (lf 9740205143286557491204)) (node (lf 1044936279761125512) (lf 139654889439260) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912455614661) (lf 1130504671069667342) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 7674737322161552801800) (lf 16577781959) (lf 16577781959))) (node (node (lf 3288604685) (lf 139648916766750) (lf 7674674288259443916838) (lf 3288604685)) (node (lf 8781505959233624260750) (lf 1144024268058198060) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040845455) (lf 134150821412896) (lf 16040845455) (lf 16040845455)) (node (lf 7047094321) (lf 7674737324360576057356) (lf 7047094321) (lf 7047094321))) (node (node (lf 118209782161559) (lf 139651400097864) (lf 8707800060372300988486) (lf 118209782161559)) (node (lf 3825655833) (lf 1135024765921837108) (lf 3825655833) (lf 3825655833)) (node (lf 16577650839) (lf 936856485035114564) (lf 16577650839) (lf 16577650839)) (node (lf 1139548161054703804) (lf 9076842997451894620174) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 999886538786652302) (lf 1135019266484568088) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325167) (lf 139654889898068) (lf 17114325167) (lf 17114325167)) (node (lf 15101321375) (lf 6493920521460625080328) (lf 15101321375) (lf 15101321375)) (node (lf 3391789) (lf 7674584207470803320854) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p34561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140c552ef800a0632976c66300b60912975c211023206741a9824525d305cc973c7f7069f21cc3e0434b869e0eb41a552e58bf61842905c3ff2415064e24a864d0d21063e0c98011031d1ce625485028e6704740a946c38e72186c39946bf8d86186435f52e389421842401c87910054b8638f8bc4a5bf07a408e91c8a5bb1424280809b01c54b6e14382e4a5b3196c11b52d786d60da413d52d58a96175a969c093017d4b46385873084070ec41d585ff04054b3e06b8020849f0fe41fe824ea59b0fdc1b652cb8c620082964c11d03194b1e30b86190db14b160568a6aa5870fcc2064223841e00b41528222a55b04740ac52a5a54a4ab475880ff1eb14b0604980e2a57f18042eb52bd8126030a3aac70b0e691d463a886230ea94aee1f9840ea3af073c8eb85d6a5731a0412752b78b7616fc28042018c12080295ac3af076e0c44207482b875220bc415481f9102207a4f1c73f13c526f620e8657088a17b42af91a893674ad44d9820913794ad6105820d14354ace4f6820b15594ac616482d1051e0302906c3fd241907b60e681eca55f4abc4d6820913714abe105820d14294ab607980e71dcd4aae04980c0a553074c0e680c0a54f13e42eb52a581ea04040858eaaa547085c1478020a54346d41cb8152a53f0d54122529d87e2102294dc7a70f231e4441c844ea533004c31952978cda113e20b844ea52b041c785487d882e017c228472180a6017c74342278c8a089c39087ed10e621f2949c319079137b607a8deca523011c0aa528f842a19f4319528da37e1e9a945c1250aea14ca944c3b10bad4a1e2fd85028fd31fa444287a8a50b03fc784528382063b62940c0610a05214e4408852a4ff1b5c0718502a4fb107424d927b807a110a93cc6330eea1c442eb527789321a4293ac20f23f2089a939c415085d3ade01680351d6d49c63f3926f910620e2936c20d1f2949ae2e185d509b949a61078222a4cf03e408381051dcd3e1e0d2819f03563e1a932c06100ce140a649cc93182a06646084c93834a067c64952638ce21a4292dc77524b5498620a863b08e210ba92fc4a909b9497615a83c8a4b71c342eb5259865a18f4018822490431fcc4418820a4af0a3404c80e2a4ab495408180e91e69495675380f71da1494e39587808193182c200878a818b031400380c8a38b0fe48e252518ee6180c3a48788a49f07241f5816503f11c9e39387230c651e0e0e782008b5b1dcc1fa85fd0f1219e41ec85e50f061a540ae44c38bfa493225fc4bf0b5a130a926c77307ea1e2a925c5f70392082c0b381f70ad715ac924c79d0fbd491e53d820d141549164f6820d14ad104e2f7878282bb1dc43c087830e161944319415782ae00240ae441188260eac2084795808e10fa3c9c0030f2a1e4a921c0970992030a3e3c8810f8d48c61ff878ca447193421e4fef80a2014c02a804f009a03e407d8fef1e663fb4833905705d6097484992230d02426c3b1825920ed488e12e9093042a0964127907706d61d8c84d50598c7a088a7f7c0f901fa014402790591fde13b478e505981f603e407e8053009e013491190691e6a4164175825d2412096484e836b20f21d8c851522381f2014c027804d24621a0c20f92228b4315642d052418af6118291fc5490ab6175a91ec36b244948ee18c836ea473011c0ac5237866243b291ac3df07c608da919c11d03211e363b9878c904721cc411523189da3caa917c4cf0bad48b620e821300920082915c5e90bad324644287ba8b07138c27485830bad323e6488c8f0bad48a632d8049088120d64318834a44f22143f452258e161d4a911c57d090e1182910c11f0791487e08e8045068605623f8c57b0ea51e6e3cd87f0813f074c04f521d8bc612a428b84dca43708ac010521989da13ac17d52178ee6093c33e86810f19485610a824ea42704740c547d78bce1f5a0a6c3e103d504fe0a6813f004148466a684ed1a9107ae2f681eaa41f0e5c1ea83110811483630481cf01c2080a8fec1cd23f9482e3b986070dae1e2a904c2150d06093a903c3d7081d48162f1851b09b947ee1ec840e90ff07348fd47bd90e61ef2438c87f10e1480e2f285e714d9206e385872e8f471e8c40d52018bca0f7c8ffc7710f052176442883290b3222442c47ff910e1ffa3cec79d10b947c60e691f0a3fb17c48fdc3d703d947e641a88630fdd47de2f784e0a3eb0f548f051b18be246c28f9c81511021f4a8f8c5f307ca07b28f7c6950d75479e18791e6a3db0a3417b51eb8ce61a4243bc6790e9d1e7e3cf8876a3d3082455d51e7872e10228f2c3bd05fd478e10b82190791478614682cca3bf1dc41f186b70f0947763cf87b702211f4644387d0a3b70e6483151d984520f6c16351d7824a0802409c8871025475621084230bad474e290853ca3a314842b551cf86320a341ed83c8a39b14cc2eb51cb87ba050c8d447a58f4a21642b551c983da07a41ee8158a38f3b9407c8e56a38b073c0bd8200a387195c22151c18fce46fe44187f2a37b034479648678f22219c30a480d90f22032403c889100d46ee08e8020a373073c10147db91121f6a3f1c8650fc546de1d6836ea36b0e441e98408a3670f6c16451b1839a02f43ebc3e103d91e863d087d6a35f071c05481df235b04448d5c7d1110e1eca0f5c1cd028a07aa8d4c1cd03d5) (ReplayFast.packedGroup 6 0x391402a87ad105a210408b938d8cc2113a9c5c0d900414c461089310a39b178c2308011095217ec8e653798af64c729b6c48121b14d963319334a6b7025c2eb53578eb643ba9a3c70b0cae4d5a9a2c76b022d4cf63ad90eca4631b5c918533ba44a4c8299bd0ef0ebe045e99d81168a9701c42a552eb8a8e175a27dc4fb0bad439e20f80710b0e118226bc05b25d5045e08b90e70c964d1a08bc11721ce19d44ef84d6a51b192c3484117a1ce4cdc722827721be045c99b8e4500ca42ec33680631ffe013420b90e721a2411c3fd882d10824a34339938aa51b4344873928d09ae118c34890e6a66f045c86f84d708c6439c23490d926521eec8768fab267a19dc33990bb21de1d748689345218a4ba499b8ffea68f43b43b390d08a1312a42eb45058a0a171c2844117822e4cee873827326751ebe44187aea68b09cc873533ba1ce09dc8629339a6b63912974c055033604644e7523783764d924e7c35b0aca4ba499f4117a1be439c4e7811704ea391208bd0df09ae439c23490d90f76045c9b647f38aaa168a3ddc64d2671045e86f93452176439c26b846921b21934868933b00be118c7d581a9267a189c33990ef253e1fd444287bb0fe6107402180930886008429a8555022e48dc09b533da1be439c99e84d693bf118c34849cfa68a4de472284d708c64e049a293791c8a273c0dc90d109ae118c87389df268e06e4339857f0b4616942f0938d0e161c442b0538d8e9a4e262fe861093bf00f404549cfa68a4de472290bb21a2017c26b846321ce3ffc82387f5110a1eec9c489cf27023eaa4e7c64b21da193486c819d13be00cc4e75389a68a42ec02f90d11ffe411c3fd882d108219b420b9389271743bc2b28452a713135c23191eb21cd4e1e30391d4a6f301dc13c53638b1e1d3299cc55726712096444882507514d16873826321ce19dc26b8e45267b11a486c930b8c9a49da4e7c1192615135e87384d7139e4cf40368f4b00ce39140779344a69b19d49a6533da1a219d42468691251b192c99e49cf89ae439c4e7827725194d761fa840ea51b439c94684d6a66f01a40778f4aa66b084499a528d9c8a4a344e753098e161d32946c27326b9277e326864b26c643624e7d28d0102019403080631ffe43442529309217643447ff83531e96277c13a90c505aa4de44e7528da1be3914868804d251a01bc85d933b266e4cc2946d33b21a201347ff928d270e42ea946c1a325194e1e035936ca70b19249a75383866214dc09b444d882e11329b6d36d1e954a3603f928d208f0d4c99f44d7a1ce135c722904704ee152c7ff90d10cea107c24884610ac6490487793811f56098c85d805b0cd64baa9c0c1bf26ff00e4045504789ae3914873827726fe09d48629047094a022a823c0371dc203fc823537fa1be4dfc0dc8ffea65f017c997933ea6ff434402e8263217608443368353048a4cbe99787faa6fb1074221537b8bda07a29bcd2cd07ee0ef417a53539066221402f9352a6ef4b047a5537587e210249b9c3af05e94dc61f7836d075a10223dfc8830f7d135e26b90e6a6d70d4c1225369883a010c9b453658afe0da40c7535f8682156439a5331a66201fa94fc211253d0d961b0836526494c0e2b187508403080496044d789ae014c9af90ba89af135c3f9cee101f2411a26bd36521be135c9b590ef26be42ec3f9854b1ffd1fce335821106b609143f988830f4e4c0a2a5c675083e4dc226bc675083e346468b80230056009c86c8fab0c9a120c220844309ae132c230854b257d4dc624692f2a6df18943138020a5fb105c1ad92fd267e4c5e98b883ea6db03b4823536ba6ca490486f536989b211029b3c4d70996175a9a6c64d26994d969af90bb00a64d6c862933104e6434499d933700fd4c9e9938838a6c714dc8765241883e19cc2469240a6c31994227535f84ba4d76862935b820a411a15ac2e9056a026414a53598b8e184292ec6b90d7a1dec92e53578abe0d0439a53559f560694823535390764a5a9a8c21100a64a7e335929ea69f1a5435e534d89061a429a5c415005610c29a4c675091a48ce3248690836b06d49195339883a4ce29a3c76121dd4c3698686b8a68b09cc862534385260f229a0c2110cd60d6c1225339808e4ce299fc2110cda091299ec76721d94cee011802b004e3eac86c8557083a193499cc49908854cde0d59046a66b0b541215333907e4c5c12153318f5a4cbe4168841252d4cb6200932b8c161e0a994c005002a195c2aa8442a64f220c3d3807ea64b0afc15983c8a647217441d53218eca43b298fc00500224b9e2ac834102b105be10881a106a605bc9738244a1d31bbc874531d8ebe43ba98dc5510ab246a298cc7510ea619e4261531790c61fe298ac6290db110be16080c30962136486c802b085d4c4e002800f0c6e4c4a2bcc2c10af14c4e874863b058243642bcc4d9018515d62bc85750bad4c4616b8242a61f08443318614a61b18a4397530b866204da93dc41f090a49ea984c1a1208d4c1e32b855524f9470e20e91c2a60b01440b9800100fd4c0e03f9301833e411a97fc35b25d920f601480251dc105c620b845102e20d3c41e52fd8cd2159422852fb80fe4be643187aa86eb19fc033846086e70dcc1da8374a5ef00dc95e5259841e4962976c21125d94bd6317862325e715f423052f18012)) (q (ReplayFast.packedGroup 6 0x3ea486d9043219a04640f9816e9ffb40042388ffc9ff740047fd876320054c863b4904ca63f17fc0ff531d8ca609128e1c55f23854c4e0338886a61f498c2824f4f8c16081268acf4d03864c1c7a287691e9d12ae255809e9a27344c68a85d6a60340040f99048a5fb18240ff4f519ea23d343b18f44a5eb3fec0f99040a5e70d4c1aa9002a5db018c82c4ea99d52045a94bc117241200dc754cea91e5203ac76250d7a52e438423890d6a5cf015c9b252df8cf6118296ccf4d08d63d227a3cf4d08e23d1a96ac4b524c14a5e235846521b54a2e02c9222a4bb485c87352538ec6413a928c5c50b9a140a91ad04908d64112918c5ff237148a62f381e89d5303d40808ea8a447439c33682d5242f21043fd8242a413018c0dc808aa4071d8c86551df8b4616942f092e4a39317ec39c51af8c1210048dc5059831a06441fc90478c1246e2722c20914c1273e3418460911303d40858f42910f19d423048838ca2497241cd1d510711526242854882df198c0b74881839a4b7a113c20f044d21ee0e691c890f30f448d748338cf220ca437c665266521b602f89ce90d7085490b4865883a3912431c1c125cd21860299334909b017c97e484980be411a417c20f20b120b63b892528b5b16b426141dd838e07720fac1c903e907ee0e481fa8443083c1104225841e08920efc1c703bd07860e381e083b3071c0ec41db838e076a219c415086507f60e481fc83f307240fc41f7839207da11fc211047d114620b845084870844121424184220902229c41708a51f9641787e48fb320bc3ec47cd905e1f323e5c8650f951e6641687988f5b20b43d6479790c61e5a41fc863107d211e43c884c908b21e442347b790f21eda337c8810cdd20a64408844902b220440a45b9910e16e23c7c8870f1d209e44388488237222408d481d91122072001c88300051c2643d87088cdf21bc337461590da18523dcc86b0c2916e643085b8875320a41d4478f904e0ea208dc7b90235000e3c780028f2f1e5c00147998f32000a8e7c1cd26f547360e0931ea1df01c497a50ed80be4cfa1bac41f06e9093e10a824ea1d7084c96c42238c82088a874c4232515439e02f92969d6f00c475b44138ee2104a3cac41d0f29437e1099234a1b3107491147d7839a1f5a868c5e32405049e0e881268e2f1dd438b4295842e0a523c3c7730f0d1e263b987888f171dcc3c541e7839a079a0f4c1cd03d107be0e681ee846f084c11b443f883a10fa222c41d08891a7e3bb869e8f031dc43c0477f8ee21dfa3bec7710ef9118620f8460864708641914533884614ca0ffc1cf03fd08160e782048f0b1dc43c24441883a110221ec41d087943163039230a17719fc8734171842e05c27ffc3fb24a103263b980c89f5701cc9044f4b883a48a2770c5ef23bd391626984408ab70ef41db836e85a305d401042cb85960ebc1684549807a107c32b927b0882156c2a485089a33123c20f857b06e9345e34a86b8910b16ec2df850290e7194c9b4486987ee473a41ec32502b11fee41687fa848b12a426f4117a626091413890c50dfa045a3e0c6790d2a18ca3d5c5cd0b11110e2548500848b391408b800108c611d423790d921be1074122804d00a6014485d8fff0d064bca122ce45022e000423a90d9083a11bc86f84631a32345c41e82450382155c02387950886186c30b865721da1eac2bd93568f5747342cf4245907a391408b800108ea436420e846f21be118c12281bb0afa01c4230867f21de1fcc99e42459c8a3eac41e8117000211bc86f9339218a3ffc08c819b10d2158c2bd90ef048a05cc3e088730fee4bb43d548699c8a000408b847521b211bc86f8463266e107408b867f08c201b47a590e901ca194c9b48ee0907b00042318e45022e11d486c846f21be20f48684851910e214241ec41d022e1da43b190ed21de4ca42bd867f08c120e692d85d7024a14ca419d3150e9915762ae92d4848b0d6c3d54001822e09149bc8000848b4ce48628e452626091402987ab84b242ea31cc21105ba090a122c117263a091400088691ffe01c49898e4506d24d1441c4245800221a47ff80712626391408b87a90f5620f44428863217620cc3fc82110cc609141a881b51f56009c99b8071036a3eac08b867f21ce489424090ed21b218e429b8431882a10c2434ce4510d24c0441c48698002107c08b87a90f56221443188690ff220f485d82110cc64bfc12192ed21de0d4433f92250ea643b43828639267643ac16e86c71e964c3c036841526da118241ed355262520e6000841f1c8a045c03f802b004e20f486c8fab0902155c3ca84d921d110be1088244856b0844331936a8003045c99080010afe4c72000cfff1c8a437c02a9313022e198420b93210ac6114441f88630ff24d5485d821104864c0400041718d320ad2000c2d3022e198420b8e4500aa114441c88830f4e20ec442883300fe008c000883d02e210bc0f880d126ed4d5699c825921894d1e1ef83c8a6434cdc989932106d24cec9a352b985da4ae29a3d313246e0da43a8860b080234643c55345836a4d52999c21126c20b749995321a1be3ffc7229301271e4c4c7228055022e01fc015802721b23eac9a39320a677045c33c933aa537198494d52b980de08541b592b8a6274d14868442fa67243147228117001e4c4c21790e8a71f) (q (ReplayFast.packedGroup 6 0xfd42fe93250f121034389811f06720d9419153cb84160f549ae89faa7930fbc20753c78bfe47129e2d25b0e694f0e09781dca7830d349dfc3bd05914ef620493bb876e0b229dcc5b309814ede0a791a8a76b0fc420753b38a8a175a9d8c5e71ea14ebe09a81e0a75b211c3ea53ab8fa21f129d4c653058e4e9e14886b8a74b091c17a53a38bce21fa9d0c5e703d94e7e1f7838d08194e763db87e0a00b40149ce805f00ba38529ced0051c9e016c70e500580a2014c02a9004a68f191c9b2531383664b2296ac491262548f6325864d22ed46ee08e81b7007e4b528d3c0692375466633682429e271cd43978319268d3a7e035923c9043208474f91a71e2613cc8cc539b8c0a1e0a9cccfef00fd4e5e40482e487530b9440683a8a6f314449bc53958bfa1e227fdc56306a23fea9c9c6290e694e460d1835307054e3e41287fd05594dee27584dea34f20848d38e9ea6f34d4c93953018cb64c0241ec64710794dde3878322a6db010c21f4f4989023d229b5c65b009211129b4c69d05294d5e303933aa68b00ac03f533b87f61e2299cc1210a654cce31486190e694c462be8481139d4c06024937ca34b138c2bbc5770ae2175a09bc137044946860cd807ea26f155c3ca4f13a34a3c4c37191a0a15f153c2a184e709e2175a789c8211d3e3c4c89b8105215d4bd6323927324d212c414b92bca387193424a8864a31f011c8e14865808621928bcc64526c913ee27b84faa223199c9884f83865e4442789c8211d3e3e0c97a8f12a2bb191c93951118c8a08923dec31906e104de3de8136a1ef04743c1503b8cce090a7c1c27322ba4ccc8d2825d2222199c4108e9f00a609a487b8029260245e412182dd1f0613b48c7903b26614cde68e87a6a2f3208474f80290ff24be403f903b266e463a81dc8211d3e40ec234804322f14cde4108e9f09da469e8d38f82a603208474f9199a6024662999c8211d3e06ac857530f8bca47fa980c107215d4bd607c90aea34f03b4857503b90423a7c231846d08d24cda410c82122ba4d1498786fd226d3f861f791b49043469c8cc88211f064c3c07b913690434c0425292f500c24ccc01b826301164e041379111032e06e47f090f720760cb41a9935710420e0a999d1a723324c3c89b81031e25469e9879137234e018499c8f82a34f4c3c89b933322224c0425292f52676145c7a2938122f23f843b3826f234e43dc32586470d224d8433a86710fce463c8d291bf00be4c4299dd36926763e0a9b4d30f226e4ccc8889301094a4bd427684f32702463c8d28fe100be0b5c12187f70ff2208c41f84530ac616940cb81b920760d4c1c1832d04de43da999c26326014c8e258844f264649ca97ad30125ea4da48cc52f5a66619b433392f5231d4da6999930f226e19b4333918f234a13f407b8f82a6cb00b414e9268a6c300cc1968224a6af016c1a9842ea6ab149c95f534584ee468299fc05f0cda4c4299ecd1d0fcd4cee9879137267303cc8575337a33245e43268864a667098c888532180760b2a987c27122ba09d4980c76b23414bd627591a4a5e7489c1be8224a5b318243c147bd8f7a1fb296ac55902b14a5e2f891a8907b00d421882250a6a20f2929c66d00be0b5c92e52518b76140291ec2f30cfa4852444c3f906e1049e2988713024d1a6e2a992ea82df05bc34d811704b6222291ac681247942e634c90b8a4070c641a250e1852618ca0b7c69b04be05bc87084a520821dac82450f3a40642fa870c0f5022d436e3b590bea1af172c2ea8502a1a7157c22250bd8c421ae285cc095052940f61eb83d30e6540061f990469e9b0fec1e44f1f8bca1df21afc35f03210ad602d82b49dbf0fc4206469b82de129408b869b21723d3407b90c68d3705bc23182710d3642e485e90d31d52123c870469b822e1a6c37d8f4c9a3b49bc873469b822e1a6c37d90008d3709c40b780830112021c2318edf207a42e468e8d1b21c242f4869805921ce21bc78f932f108243cc1a883550ff606440c790f50486005c09181250cf21a6a85cc6fb022d410e30591b88d370b4c44286090e72175c061869b264a100436c503d891e05ba771c5e309b53b7e13881171dc61dac0758ede9dc703ac7715003805e4b527fed0bf034240fa7fdc42f262e1142444c8891e513ea60b484509e93155c9be4f4787560dda7a2c03d1e831934220416f82de477a78fc6630cda438254ec03d00ce022a0b7cf471e522a7494b816f022e3c7c12d88889e3f3c7c7a08f4903863aa47a24f47953a05bc94b8f47022e096c07a80f7207d3d1e08b81c31e8e045c7d480f520823aa481e4fa9822e03d47f14f5187ae46a27a3c0f520893aa61a9932e953b05bc94b811700ce0dd444389cf03864bf47a883731d522a7407a8fe320820d4c81e4ea9a5ea4c0407a92529a2b141c254859d812e0302265c31b024d05be08b84cb252e06fc0e1816f022e435c2829251110a34542b092e50b393456338928c82df019c44389cf1e8e3ff40b7847101ea4122265c1170996345496c8f2904ea222268ac067110e345254fc6732611132e54f864d09964c3a54fc4cb022e03d491a44cb9d5200dc94b811700ce0dd444389cf25be118497e86170882132c28385fb03864c1c1b98ffb1f5203d454f904125e640f27d4d2f5260207cc99041e98be207a20b7d0b900ae) (ReplayFast.packedGroup 6 0x7442e583b903a61e446948d3b05ee0854010878b123534ee6948905121a17540e885cb03a6243c10a8021083e142a694cd29285e31b2694c29d0542347a487c90f05b20b5469d490f8baa172c2e185d118f60b5c647490d83a6073c071479189060ec41e182cd0baa07441dc85c303a6073c6aa8c5b1ab2342c48682a509c21074010821505ee348c48282dd01c631f2241c3b107860b342ea81d10b86074c3c88d5518b622dc68582a5121a137c270841d0042085430f8d230906088c6a487e70cda017c8df8243039e238c27980d118f9243668582a503a2074c48684b7097235346a2841d0042085430f8441092e125413e48b798b635541d883c3059a17540e881cd0b86074c109922d004213846a284b9121e02a4466479187620f0c16685d503a20ee42e181d3116e4b9c3c882f52876084c916802109c2107c6948c571896318463280572446119c2348c6904de3022694c2a11a522412a1dc3b907620f0c16688b70f220bd4973943b287934a648684b91a520b54640543d98ae312c62a82d5053e2412a1dc3b907620f0c16688b70f220bd497382a1060e24123c8d2e707620f0c16688b70baa170c27984df09fa13cc0e881d328760a844869437096e10749168d311b2a008408b866d00be187c11184410fce118c3c8543b89e61be4633490d83a2074c486890f004150dea1b84b709663182a1bcc67097235fa973c3b107860b340e881d325ce008463682131a3e0a740e688b5286e50e6055890ca86f31b42ea85c309be13cc9bdc0e91919120e2ea85c309064dec2204483890a120c13e5435a86a13ac6ce54358cda017ca1a52e787620f0c16688b71a7231b42ea85c3083a107c2708d891b3a00bc336805f25ce347c14e8647121e49a425a87e71b5646fca1ad33509e63232973d2e71b6609bca1852e79a72107c6ce805f0cda10746c4846725ce20fc22752e780be19b40e981cf0ff24b9c1218c8d05a6038a45bc5d503a2170c0e982150042107427086f718da22dc68f943384aa50c607d8c3c916f073414e890f015622da482c1d103a624144818020a85f0a7c62a542d82ce07da416c5eb07be20b2a15c0af03bd50a6123838f0501509e8f8803f244950960c1818700410bf61a182fca847107421084daa8431c94394863283130fe430281890f05507e31186170e6905f6302817d0f050abe32b918f26fa02e40f742ab855e0e7c15547ab8c021eac285541d87a202a40ef48eda2d23a2c234917c901f11942398e68829b203c476814d04162792a0dc5770a0550662b985d6829b203c0a68bb2a44b17cc91254178c0e1e22a0ac5f307ca1e029fbc5f327ed0bf632c8236828717cc0a142f985fa0edc17c5401828a473a9e2c3dd280105364768209101e05345278bb72816179c0e685fd176a0f948f8922527a607ac8ff8781028219449e254138bce18421b8c74906e1156e123855b05ed502e2f391ca8287050c91253d38bca4e22912c3e5235147a61f291f109aa104a8f3c71f17b539161fa8392902f0fd4204480f901e23b440b8e4507ae0e5ca018be494cb0fc48f34817901e23b440b940927a60f642f287812822164c9124817829a23b4407940b23d229941eb81eb0bce4e8c8d48bdd014204a40a18b75079a4e7c5cd831706fa1c7c5f38337281a501c40b86a107e2200c9fc8b42a8230f649cf540f87ae4e7aa06c3d923fd502e1048a2515fe50262f383d723520fd4a03c1c108190e4e1e983930819501685d89cf06dd0dc60bf8370a8070fd420654018286079a9c9c78123fe227e32893930d79203e407814d11da082c44f53ff8aee142a98ac62326294fb60908a638e2214ca44fc9f707ae07342f393a3235200fc4fc87710f0247fc32893ed09aa1af434a8697257a17ec2ac850b0aee168a407c8ed101e227c10388c7918e231453285ad14c522861e9840c913f227c45089fb0b5a27e29fec6072499203e4fb820714c11f8e3f1880e91db23b455c480587ae10323d0c8050f42078255bc6590caa1e12477c30f081d23b655b8aa511da23bc2d68abaa7f71b14223850aa7f30a1c18282aca7ef0f948ff53c5a4864f129fac4a909b54fce1f281eaa7e317e430853ef8ca24d3a9f6c6110bf215642d147b98f2e1ee20a6c14d1576053455288ef11da2adc2d68ab8a7c30e2c20453dd862210429ebc22906360d1219cc41107aa4f3a0a6c20b067227945d993d7176a0f842f391a9025246c45d6814d175e176c2c993dd1762213c29093e10a794f764a9894f10b24f745c48bb727ab17941f185fd07f647fc3c4878b0d5a4f529f5c22906894fa633b8690a7cf0c641a453e58ca64df23d1c7a310ad4f8e2f28780a7c305348d48baf02861c7c5b053df8bca2ed29ecc5e727b14f762c9859917622ebc9edc5f702da1cfc8e853d98fae46a401f80b1027200829ebc209149d4f5633c815ca7a31f6442b4365872e104219cc36507aa4f4419c85e50f024e7c9da8593244a47a45cd8b4317c21d44532830702da1cfc8d493cf036e4042912c4c307ea17f43c4867924490ce69e88be706724f4e1048a6286730f549ae81cd2746179c19c91a8a7a339145f28be307ea0f5420793cfa3e217cc16091fea79b08a41a353b587aa0c349da53cb81020a0a1b2c3d504164f2c10489af13ee07349d185e7235227ec19cc3d50ee6)))) (q (q (ReplayFast.packedGroup 6 0x1a42a20c02500563182974cceb08d233ba37cc6f925d204aaa1fc6490d7a188434846f982561be43758c40a87b470412142fd808a0bf2a1dc14d19e94b9e1e183b90db213cc17a46f98df204ac27992e68df31be40519433187150de0e792caa86719c43cb54319862119c616542fa85e11d423b8d7ea85f30d42388c2c916f1d043c446f982561be4373942f116e31ba594c653165150be09580fb0df14dee24984d126df155421e52f182564bc437c46c18c521b02978c10901f6319a974c10501f63142973c0ef01f6312a965c14d18311be609586f91811488e2ea85cb0a01400e3af8c46965313449a74ae18d2a4a3a52ecd451a9a12de32989c683271a543c5412b8256354425b8c5b03262974612847708de2ca252ec03d0072351464f846708e2352466f81d7242231f404281cd039e27cc660819903e626aa4f9c1d1039e15f40c641938256354425b89750046316c2ea81cd0b862b8401e803b0072064c6a28d0b193e353426e9003096a20dc3cd822524b235040e189f3025e021c52e49f3810e27ca570cae118b525d631d863d1a8a012468544b792ea04ac6a880a31a5235140e981d1096e008462d841f1a92119c0c98ae0896f028c4ba8d291a8a04ac6a88c5b2446119c6a484ed096d488e109821504fa064e0e784a1032536360e881d30c5e4b2a694c6530926271e268844092eb353462d810119bd04ae62d85d503a2170c0e9812b138e008420e841f1a8a35246c68d4d09ba12d42328975094a34a26c6c12b15f21e5c05149c782562be4051879707620f0c10982c70c5a04ac051864918b617542e189c709ba1af24e3c2131a160ec40e683bf0f76126464f937d0aaa356c1a68333138e22f2694c0fd184931c61a890ec95f307440e9936e944b1884360412b98b60f0c1dc812b0ce219dc17b890d096f337c0738c7c8257028c62d84b7007204aa25bc0a318b612dc01d812b984a04ac3cbc6490c7f127c34844b7896e028c324804b094a1a4225bc0a30c92012401e804709321a4464f8c25039e197433b86750ce6348c6a48d5f00a64ba466084830ac609e40dd92f106a243b43fc883f08a5120e0e883b9077e073c0c6819503760dba150c1cf0327053466f40a387620f0c16684830542355462d863f1a8a01240238c9f007a30940118193014604ae07e8d4c8147354468582230fde0a941078c25039a124c57c8d49082e01542378a27144a04ac0518796832701246858d5518b6088c3f391bf008e327c01e8c25039e12dc57c81931a9219dc33980551a46357c87692e9253e0d446608d4103764bc225bc49918b6355468582a5193e0ec41e182cd0baa170c1df84df1a9a436425b85551ab60d341998ade965335246a68af989da039463e4a279b1a088a31fc2a118b6355424185d50b86109431f84b909c2289c1528d0b007630940118af924e620c441b91bf0f5a011464f803b184a008c0e881cf2732065c0cd81a919823504978818d04a60d442be8d2321da352257cc3c307720efc23a846908e635446a48d4d09d649042a584ed04da095c90c8d591abe0ddc63e8d411a460b741aa8b28944f170c2ea842509c20a8462d8d550972120c1d883c3059a289c570cc2501f2337a513c1cd144e00e464f89c783ae337a150c48307620f0c16685d50b860a846368ae109c236246388c3d007634a44e38af9020612846d54af99b3a03a464692231b5612d42328af8a4470f0c0e683b9121a13cc17b9223144a02ac57c522388ce098c6d94caf839e32924e3c2a118da271c27e937a938f0a842418c71187a2b846c48c6d1b7a32bc4e38db308e2488a4e3c2a1090631c461e803b07620f0c1668ae11b1231b469480391966271c911cdab09da4dea4e3c5c30baa138425a89c6995f073c3738db3092232960a68cf898e30a8407d8c6c95c331b401e94308f2313cc0748c8085430ec41e182cd09061e4491182a115c21be607f8c1885432b8401e82a101fe33aa150c5c30baa00f4270803900760a8425c8c71194a1be46564ca58972170c2ea84e107620efc25084eb15f232a42338caf0ce24a341a68277194931c60e68a2703ae315425084eb15f2271c62eccef08ce33d262ac1cd144e075c0818cf2938f0734513803900760ec41df808504ee271c1a2812f15bd2b862ea83b10b860efc604803d007600e42708d290de631a45708c55286e021413b89c718ba0d141c08ade98ab19c4251928c95c3313462a8c610762170c1df85d118e20d342b08ae0a44703ec3c888b7916e04242798c669b1f12e423a92729b1b1fbc97c93989ac719c40c94ca58b86175427083b10f0a2c1c25c8d631b1e32941988ae495c314dc1998ae09a7734ec024803d183934ee616803b1a2132d62768dae9237014c88848b781de312a3c8c48307620f0c16687910dc234a4690864118de088c3f78835116e00f407d8c40916f31bc01185d5039a170c2708d8d0972289c21980fb188200e40428cb50262271a3c8c48307620f0c16685d503a207342e181d3245a011427086e11b1a31bc65a84b90542289c0eb8cfc890707440e984830f22084c91688b70042246c69d82a10dc231ba69dc5c30baa13841e181cd077231b46de943305ee34e416b8927015e22ea48dc3b107860b343c881d303a2084c010861d046e0ee48da890a8f23120c1d883c3059a) (ReplayFast.packedGroup 6 0x36ac62e91c31b1231946aa8c67196631a468f8647195234e41308d6f26c21f9c93780ef191a13b42798d9d1b7a01543328c6e99530f0c62e8c650762319c6598c690592347c6aa858f1b56014c6548831237e4444a1a8dbc9953163c6d591c31b1200ac0e68ca91b3a11a48ae84b1018932a62c78dab09da03bc6464c6f88d2113a634c58f1b56470c6c4802b03a2074c109804104ae09b40108d391ade107c02981a918d1319e632858f1b56470c6c4802b078607441d881cd03a600fc63382c90426095c11480211a72054c20f8053032e31a66ce84692661319e0e681d3017d31962c78dab2386362401581cf04ba09a41398d391a3e35bc0298c650fce1fbc8df8835253e370c633830b258232340768cf898cf163c6d591c31b1200ac0e680c50962457423492411b39319632381cd03a649a49b08297196600fc05f4c5d98da242c61e892781f233e2487d35322b9242e1e183b1039a074c137827502560b2401b80be8b1f17542e5850d121e140c493890b18da010c62e848503a6074420e80670042187c9be8af908c2163c0454a2183a2074c10a80730041249e28685c30baa136c4878c8d121631b495480371441243e493890e98c350f4934490f8a1a243c6aa8c5500c2317661e810719f131562ea85cb03a6073c07182ef0a01249e4858c6d0a1a243c6aa892703a6073c036830b01c5243e487890b18da14341e183b106020b24493c5d5039a170c0e980c5017e010c26d490f921631b428685d503a2170c0e98041124e243a510c0f11879249e493850d0baa172c281890b18da01040e681d31442355415d80be944301840848c3c924f019c0368c3d01e23232487d22d09b64aa2485c90b01fa30f2485c0eb191a0284030890b01460bbc6de86e5121d248e0e881d328a5243e13a8db29217074c0e7806101c523ce479890b01ca03ac61a490b981203c463348f3981a312c07e8c86917730c423594311a5230d2452d43118711be60f98c18853b0a7409586f918b603e40738c2500c231f237cc10501fe03cc604806118950a760958cdf18a203a407d8c7500c23062095c8a50df2128405186f9114a271c1d883c311760b1c1158af9045a084c6c6829d0d5e18cc20f826b04de04ac1dc840911e522ee05186f9114a271c09581d10772074c45d82130caa00ec13782370042107c8da88f392a6233407f8958917704ac45d80ff01461be445289c719d604ac37c88a50146271c14e88bb12160f0c1dc80e911e5242e2588cd919d6241601a864728aa4d1a479cc75121a13cc27682f704c6317245dcc510256073c0a688f3121a22ea479c0a30df222944e383c30772241417d82f709da23ca482c0a30df222944e383c3077213cc27582f511e7098c466429d825623cc14e890d01fe22ee0798c4a853b073c479814d114a028c1d883c30df20a7401d82c711764d3c4e3812b07720bec17b84ed04c603fc46648f381460ec41e186f9053a00ec16388bb269e04ac1dc8c51120a0bdc13188f2920b24340748c7491e733d43738cfc919b3184634846718c922ee051865107620f0c37c829d00760b1c2e187810d7d0a760e881d3053a1e4630e861f00410a7605186f9078607441d881d314420084315829d04de513214ecc5503a607445108021083e028c37c88a5138e04ac1d883b90f224d3c45d825f04aa102c48588cd1a260a7468d846712a522ee1e181cd07720bdc486890f1176241405789268f2331540e981d11442008420f80a30df2229409585d507860ec42e583b9058e09541358c6f124623cc4e3879098df31bc27980e9191131be20f85d50786172c1dc88f29247107c1e183b918de0bdc486890f1952248a637c41f09e631bc654c46701d23212637c3b1077210244a94c5583a6074451080210c56107c05186f9114a271c1e183b1039e318463286bd058e09bc634846725e1288605183c30762084c316944c938f194c01e8497138d256662e8cea91e70bdc486850a914b1be44528215195223cc63380a318de1a542ea85c309ba04ac1e181d10762074c12f8255058e256451080210c3a1af2510c1171ad20ec40e683bf007232b41a28c55065a02ac51048f38256040c4795455a3f249ca935c46b08e235e2479c6f9114a04ac13188f298df04ac935945518d21b9c6375455825649ac0818daf0dce369aa27c41f0a0149ae37c826311492566633829d022d23364668c60914b2564452944f025651440818c649a2717542e585c30ba2319414e8d1292b3513c095810312b132a60e881d3083a00f40104959a89e04ac07b8c4a914b0ec41e188a5058e513c37c812b0146040c4ac4c5788ca360a4acc4470baa172c62b895924d61bfc634849d24c614024acc95918c2194c01e849b08812566232925318de4e14479c6ff18d1233614e8d10914b1be42ea81d10b96074c109803b0042107c281944f03a6074491685d50b86137410986f900760084452812b0206318462b84650cda017c0e981cf01c60b4c92e48a5883e1be41d881cd0772073c6328d79096a23344798cef03ae081c65488a512b206f42045453842600ec010545187860ee40e981cf01c613f417b544f98ce04ac07f8cf2a89b0b1c35e544b888e488aa24c39504f1498e3249262a88f053467552f1829a314237cc6f925e151162768c88a6df124c9b7544395f2)) (q (ReplayFast.packedGroup 6 0xd443fd90ec98f7357c0788c7d00d601a4691884d1981316e051802314bb315c14e42a1804612246a48947054112de24a84b6928f118c234846d14b91226244806d18fa008c05180e518b603c462b8d4c8913107c0118a210ba219d405181d103a600842448d2307720efc920854b091a357c1bb8cc106b6251a244c64913bd008e2e880a3000a04ac0218c7b1a8a008c23484731a9212246a64023800a04ac01f8c7b193e010468580431a8a008c2e88caf1a9232141308d41190201442a58cc0990b31ec6578d49000a17440518489190a3532657c005025600fc63d8c9f0082342c0218d450046028c2e88055190235041308d23196a19c46578d1f85a634a265acd231ab232d44378c7c9903323c0d492fb0fdd31ee05185d1194a31ec64085d50b96140433b87969903174463d8677194a001409580a30baa172c65782f30f2e140a63dcd1f0146174463d8d39190131ee0028cb501de31ea6b7c5cb1aab0ee43c54d39800a04ac34a867125ce1b5c6574d2d82123652694c66d24b9347e0518ca50ba208e468d8109020a33ca68dc0050baa172c3cb86711a27142c65ac3c307720bdc4864caf8016003432483b10b861a5436c8caf0d7202ec35d4ca58ba2326e9a480a2991f191c9b04c81821234c2244c6750c92122434847bf8cea48ca0b9c7e70f7e05ca2e8c07701460a742e8846310e63294647846f08ea50bc6408d78991f174414e80a308c621cc6528d8308d2326c6cc45d18ba2323c6a84c9b821203bca228da6991f041467a4c8181de13b4640497598ae028a2e8cc9b12ea17446a684ed18fa03b466f45d1991e03bc2e84c8f89fa13ac6a68c8781de321a2e8cc8f0ba21b9c63e4c8f888e032c2e886e7242117462ea85cb0b86174465a8c8e9937326c4ba4cd18266089264dc10901e231f427e86e51ab13216078945118f925d614e80770146073c6898975190a008c0158029004e346c2868c9b09b2334264dc1cd03a6031c1628d111936194c2ab84449a3701dc05181cd03a633e406382c5000234a46884c8580ee028c0e681d3190a04240608c57017e347c14b82c5106e346c0004d1f896232b467c4cd1894e511a642c0a3000a347c66884b1190a2174656810919f1347e0208005052e3214913882f020a3362642cc85107604149c68cee990b074c0e7805500a6013c6968c8505e6038a668c1cd018925d66a48055014607340e98cd1014607340e989750182315c05f84b109b2353414b82c51a8a498468588371a371e6c41749758cc207340208d0b1a36010c6a289750cc24c8a689c29d0146344c6a48d5900aa34840118d1e9a4317542e58c570a01347e33080a3039a010468586e51a9a135468dc0c5052e346a689c0a3039a042468980550cc21b9c6d784d518ae03140118041052e348468dc82f24e2113a689c6e71b3d33e626a84d91afd3346011802b0052351468584d919670b140634caf82ba172c1dc8788995b18ec93948618cda218223fc47f096d32966a884751a89323616084d50189312e07680f9189531b66cc84691b0530f661e8da685d7074c0e782eb01c5319e0e681cf11d608244614c5789aa4aa261ecc571b31249e32486bc8f2307440e9879092170ec42e186bf0d7a19443c047f180c2435a2c7c5d50b96499409540a38fe2163c6d58c67187a367402a890b1b12028c68f80350fe2118c493807f076207342e181cf19f247fc106820b1439249e3f8858f1b56127c6d98c3d1b3a198402a890b124e362261ec7f10b1e121c6d54927994a1e9a051c7f10b1e36ac24f8db3124e00ec61e80050082028c636890b1b1203946898c8c924f1fc42c78dab124e319e2508c3c924f249c6334ca5a4de31ba633c7f10b1e36ac0e681d318da1454060490b8b1e36ac24987f18b1e36ac48580050fe236246578c67191a01b403080691b3a30f4668846f1b66470c32687bb265231b49be8cb31b7e329401285350232066c68f81378c8a0ccc09b4ca58f76470c1e183b1077e09a413682cd069243aa633c7f11b12163c6d58c651a3631b23f8c1cf194a242c002801507720efc6338c3d08ea11a46d98d9d0cea28840388cad04e64a346b7836d1b7e1d743488dc30c361fc2656c90b00da32340778d5498cf242c002806100ce32346ce84671b6609bc1e183b1039a074c68d8c6d017e09d4164490b921636cc6338c6d014632b46c48d13191a346e0738cf89a27163c6d581d3039e13b40718d9d05d619842338d3900be344a656ccad187a319c05182711ade242c6d993070ed236fa656c90b1b66074c0e8841d195a008410a8d390cc6319c051858f1b56014c68d8c8d09da36742378d129a37319c0728c6c8fd31fa492c4d1383a6073c6894cad83a6242c6d9803d187a319c0518c6d039e32b46ce866108de01540728c8d1a27038c16982eb089e485c69c4cad807a30f46338c6d0b1e36ac27680e5191932a632b936e98cf242c6d9858f1b56073c6328d8918ce00dc61e84751949319e4858db30b1e36ac6338d9d09d636f432f841f18ca362431d81d1039a074c05f8a21004213b414b8d390426323468f805705ba00d46304c69a38249a2633c90b1b66073c6338ca498cb010c6324c678b1e36ac2378467187a362401b8c6589a64aa262ec3c3076207340e980c1018a0104164490b98ba242c61e4c5d8b1e) (q (ReplayFast.packedGroup 6 0x100455280d107f62e240a683e7075605940fa87e10f6e25d2608c3f5165214445d64c0987ea2ca45d68c0907ea4e245d94c09880205341fa8aa507ce0ffc59980d1176217dc0fd87e10f6e0eac286897592ea044405080ab03da293a594c3f5176617f42f18af98a2e18424efc9df0a0d2b86023855d27c92a2e2f881ec94bb1adc2094a218156077a4efd2c100da14024bac3071665251e2008f4e924f01041628236924712a42eb84cf0a0d22ee3288ae0823f047c9bb47f190ba489c41e47bf808e434a37cd2d50c021244326927b1e8a17a429385088cd300d432384308b97018c08e81b30321170e2bd875089071944986445f989631440728c74878711bc23a8d7886ef0ccc11242eb8ca64dea017c3770cd230e405182eb000a22ec61885c3078600bc61a86e5188219e480143c3809a197422f42eb8cd230e434585c30fe200041bb8c3105d60f0c32e802f08bf20ec227402f8b86188430b86691872028c42e9227005e1efc35e43c380be096461042eb8b860ddc31086170c4a188c2ea85cb05d60f0c947850a87870ddc61882eb181a016461485d50b96308486b850b06ee170c31086170cd230e40518679188e4a7c3fa885d244e1efc59486bd114a00ba175cc290b862be41bb8c310cba19a461c800103a6073c07182eb05a6308402f82431a521fd4a188467244e011c69d925918210dde2e1845f0b8619fc34184830b8619ec62083b90cfe311c341866918720efc60a8377078630342768922878730841ad8c4107860ee40e780cb05ba0bfc37c49238dca30d22e1c5c312463102017c4d1005d248e33486e31871120e2be84828b8719a461c90030fe213ac2e1402f985a12c426a8cad005e30223dfc6691872000405182970582251a2e1cc310b86118c4918c2121ce19a461c80a30d2a20ec91389270f7e19a461c800101462ca46328297128f0af46048c1d005a20ba493c6690002028c61684a70a2a242c14b82bd128d248e3348c3900021dac12c8c28921f145439c45c38fe2028c34a8669187250dc27594310ca6170a3f8c66918721efe37d8c348b87107461883b10b8622ec235800b186a057426886b88cd3028c32487f10ce2277c00080a30c921fc41348c1d0ce21a5464d8c310f7e3084873883b0cd249dc61647f18f7e326c61880010baa172c28587f104e6311c610866d00be07441dc83bf039e30a41b7929f0ff220fc22985630aca30543fdc06903291fc664d85d50b96142c00087bf184230c4051864903a6073c33987f101c601a460a869108c609cc7548c288fe319cc64d8c310f7e308402f80a30c920b4c4ef8d288f7f097400046f98df22a2a334c03510ba489c8ae85d109620a5c49342a1872e09e2000c2a1083e00043348067091e28843c88af91246163e34884b78116070c13d40018542000461284b7090e123461a86ff187112de25b8001053a028c4398c2505421efc61c942f183213b40798c0c896f0004a1b42a18002028c0e7858f096e0a8414e887328624b2a150c4b70b1e028c0e7866905421fc409588730ff6053466f87fb0256028c4878c4c8ff749ac6ca84671afd1fc63f882a18cd20a8225bc4b70002028c61c866914ba12dc0008c390b1e028c2ea85cb2502073c0958873187a50ea2c7c4b70baa172c231897509361284334858f1aa236643fd8d350a0617542e58c7b0a011fee3fd81d3039e017c9458c891a3e038a3fdc06500c234d49458c888cd3001401b812a8b1f19a405181cd03a61fec2c746698b1e118c3348c4d839a074c06084b1017e0a5c62d863b189a1bfc08b4c5b8dfe35fa62bc05f1a51313601a8c7c8cd3342c6a280350cd121be02f886e92eb12dc0008c3900021bf461244b7800212dc252849f186a1c0461244b7814619249f480a324c60a7405184b7000a34824a3cc1d0ba300d43239268896f000405185d1025621cc4a380371a3612da4a3c0a30c92510a2e8c5d50b96309468985d50b96018428544b7986230d46208c2d18421194929400181461744000846324c6329462d9222804733340cf8cf28003008c00082a192ea0a72000c2a1000234b4011841f144212dca288947054112de2e880a30cea192422c8690800317440008025004e12dca2087bb189912de05185d10046000425b80290542315c084811698af028c011890f839a074c3fdc2c5017d12de014802b039a074c25b94411a22135465940018046028c14e8c5728960a7422382a10146174432485cb0d2a1fec35c86bb0962135416280010e7231ec0848d31121e33e263dc1d3039e0bcc03580e2928f0424643400180ee042400047fb80460a7405181cd03a6030435b80be8913005494c42a1814612241504669814607340e980c1017e12c414b82c51a16191c63e448998b635340518023091235244a385d10cd219cc63d8af88cd30a742e884991a8a00ac62d80a3004612246a489470baa172c33487fb0a02004c00a80a30c920ec42e186950c66057438586b90d76356c2588297058a190c6858c7da4e647e493447fb853a316c0518023091235244a38d4d1a9201542ea85cb039e03c463e92c10a020b4c1798d291a4519a662d84890baa172c28084891a9201540518023128e316c6a68c7b0cd20a740e780f118fa0bcc96046699abe19a40e881cf1a46213466084830ac61654228818b1082) (ReplayFast.packedGroup 6 0x1e406880cd155a1e640c488410c2a2e4422686890d921cf411e866e8b2b08a4a1e8205072a25944b08a570b2a3b84690834b177a0c7409481490a22177c055942d17861f5442387790d421acc35684bf0c66109c5d980890d1a09fc141868105823b6c76587631da51de610285950d3f0f6c3bf4595a87a295c4b08965040a1a7c35694210b2a32945e84595a87a081435b8bbd015614443bc86a10e562f0c2ee87190b2a04a4a1692b18faa1f4c4238853098216dc29e4595a87a081459d83070d6e2ef428886ad12c20e5411483db068a0efc18c8b9107d21654556944117a11a7e34f92f10409351639f856b8a4217dc2b5469fa5620c2ca1e8a57177a02ac10285110e562f0c2ee896112ca2cec183869f0252051ca1687d50f6e04440688aad259e21ae2008bd08d3f50f41ca820516760c1c52b8bbd015614443958bc30bba25844b2822907b60d146a283b5077a0c645c883e90b2a2ab45e8860b10d646e49559431010a1a7c13f459581a204443d887b30fb6209c6bc81fb179216cc2ca84bd084e2eca958c39504520f6c9585451851a0c2c16454318d9650c234fcd890ce61a7ca10544593da511452b544fa35604529d5d3ab0361510e2ee9442a89b4b0400292aaa89748941a09414a88f27b452b83410e563e54a22c131178505e60bc92fca88704c40ee54418ee230c4064860b0cf21b1aa1ec39127b950ee09891d2a86f003400f8154a86b181c3c587890d96360aa18c6d1284150be1da840ca85b02ac0ed409f8162027a9e7d3cf0fbd50ae92e92fc88af115c28253df88ce39fa9ecc31906d94f3e3e381ae9b33018c6cc53cd8c124f0e3c180692371052e1ed814b016e079a828d0511e5a0b748374eab9bc63aac07e8f58a77f16ec2df850aa76f378c6e680eb1cb94e96254850a8f1b19cc3c6539988aa1804280538b81a22ab29bdc03701154de6339874ea6df001c07153618a66175a9a9d3d123a54d2618d83c8a59f18243c192cf23714d1e362878aa677018c0c853358cf24c543a7533186fe27b2102cbcf0722081260ec06924ad08d611a8c1ca64721443e2428b87e61022144c311236908169ee8bce82c3057c0b0820501960a2c172861505121e6298ec24d06dd34d632380351a694c469888190a627182c200886aa6230c6c08e8344a087032482186c501960b92987c7490f194c36510941d16094bee92e91b8a5e30f7c52e52e78c0201ca6a2c3db1a8a0d12967c17524b9064e1a583490caa0ed40c986bc965314442ed8b2886b31f6c06883590b6a07ea90bc2ad0d421a9c2098bf48d3b0f244a3869d242d1b1e8ea815c85170a2c36382e4859f0edc16752b1a56230840a38344a59706ec3c152998a1e109c25f528f84360d2a944d20b17a14a0610c9002a4ef0ed41a252718eee0a441e4435983921f6c403835910490b460bc82d09e9f02f47a7526b9436034451952658802032c821526187f648428eed1dd0fc1497606e92cea4ab08e44a380cb05c5037e1f681fa81b7037c9c540d581b6035291ec233028e0d2a6bcc0d107da35e291ac8030fa948ce0658946a45b28cc5108b44a4474b0400292bca42f035c14a52118c0e1e2a8fcc72f0691466609e814b004121ae435806b208545760b481aca1d717c46af40d581aa0082870c78323ae064238bc31d0e2d434e48889130c651a7e256869ea0070c6c010435985be0d640fa4f4f8be207ba6c1c7471b053d168d48f4503d93d268f190e107913d1601f80c29b8707b48d4803f257936fe92a8ec920d203ac7964dbd81fa3b225f4c31d079129c65388a2117d136ce30d86170ea536be210944e9b57010c2224d9f8e2218ca6cec6070f0d366603089469b2b026414a4d898c1610043c646d38da618ca6c1c7430c6532262f68c889af317dc0fd4d5f8a2a09126adc0d11ab305940fa4d5187f20f2221ac43527e9337e1ee8cde9a9b05b42fb81f89a93173426d4d45877a0b3a444c319111134ee1ee91a89a7308a41414d358a264de2657c5ef195d289e0168a26855f195c1574c65895231921bbc64506ed31be02a8c6e86e30fec1b84d318bee50b21e1c3c3286134b61f193ce9a530f3c9e14d23804a4e62690c3db27990d7e091835e8af3010c2bc41cb80ae4cd208dc1cb02351c263b68708994b0c2c6524c7d8bf631f2608c5e31821347e01a915c9a37017c8cc49f380e227ca689c649247934461ec940299f3018c9894cdf8bda4eda666c57f246933060238f48996b01c49884cb387e648c2493c3d703d5038630480e086771954493411f8676047a3dfc6570f7d273e1ec930e80e701cc4e74049809243aa3e0c3f5249a1f043c44caf8ee21344262928923fd32961ff86d3049647b264fc5df2855326e0f69427018532268d481ed012604fa643c247259932162fe933a98fb12a428b8506855f10f42f882ae98f71774a0e4a218bbe2882070c3fd01c208122c0c67f0b021182632d31d09b9316e1f093d88ad715ac0fc4c25829a10046124c4d83f64e740894c4b8bee059c0fc4c47861221e261ec3f7274930c630584010f1130b60bd83f906d930968dc814c98430ef41d68229059130761ed93bf068d3046254851709bd3026288811092eb0fd45d993df07ea2ecc60489750b262792594c1110f621ecc3ed8827277207ea4bacc1107ea2ca45d683ff1666))))) (q (q (q (ReplayFast.packedGroup 6 0x2782171c2e707460b8aa22c64f059550f61f687ae83bb0f3c2ee813503b94ede01c81529a9b0fac6a653a58c2e1cc29c3d1f3066d3b7e5aa80d11599013e0278edf25114da60788e28a68f04c46fc4edf87223b7a9a1c76b1da54cc67798e6b01ca3d8a369c6cd0da54c7634b850aa61b00140aa52fb807209e2978c00f000a030a967c01b001a02fa962d33117214ac69058c06a51f0f4c1c2840c9dbf013c1e98edea4e3141c9d285152175434e327864b069542e61848af29b074e740fa4d518c5218843a94ca58caa1aea5f4c77726851b3e36786d50c652f8e31086ba830b06140c0802080f31dd45f4404f80f242e46c191f1009e2f8c65283131d9224b42f783df0f02329403c8313009e2f8c6a890b91b0647c4a234d83809e42e4a25804f194a01e485c831317c603146c18e290bde12c41ef832508261e0426c84d5067e4194834903f0056191c23994550449360e03c80c51aa2360c01b92d3017e003c04b808b0c0e14542478502a17332945e7492d925a28ac0558b049d5702649b44d83994a2f426a8c395009d32961c8804e97c70e440484b29a76e3aac07280f11dcd29c62f981cd27ee510434a80c892bf17bc20986ab288124b605492c49253366404549138a5e175a3dcc60923aa4bea3d7c7db100e07d416f815f04720db2337c7df0c2b1f1c0d64295815a3022027c04f07ba073430a87730cde17cc9fb8295080203248f1869528810a5614a866f009e50549fb882d0c2a47c403c809112ca25845e1860728622cec55683ed01a21a840508b29177a12a426a89de8ef30d1432c83488cdf0a545e74615852a2f422ddc3f906dd165625780c288570c646a8409181222cea14ac04f07ba073421587710be6505414a83f523c61dc49c3866e852b013c1ee92c3159e01e45ab83070856013ca0a872527ee19442f991cb105a1dc41ee92c3039a2c642ca91e30b760c6478990b90d320a540f7800f003618cc12693d906de1d2c96445bb8a460a1c50680d103262ea43f087df02ca0dfc3db880d0f8e0b940d6812903de028437481108b2b283406883ef175205941bf91f11e5e3fa403492c08857013c1ee8778855709ec14180652429064e6ad8ba882d742e41e440d3a73a0432027c04f14ae165468880d2823700e40aa40d3809e29f2048c30315e5013e02780910b2a0f7c30a882d0efe1e0435085ef0d3e257a048c079009e0c1c2ca83df0c2a20b43bf87810d4216ec2ec85ef0d3e2c1428880ab163249340c98695270a04a435e942d04621f541a387b70632044408a80d100ee2a14989827e809f01e456a830901520f4449689290b2a0f7c30a8325105a1dfc3c08b4b0d4217642f78c7b168a1f3c3ea85110f6e200c4238c470982045425f82ad055616dc048804f005210ac1d3821b06960d1c0948319165a08943f387af0006034c0b5811a8d3f0f440548303050e1a7c3c6d235055916563c68a57179e244c0e3861500f20f4c5aa8307162e10b450583d1050e1654538831506322f8c5d3423b847a08ec3dc4bf380d2062a5f1c3e906fe339c4124a7187a21f3c3fe81d914e20a9a2cac3d1068e0d2410d81290b292f2633b92148b2b16540ec4a7182524a3a4dec04325a5244e4898bce92c7181c3c586cb0da2434a489ce45180d185630a8a570c2a244c4af80a907a21cac1ef8b3b178631ec3ea880327f21a8435384131779257e03c8af2922718545e74799a582001496946158f1a34443c687990c2924462ee8910896712cc68f491182621502435c4a90bd2136a434c2e5100e10d23e0c67f0e9d1e661f988a08f1b0f4c3bcd403180d1cf61f48ba88d9318248e2468987da1f6c40381fb05ca17d49a346158c2a1a243958523159e29f4068828706060f440548bfd0bba31ec43c87cf0faa201c40182e50dbe0ab2351c35917511a7e1e88c7b14e11a26495892f16ae19bea1893fc8c2b1ca4392872b07a601e4515891312222a1456a8b0b01a20fb42ee830716320fd430a81fb0fba1f843e8880d0c0e0fd43c587c10d8a104c172839f261918562fa94310f1510d61e887b10f9e1ff40888c7b283a28849fc850d0a262fec2ec8bf30d4210d45f14595a46a0a9a291c3ed159d10b658b80a914f5081607e8de480f3081403c941500f246c410280790a4610b2226c60b23a910b61028079039a50f44b28961089a2f4418c83db085a0fec938444da87a2ef4288844d13da08143958bc312c2259403c822917220dfc1ed9225029647c44de907520f2410409e80b1084e14743f88487093e008441d907720f601349c645258ce21e32291c34124491136102814300f350f452b8205089a1a8403c8ee1287a16543b889ed177a177c05585110a462cec185800110d22e4429287cf0faa1f6c42384c10b6648349278aac8a4750f410280791dc22ef405585df0b2a148c292d42d105a5112291c205287a0c1c03c8ee1177a14443ea87b70222032c0688aad0c1221ac8dc444d840a1a7c03cd43d14ae081403c86b70d421cac38c8595287a2f0ca228bbd0bba50b40558511256101e6102822907b6514452e8078885b0fec18c87292842360c98e4079840a1cac38c943d0b2a27b452b8bc3288a2ef459d85dd285a02ac3ea87d30f6e211c42991d30a7a15042db85230a4a10ac21684271792258c4af8511060e130408a81110d46) (ReplayFast.packedGroup 6 0x2b560488c0717a22af69fb941507ca1dc40e683f3258647c4912840f0716047c54ac30f062205aa4cec3ef071610322fad1ef0d2a17d22d0c6d712c50246048920b0b41257e4ce895f14670f8c1e4417b89e61e2a048ca33012205ec1f18bce950b0c1c59d4a6b8dc641aa52ec4f3235d24b616386950caa1ae2401c3cf100505ee0bd8a3314ad200e40181dc82f728cc0278b67146605ec1e78a5d16762ab45de80d1125910d600c801301c505ee5198a57146610d40bd4a5d812229745354a3f88021dcc0e791e3147e47fa21aca3314d616840488b3b079e29745de80ab14421f543db843494d728cc5e74a3f8d5a5102519c5a113fa024250dc68b222d033e1fa80ce93fb0f54188935c93db47cc69449d1807e054a2d0c5a117a1265e5b3837d17210c86190836e92c70c2c12383f723d9122e245808a92bf18bc00f8322925f005c00480c091ef005c06045a18b424ed404845a196ae168456780d114fa013c5c283cf11ee2fd4496c0ab14421f543db892b860e302247bcc07012223d61f18a5c91df513476445a18b422f4246bc22b010a0a0a45bc213042a09ea401c135270d1e7e1ea831127911a7e01b80c08beb185c36c45a18122148e18883f3019f0f5420740918122033c94443a781920bbc8d7432986fa2ea2067c091019e0a561ec8160851717ac3c0416187e223ba048c0cf01222b540b08a8501a20c1c14a8a2b16320a2c5794295809e2b8c51583cf125a2c14510851123590a2e1fa83d9009e2b8c2f784130f021ac414587dd0fa20774585872312c50a2e1f680d11af207ec58885f5116e258a048c28b16760584145831314ae02440548ec90f324e2c796428b819e0f640b083090516235c50d88d5146649ac1438a7d07ea1a2430387b10f161e2414a86d10d9629ac2f7815c851702a41e880cf07b20584027828b152a2c7c0688287170a0fd434489970ffa4fe2145c0cf05160ca41bc8d1116ad0ca614580cf07b2148c1fa892f125602a41e886070f161e2436886cb02ba17642f785eb283a2d145a587d50fa61a9c09a8803102a0ab41d383288a470a2c5ab4359826a0ca638f833685c719d4319428b82c2033c14583d907ea181c3c587890d8a1b4436582e306520fb447a88f702ba17642f78c470a222af2171c0d111ea23dc0ae85ef0bd62af4353869e85170a1c05481610a460b8c3d987dd159e03446bc8295065204446018bf50d8a143428984a927322f920b0c28b02c22bca194c28705c64e5a0b0c28b14ae0a2c0b0817b809e2d9a0b0c28b167602a41ac828b062602440bd91af01960ca41f48b91071e27b4764812f02c10ca614380a901220b8c3d9880902221ba417242e381521f4419485af283905ee1ac828b06260244067828701520f440e780c90d8a16841f4896117221e7c51081d9177a04bc4af89ed075a05ec61689470472032c17188090ffe0a9c19690628f3f16841f48b9112c20324362828701520f440e787cf0faa201c40182ad0d4e2ef44af83ad20c60e044f6817b24aa30b22d0c0c90d8a0a1c05485a1283a16bc194880924ca0b922d0c28708021f3c403904286b32f44145c3591456013c57183cf019e0f6414581cf0ee20fcc8f1895f160a28843ea87b715aa24b421ac3070a2249940884359819e0f6414581cf0ee20fcc8f1895f125a0324362804f147e0f3421a837906b228cc9168b45072e0e2c18487d50fa61a9c28889d1165a1e7c40a812f062e1c0c3b2833686b3013c06783d90516073c3b883f323c6257c4968a3f086a0de41e68c310e760324362860b06060a1c2d0835907164fe452487fd062e0fa4403881d28aa0d722d0c04f07b224b451f83f3081e0a1c18183cd018a24b41f98273072e3b4c3c189fd0eca04bc76c8eb50afe168251fca3f163e265c5bb83d1193f4fe491a8c9e886b0fcc21a80ce93fb27f4353878d193d0a2e1458b1893371c2ca0f874e85170a2c53e43598d421a9c2098a6a8517033c4cd8b570152013c181828b072e0d645c2428b87b20a2a39ec73d16ad266e1808eab13360e5c5ab80a906b30f6414383589d57013c5c2499b87b24b0a1acc3d106b228324cbc6a10d4e104c5bb443587b210321acc12f03b21f54401921686530f440e387d10ffe1e3c0ec8329054d033e067835925122c5c1848acd085a2d5418980d11d921e647964359962e0c240278b83019e2b3453d842d06b22d541878435174e265c1cb8a0b1d9204bc0b28f951fce00fc3994997974e2e0c1be9458886b10b453d8b17159a0d6438d8b5486b30c241e8828701a20fb421a87db100e0d646bc81fb05ca2e9c6008c070bea1b141f7930e90d30314772471d85ee0e3c1de8c868e370e2c1d146158c2a1f4a067c0cf179d0b8618f8c86847b0bbc189421d85e23aaa067d453174e29ec21680ce82c3511c7ca40cf962e013c5c183cf062e21a41cb8a0b025e0df40ec87d3102a0cd410e83370e361c743e7881d100e0fcc06792b116a9033e184899b132e0a1c1f48c070c16032461886c50e760b94170835d019e08f40b05459861e418aa29c38b009e2e0c53d842d07e618248e28a0b025e0e04a29486990d20e8c5aa4869962e0c2414383e9180e03248d786c5019621a2a2bc3af081151560af923305c9514e8dc8ecb1f2e511e01f92d293c31f2c40c43a3861e1042173c38106fa)) (q (ReplayFast.packedGroup 6 0x3ac76549b39366278476880e51c61278607580f11b9526ce79a8ea701fa377a4d1cf2d26d241a24d0c0ad0152285a4cfc77306323d324cbc1b30f0525964b28ed101f638c24b2c1030212372a4b0d0691b7a38a24afc4610c4614ca450c0ab1445207e068891e903b0f740e6880ba3c6400c1e442d985b20b5482e48098c46185c397480784525122401c4610a01200633384d68fff173428547798ef247e23fec62f0c4a1d4a3a3c5f702da07f2057c0af0d4e327a1cec3ed18950d76a0a93ef27ed0ca60d687c30f8a20743e8835d073a510a0b5c71f1005050e0b3866f189502960e687fc8123059c9e7404f809e0c0404880a524162a141eb935c82470f5c9f0404f8ffe05ac09180910e8e20040278143024605ac3ff8747009e0244400941527ee19440e680a50c0e17cc905899710121e1c36586d10652201c0e09224900f048c4038f54865313e492d83289013013c32883e50e1607ae0f58734900f4e2c59d404fa5664b1402791da8e8f02943038091039a1dcc1fd87890f161d1c365880107ca17cc8f186c690032f3c3ffc16b01220f5c9ae80a48ffb17cc363421d8c9247ba0b5c16b012208740528d2d24160c4a0b5c091043a50549fb83e5014a1dcc1fa840d061e0c441f281cd071648948f8811f02d51fee1fa870e843b2f3c10e80a50e7b0fd4a0b421d843a482c052469d8cb21cc210ec21d0d3a0e5c5e7469d8122029434e8bce8e4f00ac640421d979e0874091809107ae1cf413983910e4e3b7c0488f370eca3cf498d86c28e7b0294048869d87ae500a10ecbcf014a048c30383a7012207343b983d707ea0c44926821d07921c4c206832387160e441914329886a0ca431945af80c24dbc0454489874e1fea153c3a717e5048e0488123047602945e781e1880207343b983e523c629c20a0c0b70282079a091c123014a100404881cd0ee607841f091e314e22f3a0f0c123054e0292091c0a501220f5c961839118620f5c96184010c161e0c1b491af019207343b9812307920c4410e40918b5e0244244896112ca1cf492280a50802182c3c18175238a03248d78e9f02fa30c433c81e10ea6497430d822b25960b7a2dad2670b6a1c040808dcc8b6b499c6e880ff1cb916be048848912c2259439e9245014a1004305878302ea05f48e28c31019219e48d781cf03c21dcc3a9925d0e261c2c2798085264a4b2c91e89970b5e04040838dce8b5f3bcc07c8e6a891307844fe80a4885b3b2471480e51e590e9e00b801101c50d868ea8d9f0bad0ca6244801b01c50bc630384eb2499092e1ea940283c3092c048873d014a46bc61880c9248a10043058679238a05f43a981e121723a7c153861b0ee6073c10e871307920f7c4cb92cb05be437c0428041238d0b7e13d827901121a42153c3a70625092e0f080a5049602444d983971a21092e05283f503c20f643b981cf186203243058d11235e1e0c125821d07921c3c091c123054d092e16f824a83c307845e742e5872a08bc0428278854f1c4c19141e185e202941fa8393170602941fa82f1012229ec58b842d061208245668c310192182c8d7873b0d8a47143c180cb174e057c0e38b55074e0d920e3c317079e071c14383e905ca0ea4404880b0b5e1f443ff881f03c20a9c196835c85e3491c04842df8ee60d841b483c905e2251a125c77306c20da434e40a597a2228460380a504960b7c3b68a0c85bf082c5e88329159d092e5e88b19180e2284052830912be28340a18b85079a47c4050922502524fdc35094150e320f949cf8abd17522b3c18b81c9049629945ab828727f203449c787fd100216d43ed8807102a07f416f8353066d257e1058bd1157a2b3a450cc07014a29f4104820d159e28345e883f307b220361cb840c8edf0f3c2ee93ae8edb0e5c9ee42e182ee0b8239eca5704122ab2393ca0b04162b32387c39111411a8e1f08f4e899b02aca278a20865334b411d42fb87e64b62173c0d118990aa6160831285274bc49bd4179a4ba05e401042858cfe49e2125c3eb175108ee1eb92ba843f12849c041938c2e195415540a5980e2b540528bd0825b34b418940a581224fdca0a83e50be61dc402780a5062223d435693c903260d940964193862219440e683f1051a478c4af83c90e1e18cc12586cf23d904b6027873d17522e141738b57159e28345fa80d102ca064c3f087df0f6e1f1c49580a103de04a40d640a5a82a1c649fb83e50be6013c58880a507e20c3c2058379072e04b458c8b85159e2ea450683cd062e059410f8bfd026606b44f08336843f268c3558771039a0f948f186510e3217cc39187270496087c14286cf05ed087e0278b8517520c5c56783eb03920f3450681cd043e07bc094833710221f6c41285b5249d087e5d48acf141a05940278b85062e0fac0e483cd06121a8405084cd271e330c9aa818e825b19440e686bd0d2a0a4c5f482fb023e4ddc0f780092579029658893f70d42505438c804f0e7a2ea4052839723e21044050830116322e145ab8acf06520f3414383170392339c9c740a597521cf40278b19170a267c4d08b57159e28341948309079a0a1c18b81c901a2356c35187dd0fc21ff4408878f101a4fe415483370eda1dbc16f80a7014a087c096823a96230f944ce4b0b895a1af2582c37b066d2bce003801702b12b8e912942702b1) (q (ReplayFast.packedGroup 6 0x158c4a68d9b199630cc26b81a319564c1423184750b9e35f24a6c3c708a2118c4a2846f199e361c26b93010aae32c24a2c463078e30ec60b846709ae30bc60985cf8aae4c02204c3c107760db41e383c50b921dc42e782810812251432e86710cea0bdc2c4894d1aee34fc6b08cd71b8a0d4c16b8b2e929b40141dd83c106da253459583c507760bdc3b98d4b1a5e36841aac35505ae2cc2595c3c507760bdc3b98b2b197e0d5c2b28ba496571dcc94f83550ff220fc8f98cd316620b5c662494d878a0eec17b83c106da350c6938cc71ace35cc1ad85651655251610983c107760db41e382810c9e10243bb8775243218cc140841f07820eec1b6894518fe34ac4a68d3d989236942348d92929b1dcc4a6835506b6331a695cc231a5e11a46954945883e0f041dd836d0766118c24f884d081634f465f8d3f06ae251269ec7731a7a0d544a64d3d9ac21c046d8484d9a4e331c6b3884d1aed31fe3b9897e88131dd43b99378878f0954133826b078e102463f926b08c600ec1d983c11a32368c32d9301260e155c1a482371a7a49d46b34d3d9a32368c2ab930724aa0f041dd836d08c60f141d9877308d61d442b18d3d248a35ac3508dc09a7b1da469e8cb909ae33526d1d25507820eec1b68da308ce33246958d650eea1dc43b987690e9e1d446c886170ac61cbc26b8559194d368e92a83c107760db43ba87710ee6359c6978ccb24ca158c26b8cab0ed21d3c6d186170ab21cba93cc7691b8d49d63b48da296570b5c5954cc18cb63302935c26b08121dac3af8d7698ff31fc1e3526789d63602932c7730ea1370643282cc88130f1c2048c7f8076118c9044b278eea1dcc40dc57f0e99102613782551a6e099c1358d6d07760f041b68ccf06a60ecc1dd877108122e4a1e3c26f164e206c1e38d9a90372c9c137881b04aa347469b43c7964e09bc40d91bf04d635b412a8d3704ce354c6e08ccf0eea1dcc1e38c8b05aa015c0e5823f253e19741a88c7f1b750f1e137825504ce09ac5938d53083e206c8df8d6d1a6e1ddc2e983c70b92170410984fd1b6e199c16b824124ca0d541428dbaa4cb36dc6a986550dc236d26e0c05b10920d4c8888d9b047e37046db4ca18e9e34fa63fc5870ead2c9e12a826b04ce206c63f8b2698e334cc02f8d96964f46fc6928d43056a33143b987631ac234642bf8d4b18e21d4240dc26b04ce09bc3b88831164e354c6a187691aba19643b18d61260e351c40d863b0a6a10c42ac803319412c9e135826704aa09bc1dd83c118fe35b469b8b271b36017c932873b109a0d5494f836f199e1fe40dc883f10fa158c2e58cb11ada0ecc1dd840919ee069c4ee526584de0954133826b18fe2c9c6cd926518ae34da932c26f1b762c9c6cd82551a6e1dd43b982d71b6e4cbc1a88876a4331ddc3ba8213083a196c3194b2784de2c9c68c8dba964f09bc12a826704d6107c6b687770eea0eec1e082130e760dbc59386330cb21d746dc4dc185aa13f46454b279a6e0d541e283bb0cf60bdc6db82d7091e2c9a63fcc7f0eee0f141dd87731b821b9c6b986ff0cf61b6490c8d6a9b83107c3bb85d30eea0f1c2e485c10426370414286330cf61b9c3b18dc49b83195432c8dc0a48f1da469e4dc18de61da46e04c7fa48e1dac6b38d270dfe35ac279928b18fd495633086631a5d49363ad8d74a48f1b9c3b58d72a48b35c44e38d6a9b0f366c6c38469187548f633681cb246b47042e8522d87b21e02915c29f24d1485e3078576a3f305541c9815a83cf0f5c0f351f380ba159422951ef82621854a2151ed8bfe0fcc3c151c7895248aa85cc647217146661df83b906d94476030808a90fb19b443e46658cca219a88bc3ab075a42ec039836c8d531a4c35450df87a62fd420550b9a4ea10ca82ec0112619410e1ea93bca0070f4c5fa840c9e9f0f643bf4c09981211d4237911c9e9b177ca164dbfa54a36fa3a3c3eb0e8d0b861c782e09e6b0f5c961437780620dda76fc029022d3aae2f293929d3f00d497a4e5f8c02506a72dc071280939661ee919925020d3211ac64b046937362be8b109b7b0d1c8c783449b57005c0aa4d9f87a2077a6adc3d115e934462aa8348993f01bc96440df81a2037a640cb2901de03a407b8dd08fff04240818dc88b8b17143ff4b1180e2118253dc00f000a02fa538c6830c6510b62168a711bbe03ec75344d989b229ea4d1c9a31622377c0848f3498134484234912a9807397c72c84671cb52cb6596856097fb185c2304bf5876a0eac1a34bf3802e00240614be9824205525c1c21317052ef62f98784975317242e9850097230f4c94e442b839e10aa5c2d19923512e0e10b82c896ef3d2c21e87950cae0d2a5b3c5f323e2024c64d4b578c9a4df25a5ca5b01562f024b2c131035925866e78e57020639aa2f7cdd11d1a12e473a45b58b6a25944b044db8bde136a18ec31b06391b0630d86c0863b0f0418e9360968b0f749408349068e084c8cc4b3b8426085413f4abd84262af2596cf4b069528460558a10809708bc0254b1f923e0c0c4844b1986320fec1b64a258c2e289258bc03d08812c464d180ef01ee38c256ac007000a038a2a8c55127652b3e3038d89080242ec3c14abd842a09e2556d041054a41f2542c3db278129f6329843c94f7194c6d54a7181de03a46e54a5798ba04aa4f0cf2f20f2) (ReplayFast.packedGroup 6 0x4f4429e4c49872210423a7c3e503dd05f6312862f0ea61d3c200817c988b17ac2b04c33a10a15948474c2f8ee207342f991d4984330846904c2b86320e141f7836c984f23ac44e82071185308e2888c46903717943b884210846206a60bc6a71da9302671b8ed701ca3cea601c015001a4aa40954b85970a03e40828eea970b398407f8dd49657039c0768dd4964f37bc07c8eb291fb237410488fc94e307342f3865a929b0c348fa4945a3621aea482ced50dde3b4a40dc1cf103521de13a8277082121be14f85d0909b0a7c91e481b8bfe175a3fbc03521711f0675490828ec7178ca1147598bc603023abc5fb1b5d1a762fd85d68d1b11d49ef465d86320f6c9f5465b8ee617f48ea46598a6e10ca310c6170c421af22e4c0510b91172e8df926f1f5210ba2e4c029034601fa2e0cc09180512d625a89048b0f190491544518bca48b2227c5c90b82184202cc05927190f1e1a885630b950d3e937866118dd009e02a8027035201fa19fc83104a749bc63740498cba30cc2338c2e804b012419f802504a2352c227834e80930d3c012825304a2095c10983c70cb2012422881051a021da467444519a861da46ae444f820a33c21e3c7770eea107c538433f867e0d3e1e3802504ae30ec129876b18550cfe19f802504a2095c024433f804a0cfc90c8681069e1da43b184511b8d0d3e012833f24321a04129834f1aed0cfe012825304a20cfc37e8d42867f1d940128251067e113c37e8d5c889f015401287750ee2196422783430b0e135c3d4885d0e5e14d420445878352068c64a8ccd0ec632ea227c7750ee21a7219fc7651b220cfc0cb81a90346329c6648559243d0cfe3b28d91004a09446a3846f0cc2015422788410f5a01fc69186f3004e318c6c58ca706860cea15ac6810e9900961e3833f056a00941aac765188900961aa8024881318ec23a934a867f00943ba8771067e009413282b50812161c0828d008b0f1d9415a440986aa1d946ae43558eea1dc419fc33f0d390ad6012826d078e30ec13280499aa6041467b4025856a102402480250eee1dd43b9821306aa196c20f86330cb236e434685870e991a363ae8dba8cb70ad42048355243234dc1e38d9b1b0e196c346435586aa102415a8d37078e0a0401286250c2e1a3433f86790eae31ac07c8cf68eaf36dc6cd83c700820aec11b8757191621bc231846d1b0e21946d44757857601041d985c1042601a40498b8525a51a3620482b500921d846dd42b580920f1c13482b50ce61a343ab83b30776102c3b88bb48eaf084c32782e30eae4c042aa87610ece371a3abc7611a790ad6109864f05c609a41aa8049004a486415a8b270ec2369215ac75708d22c9c3b08d611a7e0ad49298dc48eaf1dd43b987611036364a1aac409009200941e38c3b04d21d5c6118c27078a0eec3b983c10ce619c41b78c4905ee0d5462147578eea1dcc3b0881b1891196e336805f0eea1dcc3a68ffb0e9d0b8e3bb8775083e0b8a31bc11d036e0642142c41f0509114632d87750ee21d5a204c76b00910d3e3b8875b1aea155440440498092359490c834f1ada19cc3468d77260215543ac8d74869f0f1c343834f050101261e38049050235b41a7c34f0dde35c2024c3c7185601246b384691a4e09a46a184510ce21022228cd431a4e0ad4204d2531ae50ad63bb87730db20b4c62b40498eee1dd4109841f009235b432782e2809300941e380491aee107c3438281056a19ec6b986db069e35c215ac7770eea084c319823108a101263ba87730b0e19fc3a6402587760f041b6840904d20ad46b680251aee1dd43b9834f10ee18dc6b84025878e0ad46158d2700a6331c20482691ada0ecc1e092ff0ff24be401287c108c611d42378d651ace33040248d1126011f063ad8d7505fa328c01391a0804b102413482b51ada0af401286f11ae111463ba87710eb61a746ba4025881209a415a8d6d1a4e331c97f87f510ba0f1c61582bd057635c462f80251aca114423193010aaa4932228c73b109a114431bc6db1ae5009601286371b1d0ad63b082b48eaf1554397434f8eee1dc41a744518cf64864933434f857a329215ac40904d20f041dd836d078e1dd43b9834f056a1f0462442b58eea1dcc15a87c11a7d0ad602984510cfe36ec66b82b503461fe497c84d71b26253423193010aaa49e226bc4752689114620f87770eea1dcc10986330cb2135c228927889af1dd43b98dbb08a315ec3ab434f881209a41e083bb06da0f1c3ba877308a248641a78d3d1a56361c3ab92550ac6135c32ec46f08ea35f226bc3c7128a30ca1a7d0050eea1dcc1a7874f18910d3e32e834f09ad19763ba87730e9e335a1a7c35303460d3c42482b51b350d3e3ba87730fee1fe41a792f9260a01fc2b1802b0eae364a26bc7750ee63282228c3c7200a102413483c107760db43b9865d09ae34dc6118cbf1a5e34fc2378b2b0f4e49bc98184509657068c2378d2300fe316401382bb193a0bf492344d7878e4014204826909ae19e46dd8c4919ae369423782b503461fe497c894d9a4601fc3b48c73004e371c15d82fd1975135e1e39005081209a41e083bb06da1dcc34284d706a6305c6678751199611bc30b865d0eea1dc42b18451107621743b48cd50e5e155429a8cc90c764d2a26bc65d04d20f1c21787f70ff20d3c97c883f24ca)))) (q (q (ReplayFast.packedGroup 6 0x59c2b54cbb90a61f7a634c6d10d9618ca161c02900a631a421742b7856e0b0c1e44ca798aa435a652c093007e003264ad1b9075607b2644c5e50bfe0f948d493a1284e48c43c18093001931c633c91ff0d2a0572636c19b118531ae34a867b0c65319e8518f3f01e238ea630c10d2356077a62dc753133e1d32622c04309b2111432b8784801b00348d34b45801a2d12617c00d1cb1202e006880a903b003440e4185801a06120bcc00d02f10b4600682d0984f0034a1546cf801a1b3a369c00d0da52de6006943095c30034a1a40db801a036a538c00d24b9035600680d494cb00347a449a9801a322245dc00d1175261e0068c5a92ff0034a12497d801a508209fc00d027d25c600693d492d7003495145ad801a16b20aec00d02b918ce00686328043003401044b388e612ca332c4170cc92516331805300522514217896b06fe01fa4b5c63d25e61ea24a2c0530c7a00a43fa87f9244e4be4112838100fd245e1e98c6a92170b0495e47f38376124c65487f3099e13142ba48eb84a61e9a46ec5572471233601e843e9123224466d48c38052014403f489d823a06cc01c87f0912333a41978d00911f2de43538ae483df022c01c81ee9037009460f829f187d0f0e1e18dac8ffb00e403181b301151ef630b874c8ec7479c5b947598242475c1d591a88cb704c40ed462f89be2b8492f462b801a0b341648093243508ee1de83af068905f60be8fe91c56066c7cb417d9f0e38040cc8e1880370024977400d801a05f402785930476006c4b844ef90a6212a20fc59b009d08ee2fe862a801b013c20f800d0c1e183432d400d801a006c11d889d041623aa11dc00d089e006c63385ff0476475220fc01b09de25c2006c5fb083e1794277877123aa18440068c450a3225fa20fc17d083e17ec317865b935205f46aa865a89df05f46b784ee8eaf17f43c3462f8c1e4ada315c78b0f0e0fec3fe462587f61e2a16cc0cb05b118762b290668bd74b2c961435f87de0d7a226c3852475108e83090b305ba3cfa16cc2d920a1006e00d804e88430f44a21435f870a1ef200ac35f0791003600a800d083b128404543c59d9e411415290948787009408b829f1a9d01261e28c94803705f420f84210092006a11dc17d0842107c024c60f24a1007e23584771ce5006e0be87570092273c350845107b2206c3b8801b02fa1874317860d23aa0ee4000840d04e64d7c00f8cfd0dc633d200fc01f002a0f0c2cd85910942063411d8c93111d0f0e0008273002a00340a683c30386022a1e1c41f083a00bc1e18c6c847708341048890809305f426189a8803718ac30e801b0846251435c401b87ae05844e783d7235207340be841f002a108420e801b0eae17ec285851923aa038c4be93811e6a08ec1398048884717ec61742f38766103a0bec04f08460bcc653817c88470bcc0be844d1036178c288898682fb0bcc3b18423119a05f4461804f0ee6189430e841f083a29c42fe8759184e166c348814d11ba178c30785eb22fe45ac233919091bb003400d80bf11b9230e466876305e6003400d804f14e21d6405f890a8eb3179427783b123fd05f6027817d05e611343b1800d003629c440d8759121505f6179844d0c1623342118763001a006c0278a710bc2206c0be85e30c1e0304a1b85eb1e0a3f540eb88c2919b1d8c315861d0d761af402782f3114b145c9e94423884625ac3b182f30c561874452804f139e233435e48a5a59e2294027890b8c56187435d87730bfa23742f1860f0bd6427a46ec62b0c3a1aec210841d12152296315861d0d764b3c3b98421083a013c2fe88a511ba242e8ea84e10bd6028a46ec60f194922961fa800d003e47e4315861d0d7611342f1860f0bd63c147ea81d711b917ae48b86a7130d108e532896b0ec6229402782f30ee6108c2f5940d0c56242c466c41d259e4872452c96b0ec60bcc312861d083e0054006841d259e013c2f085990b2e25f432d808b0d220f0c46688a501f233d2532c60705e525ae4b582f28ec70bcc3b1896b94e2013a4a9d4150ab248923b1c2f3009e27f446186070ec6319c32d860f194a05f4106889c8ec725ac40d84ef194a146465d89528e030c4469c44ef8bca196a179ca650c4a18ac36c84ef05a6187420f8421009e17ec2f187630a061a8417982ef000247543b886bb052e31843808025083e10746a58d0d1a8e34d46924c61804a107c20e8d3318e236046cb81170cda00d43238c6094cb29944d44c95804a0b22532ca65180717ec0274a658ee2189431586d909de107c210850305de300c8ea88fd8bca013a277c6250c561b6430e84ef009e14643078517241a23f43b891d50762300c8ff830b269d23f630786250c3a107c20e897d11fa47545328691009129961d98015001a022c532897091fb107c20e8c0311fa256413a8c4491fb073447e4c45883e107464a442388421074211869b0aa2311265fc1311e9901260248d869977189430e841f083a1a444ac40af87a202ba655c3d9081507ee8ee81fa994f1434652c607083e0054210801b24fe1402651c46f1ce93286a218131275532761f191fe82fb30c48e2817c889b073c2264c95a5d230622f4c5e90ac1322e0b491ee98ff04bc0d642e787da0b9a639c7db01bd31ae93b840a98c71cc466f872e889b1dcc2264c5f8bba1c7c8e94c5983ba) (ReplayFast.packedGroup 6 0xd44016838b071e052405f80c30be2085410b83c507ee0dc420482f70dae13cc27f861117a11026316861f04e60bbc85486bb21621b6c8564371842641340058019017e085c68081cd04320f240f18fa300620b4c10a905f01863cf417a805704e609c411f90a91c721fd431e885d244e22ac6688370878b085482f84351e7a0f141899070878b0b5448f437181de03c483890a104e6134c854840921190906016838707160e3c1208148866347fc26a8313134509060058019017e50540058019017e489400e886283d3002c00c802d070e0e2c1c78149017e1c64a0a838b12cd05260a491f112cd05fe1388dca8293002c00e81531d6a24d444c812f117d040e4838893025e22d2053c1cd111500b60a4802d015202b405380a1003a18c410c81030ee60a640bf8925117217c48f88607095207a42eb9401071e0dc4299417f82061dcc1fd80a1014e052414c91e3005a02a40568303048246bc198838b071e05fc06888b311e247c430381e8866346bc1fd80a1042a004c00e821906de0db4797874901ca03440c68e2b116634d447842418c5a187c1098331155a418c120831286630fec009801901c64cac30583690f110a660e784350531040e0a4810303e210d401680a9015a029c050800b00260f1479789e101ca0344715892511720cc469a808a878b052408181f1086a00b4050800b00260e2c1c78313085a36fc0458331060646f2198c0ad0a2a249214cc29d19ca117c1388c18820700b405480ad0142040c1d583f911662a2c4784103805a029c316861f042623fc0e78609238a040c1c58ce9155a478c120c3d90d75040e01680a90142040c01680a9015a028445f895503d312a4316861f0be207a420e81ed0766157435d84e0829300b405480a124161c6c4b38103a3e2237a016c02d07162422016c0a7005a240c08183f911c610d40688f2e820700b448180a719ca33a48f1830720c60524189402d8426029c820802d042a414c6728ce90c5a189c30f863104320d4416983f7190e29941b781030fea489c111926920fa1914840877b0d75040e8768241047e41dc3318fef217641ec2488e2a814f0de4053810307462422081c0a706f2085410c829911c6073c0c483f9185a0dbc44989090206189c10b863107a6316a14cc0a7120603440f8843518ea31e448483ef23c605261ec891482070e0448340a786f2085410c835102920a641b7836d0206084c22a80a7015202840058217002608643ce83c9117a0cc404590bb078a1cdc1528e27115601f44bc473786f2189c10a82132096416c87687f5244e3e0c856928d16750cc610b879d0432084c22a83310791115666c82a501450cc605480ad014222f419890eb11b11076005801d0be221ea198c8c907ae2552081c14906f20a6420e821504320db405480a10c5a187c0058013003a1cdc28681030e8a022c3ce86bb117a0cc48f181cf18ea063422a8c548e8b05241bc829904321cdc07e80a90c5a187c10b87de8e6f1cdc46780a9014218b430f879d0d7a1aec8f888bd0e8a478c03e8cf30a2a2312467c0a90c5a187c10b82190fbf306c60c83c9117a1aea39bc0a90c5a187c005801301161e7435e86bb117a478c28a8cf2883b02b405480eb01ca1cdc316861f042e08643ce83c9117a1aec005801304261f7c1528e27083a045a45ec3e507b222fa3efc00b002638d420e909e8f3b18b430f82130ee2336c35d82a519f51cde0058013039a306467988c90a2a022a198c013025633848f1429981420854005801304260fbc1fc83f7086a0c4c13c88b71b7e128c045417f86263cb20a4c0a906f2085439b829902922c6446f41498152085410c8c2d1166084c0af817f11a617dc1988345029206cc4678abd11aa03940fb87df0f3a22f41b7873b23a1235660d8c1923c622f61f7878f87ee0c4a198c0a907be236214cc73701520a640dc8379042a08641b683fb11bd0a6639b83790c4e0854005801d0c62086414c836d06e607141fd936302b50a6639b80a9117a0cc410a8379157a0f3410c8c2d1166057c0bf88d30bee23541528299064e0cb43c781b71bf11e3e45980e503ee1f7445981c90c5a187c69b8c7918ee31d479e8f390f1e1aec1f3877b23c534de009801901c60c3c45f48d5815202b446482131c4e03f408b851711a90cc6109821506f20864616801300320cbc1988e271f22039479480e3036e321a39bc0a1278a50048f8873712761c7c4c64d35842a08642f881e903da06cc640c3ab06d91cde05093c50c3e18c48f894010e6e18b4109904d054a1aec856488b87de0f5c8f14745911602a444946038e8a180a594c24724751ffe5948c810ffe37ac07d8eb09a6702b40558a2e921f003c00280c08c03180422a890e802b0fcc2ff93c323da32cc0e7877107b2273c8fd840d02e20052697c5df0262196c21387d50fa6211c42984bd0b6e14ea695c3f1061e46d257cc5fb15f1335e1eb85e72742335c8d44d278c1246e49e189a89a4b1c7c29e4d238e8a1d043194d11a67600249044cd7a3da32946594cd589520f942f986b71dc202f46af82af23ed32ee8e98cbb1895334e2549270999f46bc666c4f30191332e2fe83f50f11332605087d68c07180c3c3466f8bfe48c4006878283f319bc0fc4cc787be1e02662c5fd0bca1e24638878a98b3177409a8c589983)) (q (ReplayFast.packedGroup 6 0x146431386910c62004c0dc81c306621d4c09590830ed642aa095c7610ebe41ea009c6270bf61794308851915f2187c348858d09b6084c10a86270c3e17ec2f286110a321a4413f82150c4e187c2fd85e50c221464348800b15f21104009802d0b2611842c68631003a16642998197037640140958241183233ac66e8cef12b233d499b84d684831dc410a821704320f242eb83e309ca139c17f83128257179401685990c3e18c41d58781072a1cd2016c5fb0bca184428c8af90016004c04582410256136c44c84ff042e1dc42f28af90482189c30f85fb0c221464348800b0026022c59d812b09b600b41f1821906f2104c185829907921e0410a84910b461394273882d18120e641fd8955123e237c0558ec705ba3a9a27fc6270c3e1a44005861f0882253c03e8e331c5a1d7c2338e3b0af638ba016c5e50c5a187c35e802d23fe0f7c1cc44db8c5a187c26d89ce8483179430f8af9082618b412089cf08be136e18886bc89230074318855126c1117e10b821307b20b1c0634455839e1dc422a44138016006405f80c10d6e3b8422f87710c3e002c009801d0c6217ec254851709b615549be8591090214cc6539366879b15c4299433787b60d12150c0a928710a2e1c38b28837b05b46a2418b81520762095c6270c3e085400580130426022c348827c820717cc3a740c79892031c1fa83f311fe031c1f883ef07ea0fcc10a80130426006449f89a512322524499810305420e5c07180d106063d0c7a98f5506a63c8419681b31e31040e06383f507e224cc48c8287127e0f34081830507ea0fbc4a488af06f6059400e801307e6062c18b81c907ce330c41288111fce0cdc1038129244a237a081c103018e1c6422883ab0e3224e438f828b1315040e06383f51349031e179800b042e004c10c801902060f641e283c9000204ac3508413018d040e27f81030822245424883d307ae0d940de88ab042624ec46c812f041a163a248c217043212441e441bd801600740de81528b771a9c4c1410389fe103c20883d707a6187c005801d0c620a841c592a10e62084c2dd863d020618fc838829f209918fe10986450c7e392a322c29f1cc618fe0d288aa8c7b3e8c7dc81051c1d16ee009801d04262454455893b11b21c7c097898d0b1e081c4cc88f90b1606448f6458f9f2a0a7c7c842a1842a084c150458d842a084c13e44ff8002478c1eb861f0016006405f862d0d7613fc77589150152236228ac6270c3e08540058013042612842c744ff86122452248c00b002600640e680bf0255117e35b83e3170511561f983d923c510762f18af88813069c6fb42f5842a004c00e8219031a16ec0c842419132083445f40a7814e239a0f4c8d9041223e20f2cb2b164d078e38c8336829322d405688c8814f082445f402d8c5a187c00580130432084c00c802d0292079438c80a703c60d1c5a283df07a602fc7628ecb0d763b54484829f1d9209d43b48ed283c705240f481e3014e01dc01689070482073c17a891d0606002c00c893b0ee20f148f180bf07b20dc61898ec885eb05240f181e9005a029c03b8907241a090610a821906da057c1b7821711ca0904184837101960bd4187893486e3034c0fb893f0bee1d2449b424191ca086448e8371050e0fb4181810d0f5e1ec20f4c1e303ca1c640a4821307de2fd449a41e3814e07940a4802d04260c940f480890482078c10a800b003a08642c68159083a0eac1b7857f06d9078e109802d0292079412080a703c607a21e2c1cd0ee20f948f141e38032002c0618515017e17c4316861f09364fd40f192250d75078e25288b70032002c05f81e3066233e4906899d06250cc631382150c6208641b6837307f61d32120cec5065e3b2a0f4c0a700164824053800b0026022c109814903ca085410c8c2d259a10d40f4836d07de0f120f4cf2f065e3ca2053c213042a052413f81e5005a004c1a880a71d8a3b1c7658dcb0c8a0cbc01482250fce46fc87693511d9e490476d40a782920794109821504f21c640058013003202fc5a281e91276084c10a82790016006405f81e90e3209041988891014d0906187896683d307343b883e5014e09020f2c149005a07a420483ef07f20fdc0f2441d8016006405f92970185079621a83ab03ca1072198c21504260c4c13c41e58756187c00580130c6200642ac872f08aa02fc0f283312702129418988b686630064005833101851156313861f042a002c00e821323e205540df827f0c7e26ca20ec4350c3e002c3188219042600641a28731244a02fc7628ecb1d4e3ad41968370881307a40a4802d0c3e085400582170c620864109801906a20dbc1b68409017e314c7628ec718a23b2c78985350ab2155475a8ecd1d6e191c64787e70fde46fc41a90ed08623b3c23190ba881308540a4821906de187c31884090ee2318a204c1cd0c3e002c10b80130432006440e83c907ca4b42120c78f23c507a600c800b029200b476c80bf1a02029c12081e907ee10d479e83c5903e239a1b8c8e501a224720f4c0190016004c5a28d01014e084c826908119fe085c10c81e8848300640058013168a34040538213209a420467f821704320fe40f4c3c903c63e8c19689348293187c3188387071607a4120873102920dc4906831286e341c49068b1e8293187c318838704821cc40f4800b0032) (q (ReplayFast.packedGroup 6 0x16483986f91f4a1e7482782430f8238ec23f80431db6125c85a83770fce03f407290a31e7e34743c7449788fe010c76d879d209e090c3e08e3b1f4a3414684849701fa31b485187f31fed125e21d90ab0f52489c3ef86fb214511fe3ce904f04861f0471d84971db611fc85a86570aaa4df43d7c49301fa428a23fc0531f4a0ddc3f380fd2146124c23f87ae892f1e74827843b21561f0471d8497087642ac32b8555088a134c85186f10e6d1f0602c827120e5090e3ce904f00b241cc11c82711c7508e6231843b215608e4029846f08ee426c851847f008613ac76d87df0fce46fc3e082428fbf3e941bb8223216a0bac410447f9a0a342423f88210fbe0a5c1528edb10ca134c30b936d25e2490c2a7857708c11f7e21d90ab1f4a00c411c882f0fce46fc12184eb0f8313b4211479d80b20994839472f8cc61be612c90608de74a6c01346e7a1ce4182346c76b2105016602c8f3f087642ac1e3c6ff21461b9c1e3454988ee13b485144b58de6208224bc7652169016621d90ab00b203bc71d84970dfe428a02cc6f9209e10ec8558fa5006212d411090611a0a34240748edb00b2426c9738549216a097c34640598442418443988210b0e1f9c93780592146219412f86570f391be60778e3b087642ac13586f8896b03bc71d443b896a41cc21d8f3f0e5e428c8e180e91db51cbe25a907308761cba39bc0f11e7d12d625a82751c7512d621d807718ce3cfc8e180e51db510ee21d806100d638ec83087c1209e1c1408484b5214510ee21d904f09324c042aa90b504da1d9c841470584d241ca21dc43b20c2097483987052146470c76d826301f638ea382c43b20c20974839810904c638ea21dc43b213613b439b90a28877088483982751c76014c107864d1a0a342420b866d0e6e428c8e184951db613cc859827321061f7c4108641054a088c34982c30fce219c1a8835324de1c147fb84f109ce114c31385630a2a10ec21e90e9245d10ee21d85990a391f7e24a84d1215e43623e0c22120e609d471d80290c9a00140348ff709321eec994937d1f4a42d429a819b0f73046409b4737844241cc37890ab04ea38ec13990830e6e118c236909b110e13f43dd857d0ac642cc7d288011fed1cde37890ab044241cc139908304ea38ec01480530e6e01fc3d3934d0f5f347484d473783521eec7d246f1844241cc39b8edb012615e437888208f3b1b6c84147378e6e03f471d4737844241cc13886f9a1061bb698386db8ed242d2110c6ed211e1cdc71d822121361be479f84fd0db642ca37cc6f901ee428a37cc7371c763424110909b1a0a1bb484786f921561d3e27586e721651bb63a78f3f0442426c37684fd21651bb63ce86ed21451e763a78f3f04421e3e276909a8e9f088484d805701ee428c27590b322221fd491383090ba11d2685184ed0e8b03bc79f47378442426c0778f3f09da128e08490a2844310bc11084a31c7611b423490a3211e12d68e1874489470884231842f0cda017c251908f006a191c23290a304ee420c25a87f5244e4d942c385d11f063b6c4108297216a1354310928c896b44440e590b309e63cfa251c42f0c9a0884231803d26fa14d49048277260e1eec7fb9083216a3e940188119033a04da1e3c4f321650886217866d00be12d471d822121460f1c84789c72386208476d82230fce46fc1838242878f10bc25a8e3b0442428c25184470e6e0f1c13b9082896b042485184b50e8b03ec76d44b5805210bc8e1908f0c8e34743f3883101de161c9348d1f1e7e208414b84b10d8d10be37e90aa8443088437f90aa84434a2c79f842f1db600dc68e87e710623a7c847849d10e6208413b86410b0e0a7c841803104423e94197918f216910be92990b3096a423c24e933d0ce245e494690b4878f0f1c7d28c8f0fce1fbc937883510fa19a42b185350372168a1e3c66d00be22743fa883b085e0f1c43e4737a13609dc3e08ff68e5f03dc79f471b89da0be236dcd051a121be437390aa8d8f4af435f942701891a363b490828cb703f43938edb194a3e9232cc5dd026a14f2322c529238d18fe1f28bbc8c7b192c324877c8c4f11049be859f899e13142c7c5430bad16362eb85770c1a167a28ac009000a064215bc025056d06f61f581bc89ff177432d44db826a317a248c0330cb1117e238868c878b0f14644444d87de113202cc46b00b101261d9804888ab009460f4435804a3432209d3c321c10cc63b886c6814b1dc4052431d839e1ee216cc3d91d550b5e1df831c832719240c942a186fe457211ac6490469048e1f7812284830f8c51f421987f62b820bbc31f02ee4b3210bc21704321dcc1fa83c883d71dc4519412d85b2414479d82d71e55004e009804e803b337463a82dd19f9004e00e81eb00260f14120801d03d604b4009429986820e620f5c01307ca0f142f2862d0c4e006422a83f107ea34b421a86d918fa326a00ec013282a002c00e81eb2762218c20841eb80260f94a0a801d03d6254c571944b12da4f4c28a8abc83d7187c318940b03d509061ff896c82933b9c37a8eea82570a840a440a78bfa1e2a016c54321d1004e2fd85e50ee2187c00e86310432084c308802d0b26166429980130256029c0e785d709ce080c98f8781036e06ec1a287348257179457c841309b6117a009c5e50bf600b42c9861f0c22) (ReplayFast.packedGroup 6 0x31aa198c00b18d10cae0058d22864f002c638431d801619ba17ac00b19890bb60058cd685c7002c315400d8016003216dc00b05c50b460058c2e857b002c1b040a580160292142c00b05090616005818482f3002c0bc42bb80160b42153c00b184d0a6e00586ce84cb002c369425780162de2128c00b06390866005821881b7002c06d424f801629c206ac00b01a9090e00583308473002c4d4422d801625fa110c00b12f904fe005813e842f002c4b842158016261a109c00b0b590576005815c8423002c319402180160082100c05b268105ce01887b8818f1a6c2d140138bfe504a005c1730016031c1ea8b830d42000410b8013134907a65fa8997069505ce009896682570f7c39a401987b6267a005c01312ce004c4cc801303d2002c0e781728017004c18889150c3e18b435d800b0c6200644d287fb042e1cc420383d7083a02fc09585bb1dee1d9c78841e9802607a40e683d7042e26920f4c01311b20c3c1888931122a02bc20e8982814f0ffc05341b5871606d20b9c1cd03d101461169450804f009c855868d004e42ac028908f02e611d471d84712146119c84d806708c6070c138937b20e63b6c07484ed1e7d05ce01390ab00a2423c0b98e3b0056084442e8cad0962489c10090730eca1bbc37190b5104242cc328934f00a2423c14b82bd0ba2413a108c20120e620ec028908f02e638ec01390ab0ed6420c10886fb0dc6428c85984eb18de426a108c0270e5e42aa100c027085d05ce0b99061004e42ac12f868c82e705cc827826720e6080484d821125163cfa108c027215605cc8278267078e41ca100c173209e099c839802721561bfc3a790a282e7009c855822120e609c4346405983723442013c0271c7601641009060804f009c841817304da413a0b9c05920c2009c841822104e641ca013c05920c2014c028908f005605cc01387f925f220fc03f81a31fee152c12841738422413c028908f08d211cc84d90a309da05ca013c05920c2014c1098077004e426c12784eb18cd084e013909b0422413c02c906109fa42cc48d8704804f0844827821300b241840298051211e00ac4248d1b21da3fdc1698351042a21043d6802700fe3e940cb8045023a08e453882a684730844827817382e63cfa10ac0590dcd084602c906100a60144847802b0c8e08543938fa504721ea43d3885d244e49bc2e882251f060c9c1958243214608442768251a1ce426a108d0b50c960a5c028908f1a3e12c4334926f237e01648308647042210546818d071e7e093c9a7882105361a94275909b0cda346c43e886705b614844158708849f418485984232075090e028908f1a3e12c402c9061044241cc07e84b31db6208401f890b0e6d08e602c906100a6014484782150e4e3e941bc802b00ee172403f8ff7032e04742a5909b0472428c633865b00160bd43f88563107621f211cc05920c201448478647093e4cf41128f83064a42d49468559283d085602c906100a60144847802b08c611a4239909b214619d42a584ed1fee4a341a990b51f061f9c8df823f09d6108a02cc051211e098c12e8e3b20e6016423484730e92426a02cc2391f4a095c82782631c760984841825d20e6085407d8edb04861ea4913824f00b1090e07785c90485093e028908f04ae413c12e907304c638ec07d8edb0056161c2e88821052e135436387448473014484782631c760984841825d20e6095c8278c8f0fde4be40778f3f004e426c2768058804f11a40134059a14638ec084825d20e501460288e3b00b242ac11c826320c108e602c90ab00a238ec100c27504de41cc110904e80b3014471d849b00b105ce077870480a301440b987bb215505ce12790a302e641840788f3f00d6080411c424f8926016211cc10920e505ce02c80770472413c2498172847308e4132907301f63b6c12784d30945093e028855726d508e602c846300a2420c11c894520e6413c3d78edb05760bf436d42439fee329479f423980b2124c2514201842a01640288d05047242cc33e82ed0926428c0788f3f01fa3b6c6528201049e4b0211cc05909261b94851405980a2463c85a876900a201642e7904e80b3420c028804700b2418412c90730aae4f9425a4059a106088483982711c76014c331823900a2011c6828d090382155c3ca93e5104205cc02c84d3098a133c090811d1db616347fb8223144e426c2e587e6847301446828d0904724184110907304e238ec23784772136428c0e0855700b21e5409084c5099e163211cc0511a0a342412f8e3b08de11dc84d90a30aae4b9c039857109da13ac491879482e7428c3788c6680b3011c2ab88dd0f2a055419e84d3099e07b2028c243210610ec85586db00b2014484d8243210610ec8558fa5260e155471d930108de009c3f4904e80b3014484d8243210610ec8558fa508c6126c71d80550de501461219083087642ac2408051209e4c042aa86da80a3090c841843b215601443768e3a80a301441219083087642ac02c90610472251202cc24321063e9403b843b215649643f792f9090234146848cb525ce01cc7fb85710b92152463384eb09c6485c491851c80a3090c841805920e610ec8558fa50cc2198c32f909b20c242cc2408251196a01cc12d82ed209e3fdc2b18e3b1f564964028819b02320d440b9424380b241cc21d90ab0e5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14fe1f182f48a77002429940158bfe0fcc1ec85eb002913662f986b71dc212a466a80bd0d46157c27044cb9b1213f44a344bd87c623d423dc43d14fa195c3bf44458cae10f220dc52d0e2d10663b9878b1ade0eac12185d7074b1a5c8ff42e1810a0b84157c0810041060e1f283a5055e060c08140b9816602e401044178c96192431f44158c0a149c2f681cd03fe46e464a822d07764d6a006c0d700190e96023918f27ca18fa0c1c4d90c7d04f62978183027a132a09fc13f239d05b60b6804e85430f942f98c450206011c3df84450ca618fa0e4c06717fa49ea0b6c16d0e5e072432f82a111c2179c9d18f51014204a43c784150836106425e42a18392197c29a847b05421d240e4821311b605b60b6847b0cc505b629f85f7074a105c0b68167116105b60e4853f074a17dc20b816d129650444d344178cbe17740e484150836105c2b4885b10a2269c32d8538874b17dc32f85dd039214d420a841b082e084c665873b0ace216c42883a5115a14ec7228135127914fe0e4853f0e5e072432f83f30e8a16e420e8393131225040558737275a1dba3a2c1c91966197c20b91ed02be17fc2ee82a1082a106c2618ccb0de21cec2b6885b10a214ec279872f0cbe14d41508415082e1844848915f0bc6075c9b68efe8b7311ec0e48015134d14fe480821311f507264b7865f08f6257415089510a6a105420d8417083225a49e9850d092e1d1447481c90bee482c28b892112ae1a2c29f80d10bb6210c2dc8d7b1b0a16b464147458d8e25a232fc7450cbe23044ad895312d1197e3a2895b0cbe166444d465f8e8a25bc1508951082a105c32f88e9265a1bc4106807d210a38bc367c03d2411197e23d874512ba17dc4b7865f10be1f9436783ed241624823a2c7450eaa1d64470847b082a166445889a708a2005441685590aaa24044a08207025e3e623c7c41d13111d661098599115a17842fe86110eb2130c3b982f109ca082c20a8417210a33bc2c747598986084c3a788fa8eab2644109898e8e9f13cc659474588f60a843a289910e9350242d147458bce254c97289a70e6318342f38f51039a1dcc261872789ca1a6a382c5e725c91b3e1038c4a8d770fbc94744bd8bb612f4277853a8a7f105420b86ba88f71c142c9858b082a107439787310d9e2604451847b108621444c2872721a211444658f510e3204a429f46cf8e621cbc38285930b16105436788a708f6210c413873711a24e8c05084bf0d42273c4c74737882a106405585df09791b3e3978705082a106c36785db0e6e215429d812927621c9c46d47378e621cbc3828593082a1064422884708f612f405080ab27462232398c72f083a162c150897312ee25ec367c5db0e0a105420d8419139e114435087190d9d1cbe20e82a10a2614444b947278bba1c142c98415083614ec29c81310e321144456470592d210742c585f90542179438286110e131204654877c8e0b1c144748593113617e420a84170ee21794308820b210a33ac8d2470592de1bfe996857f18611be6068892a8dcb0fa40b280d10dc91bce29286908de346bc27e8ace8ddb47a49e946e7845a4c7a372cd83022511ee20a841700fa11ea36dc43f087a00145fe46d3887a29f432b877c8d9f12ec27785388d8f1b1c8d74179827205e2363cccd27a51aee34584788d570ee41d882f48cfb0ffc17a461f8bce0f843eb83532351176638f8c588543146433e85d90c3e230420a841b0b22165c2cd895d12b6226c2ee820d026214ec42b87cd0fb20a84a21894312d20f2c330461f8cfa187c28c85d9002623a22ecc2130bb24e242f388da8d4b4f44a2145d999961cec109861f082a106c20b88fb23da4e242cb815f0bb2263c2c8859b132622b42b6813110b6214429d467d934e146433e468d8bca184233ec5e525c919be42c884e8cd30f9417a4633895e008230fc5910b2e166c3198591082a106c33488510cc6187c337867d04261a3446085dd026214ea346c5f70cbe217c3f283e505ea0f9c1058c4a8cfb10544b784510e3214fc488812927622382337c61f0b2e256c10989908c3f16442cb86690cc60e944c785d90bb6261428d9389134d0e962fb865f10be1f9442881c9082a106c30f83a5131e25a4625853b040e04a49d888da8cd3164433485f7132a14649e989928cd3216c32f866393262654109895c8cc30fec17a465f8836105c0b385688c67106c20b88a9114e17dc319885b0ace4f6c39d8897190a22c2319c41510a222b431985dd111a4894094853f1136196e38c84508c67106c45685e510a2105429c87190e3e331c44a454187a64a4a29fc53f0b561502318c35b058518b62f6813f0ac118ae05580df01a20c1c8ee461f8832106c2dc45cf8a2e47222adc3f70ab5172635582108b770dfc1be89d68b5b01b4443458d8bca1e122a4cbf527b1055601f88f702a912d61858c3c896717fc0c28782894719b447588c2892f179424091ff0efa0eac1ef86570eaa4e52240c4d114f9003630484a90be2093c23f83bb07661e0c00691a888ff07343ac85d688870f945b341ed87c207b221dc3b523c910be2fd85170885108e211842f135e04d44fa442f825e04cc52f4423947627640988b6e880f1a5498e43c7806e0184955821526f50b5616a8057047d0d8632886970421002e0058d2686a7002c652433d8016) (ReplayFast.packedGroup 6 0x3440fd488b82ce1e921bdc37b0f4b222c69446158c2a34a22d5c5ab0f49216642c87ce8c2b04bc1c0861490b321648e8488d87da482c59e488b825e185243fc16902ce2a6a43ec38727cd21ce1c2920285630ac411d40798cf201e2433c3bd075e0d22432c3f900152156a1392ad2449213e39f8aa2908305a40b38aa2907f08b4571482f82ae3ad2415c5f327ee18843f946d1a44a1dc41eb81cd07de15043688ae2904b02b4508481f8d4e272240ec6a7150d20464fd8427140920061c08c7e84a3149c12846598e3e19621e3c3c725ed04de019938280bb017409b466ba62a19aa357c3cf0d5d1fe61ed93d68a830fbc2a046458c9247aa242c7750c89072624281c88c87121454e44b5851a12d2145c3f70515172e1868b908923190c24841378cda172a018c031026d02961f280a48fe70f7c11087808fe304c45b14237860e0c24569410386122bb2020c237008a0104081466ba58e0cf2140c27b050200ec04546318cd618c23f4d3171a351f7e92b92c1058d1f7633684528f9b4ad416347c187aa4ad4164463f861a0a341ea863e8003000414e86a118b91efe38f8ac48f731924a2247af9ec644540778e6a8f5b08a411d91d88d470a0435182788f3b00942eb463f929a18fc16447939dde03947af477f834637e2372c61721791b460e892208d6b243c9bd45c58db2171232ac3a715aa0562166c2cd0caa0b1a0f6c52703d91abe18b812f1609180e3688602864f0c9ca0a93f70c061ab411045bd971a2e2c2138b88874b16f46a44243874a090a128c3e30b7a14b43c0825123fd1a8e32786908c7f0104955462f89ea15da05ac24f016908b60e88912816b08b405a8020817b02f4351441b87c246a205ec1cd0be202f4254862e864f17cc1f082570da218fc3b78327083516ee2dd89dd07022d6a2afd2e116d114ee35a86af042108b611680208a5f0a3418582c6895723b422f8ca322bd02de05880b6845b25ac25540b7816e08b2245c0b704560b2a153c0b10efd0946359873483db0f842de852f03da46a405b8158830f019c245414b876e4f0c4b5413d858e0b2c32493a6813f04f40a582a7049e061c116896b013d047e0da9415073e17cca06811f124e472c0278251083a227a128c39f036a047c9128d2d0382104208fc1b5073e17cca0694150d4221fc050922504a207341ec899d023e157c02781610a762b2c1058a088a772b2c5a983ed083a14ea2afc3d90ee2157c1fa8a948a7714ec5658b5317e2034428881fb83f616a42f645eb802200140ac4251836a17cc1cf877107e63d44a13860921ee09421cfc5eb0dca0e7c52a820915550e7e1cf81b50bd61b940278aab041627aca0593f3179a1bb43c7d415113e4fda1cfc5eb036a013c3728bcd1556082c4f5940b16ca4fcc91283e5282a085c33e8d2d27ee507c5c7859b03820e7c328869106fa286c0a646e5809e06d43638bcc8cbf26f49fa45eb979a17ac0da88a5009d0f161fe83c48bd7197c2f54657802211822f5cbbb0a2206d402785e5073e2ce43c78aab0bd629542ef80af0e622bc43508c9c8bd72f342f28bbb15560f943308b8f23fe505428886e516ca0df42f58953113e509c9129415042a34b4008886320c517ae5b28b8f06fa2aac4f5818f0732059432b85eb202d1b961f28661171e0bd41db94150bfa07345dd8511281620b412b872513d60a843c38c5b0cae1b94339867f176201dc28c84a68f1f2ce40da804f17762f342f281e1048229540578af08eff02dc01047118e220494299476f8d661ab410841c79b66354414241b59796071c0da836586020d9229dc30716a505ae18b837d02d50e7e1838b38838f30145e5876f16261e3c53b8c01036a14ec054877f038e2b24104839f083a2fba0e3ce4516fe332c39d84c30d8a47b49e3815f038e2e8a3c7cc01036a2f2ca048c048eff032c06891af15911dbe0da876d1795077e1e781de82f3175c38a85328283179c0a083e1042a46a400781788eb314442f6414187c205023aaca630bad1d263a480ad015628a23a4cb03015229a20dac1b50d13107402741b5836a2f2a0edc0130bfe100452e878a836b2fbc503804f0e921a240da8ac90eaa29dc05585df03b62d449058c0483b70c041f680d106062c4c1ea93c9174605940fa87dd0fa2076c694812916fe0e4411489168eab013c2b38c04836b013c50387490d120c045f785ff05da0fcc8f693c314ee104420780ab07a60f545bf80c5025e06d475a468997de013c3aa8ac90eb22d441f88c050ace1a2453b4759980a0e7e1fa8567073e29da3aad20d180a2d445f7804f05da29dc4fe80af16251d26106820b14ee0bb45644745818a1afc60b4689873e14ee9058b50873f02ac068892b01a21ec43d986890fa20e7c510400380061f9a0b6c53b26f9000e0b680028e6f05b43c94731815608242f6472f8a86471a38bcc1127ca4872331cc110cc64872287c0ab041a143c69747018622048a331cad527c9197e9058bcc8cb74db43ca92288caf0c1c105807d0a261b922f6c0d102221ec43d987db104e4ee406f45eb8a322ec2259c3dd0965002e1f0800a813f12bc04f45b987221c0203cc07918b515a618890428acf4ec42f381cd0ee617f42618ccb2712139439893ed0bad11361af8c9f089912ce2f393a1235200fc1fc84b3012648c22afc3f523f5)) (q (ReplayFast.packedGroup 6 0x1ae73190fb225e4494336846910210106193804f278e0bb40ed884b0ac61d442ff8325032e2f4c91293f323e2509c0a08139016646c42cd80b905761fe40208313046e060c808806b00da0184865912721fa44c42518e6482830c9c9e385630ea20bb44258027244a0504189823708864c7c7ae81b301da39920edc32703b6013a193c33909de1bb4193841d180d0c9e8fe85f11ea204e44938563039a1dc4193804e8ddb0f5c1fa880c89df0ce419284ef179e46c411b83130b362ed428985990abe1b0c28b913289df0ce42f88563039a1dc41f284ef17a24fcc9d0922502722f44193c4a90bf6145c2eb832713bd13be376804e867313bc1eb8927273e0ce44508ad116b22ffc17f8baa9143249c2b38acd16aa2fec5d382ff81a20bfa19cc4ef064a013c9128139284e5054493886306720b62277c32509de2f3c5578b3d17a62efc2f380d10bfa18442cc859b25c22f143618bb50cb60bfc2138b931ede0fec44ec4f3242113be02793f70d420c949f991f1244a0284094889b178e2f042cd85210bb62edc94c84ef1a49226e9f9941527ee19442f981cd0bfa4f4ca0f93330e6a029492d84e50ead20fe3b8883e913312a495f48978cee0dca44ac8a115d90df61be8a7883ef29ec9bd411182224e740fb41dfa35a077a449c063031921d60db90d28fe31cc42e387f090971cfc5ca47f9857607fa2e3c12f0266294a1bdc16906f5051e00b8395028e1fe2121c5c70485189e28886268e131774a1d44a388d2128a121c5bf048518ae2498708883310643c34627841218aa281c4930c4d036e06d843a88b3116428140038066083c0018c8e904b0fb459f437d8e7e2932160c31706fa0b0240fc82513422a0a408c055264e31ba3f1c24904fd1e361e8878d1b3d1dfe0ce877e847709541a3422f845e4bec11d45098ee6181c28447df860621e23ebc80925190ad615a93d88f57188c9d247a39b6636223c7cbc904f11e1605580a915bd1d6613a841086930e441a4474787e61c3a38dc73f17551c0e3a880270da32cc439f8b528d8f2fc439f8b9c8d2b00dc9694655875a3d1a0cac009000a06522ecce6f20fa06947e145ab823a4a4226dc6790421054e002815288f304c42ee935286b30eb4640432b825e06b43d285ab0f850b0626d87a305810c163f192da80830f942f98ab700810bfe9ed92490e8d0b16a0f930885830f3c1ac41478276051c01041fb8be6472c9f9878e83c314842ec412d825a013c17f81e103f632cc8f681cf04a2283c15cc5f90ee21794160868c84a315fc66541fb83f60cac109865483f707ec0f0858b04a227fa0fdc1e10b1607ea128c5f90bce18441eb89cf08a2094444f8dc3058909462fc85e70c22159c9d893a3039a1dc44e784511a5a469415c84110da2512c8e69213133609442c442c58bf2179c0e68771139e20ac8d2840683f7159c0fd81e1060a164432d8811276a27540688307141e4ed41eb93b12746273c2288d2d058a10447ab91cd0fbd0c162b38511140a4e8c05083d70bce07842fc8dc31e8a272c04b86a7061216440a688110d164a644258827105221d423c93fb0e0507860f0830513fd078618281e10d2a19545078cb30bc2130c27993888d2b159c50741e1860a078432a8cb31406283c4da8511098613cc34a81350ff6276a34ac7fb14061b0c0ab89db0e3e3f5a32ac9bf041226d20f0c5e703c10c1600a8213060a254c195c9b704122702182c5e503c34b9428c85a2812b4e8c22889cf0ca217941ec87711e8a1af404a80970c521a540f042ff809e04b417f830513e2100429f89ee860b0c144f84327a62a14ca182d2af13de17f43b985e707c246a43eb81cd27a650544a9851927ee168c35986ad064e09448d2832b2376162217fc04f05fe27bc36389f085ff04b402782ff13de4abc1f289f10cfa273217fc9ef255e47c41f28bf3244a509c169831313e250549e9866105fa218c9fb86210f2e0aaa17ac3df05e907ee1768567138104b6027881f03f604b212cc2c125c907ee1098a0104b207ec9da89cf0d42084c2f2877125ca26dc2ef80ab0eb227040e78cb323da0054160c4e70ae90a5614a86eb14d50a5683786fd214d09664e781fb27460b048fd83ef08224ed4a2582ed27624e8c0e68451139e194410985e50ee24b9428c895326be46ec2d1865513364c548d287aa83f7084c50082950ee217941ec8213139e114432886bd0c521a5434b869903c227544db80af139507860f082ed27624e8c0e685fb0bae1a6c5f9922327fe14ca0f0c3f1081e10346e1825905fd04b640f812d0e36279c4e689c3060a02bc35389ad07ca27c40f082f513720f9c28880ad03f51c6e90589f0825b04b44f346d587c61acc32587848d071b54341871a825b04b44f84731935a27a409a89d6825b207c1f185e5042e19f41208781025a22449128d2d0532418c44985ba825b04b41f185e523fe0c049e9850d0d42090433e89cd137226b4340c5df0e6104b61f1867d042e2734448812d0b76476a096c3e30bca47fc35682f5076e1e04120867d04421c948ec8681289a095c0964893905a27744dc89e9037a0c9c4f5468191761a043ab4891860e273240fca0b103e27ba3acc9d5060e1d6240fca0f13fe159c4da80ab13fa031435f881f1da9159e66585fd09861dcc0e685e70ace4e24272941883f7) (q (ReplayFast.packedGroup 6 0x13c21780d7075608b40038299277e141497e87f10a3210041f9865d025a162c28786e68fe34e8405b8f448dcf0fcc2008bb68533035c20083f30756013c2178591053220f4027865d176e183c2c591a9025a143e52d8bc70a1e2f0214cc04f107a013c06b83ab045a00fc01c859107f210041f983bb0cba10bc30281cf09ce183c2eb8573176e183c9d0812d00fa142c01387610531142e1068a5a853338ac5e982990f0108b6116804f0c0a142c25786e6845b181406b824f0802013c1f983bb17a6179411684e725c9187e0568895015229422e3c7f10b8e28e206bc04f107a073c02780d70766187a44dc58b009d21e637786e31d351e9e1c883448c3f4e6c91884e70f4d174e2f0935488ab0c1c59b4259a6f64c8206bc04f085e181412c85d31752142c027851901ae1dc43b9865d025a18143c18bd30b16187c207840d04e20c4406286bf16360e4443c807d08aa302c1528c3e90f3055c2118c13193203e46274259809e18143c181cf04b216fc3d392b684b3013c91886050f06013c0e782588c3f179c30f8f4490e300a483b483da56e4b9241dcfd1034a3a223d3c60f0ae91ac689d914508d239aa056c0ab015a1c0a32ec593009d172635885c8870f0e1c32e46d58ee62f4a2d5c199203112ae2ab85aa859f0eac167445f8bca1b5200fc7a70956117c00f48259fe638d40cd8fa0903b3fc40cd8f9e9023059c5e647eb8aee257a0b6c62302d91e9e25587a708e6119474047a79cee11b48b0434f869e1e9a0fec82503f91f8e2df93588cdf19bc8e8432b865616a43d247bf8c061dba3d7c5e5198d0f761ee93a1088646bc1a9932c8f43212c5e6474589ce104a383c5510e691c0e5158a23145e084c516466b87da3302156c3d10f420ab206ac1cf05d24d2406a44cd8a221332256c04f079b0c3c1e684ad0572084c54744ad879a19ac188830f151a10741768a350e0e0fcc8f68b470d7e031425686a7041a274c0db85990e1e3aec5a6813516410f363358311061e0f3420e8b470d7e144435380a30e0612b41eb93a32762179c7a28cfb213e025c2fd8519168244dc34d908b084e2d32381c209041628d44e980410b2606d2256c7070e8a2d1a1e6c311061e114410989cf0ca217ec20e86bd0e06101c2568209079a28da381c213061e19ac0f889cf083a2d24288830101962b5448593a3146e177c10488788a0f12a428b85fb0a0d12b61ec899d04261c0c2f292e50ee2162c8d282d907721c3a1e6c5fb095a18a42f289cf07b21dc40e693a31b86254c2eb8bf3079a101a335c311061e2b5c1098ad88a0f173c33585068cbf145c2f1865f18211dde53d92df0b9d07960f28e351daa039479c47758c2e2f8a38ec5e327e91c1e51a80a915ad0c161f680d1060a35e2380d02d229e06747e9440982fa1c042048e128e0306a47c38f848ddb0c1c68d46df9a6602a453746a996361a9c5fb4693903a2afa332cc93192e30640cd8cbc87830f0401283448c833edc83681a51cc1079e01c803703cd0bb6176804e8bb317643208e35034e382a320c1a903563e822d0c761004d077e05585df0a22077a173c30705cd15e627185d6893b127401e937c89df08347d1418b87a2062a268ca4b148a29241098a4c8573073c00a91ed057232ca218ca5901562efa1f4c43112c60c2c1f483d50dae2f4a218c5a108621c045e9433f8bfa0cfa218c43107aa128e9058bd2892b024c34f44318616258c25a8247051a024c487892f25561a7c171822b1a2e192413e43e9851a24b48f043a9979e082c10489ef0272296219fc5a30bc218420fcc5f702ce330465d875d03f108e606e80d7049e08e409f83e117e50c5e28c92e48547081c27f42538eea1ddc10840fd87fe4e5203fc06708c1017627b8576805338ac820905304f209fc02e9075005201fc7974029a08238ac6728ce9005241e424a84ef09ce13c426884810a3a17842c7402981960c040148ce719c611b48738c57265e20ec07e83e9244e3b2c049857920fa19049348225050e0a8c18b86df075101fe07880e520f2470c765405d8cda11a402e833f1a3d01762518f2f0cda094c234864700aa00a43d387e7106201fc2e88225086202b414b81331d9601747cb44a388d2191c02a8029094610c493984b10cca1e9c3f3807f01ca174411281971d960a5c0998bf31f2e00fc41e466588d23472251c66d067d017601f8469257a0d4c2588fe91a3e128c02e883089df410483e8641041e470c7658aad04461f9c27790810c9a1a446b1867320fe009c34987070cc913be8e18ecb04461fac438864119524a3425886710d5241fa221c5e71a750cee3df8a968673134c9b643279cae445407e8ee485bf1ebc07b81091bc90a9e1f0896b054e0b1a124c10b2509085608581051d2107ee8508e39021241c207acf55222a03d48314141809e04e602080b98b26047a020c0412816013a020c04f008202e41eb83f1280e4ec205cc04f0b320504027804117a647c4a0a93f7283e0cec9128139282a47c410a81fb0172166c8e6928d037e1f8a10ad41527ee19449128139284e0854185824910c60b7a17fc2470e39050690580418082013ca0581db0282159c59141db809e05042b38041281e502c176892715322df417f8b5e82830504027804128162daa0a0c04f2816226c0208b6881674c7c3c183ab1b85) (ReplayFast.packedGroup 6 0x1afc40f86931da903d616f80f481f70c9c07d8960861b143c584405d8cea017423042058f0a1052075d33101d6081475642e9839a073c95742b7834e06847c5414d829a0052151c81115610a7627d805d12bd086e295856083db019c27185d308c107760ee86fd0f79077680786e3201907662e08014837b005423390068327064c68b41ad832e171a0b5c52b0c590426694812f275503ee08480fb1de503ae07880eb1b9d0536358880f1cce11b489c401f894e007c00a4143884e005206fc56f0b6215b205ec8592885005600a8bb5002a2ecc5db85fd0bca02f40a68c25199a184205ec0bd05d2005406f8bad0bbe2ecc5db8143105a2d842cc858b13ca2ec41c0837b11161e940f68aa502be085c4a38aeb0196308a0a1c015175e05ac0a18b6082d7005406f8bad176617945db80bd05d21ebc39282f507be0ffc1fd840123fe2ccc0f68aa5037a2ec405787bf15d5050e00a8bb7017a0ba40b581e103da3ffc5d840df802a2ecc4528bb6802b050c06f80bd05d2005410689f6828702f417480df041a147a06fc04f01be162c0278143057206d48f6815f002a02f417489f9035a2dcc1c0832b0e76332c5f341ad8e8e050a06fc1ad009e050c15c83f301be005405e82e913f22f6c210828915f906b602781430572005405e86c30742055c1c64143809e050c10985f1009e050c15180df002a02f417483a11e9a062c21188f515f6077456e41438d1a037c02780bd05d20cfc1e781dd025e0e045ed81d90142062c57e83d502862d041f8830d051a253414e82c704360adc18a833510321f2c2c583cc82871a3406f80bd05d20cfc0ee8bdb070204bc0d6804f07da162c0a18bde867f2dcc151c6af01be013c00a80bd05d20a8c109833f17ba04c42108f4d15fe23d45ec433f817a0ba409689f511ea31ec4e242a38d5e06b406f804f002a02f417489f917b6510c098842105460e6c7a68afd01422f5c5f38ccb09861cec33c8cc117be1d0419f46af8d761fec44d88aa8cb33fd43b28ff0835b06b455c433f8a7630420d6c0151376037c05e82e9035a2a4c4168ab50262108454088f51e9a2aca0d6c0151376037c05e82e9079e34a409785df03b22acc47a80a91501037e02781ad0426037c15c8aba81bf013c0d684510e32084c3e988530f9e1f6c00a80bd05d2037c41689fb17ba04c42ee853d0b62493c32c40df809e06b410980df16e909461838812835b06b434687cf0fb6094419f804f1572482c5a0839d1165196635d81ec867f09442f8804e84a306b434680df0fa61f1c5f383f516e60f4c35d840d03da0de405e82e915722f6c0b28964835b013c34682510fa61f1c2f8804f23da057c00a80bd05d2168c0c481ed06fe06b40988bdc84a347b412884c3002a1d3c19f41e3862208a486f40df81be1f4c3e3804f079a084c0f143cd809e005405e82e913f22f7c400815f02ce47b455c40df809e02f417487d3102a005406f81ed02d60f34357858b13e90f3602780bd05d205ac38c84510b162f6a06fcfff03122aec44d8fff009e1f4c42987cf0fb602f41748bdd0cb22f9c2d883d901be0f349e4468d809e147e00a88b4871b1d8c7d142c1925e274200ac65d03c6013c16093c7029a0e342089411273e0d4400a83250b32332c3618763222e420484c876b21520974997905e8583005402781ed0a3e166410980bd05d206d41608bda8a3f013c45588b10299005600a814d0a3e1a34a088b728d1b2dc400a8a93029a013c0f681bd0b322dba00ac04f07e600541c98b728a3f1aec72288aa817b147c3bf80bc8be3162c0f1451f8a3e02f402782ed029a159c45585f917ce47a434640bd9766147c2f881cd0bf6145c457814d154a2edc3b9920b12ea142405e8b33046e48449ca8aeb0d8a15cc182811e8a3f013c4548be70bce07343b985670bfa25d4308878b0f1204e436b84f309ca1cec0968b33235e175c552851f0ae6034492581b4915322a44ba8668915322b48f880a127ee1a844a98bb717b22f7415c85110bb62aec04a93b511522d0a1aed3f7282a194433483fb0bca17f435e862106ba10643c385731aa11dde28b865f048a1ddc63e48b5883a04b2459c58b17bd22be28b8012907f15d42d148138a221a02211cb6d03ba2f521d0c1292762108a0f1cbb7107e0ba45f088af13f622d45f288b716ea04bc1e7838111662aec0b3814310020e843e28be71026078c22848b7916a1aec45548b5915e27ec41f820d05d122be5db88b3029a22ba459cbe5116300545f348af915650445f3483f915a20fc45548ad829a0bb45db483f976e1dfe1eb899c882b02b451e4409815a299c0548b0082fb05f420481a10efd0ba652788c714c1035606a82e90856145214cd3011b7907b65cb8b891732084c5cd409f839a17ec2f28771013e105441f81ed09f613e414c48ab8ea2009c5f0873f17350bfe1fb82fe90e70f4c43942038bce48a48d4937b00c2080a454c3070bd9229e9968069235d18163af8f36882b509c302841510aa07fa451c9ed0d5d228604d869a912b0fe421587830302052a41ec84113c509e614193e904f11fc63f8819f03363e6a3f8cfed034a3e223dec6eb206d1eae38f8a728dcf067c70546df8d36055a36ac61b0f791a763d593088ccf094c53246398bc612a434e450f852e1b7a116c7710da9035e3338638800f)))) (q (q (ReplayFast.packedGroup 6 0xdd45318cf10bad033618080010896064c07480cd1da63fc467b80c1125e159404b8755004d0336074826304de033475f8fe51fc6031414b923c819b109c2b280270c8a033483e9053109a4102066c0e903d203347d0884d1f25033608c80cc83d31bdc82540cd8006323c04680cd0fce1a7c8df8d1b1d8d064e2258f1d1e2e3cbc79b826304de3cac79488492382323a0bdc51701b104de040809901b2038c306860f0b260e7c09c8599010a06e428b8301000223346768f311fd603a476680c1125e025c2eb87eb14c630ca071c60d0b260e7c09c8599038606e40df814701e6052c09b80e31a3201cc96f851703921e1c1b9832b0f42050c7b84137829603cc28b88cd0656050c09b414b88ea294a09bcf230dee1bf42b28f6d1ed619147b840e381fe03cc78d8f6101c63abc19c8f6681c704dc0718474826f294c071c5370ec21dac7bb8f79026e3dd206cc0990b2604e40428081060236fc2fd80d925be345206cc5fb0e72167494340998b2616640428081038606e40a3809901c6052c06c82e102f3482c1d0414b82720364170920b021603fc3a887a11e16107424a40e3828e06e40e18081010a16642c980992416038c07f813901b2145c27982e1092a1d443d086eb1e29038e18083a109e60bfa04cd2c1074e24340718717013212bc0c985fb060208b411b91d902f6052c2f2817903d5052e361855f0492052a0bdc22d0bf6183c0bd85d70a661c540f58bd28327038c25780990bf624341d392c106020eac1dd8237058e0b3417182550326183c2eb85330e1a18a49f186b8832717ec0f483fb27a6064c372880283d3100c1b9883306ea14020bacd190869052e94190a0828f013c1b28301241a08dc32e839f028e4cb40ba84010a7e4f1c98991af049e021411582e504fa052c2cc855f0d8608540fd414b8bfe1004292851909e61e8c3484147a41a0d9411b804f0bfe073c1808599028e118c2f283e30f0218448ff941f0ca21cd43cb925b09ce12bc0ff87f90376235a0a3c301241a013c1b282370ac616649e385ff039e08a41ca8147055e34e446b82ab279607a40a580210c4608b440491d90a6617949ad42af86ca0abc1e6c6230c520f345e942af860248341b28237072a08d40a38229009e158c2cc85ff039e14cc23187710bca04ac2eb876f0b3619dc13c82e5095e0aba243c3071461118e1b28bd287431d443d08026869f0d3c844846521250d3e2358473210905be767846b1da504de32591ea820f146c02740558ce61c2c54f92610ea500ae08390c7026e05bc2508487092638fc86190c100aa00ac0cb834f09ad00ae09b816f094238fc24390c300aa124c8608107218e0e84015863b09ae04b43d484b108c50e8681f80f901da06940cf8edd0a3e3d0a0b7c117020e1bec8634137820e431c1d08137022e119c186816e826f123486081370742041c86384d31dba40fc07c8e3f0386436a246c3a1020e431c239844b02df38fc86181c3091904de1d0816f1c7e070c08390c7026e430422590c3091b3464879443580e60dca09bc3a102de38fc0e190bf020e04dc863416f820e431c2358473061a430c86081171952432421a86db0af605ba21ac4351a16153c2a184e90af10e861d0810704fa041c86383a11c7e0c3408b8473218211ac86184351a1632d40398ff9234a153c267812d0f2a15b21d0c107218e0e8486093070eca43221d0c107218e112c8618d192196041c3af90c682df1d6c8654137a60e1da48644107891a430c0838e3f094a013c09b8117089243041d0803d0b32162c88e816e826f013c09b856f0a2e04b22b7c1071c7e09dc85f903f094a06840d38ff90ffa3e9a09bc1071c7e013c2cc83a1218206fc7d381b91ff204640e190bf032e129424690c304c642dc424886d0fea432c6488673026e4a348644107820e045c24690c3093e119486091c31dba03e481f446390ba118a083c107207d15b60cd8fa6891b15b471f8675091a4c2c860846f022e13b47a180ed207d15b602792d50b26342c21a85710c7204b42a58ff904ee3ff228fcfa706a63fe2289ce97232611a48c442458bea0912287c7990cc513ee30583c883b708341058a168173076c05c44db87a2130e068810d18c21ec42d48c7289572aa45628ac304262b1a253c67b162112763148d9489331c2c26d417b8bfa05ea23ec3d5273d0f2699680c9186246bc1e492a688ef28540558aa680f301e43c542df818a0b7a23ac2091551118e2319272802b11f400a447388ea0052238c513002911be239801488db11c400a44298852005203dc07b002911ae237801488d311b400a446788d60052232c4690029112e23380148893119400a442788960052211c44900290c3623b8014860b1a2c00a43039a660c3211cc303060900360068238835b06b4398432789320c9a0f1c39103c50ba61e987a68487175412140d7832e0ba202bc05701ad10860db84aa882b19cc3cb41db85a6076a0a3c011028d0f3647e87f284af095c1c643c98b0a1c421e0c3b307810e86326849c871b1ebc02742f585ea013a15ec2530579054e008815286f7006c399433f873e084c0da4335866a38cc84e80f11e6d0cd619a8f7b01da3a2a19ac1071bd904ae8ff812b0ef90cae553820914a10c9e096859921b10c5614683d507e20f2203ec07d0029025620e809485bf) (ReplayFast.packedGroup 6 0xe5c0278451196601d628b812d0bf6183c3e080752246398432084650146355c063912c80eb1a4c03e820b1c5101ae02786490c963c7c5e991af0c92192c78f814f0c1e145c2fd868f045a193c139802b04c209dc326861b00ea1e1c642878909ca0ed41d583b70772175c16480cd025a0e5409c85990382031475b855f00d50336116819707320d3434d90e900fa39846f18e291c2e07cc3494075a35e19240a7860f0a2e17ec130827304ee193c91b807514ae054427284af0f1618941d583b71b660b242c98f45018a03320a8c68f045a09cc13b86170c36175c2b98753071e04b42d1869b00fa38a470b81991bfd053e11686490c96185c30d814f0c1e183478f84eb09c62f4c6b787570c4a15dc3a9414f84e609dc2b78f591cba03b483440c789c6469406340518d1e09cc13b80b100a212c4324864b0ee2105c2c685e508be0ec4062805d0ffd0146058868f028612c40288705029e17ec27e806d24821e1c5e9414f84e609dc2b7864f0c92192c34787ff0a9609cc13b80c5121e221c0a8858b0b26157c0aa812d1fae3a440cd903080a317ec258827304ee15bc324868f0c32185c1cb8391025a053c3dc83d500a205ac2b382ed0db2277c27b809980fa268c04c8e5c82d712c4096890f0582221c2c5807d025e381a0a7c4b1025a1934324814f018a01f42f7414fa7464ec45f992f1007e221c2c581588163193c2b781170d1e050c21484b104c209cc13b86490b8e12e42d885d50162161c14f80c50fce105c8df8b0d0b160104096807d1cfe1bb472840b18d1e15bc13b82730baa19242e384b90b62192c32680d90c9e045c0a184b104c20a5c22f85d10fce46fc05885e70bc2221448781510c0a0c1c31f8b4c81631a3c2b7827704c2193c08b82970ba21f9c8df82730baa17c422f86490962171c25c85b118ba050c326864b0c32185c058890f07c2014416486d90ace04e4096816b07ba2a140a784ab041616720b5c139025a17542f8804901b217ec2af839910ca0d442e08e7f05aa13e460e869b204a066c7e540b18d1e15bc13b82610c9e045c14b85d10fce46fc13985d50be2117c32485c7097216c4325864d01b2186430b831507c2122c15380b100a20b4436c856702d6157a18ac68f0ade09dc130864f022e0a5c2e887e7237e09cc2ea85f108be192402484b10b8e12e42d88c5d0c96193406c86190c2e186c49781510c0a0c8c18a93890db105464978395150a46cc0aa815112d518162af86051cfe394487683510b320e62302c4b10b3201f409645f18be239fc728933f1d1d17c623284cf123644122eace5d08ca44a22e3d17f08ca3a322e0c46521da394216acf7322520b5488245b19ba2119477f459d9c62119484845859c421194814457da05e427c0cf8e8c8af343942328e4a8ae338b423490848adf1a3c238456d8ada11242348e788adb458c2378e8288a7114c3368e5108ca440a2adcaab02ca2e3a2a7cbb90bba294228fce2d08da38ca274d07b04e238ca26bc4d7213a2074234857d2125135e0d2819f1fa63e2c234857d1f9913562379088899f1194237918087130e240e244b78e320e32122c5e3048a304438b8775000a118421744a5a03e409c2328e1e81b303648c18e9108ca45ba249c59b0bfa2c641fd88750de512368c8846f1d29121e23684731d1911d63d58a4088c73a242399166886b38d48458465212910b68c5917508ca3a62213c6230c2e1884095441d822e3b7c01a8e7481b303648b284691cf5036623780d8880711ac71843658e061a9c536434f904a0d3c0d281991c410d3e3738f8c80f301e43c440e381c638c217fc1310266284a097ca73025e0b965bd813114810b8e47e8bd28493092417190890892424a171c46d08ce4212170c5e7009d0b3683b9075089641ea163c07d08e2044a0d7c07d035d0abe8a7913b08964512155c44b1cd109f6304841284934244843844b21390176036805c842b22d402741fb9e4a3c8c2328ddc83d713f485d894683d322d4506419387564dca0bdc309138505e6529814314a1051e0a18e2c819b4abc216409981e6042c6f54003883e000a020c041023d000e1b280030132033408581050dee1bac37e8e8d1d1e498c74540cd828e000c0278599027202642c9817901fe041418080cd0dee1bac37e8b851bae50cc6e940cd828e04e40a5810506020ce428b832b289a050c066920b0ea21e8473e41798296042c07f80f3020a37246f583391bce050c19584d50dee37ba09bce7d08923a2207ed171230a119474940e3a13a11cc843408d869e023206cce8708923a4204cc003060202641ca80d9019a08dc1148d39046a09e206cc04f0b2603640718099072a0e849ca80fd0eae0ed411b8671251a3482071cdb323d5036604c8395009e164c00183011a7205e411b4099809e164c1cf81390b32000c180809902f203361c7824728521a8c33986710ab502661838455163a078424340979e6611ac79b408d9c5a38cc2258e2e80b7423484c844b2151000e02780850102070c0dc81bf060216642c98139073e026406c860f0c1a038c09b817b0002033400180e91e66346496a8605004d000e04b826325aa09bc82b8f9b1fda41dc767904500b60464060808d0005025e04b93431d95025e18080c1125e025c0c9802703d201cc4af879d096d07a63b090768327)) (q (ReplayFast.packedGroup 6 0x38047de84651f7503060278139125e243c2fd822d007e1e44060815b095e1a6a0a7c04f1e3e2f4c28b82cf242213ac279814e813302648a5414f829e1e4c733414f8862373c2328ef0819b0c94326864b2226446c1998fad019a03660b98868819b350432786490f720464497803f24221c9c0ad4053804615bc3248053019a1bdc8a840cd8c9619242b780530dee0332029c56f0046192432580d900a6013a06cd151019b1d9c8cb40538c92193438e85fb0c963c7c327856f022e008c347863501b235ac6b491532276053c88a803504ea097473590ff0a96014c80b80cd1f7e07043f391bf04024554920857b00da1b546d989471ec60d4431283fb222e0db411f84f5077a1a6c03c81cb81a20cea0e0cd691ad6088c9348ef3052e00fc06292f1257a030c2f38887095e397a06cc6490c9a1c742fd864b0c9e15bc08b8635039609d412e841d01b2088c7c192691e120a5ca0980c481b31f9c8df86490c9a1c74327856f022e192c34781c1064a0cbc19680d91d2244247eb854b26a240c48cd81a3248204b400880050b3204e40ad41c18c9e15bc326841d022e192c34786350ece0364748854b038240c20e5c767226507060d182250fda208c9c8838322120d5c039857b2335064e18893bc82d709d413183af075605ac17b41458d2608241058365028a04b20b9c4b9054a2bb20b5c4f3032505562ce9086829f445489d914504ea1194735411987564eea082d0e31c8e119486e40ef9c82119486740b18c92192c8c68d1308ca3a7204cce7108ca4502035c1b900a3006c9044031806a10ca011c64904ee01ac011805101de03cc71a4023804600c4276806b04ee192404c81051bde13ac3708df08133008c01884ed04ee377c347807d00d601ee0018214806300c403582770c9a192403d86f71cf101ee324864d00d600c402881052115014637b806a80673dbc279917a80631a3c018846500d6192401980510dc2041484a4051820a425a019c0230d1e00c4232806b09e603bc0828f32806309dc018806b0c921bdc7414031806200cc035827704c219240284031806201ac13b864f0c921f9c03d802300d609dc3248635006a1744437822526ca0a5c40d80a3064a37540e0805f809e017601f85170bf6490c061869b15e500ce347827700d6008c018864d237e43b41a8866d0396017c888926f016201242b185a50b4617ec0198df118863104273869a806713cc2728c0f181a1a6a018c02300d6098413b864f0c92192c347805d006600c42bc8e871caa3a742c3884d0e421f9c6f991bf222213cc750405d9c0a37f46fd8e0b00be00d42c3884d0fce376c8df911109e63832018c02300d6098413b864f0c9a1a3c29b809900ba065c1c7814f016238f40dd8031023238520a7c395072e008c3478831092212c428e85990c1e18f42af40b18cda017c8df926f21da44440e580490ac636cc05884f31d4606ec1ad8e22816337d40dd835b03f5026629b8033004601ac13082770c9e19247218e4f1d060ddc199829f0fce46fc3708e8509e637a40e58613044d017629b8033004601ac13082770c9e18d402e8433106220dc8df879b06ee38f402f866d039644446f084f31c910176258812d01320ddc02e87e7237e49bc1308277200a008c035864d0c921a3c1a7829f00a248f48769111009205a471184f303f5026603582770c9e192403dc6f71c8d017625880230d1e14741bb87e7237e49bc011806b04c209dc32686490c961a3c30c86170c1e01742d185610a56014468d90ed05a60d4428a8db3031e30c412785c480bb158c02480518dee394a024c05f0fb9008e035826104ee15bc327864d0c921a3c08b841d004605442c387e7237e49bc0248e752206457c02990ed06a2114c2b18db30e7e03f2011c0230c9e15bc08b806b04c209dc32686490c961a3c31a854b009245ac73a910322de3f1c80e829f023218c40cd803122e2000c29a857b0b45012602480230c9a01ac324864b0d1e000c03e812d074a17a404c40498046193c2b78277022e01ac324864b1d1a3a44703829f066614dc3fb8051009d008e02781c10046053c03d85350c9e15bc08b806b04ee193420e868f0c9205442c387e7237e09cc0248261016235fc73a910322be246c430805d1ed217ec27c869a8163193c2b7811700d609dc326841d0d1e19240a885870fde20d431a80b1086501ee327856f022e01ac13b864d083a1a3c32481510b0e1f9c937812d00f6168a0a8c5c722d501ee2b1826104ee15bc326868f00f639fc728805f08a501ee2b1868f0c9215bc13b864d00d6098403d84530dee45fa0a7c64d0c9221ac324864d03821a3c04cc71d0b4d0176267916c8047070403582770ade1934324868f0a96008c2df855301323b8c2d340238c9a19249fa81c10a9619242b78273009204b4011805c80931dcc3b8804907862c6a011c56f04ee008c61a4099838204b437b857c80bb0704096856f04ee09cc347805d013101ae13982770ade193c326864b0d1e00ac035911f226639742ea854b201603347d981c1042a067c83440cd8a6e066c0b940758b2636ca035c04f0d1e1934327827704e601ac27684f309ce13c4324864b0a2e183c03a863d17a603246b78757246e054203ac60f072e0e2c228807507e6001c179841280d7193c13982770c9a1924325868f00d6) (q (ReplayFast.packedGroup 6 0x13663bb804e86bb0d7402744cfa7c6013a19fc33f009d027e04f804e8973174c02744b38c72013a101c203009d0ae615c804e8943197c0274497a7e2013a249c4b3009d12463f1804e891719a402744838a0e013a221c443009d0c5e18b804e88bf196c02744558ace013a1e2c3c5009d114e38b804e88a31aac027444f8cc2013a219c67d009d10be24b804e885310bc027441d8b9e013a053c0a7009d0c7618e804e882f4ec4027440f88a2013a1f5d217009d0fa663e804e87c34f4c02743dd939e013a1e3d389009d0f0e9d1804e842f085c02742d985b2013a1ded229009d0eee98c804e875f4b8c02742138426013a1c7d21d009d0e0e2fc804e86b7183402743578b32013a1aac597009d0d362f0804e869717f4027432f8bfe013a196c519009d0c8e28b804e862b184402742f78c1e013a179c5e3009d0bbe298833085bb119c2358e9285ab013c28b85fb0e720bbc2174245809e12a428b85e30bf609143bb8a7b0bea1dd440142d19822013a167c20d06c90b26027822d07761dcc16482d103d20b3c207840d04e2306c10683110a2e1dc41b286bf187d0b4611683bb10190b3e1dd82cf101a08b2167c77303d20b24167807d009e1dc42cd84a10b2e127c28d86c3025a055c16882d519621d9465c42d5834a33dc3b28d0085a31dc4361835518750b3e1dd870f04590b261dd822d0136103a160c44f009d0afe972804e854f407c8ba856522c10a7e23291468513003434842618c0e063211fc34b19f2152211ac887000a3d020acd323036104563968498821b01f423881148137013c0a088b527460284180809b095a089c10580d1021a1ec43ed81590ace02541eb899d1755034e068820b01a635e2113c2ed009e159c04a8ad0844b164402741dd8a220b9a09cd1b107d1026e027809b027222d204dc5e725ca146403e409581360254027409b8be60f5c3c08771039a013c9d193b10ace04e4a138d2d082247eca2583ef0135031e41e81dc813717ec97285190ab246ec06388630b46266c09085888127026c049920483eb2f0c2f281f504822f1a0facbc71786089426c8bb9095605044f4820b07c6085c29f867d171a0f9c59b816501a207d43f087b719921be2112c4ab17860f8c2f28a53178e23d433e8bb923fe2cdc22a85110d421a02111c07d04163132100d2430ae907ee21e801e83a7074c0e8802083e7050c19541ef871e00340f688970d2107b600691ea838317dc8e84193a0ba4e020c6c00d0de505ce20082f482b30fac6ac402380c6008a0a8ce691cda112c029414f9fda3fc42258fea81df4dec0f740d980da007a066c5e10b2e155c2a18555165903062cd859916ed02e62a6933881670f4c1c8828904522fd42418192816315b40a8405d8bce17fc05940539cce44e4235913c8027004c027403388963872014c90f125e0632011c08b0b161452006c6490c9e008c00685690c9200a4051803300a6192c3278023001a013c28b864d0d1e10448018275095a01d409685d900ba055c0a987670b1639bc89f888708ca452202ed3a3100a0eec02e4075809e02e4062876720fa39bc07c8ef6805300a4029864b0046003402785170c923d3c03a84108067008c0068411006600a4029864b001a013c28b86491e9e01d618886a8806700a4325802300a60034324868f0c32185c208827504ba12b418780b1221e1b6427691a305ba3e02014c02300a6003434782f1005200cc3ac80b0806700a4006805327fa13cc3258023009e32cc36282f10a2e19247a7864d0d1e104413a8311095a00cc06886928053014c00693fd09e60bc432586491e9e008c327804f0a2e159c3b38075196600a47b0841120ee09d40768e688053104413a825d062200a404cc36504121a4a03ac00d00a61dcc011864d0c921a3c3ac8098801b014c011800d0ece1924325804f1e3e2f4c2fd864f00ea013c32586491e3e2f4c90584f3018100ce7bb803308ca37ca060cbd3235e2abc59e80d107523cf203ad2110c4a1e1c5fa80750b750036347822d00a6008c327864d0c92192c30b804f1e3e145c5e9920b001a028c8ad913f21aa026413a82632232440411b829718421ee42af83c703da3d9491e9148813344fc05185fb1cde119404c9148801b1924325804f1e3e2f4c2fd868f045a014c011864f0c9a1bdc006802b1a1e433413a80ef013313ac27192170c4a36cc3c3400d8c92192c0278f1f00a6145c5e9920b0bf6008c327864d0d1e026409680c104ea0974189829700fa30a47338e4d0ba21f9c9378bbf0972373c15f82b3001a2fd4908807909d6158c0248e68801b04b45e98e7116d20ccc700803f058238ac105855f155e00348d740c180a6013c28b8099025a1bdc324864b1e3e2f4c2fd868f045a008c327864d2226446c6a0807d1cae030461087b902322da401b937b24220334199801109ca179c7d692eb02b103060b982931dc9026637b8053009e145c324864b1e3e008c3268139018202648898b69046a036204cc04f00a604e4324864b1e3e2f4c90585170d1e008c327864d04ea0974189814f121e07cc2cc81c10abe02620e0c5930c9e192c30b861b17ea124c3a993948183013c02981390dee19243258f1f17a6482c28b85fb0d1e08b4011864f0c9a0c9406682750626053c48780c1038207ce2c988868383056c199809882b7) (ReplayFast.packedGroup 6 0x1cc72d93d884b30aac73341e5823e29e20b6c0e3061a1352021c34d039a473c20d85d700861652090c46908d640b208ece3308ce38ba082c1cf2002139c1d940f1881a0f5435f82cf001103b671c87651c6502c61ad85430aaa0d3465784f90f02194c1d883e316160eca03cc34b00f1028e7358e6908ce39b203ac075055d01ee2b8844908de38ba03ac075089211b48a34075a27a119c89c405780ce18bc96f4009801201d402b80b100f643645ab804305a101ee1a68009057d01d6004805700ea3a0c74684671d2901d603a830d08d2461a03ad19108d645fa004c057014601bc03a842106b60bdc03d8323025a19741ab8339087a10fc30d80090a660ecc27381e4808f0b2417b835b226e011c2ab84d3098a140c1d9861b01da048432e853280f703c417b835b0146065c0d2807b226e155c26984c501da0eca078d09508d6429203dcfdb08d63f3a03ac05700f60bdc082865d06ae10d40378569051207b46ce86230c2e2084020812b072e1db420884ad101203c41918074820b01bc03e8323025903c68bb8465231901ee32680a306b60bdc03d81970cba0d5c19384c5051205b41d9407b85921eec1ad864d0146140c004800506460c9c86c834f0bb215bc44d819100360d8c273904680df096474a856904b23a54191807b025a0bdc1ad8e9b00de03c413986eb1cc103c60518c3f1c6a39bc2ec81a10d3620fc710406f80ae0c8c03d812d04b23a540788e791c6a139c6f7806f0b0a068416d8e6e80df139c0f282591d2a12bc273832300f604b46f7805706ee1bac730811d01e239e4134803f24860414010829700de145c72943779c6a176416dc27301e6398212cc32300f604b461f805701461a1c2109137069e00b42728878805b0bdc1ad85d70ade00b430d843c80f701ec12c8e9480f7065c03d81ed04e620843b08e6e84b30d5c17b865d06460d6c61f805701461a1c2108339087e10f40f280090c3608d6273936080f701ec730419b895a1042078ce3523861eec2ec8273170903b6023812110f62fa202bc0570a1e03c40768e9509d621e2038c2f700e2118c2be81970a6d03b623990a501da13b47be40f18a1e015c243848c80af028c18280f100ae0c8c28384a918060bcc39785770af1015e182805701e336d46c5864d05b5015e18280a301e2138c0cd83eb0146160c7a584ed09d601cc36d82350aba015a0cdc3050a1e45ca078c19b060a45cc2a58259088245ac18291730b5a03c47b642598cba0964096419b9806110418280a303360ddc25c879521b2135c29f437781461b6c1a6858e83373d2c18284f709ea066c03986db046a155489b8057a1e23df48ce910b233e3f6c02b91c106ed066e220830508b6373444d91370a7e43647ed819b206911061828e791d2a19342c3843d0882001444d88868b0f193461f80a305a212cc021854326f9160e2228c0309c648fa2aecc0309c615722becc0309c60eca2bcc2d10966010c9be861b0c2e15b632b85328a7f04b41ab865d0db5118e17b835b21de138c19183b3025a0d5c8744421884245cc73c846b22c510862b6847308963a0a1ded157227e112c8a44259a042422c0cf8e7881ff126c46640f794c64cd43b985d681cf112c138876b1f7500ee07380f70076065c013825908960ef48a68271226203cc7bc911d006e03fc78043bd8342069c2be4259832e09648a181a1034e15e212cc271224e03cc7b8911d006e03fc77e40e781ee039c34488cc81cf009c01d80e70aae096407b803d03320ef4233920920550ef601e9209206509667e884671fb1039e07b803b138e039a07bc03b04b203dc16ec463089611ac73e425985ba3a24186918481ef009c07b85550aae20ec23587651d4903de24080e78dde208201dc197231600ec74c846508d245d48ca82f7004e067c0d290391fbe10842ab8047023a0ce443d403b8076462c0cb80e722ea112429f802701ee40e403187fd26f63f7c78781a722b209c407f913481ef009c0cc81a11fbe456410f827100c244d40798f7e81cf00f49f292090aae40e412c8fde8077462c0cb803b232a11248ba803d01ce40e488e8f7f004e06848ac80f704e244d212cc199004d039e01d919508921b3c8ba403b9042065c01380e722ea160c81c87fd00c648247ef937b0076069c78783bd21ea45640eb82a504e209643814583804e06640d08fdf22b2087c12f827104d60184886913521ea21347bf40e7804e065c01e9209223a40e47bf819903423f7c8ac855704e2039c07983391dd115f681587fd1fa115e681187fd1f9115d61dc83b1081a035a09bce65224e119489840fd81fa04dc237846922cd05964d88165148d15be1a6835b0a860eca2b6d18708ca3a520aec8fd02b9157e2af8f9e8ad319c414445679e66112c79b455f9f36112c7cc4553905a2f4a1d9c5d705930ecc164454d91fa47fa0b2c16902ca2862020c0410f421b2428e4549a0f241ec2369074827f0ef4450813e8a7f46148ca844b22e114de09284ed0b064162298ce7701da3daa295c99d07de46da28ecab10412296a28dc8fd0a3336745e941f383e6052a28bd23500ad143e33a828887530ea455740938462003413f404f8126013a283c71d009d017602e804e89fb480402744f99e3e013a011c023009d0306060804e819b033402744f18a1e013a193c327009d))))) (q (q (q (ReplayFast.packedGroup 6 0x50400e830503e645a404b8bd281030d5c32e802d0102022400e81410132221c1ba92df0392300c34482bf0f0e13b402081ff060a07cc8ba4099838606fc1ab865d005a020400e8099039e0cbc364932d0f064bf418a875100820ed41d58bd30f02038c27980e50d0a507c137834481cb000c8ff8781062a050400e868909ce125492d876f0626187c77640e384aa48541a2941e8133070c1ab865d005a022400e839f028201dc182814b0a421a2423880ff065607cc2ed80151086214429c8099012e147204cc7672279025e0f685691b3900b60e1801d073e0224016809709d605d41ba8d9d1096009a04bc02d0112070c1ab80970132009c08e87610599026604c8089005a025c1ad82f7003a070c0df8357010202140718db31aa249f416680e50626099c09d80f71ade049c39a805b8ece016a093c623024e18cc15e40f78cf21d4c27281271b1a03da09dc33705620f6c1da83bf00f1038e04c8089005a025c1ad835707f618943a180e3023a0396001846881c70d6c17b81c306ae096c8cc836d063e14cc27283b281330224016809705ee06fc1ab801d01321d4436a927d17a6000c234831307c60e1c16287808133022404b81c306ae00741cf802717a6000c210831304b612f41b980e30599025e00e8098805b0074044802d012e092404cc1ed0ad207bc6ce83a0812f0d5c186402d8102022400e837525be146c15f401d8cba107c1cb8099082200b400e807b012e09d4124854906ea1cf40714097883e0264016801d00f606e41cb82e4803b00b41cb84110132107c32e82f706b600740dc8275012e0b3417280e327fa1cf4a0186cb0cf213946d983b10579038e3a885a0812f0e5c208801d0372026420f865d00e613ac03f826709da05d41ba93fd01c6009a00ec099083e00b4072808d09d60bc432e84ed00e60e5c0cb876d033609fc00e8463038a05f417e85c3081e025c01340e585ee0e5c2088099083e0d5c32e828903da097439e80270eda135404b8323084d038e32e809903361db431182f7072e13d41ab801d012e103c1ee8427283e141c174813b0a65025e38d81b4805b065c0168689064d00b620f80e3012e073c17d9001064600b204bc357083e038c24083dd072e13d407286c3031a0ce404c8141032e05bc1d883d5008e07142318097094200b20b7c357083e038c24083dd072e13d407286c3031a0ce404c83930cba065c206939f0772011c0e2848908c6025a072c3d30531025e076816f01ca025a0c6c35701c6047619180fe81c70d5c20f8099032e1a2408e407b80f6143c071411d864e03fc29f811c813319741ab841f0726026436482fb037206341f982350282483c122809907e6483c11a865d06ae107c36482fb0372063435f84f6831b0fcc800832f0e7a06343788db3113a1a240fd4099846a0e5c0a0841f06ae11f41a583f51c8a0634a0186c3076e0f5424383230d7e02648cf876b22b5121e18a82f308e21afc04c919688fb145c23e84870a2e08d41cb81410726107c1ab865d0822135412d82450d7e02640044487846a05041c9841f06ae197428f82450a3e197420f8517046a0e5c0a08487013200240dc82e48a3f11f428bc23502820e4c20f83570cba144c3a8876d048a0e8e35f8099104108d61cb8393083e0d5c32e840f07461c9411a451386fa08241f8c84f159508d63b888fd05720f6420683b9046a103c1ee865108220c441f84235874e300c11a82be87e323f43b88c030d121af42138697080e15b42eb43a3872e103c1ee865108220d5c99983110d121af21c9c3f106ae0e8c9da83930d120b62283c35b098e0eca175c11d05d60232281d0a9213211ac076419b872e066a1d1c689276a1afc20f920b074613de35480088747070c1d144f5875a50ba26bc311018913561f7836f075a4e7a080c101004d0ede23a820906750d4e112807c84030edca2b413f85c201a41a9813f110102de16482e1039e02dc1004203840600e43fe911d25f9134e26980ad015229b2269c0ad160d1316197911d011607fc00892ec897314b429485a2891b159c798419f833e066470841a59c4a06947c74487944a1b043a6446f85e612a4142842888db3ae43b28ebc8203040494a8dd883fb17dc0fe4469a0ca41ac22590668203040407c8e92885b007c22290d90145100e0e783c885bb0b74216411d823a100a0aac0270006108203dc07b02a9119e7668ecf08963b4a232c7510cf21d34389836c8147028c3b587670a25116e1708496861b1a2407f411d823a11a4186909282db01fc1eb862081c7038c0b6851e88074244201909c886b10d43f8844103323812224d00107e61d12220d0271c3a11cc80d44358aca1294235844b1c35108630e8fe686c70b342af836313dd0fae2f5938087af019c1bbd37b071d0d661ac90148357082c5584033894a0ddc0d580331c350dde80a846b1c31056e0ad8fbc86c706740a74359a026112c80c415b9f82112c7dd4151811a056c0d281a702a104860d18121204e0c34812402d8592139c016434f80ce4b54039828081df0b8407742e588220b6e12d817c855f0fcc0c742ab864632a2077c41707ae17ac077417d86b226720adc17d0556056c04681ab1c12380c2258e0485570b244f98070825f0b941928133025d028e05182ab228a0c348a342ab88d611a48a742698632) (ReplayFast.packedGroup 6 0x8540ec802b0062018c01ad009200e112c8064031805611a40ec80350062403201ac02b08d2076401881bd201100c600185a326f64dfc8e7808b00b2006c1c583691862142a015c469000607640cc802b26fe3ec47da844b1f5d00ae23481990006168c01580311f6215643b2912e8063000c2d1844b1f5e15643b2912480570764030804d08d20664135802b041e097c00185a30a6a3ed47ad912b21f244842ac8647006a03fc0b4816321da1fd442e92270e6e00c42e8808f09620a5c1498ee88257059c095816904262a82099c61f16960904218412b80061d4441e803a824f000c8ef411d9522059c5b24117807a0dda07fc39f081e06d207ec133026a26aa039c51300e501a61e982fb200201a498840f990fe156a072c6530679036e5b48b7f02ce07c40cb80a3170e0d5404b830508e201f481680511d1503060608a4101b6028c00e89db170e1cf4072889b06aa038c54b8b7f060a01f40b38ff100a238ca07bc0a3069a0f1c5c340e581ca1cf45c340e5865e0fcc9e182fb0182290406d80a3003a276c071832d060a01f4719889b26f601643cf8ed301522b92071c49f03d9028e060801d13b6055c0978a410d86036c7d1801d02ae276c0978a4101b6028c1838f950ece1d947cb82731f3d036e00e820d13b5030622a8b8681472c849058b868113028c097801d02ae0c0437e86f701124ff40678f9f043a3e82051c45501131c7c5ff4081841a11d2038c2bf05c201c40624073833e0692038c2bf05c24ed4a26406d9dce1bf43758f030ad23c1a025d3a90595007e025807104e601cc5df804b01360074096801f00da083404080c5160e02a476886f51da902065fb824b177d01ce5df804b06221afa038c04b177e0c445df801d025a012c036820d01361afc0628b0701522412036cbbf0096026c536404b977e012c0678bf680971afc00f804b160e031418484d30291017e1ea813c803f017c5df801d025a012c536820d17ee033c00f405f977e0074096804b14da0834188801f803e012e5df845517ed00b6164839100bd007e35f80c509a63b5437786dd1da63b5c338832d051100360d9802c8007007c47e82bf06460d6c0068003003e23f420f801d045a03941ab865d032e18ac02580db039e1b2420184630f421d4416e404b811a03dc038400d8cba000c0db801f244a23f40dd80e5083e0d5c14481ed001a143c3118677012e04ac036835b09021a2421383e30f02507c1148807066e323416b804b095e0aec04080270ec221c2036c01f008323f415f401f800606ec20f801d045a03941ab865d00da007c17b835b00822f4c04b840301b60234980843f032a4d5c312827f25724b5a020c323003f000c248806d0376039420f835718061a242808569003e0304020406d8006107c32e801d094e42ec28c40478ca21c2c98482190ea5010636180a28007107c0208097008e00740a0841f06ae01042b4850f0852436460182890c4607b4072865d00da009c07e82f701022f4c97e87830006139c1d5813707661e0413980b9038901b600e865d083e01040f787a0808f007432e8c03083e01040f6828903de0ee429287a1039e050404080268083107c072804100da011c04480f7003a19741cf82f706ae02142be80e3004e212c20f865d008e01b40728041011203dc042801d00e62f4a07bcc1919ea11cc675407380da0bdc32e8357083e011c03991ff0f021944271835b01ca496c2be80b907121cd2039c07305ee0ec432a80e30af90216275835b0109022620f83570cba0c8c36d4047808201b4072841f06ae00740469301011210bc15585030eca33d482480471f3e0714199839516d1022620f83570111010600e865d00da0d6c072841f01b61b2499692fd0f0601043a884ed07560b7417b841f06ae007424091ff17a501b6036841f060901b6036841f08e101b607f82f30cba0d5c20f80e5003a08b407b80f9232a42746d38335008201b414e84cb218a0e9a07fc1970cba0d5c20f80e5003a03dc07c9195213a14fc8b481410082132c0f940f98cfe1184036833481ef1a248be841f003a19741cf842306ae3a2c00f930126da29f421e81171e06002431a82a501ee46546d983510586441c1b3868906ae107c00f843d0cba03dc8ca8db314fa0024980811726da3c0c1528e8b22fa00741cf84230c6a0d44161910706d644dc0e240f786ae107c00f8689088a464c8be801d0cba0e7c2b2902d03761d748a740e5837200b2071c5810022298a06dc3570d1200740a083050102482c0f983a9085e39dc29880f9289a3bea042c62506960bdc27184eb0109022600e8bd30d1223f436940858f0e35bc0e3407f8a2202aca278f4c805b00b407080e3065a038c191807e8103007428e407f810a00b4905865d038601fc3a882470ea20fdc966817708ca036a03fc0890cba0d5c07f81c300fe00741cf81410102007418281f3054d02062d082cc80ff197401680e3241601cc03f806725be13b4341843b04ce185c31180e306ae06fc0e182f70102109c1f184cf066e1cd2044c65d25aa00b4071920b028207b4144856904ea09bc131816b05f212542978089003a050402083a306ae0bdc21340e3805a0074905809985c60afa044c01d02aa0e7a040c01d17a500b600e865d011200b41ab808111fa0bcc17b80ff01324cb45e9409988e2)) (q (ReplayFast.packedGroup 6 0xc2dd804d05ea0f9c41681730ec208541bf8b8f15362e341058cc0809b08541bf8b928017000c905804d001601ac1fd93570ed601cc10b848b255e0c4c11b83e101c641aa026c003001601ac1fd82f5155e0d2c31293570ec20de410a804d069a023c5e58b3d0bee034418383ed062a0d542868222811f1d0c3668265048e0454118823f012501365578bcb178a2234026400b80d64d5c3a187730ece1dac1bc86c9011e05cc18c849300160e7c10a81cf14b22f141068709013a215c1e58d5b0fb21de469084ff017212cc218400b839e0d2c9ab83fb0ee6031c1aa826908e2002c2aa80cd0b3e464a063c35503d9023e364808f07020852047c06b0d9201cc1fd848b042e0d2c31293570e861d9c3b58adb1472275c1068309011d02763528708811f073c1a58773235e0f8411e907120d61394325870680e708541c08b6880d7007410a821307021aec02dc0c101ed01661aa8bc4809b0ea46608aae808b0e041bf87610ed62e545b5804517a613f41c6877b009a23f41c18315004e15cc3a58243082a33d41d9404d831206aa022c37f172a0e045b5831906f22f34026885f0fca01646438b3f17a60e34392804515620a8c06881fc80b3013442f87e510b621441bf8b9507022dac3b38761079a01645588bcd17a613f41c6877b105a19445e3870914b60734290815f0632082c925839d0ad6032c59f83e7180612d4145829b0cce334c3104059979a124c52d87090aa62f1a026cbcd06fe2e541c08b6b06321d841bc8bd30ee223f427e838d0ef61c944168bc7009a073c19783f90856011441c8699013a057c1b0818501be0934223822f11060b540b88482809b2ac415181c0808b0fe415a8888808719bc38440398416083450f40338056000c2d18555045a0e7c093803101624abc4f78aaf02ce1964035807d01d900c61ad85570a8607342cf80428057004400185a3006a00dc005803100564abc4a98139009a05ea015c031001600d4019800300220234035802b029e059c9058ab08063002c01b80350066000c0088891046e00c4046806b029e059c5578217156100c60088035024e08dc0018891001600dc164835b05ee168c95780d708361a6c27286250355002e01b8035024e0d6c17b80030b4600441fc93c3241a08dc0058039006222748234039811a4dec2338323026500de0018215006a00cc001803700724abc0c7887f029d00e601a8039265a1d443d0803a807300d409382f70006168c02c808d0062229c61880c90c6e06446a88db30932086a01bc035024e0b241ad80030b46073466f895307322f4c01b8203265a46bc0a88515027d00de01a80030b760e64019887f031e0d6201ac033024e0b241ad80030b460044180821508220e2c01a81cd05da105c22a818f0d361d4427280c7007500d60938011060210441c5800305920d6c17b8449024e004418084110716000c164835b05ee168c01a83bb00a61d4425c93fd26ba15841d88726806b004418084110716000c0c78215006600ec39e883d0a26053a019c12706b60bdc00185a300220c0408f839f036a0cfc07f821508220ae48fd87230a8a0e2c1dc83bb076600ec28984e5052900ae0bd812d11ea27ba008c02b024e000c2d18035062200cc046827104ce00e410f8559006e004480181cd276d00e60198127011a09c416684f504b6099c00182150abe0ba40ce814f00b201ac2958ccf05721a7402d4033824e000c18882c906b60bdc0198271080a0e441c58039008a1d148004045882e000c10a812705ee168c0c780450b9a1584029941700e5014e38583ba808b000c0938215008a0b241ad82f70b4615442eb80ff097210d41dd803a808b073c0c786648073000c10a812705920d6c17b85a30ab203fc01c869b082607341bd812b182a110423584a48073000c2d18559081e049c029800900720bb41e184c9028900e609380030b46156420780530012085425482ce8067049c001821506b60bdc2d1803902a2151c019876b0089014e26386be808b014c2398258806700cc736829f00a500ce0938215034200cc0478045207a10344ce82ae811f09fc0828c9e8073049c00182150aea0c442d18267006e105c01c808f00d60ae419182cf0d7e0ef40d38fda811f0adc2d5815a80730c44133808f0006049c2d182150aea00dc20b81f70ed6056c77890cf0332075c80a870300d60a9415c80392291023e09380030b460c4410a857504ce00dc225808f034e039a047c1270006168c10a8575006e105c0fb815b1dde43340cc81d720261c0c03582a505720ef401cc3230d7d00de164835b0006087c01c85590d36400c92183c302a500d600185a3024e00ac01a808d006200dc667808e806f0bdc0018953255e03248d78241047900c65e98953006100d609382f7000600ac01a81350406131401b84670d1204ca09bc003042904d60938271006a0b341cf80030b4601ac09a814f042a000c0b3819d155e157c4168153043d04d616682c906b6000c0e68cdf12a616ec5e983630e4e189201ac0030b4600d49578953011f0854026c20b155d00d60018203199e00c6001804c8057076400185a308d200ac208803126f64dfc14091cf255e00d4026c50b042900d69968c3106d60162018c02b08220e7c23480030b4607640028063098a00d49578953042a059c557402b8006) (q (ReplayFast.packedGroup 6 0xb4059811904da0232017c22500060c8c096807d059200bc081808c81d3119c23480e90919059628785690a09058e0aa8b1a82b7026c903415587a20c242664151812e333c022414f8662367208bc18f07f609849ab90bb0065037606e864307ad037620e80dd022e447203fcbc5177e04c403f4105980604120a5cc030dbd05266018894828b300c20c413f980611fa09ecc03080d04ee6018484814b300c052413998060a1209acc0325b904be60183ae8257300c92d40b387d602cc1494121865a0f8208dc05d062e02da083c89b005502d608382110a7610dc1d2408f9806073c05a808f08de362205acc03064612a405a824f08b1045621280148227300c17981070629044647e84268087123c021410b803a1132081c2f7234902461038090811f074404740f782822152079c14115c500c61648030801b003408d40ed85e61422073c32d08ad038e47e8c9c81bf0b2416040d985e6138206ac3fd01a9035e34480c4819b04c419440c798060c9400e81570d8604bc0638a6d08ea144465c8cb71fae0bdc7d1820b14fe0f2450e40c7818e0c9409786c3003a055c38f84ee818f0c9409786c3003a055c5f58a730702177c10680c711463f141c58b9e818f0c940978beb14e6083400e8157018e077c93680cb095a40040e540c7864a022201bc375006d02f60ee8a3681630c3c1239374814f0e2c16d404d89f204b4a0a84cf07c6002606281970d7e002402680b104262ee430f80a6816303140cb830317da029e1aa807d01610136004800b0d7e013410982b9161229bc56083d1012232841a98bf0809b14d435f86a1032e153c5e0861f14a22bb408180a70262013459a40098d7e1a840628197015a144400485350bb602f43818309018e296c1b880a7818a0ffc21980a705ea1dec9c28157035a11b2063c0ad04260ae416c8a1f0bda34ac51b40098d7e00241aa80c704260b6453a8b0f015e34ac5a740c7978e294c57780af24162cda004c0ad0d7e03140cb807d001202c4587821315dd02c6a1f86bf1136049c44d80b11b9605b423340bf8a6a050c53e8ecc817b13fc3e988530faa211c2ef84c10b6e065c098853d0e320e34417400980fa02b425880c50d4e0c24004943f00160c1405e40099dd6002413882751dee24140d081a71d821ff475d40bd9dd2374c1388ef481730f4c1a440b78006168a04fc41d09520c8c17981970c02117403e847100764dec61a8c371cbd00ee1f4841d0cf612a419182f309be137463286a1067a190c129802f0a5a2262013c7510076009c039801d1082047c106816480771a2401d8751003a063c04f903308e20d5404d8073017212b418881db018a3b0c20487490cd6207a04fc09b00e60c8c01380b703b500ee00e818f0ea2404404f801d031e1d44196901100e6104401d827700fa389201dc027007613b40798f26817302dc04f9010816f026c18880c5015a3b0a04fd0330216009a049d1550ebe453a010c08701060082048c5f702ce04c42ee81f9073602748f7875d0179023e17982ef0a1101263f48048810b15542224073803a085201fc03f1b5602fa030c06101b1017600182ed00ba1bfc5e9405d8026226ca1391f123d202dc04f805c80d702446984057807a24a2022c0850065010e1a587731a32015c3c3400b8016226c00182150016010c7ff876b06fe0e040358213008a0b4c03984550e7a1dcc1c18379044a15ec2bf8573012e048417d808f09661ce42d78c38811f11c421681930e0101ce39e83f527fa0de427283830ae60bdc20683b1076501160228b5c80d70dfc00580431ffe1dac2dd8b9305ea05cc27e83e707fe2a6c3508b2501a20c1c03582250a1a082c03e8223022616cc2d487b30646209c5c585bd097501ae112809708e201f47bd85af1d1501166958b2e8087010c022801d03d20dfc1c08bab16be0ae41ee8095105a34ac55186a1149a2e8459881310bba0c1c0268ae911ea204c5ce404d850e02a4156404380160de4022801d03d206241f78381100a00e40218ad1143e2a641ee879f1fc220b43508a89060212b403584aa8087002c0228189003a07a41bc83ef100a00e41c0804314863f8418c879f060212b438180d1050e50f43d88225058d010e0058045031200740f4837907de201401c8381009a2e1c3cf8fe10632010c58d404d83120de41f7880507b2102c0268225003a07a41ee84ad05a6034447a803900fa11c417385a90fbe2b9c41684f1090501361f7837907b2102c1808189003a07a44028039044a01f4026879f095a0c0c26d8b08809b11c418083dd0d421a0425640458016011432e81e880870c04256828701520f4406884c3287a06a43e7818a801704dc021800b0089010e00587670ec20de400e821506fe0e0402683ef100a010c15c86bb170d010e00e8215007201cc0218a43143e29fc7f0882d095a19ac53a40438f3e023c58d8ae7151220b42fb816700862c3a047c3d1013a024c5688b8701520c242fb81671fc212b4047823881270f649e48301095a02e44168093153102e62558093815208e42fb8167011f0344374811080e706d45c081e507ba20b47f0879f095a1a845fc8301162a01ae2ee828701521e32026c01d042a2e945af8bab012a34ac15c882d16622a8c01c866b1741002e005804d003a0854109837f07021fec5ae404d8016) (ReplayFast.packedGroup 6 0x75400c828d05222cf41838355178a04c400e8511177e03b405d808f0c36185c05a401d80060cb41478aaf1f3a41a418e82b3017610c47684019873e002402c8003155e073c002820d03c22da400c8b9306fe322c0b4873f0736033200ac20d02620564384400980062abc1068197060a01f45e9840104c20324618800903d600ac02b8e328013000c1068005155e01f45e98c31019219e4005830508e2226c3a08bc5026200a43e287c90fa221147a684ff002a007c05084250a7612a406c4005800600141068aaf17a62bd40648c31080202a4184835508e20c1403e810d04c207ac3da810710520452002c0031ab6083457a800500162abc5e2801f23de02bc0af80e11679001617980050a1a0afa002c0031ab608340058aaf178a2f4c8f78af50bba057c9198c4680071a240178355065a00140018215005a007452c800b03e2007c06380a307220024018807700e203ec18886bf06ca02b477b4031805a00740028a59005e0d540018215018e028c196800b0722002403b80f509ae03aa004c02d003a001452c802f06aa000c0048215018e028c695839107a6007c10581b50bee002c03580d1017a12b440b402f800a000c0048215041606d40b3802d003a2964005807d035e01ac3e180cb01a21f6c6a684d1071602c451a40098d12226c112802d003a001452c8003001607c4096820b018e028c1e98009005e143c0b290d902c20e442d7814c805f0e4411284711136002c5bb80930af601d2004c225000604b403e800910ee0e4471540098592089444d839116ee0b346728102800b000c016801d03e223f400292af0d12296c15f804d065a32a40a88305113605e404b9088800b000c016801d03e2084c1ee840f03d2082c0028225113611c453a86890012021453793b50002019c51b85af01a20c1c1888f58800b000c10981e904160f74016800b003a07942fb805f00fa11c403582e7019628dc9da8005001100b6016804b0282002c0f8889b023e010c105807d00d600bc06580310aae059420b80330c8601ea021c141042900be0a081f10096226c017805100ee047c0e682e10016082c0b3806b035e032c3e187db18960f9c0ad804312a63fa45e982770089010e0b280990086041a017c04b0d12226c08f8141001607c4096820b00fa059c0d787c30fb6312c1f3815b113605044a98e13022e2f4a016c04b02820734170802f016e012420b83c300e6125c34480df226e082c08180b3005a023437282888093012c05b8563005e05040e682e1001607c410a868917a6128c5e2820b003e025c0a1845f00ce010c2d782cd091a421412f80d100924152033c07d028d00be0258141042a082c3448067012e4fdc350818307ca133c0a080b706ba180c22d802f0d5a08841f5922480cf1a240a08215012a2f0404c847100fa4fdc1f284cf0ca21a843b881cd001602dc08191f1244a028409481b10f8a1f2441387b7021e032c09e86bd097e050c0fa404b85c20c5a014c07d03610076014804b0039001617984d9064610741f492df000a29ec033838f08a623cc09d80e4803b1a24104806d00de082400e812d00fa075400483dd02c62fda037c01d025a01f40ea80c504261afc04b800b003e177c055810900de223c1828f0c80df0f4c1fa940302fe46d2036c20900da0754062861f00de482c1b8406fa41608da036c20917822bdc0aa807d026d012e014804b00bf0cb4020404b83aa035c1128355036a012c19682d10412075420f812d012210245f585111da1012e34486be80531a24014804b00be007c00e812d005201b407385f701220d543138b4c80db177c00e812d065a00a41048225036a059c30a80db0722172a02fc04b0d1200a402f801f167a189c2fb80e680bf1a2402f404b8d12012c001812c8097012c014806d06020c2c03e820903aa2cf4218807f01a6226c0da406d8052012c036820903aa07c459e843101a20c1c4778f2c80db012c02fc0290945012e1888209005201b4025801d025a01f402f83051c65017e025801d025a01f471482890dca1bdc037404b803a04b41ea81d50d6a0c4402f804b017e08a41158187020e031c06040bf803a075435a831107aa1f32025cf4b009501b600e812d07aa00a410481d500da3d2c03d86b50622012a03dc07d08e238c2036c029041201ec00e831100d9017e188826f00bd01b60ea86b508e2007c055806c8053010408c8029081e021408c802907ba1a849da8213041207540f8800103e21e7c01386c704a21b42000c3dd00021acc9da840f0ee2038c08180be80030c4400040e3803a0a24188889b283e0e441148917032609e205fc01d05d61ad42d7831101d100a608c83e3041207540f8802907c2025c07184cf0d5a1acc05f82eb00060114654889b025a07d40c981310abd02fe22888fd09d6138c09c8d9c8053000c1f18119008208240ea81f1025a01f45e085df0156133c654800b021202fc6e5814703ea20b444d811d0052384a05fc8fd00160f8c26780e30d6a314405f8ecb03ea09dc44d85450afa00ca08cc32d07c2000c1aa8225025a04641ee93b50d4204d45a9825117e104d61048091026a1f843db8b4f01a22fb4055892a826b35e45a7411983ea02441cf40e7844a06d205dc0bb08720e3a030c76f0662039c0308134805b0c8c00181cd01360f0c20b815b0822)))) (q (q (ReplayFast.packedGroup 6 0x34ac00385b90f3e0c443c74015800a0f4c961800f001a065c20781e306aa417401f92c9022600460018007103e1a4c35f8ec11baa068c77b400d800a0f4c1c892c3016e20b4006400f800600141e9800f06824b0c1128343113601f4003819700221ca413c8311007e002c6e78689103d004600283d325860032007c009000a0f4c961840f001b000c00287fb15a100261c88004800f00241128003000e008c25580090106021c0e980050022103c07f800f001a00541e980b910fa0e4443383b500f2007a006c005000e003c0118011032e33e400d8157001a0f4c00b831b003e0d1c1fa82670815003e04d800e8037008c0038005032e0e44138800f02ad005e18c823b1855005619d8003000a0044207800700ee002c00a8a1c80230024112800906aa0014008805307de00841e9801718560e1412d840a802f0014008802107a6014c1f78007032e224c00d806319f20da400b81d110e60f04405826704010086a0f80208023001c00281970e7a004400f83ef004600944498cf9063e0e2c1b7825b04aa21cc65586c2804b008c00280070e7a004400f800906be1b0c47e812e80470d540044011844a00260038005032e0024188827104b6008c1f78025002248ec1b9832100a2226c01386c3283e0f742e482d8804f000c01380048023000c0128023032e002413380050136001c008889b0e96064c4398021004f103c56840218d864ccc1ec815c802300940028007032e002418785af04ea0c0436a837500420042012c0050046065c00480071ffe01440534023800a065c004830f000e09d42d78023004a026c44d8193062207dc133827100ee00ec0018005062213d456882e905b100960018007032e0014004809b062207dc18785af04ea084c182809f0d7e1a4c40f8f0c8047007c39e8db3006e0dd4010c41d162d00260cb8007000a002444d8021003e1cf404b8db3006e0dd401e8b17223a1072010c197000e002444d8051000a0e2c1a79371032e00140328263011600f401a401f804e000c1f8400f80061154091811f109e009a004c197000a002404a84170786079c07791b526fe0e440078065003e09ec11486890185007e13787d717e9002600180070956065c00281930012084c00f8021000617740038077000a002c650810915320f441c8891704522a22010c003143d007e00380388013000c00380050012007c1068a130ff600e200fc00b0006001c0048197032628740018007095601dc0028131194200a41e887c501462a1c3e8839109fe02843d640098006065c0c9800709560c941c080fd0e3e1b0c7e28277060a3f72003c1970012001c1c0800505f60ae41768077060a007c06380230f3e0e2c35f802104ea13a416791568043065c004800505f6008c1c59001223a00f444d83f327920d3c1d6810703da098c1b7401f804a00260038009000a0fcc9e682fb05720bb40e78197005a007c112802103220494017831109660c943618005005634040448ce0805f0014016849b20020bb434a838e805b0014176800705720d540634007800e065c06e800705e604ba015c6c30ea20834040837d1b8d008600282fb2002060401280210936013a012c19701b9007e0cb835501b9001e00283f3032e007c00391b50722099c012889b00d1009617d887306aa1ff2003c0070009007e002900105da12540128523003d00963a38004803f001415c86c305da1afc44782051daa0204788401d800a0ae40514009800a0bec15c82ed032e1cf42bf8009016e04bc17980c700271fec003400986aa007a003c2b900b500160098005000e1004004819700fa098400e801f060a11c40a88e8a803f100413080571b32041c96f83751b11007644d8008800f001c004895317a50016002801386aa0022002c0031562000c0098005142a002466f8a9107020c1444d83e5032e113c04b839901f2063c80c401380062aba004c00300122abc00480050026296200cc3db004a08cc0a4401385c2046a004c0030032002447e93f7282a194439280131562007412b814f0c0615cc0a2401d8006002400c801315621a24150801c802750549fb88fd078a017400991f10886512c05b82a9068604bc24f8282803b0f7c219844f02e6505439293f70ca2095c0a78d51008e0154415867f00560cb40304019801200140018a1502e6296a004c003000a002450a81cd0d1223f400c941527ee507c999889f0ede02940958d9d09ca0afa00cc003156200263b888fd001203dc07992fd027e139c2484009839e1dc447e84fb000f296c002c01d00320024003839f000a08341aa8bc703c2027425b8b6a803b0064003839f000a08341e583cf07a215342678b6b15ee1c6439586b703ea2f0423c8cbe80330024090800480130014106830500fa0024719800b012e1a245e085df02aa042457b8b6b07c620b423d8067178d00260cb820d000a1a2400188fd03aa1ad4004809704ea09dc55881d5001215a400581331df21bac772400980060c14769813308ed001e004822500fa0c141068019000e38ca00cc009044a0c14344800511fa08340ea81970d6a00640998ed28033089400480078a1e15a400340098006089444d807d0d1208340ea8197095604c40048003060a38cc04b8ab08013000c35a819308ee3ad2002cbd3001208940018aaf080200240e78005041a) (ReplayFast.packedGroup 4 0x226c2554001800600340028009082e001c00a8017003216d4067801f113608940008ad0803300541888004800323d425e8000802f000c0028009082e005a00ac003000a002420b8015002f083450e82130071005600180050012105c00a804105be0bcc1e38ad0802b000c0028009082e001c344832d103e01f46e54011869a00141f9800d032e1734293827c801b0034003800506aa01f41c58011001638aa008c00507de10341ec8009082e001c34480f0801b0044002800d0572002420b8689018e0072008c005001a062417d90010572073c004819707a60e14439831907823f842a080d5003212743bc400d80160014006838b000612ac0078009002208347cb4011800600240028417143a084c50f400f80060014004841705fd003635d8004801300140cb8009001a055c1a6800f039e400406f814b09ce0afa007c009032e00340a98157000a003c008801f27fa005404b92df0aae00d200ac009032e00341aa8156802300240cb800d02ae0d540018009032e00340ab8007000a01f400585590716103c7388ad10eca025c736400f8012065c006889b02ad00360018227000900260018005044e0024007800d06aa00541a1800507a64b0c007819720ba4b2400b803f003600441098111003e4c24085401b801e044c0064017800a)) (q (ReplayFast.packedGroup 2 0x44093834d0209000e002800105f615fc39e889b00fa0ae40048417000e29fc5ff820d268d00060028009082e0004106803900060014004841704262872000c001000a002420b80d7000e002c007822500f5003e006800513fa007a005c32d000600340048007000a01f46fc800b1c560e444fe800f003e) (q (ReplayFast.packedGroup 1 0x31c009800680170cb40014007800608940068751032e001400083f3279a0bec0c882b9036a002420b8007125e1c6c0804003800a000406f8003016e) (ReplayFast.packedGroup 0 0x9b800b00060d5400280010572002420b82bf05e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34561 : (runProg 6 (evenMask 217) (s34561,get4 s34561 0) p34561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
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
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h56 h60 h64 h80 h84 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u56 Z3269 56) 60) 64)
  have u62 := (R u64 (R u60 (R u56 Z3275 56) 60) 64)
  have u48 := (R u64 (R u60 (R u56 Z3281 56) 60) 64)
  have u32 := (R u64 (R u60 (R u56 Z3282 56) 60) 64)
  have good : Claims4 f s34561 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3530,Z7314,(R u1 Z5 1)⟩,⟨(R Z773 u80 80),(R Z5028 u63 63),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1595 93),(R (R Z5855 u48 48) u62 62),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6753,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3861,(R Z7441 u80 80),(R u84 Z175 84)⟩,⟨(R u84 Z1040 84),Z5212,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u108 Z1846 108),Z6130,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2616 113),Z6850,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z368 8),(R Z4251 u63 63),Z7583,(R u8 Z368 8)⟩,⟨Z1201,Z5474,Z1201,Z1201⟩,⟨(R u103 Z2024 103),(R Z6340 u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7007,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z550,Z4595,Z7772,Z550⟩,⟨(R u60 Z1429 60),(R Z5642 u63 63),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2229,Z6540,Z2229,Z2229⟩,⟨(R Z3207 u128 128),Z7164,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,Z7357,(R u65 Z34 65)⟩,⟨(R Z905 u20 20),Z5089,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5978,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),Z6774,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z4084,(R Z7465 u80 80),Z247⟩,⟨Z1111,(R Z5256 u62 62),Z1111,Z1111⟩,⟨(R u108 Z1862 108),Z6188,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2734,Z6878,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z441 65),(R Z4379 u32 32),Z7646,(R u65 Z441 65)⟩,⟨(R u93 Z1293 93),(R Z5519 u62 62),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z6386,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2971 u62 62),Z7056,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z571,(R (R Z4707 u48 48) u63 63),Z7835,Z571⟩,⟨(R u29 Z1473 29),(R Z5692 u63 63),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u108 Z2291 108) u124 124),Z6588,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨Z3337,(R Z7197 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R Z7400 u80 80),(R u65 Z67 65)⟩,⟨(R Z958 u20 20),(R Z5125 u62 62),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1761,Z6014,Z1761,Z1761⟩,⟨(R u49 Z2529 49),Z6795,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4147 u32 32),Z7502,(R Z295 u72 72)⟩,⟨Z1137,(R Z5284 u63 63),Z1137,Z1137⟩,⟨Z1948,Z6246,Z1948,Z1948⟩,⟨Z2785,Z6927,Z2785,Z2785⟩⟩,⟨⟨Z496,(R Z4467 u63 63),Z7694,Z496⟩,⟨Z1349,(R Z5549 u62 62),Z1349,Z1349⟩,⟨(R Z2162 u44 44),Z6450,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3037,Z7082,Z3037,Z3037⟩⟩,⟨⟨(R u108 Z607 108),(R Z4936 u63 63),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1495 93),(R (R Z5724 u32 32) u63 63),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),Z6680,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3427,Z7242,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R Z7421 u80 80),(R u65 Z115 65)⟩,⟨(R u84 Z1024 84),(R Z5152 u48 48),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1815,Z6062,Z1815,Z1815⟩,⟨(R u49 Z2578 49),Z6824,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4187 u63 63),Z7533,(R u103 Z346 103)⟩,⟨Z1170,Z5436,Z1170,Z1170⟩,⟨Z1975,(R Z6304 u80 80),Z1975,Z1975⟩,⟨(R u56 Z2844 56),Z6951,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z515,(R (R Z4534 u32 32) u48 48),Z7735,Z515⟩,⟨Z1390,(R Z5598 u32 32),Z1390,Z1390⟩,⟨Z2187,Z6488,Z2187,Z2187⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7119,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z696,(R Z4997 u48 48),Z696,Z696⟩,⟨(R u93 Z1534 93),(R Z5778 u63 63),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2356 109),Z6734,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3464,Z7285,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3538,Z7334,(R u65 Z21 65)⟩,⟨(R u8 Z779 8),(R Z5046 u63 63),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R Z1653 u80 80),Z5954,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6758,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3881,(R Z7447 u80 80),(R u84 Z187 84)⟩,⟨(R u29 Z1056 29),(R Z5221 u63 63),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1850,Z6146,Z1850,Z1850⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6854,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4326 u32 32),Z7609,(R u8 Z372 8)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z5480 u63 63),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u103 Z2028 103),(R Z6344 u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2916,Z7013,Z2916,Z2916⟩⟩,⟨⟨Z557,(R Z4619 u63 63),Z7784,Z557⟩,⟨Z1442,(R Z5653 u32 32),Z1442,Z1442⟩,⟨Z2241,Z6550,Z2241,Z2241⟩,⟨(R Z3260 u128 128),Z7179,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,Z7365,(R u1 Z38 1)⟩,⟨(R u84 Z920 84),Z5096,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1725,Z5986,Z1725,Z1725⟩,⟨(R u113 Z2515 113),(R Z6781 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4099,(R Z7476 u80 80),(R u8 Z261 8)⟩,⟨Z1117,(R Z5261 u32 32),Z1117,Z1117⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6198,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2759 u62 62),Z6887,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z459,(R Z4401 u48 48),Z7652,Z459⟩,⟨Z1315,Z5523,Z1315,Z1315⟩,⟨(R u109 Z2115 109),Z6410,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2990,(R Z7068 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z579,(R (R Z4732 u62 62) u63 63),Z579,Z579⟩,⟨(R u29 Z1483 29),(R (R Z5701 u48 48) u63 63),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),Z6608,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3352,Z7205,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R Z7405 u80 80),(R u65 Z71 65)⟩,⟨(R u84 Z968 84),(R Z5133 u48 48),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1773,Z6024,Z1773,Z1773⟩,⟨(R u113 Z2549 113),Z6802,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4154,Z7509,(R Z299 u72 72)⟩,⟨Z1143,(R Z5301 u62 62),Z1143,Z1143⟩,⟨Z1954,Z6256,Z1954,Z1954⟩,⟨(R u56 Z2794 56),(R Z6934 u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z501,(R Z4510 u63 63),Z7700,Z501⟩,⟨Z1356,(R Z5558 u63 63),Z1356,Z1356⟩,⟨Z2170,Z6458,Z2170,Z2170⟩,⟨Z3044,Z7086,Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4964 u62 62),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),(R (R Z5738 u32 32) u48 48),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),Z6713,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3436,Z7255,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,(R Z7426 u80 80),(R u65 Z125 65)⟩,⟨(R u84 Z1028 84),Z5159,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1822,Z6078,Z1822,Z1822⟩,⟨(R u49 Z2589 49),Z6830,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4211 u32 32),Z7541,(R u8 Z356 8)⟩,⟨Z1177,(R Z5453 u63 63),Z1177,Z1177⟩,⟨(R u103 Z2008 103),(R Z6308 u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6976,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z522,(R (R Z4547 u32 32) u62 62),Z7742,Z522⟩,⟨Z1396,(R (R Z5606 u32 32) u62 62),Z1396,Z1396⟩,⟨(R Z2211 u44 44),Z6502,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z3067 60),Z7129,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z719 u80 80),(R Z5005 u32 32),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5797 u48 48),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z6739,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3489,(R Z7296 u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,Z7341,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5058,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5962,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6762,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z207 1),Z4056,(R Z7453 u80 80),(R u1 Z207 1)⟩,⟨(R u93 Z1077 93),(R Z5236 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,Z6156,Z1854,Z1854⟩,⟨(R (R Z2675 u120 120) u124 124),Z6860,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u8 Z377 8),(R Z4350 u48 48),Z7625,(R u8 Z377 8)⟩,⟨(R u84 Z1238 84),(R Z5494 u48 48),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u56 (R u8 Z2046 8) 56),Z6362,(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,⟨(R u113 Z2933 113),Z7028,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z562,(R Z4671 u63 63),Z7803,Z562⟩,⟨(R u84 Z1450 84),(R (R Z5658 u32 32) u48 48),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u108 Z2273 108),Z6560,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3318,(R Z7188 u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,Z7374,(R u1 Z43 1)⟩,⟨(R u84 Z924 84),(R Z5104 u32 32),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1736,Z5994,Z1736,Z1736⟩,⟨(R u113 Z2519 113),(R Z6785 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z281,(R Z4119 u63 63),(R Z7483 u80 80),Z281⟩,⟨Z1122,(R (R Z5267 u32 32) u63 63),Z1122,Z1122⟩,⟨Z1924,Z6212,Z1924,Z1924⟩,⟨Z2777,Z6893,Z2777,Z2777⟩⟩,⟨⟨Z472,(R Z4414 u62 62),Z7658,Z472⟩,⟨Z1323,(R Z5531 u63 63),Z1323,Z1323⟩,⟨(R u109 Z2128 109),Z6418,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2994 u124 124),(R Z7072 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z591 u44 44),Z4915,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1487 93),(R Z5711 u32 32),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2302 45),Z6624,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3392,Z7229,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,(R Z7411 u80 80),(R u1 Z90 1)⟩,⟨(R u84 Z1016 84),(R Z5139 u32 32),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1789,(R Z6042 u80 80),Z1789,Z1789⟩,⟨(R u113 Z2553 113),Z6810,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4163,Z7514,(R u8 Z308 8)⟩,⟨Z1147,(R (R Z5312 u62 62) u63 63),Z1147,Z1147⟩,⟨Z1962,Z6274,Z1962,Z1962⟩,⟨(R u103 Z2830 103),(R Z6938 u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z505,(R Z4515 u32 32),Z7707,Z505⟩,⟨Z1360,(R Z5575 u62 62),Z1360,Z1360⟩,⟨(R u108 Z2174 108),Z6470,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3048 u124 124),Z7093,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4974 u48 48),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R (R (R Z5746 u32 32) u48 48) u63 63),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2324 109),Z6723,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3452,Z7263,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R Z7431 u80 80),(R u65 Z129 65)⟩,⟨(R u84 Z1032 84),(R Z5173 u48 48),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1830,Z6090,Z1830,Z1830⟩,⟨(R u113 Z2602 113),Z6836,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4218,Z7552,(R u8 Z360 8)⟩,⟨Z1190,(R Z5458 u32 32),Z1190,Z1190⟩,⟨(R u103 Z2012 103),(R Z6316 u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u56 Z2852 56),Z6983,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z534,(R (R Z4552 u32 32) u63 63),Z7746,Z534⟩,⟨Z1409,Z5611,Z1409,Z1409⟩,⟨(R u108 Z2217 108),Z6516,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7135,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z724,(R (R Z5011 u32 32) u63 63),Z724,Z724⟩,⟨(R u93 Z1581 93),(R Z5806 u63 63),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2364 109),Z6744,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3496,(R Z7301 u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3569,Z7347,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5067,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5970 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),Z6768,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4078 u32 32),(R Z7458 u80 80),(R u65 Z232 65)⟩,⟨Z1101,(R Z5246 u63 63),Z1101,Z1101⟩,⟨(R u108 Z1858 108),(R Z6176 u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2714 113),Z6872,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4366 u63 63),Z7638,(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),(R (R Z5502 u48 48) u63 63),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2061 103),Z6372,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2946,Z7041,Z2946,Z2946⟩⟩,⟨⟨Z566,(R (R Z4702 u48 48) u62 62),Z7810,Z566⟩,⟨(R Z1462 u124 124),(R Z5670 u62 62),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u108 Z2281 108),Z6578,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3327,(R Z7192 u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,Z7386,(R u65 Z63 65)⟩,⟨Z936,(R Z5116 u32 32),Z936,Z936⟩,⟨Z1751,Z6006,Z1751,Z1751⟩,⟨(R u49 Z2524 49),(R Z6790 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z291,Z4134,Z7491,Z291⟩,⟨Z1131,(R Z5275 u62 62),Z1131,Z1131⟩,⟨Z1943,Z6224,Z1943,Z1943⟩,⟨(R Z2781 u120 120),Z6911,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z486,(R Z4450 u48 48),Z7688,Z486⟩,⟨Z1336,(R Z5536 u32 32),Z1336,Z1336⟩,⟨(R Z2157 u44 44),Z6430,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2998 u124 124),(R Z7077 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4926 u32 32),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1491 93),(R Z5718 u32 32),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2312 45),Z6664,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3401,Z7235,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R Z7415 u80 80),(R u1 Z101 1)⟩,⟨(R u84 Z1020 84),(R (R Z5146 u32 32) u62 62),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u103 Z1798 103),Z6052,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2557 113),Z6819,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4182 u62 62),Z7523,(R u103 Z342 103)⟩,⟨Z1158,(R Z5430 u63 63),Z1158,Z1158⟩,⟨Z1969,(R Z6294 u80 80),Z1969,Z1969⟩,⟨(R Z2835 u120 120),(R Z6943 u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z509,(R Z4520 u32 32),Z7721,Z509⟩,⟨Z1374,(R (R Z5586 u62 62) u63 63),Z1374,Z1374⟩,⟨(R u108 Z2178 108),Z6478,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7110,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z692,Z4981,Z692,Z692⟩,⟨(R u93 Z1530 93),(R Z5760 u63 63),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2329,Z6729,Z2329,Z2329⟩,⟨Z3458,Z7270,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3830,(R Z7436 u80 80),(R u8 Z146 8)⟩,⟨(R u84 Z1036 84),(R Z5182 u63 63),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1839 u44 44),(R Z6112 u80 80),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2612 113),Z6843,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z364 8),(R Z4246 u62 62),Z7572,(R u8 Z364 8)⟩,⟨Z1197,Z5464,Z1197,Z1197⟩,⟨(R u103 Z2019 103),(R Z6330 u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u56 Z2856 56),Z6988,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z543,(R Z4582 u62 62),Z7761,Z543⟩,⟨Z1413,(R Z5623 u62 62),Z1413,Z1413⟩,⟨(R u108 Z2222 108),Z6534,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3201,Z7143,Z3201,Z3201⟩⟩,⟨⟨Z747,(R Z5019 u62 62),Z747,Z747⟩,⟨(R u93 Z1591 93),(R Z5842 u63 63),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),(R Z6749 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3505,Z7308,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3531,Z7318,(R u1 Z18 1)⟩,⟨(R Z774 u80 80),(R Z5040 u62 62),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1604,(R (R Z5856 u48 48) u63 63),Z1604,Z1604⟩,⟨(R u109 Z2420 109),Z6754,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3866,(R Z7442 u80 80),(R u84 Z177 84)⟩,⟨(R u84 Z1041 84),Z5213,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1847,Z6131,Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z6851,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z369 8),Z4314,Z7589,(R u8 Z369 8)⟩,⟨(R u8 Z1204 8),Z5475,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u103 Z2025 103),(R Z6341 u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u56 Z2863 56),Z7010,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z551,(R Z4614 u62 62),Z7773,Z551⟩,⟨(R (R Z1434 u20 20) u32 32),(R (R Z5645 u48 48) u62 62),(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨Z2230,Z6546,Z2230,Z2230⟩,⟨(R Z3208 u128 128),Z7165,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3585,Z7360,Z35⟩,⟨(R Z906 u20 20),(R Z5091 u32 32),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5980,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),Z6775,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z249 8),Z4087,(R Z7466 u80 80),(R u8 Z249 8)⟩,⟨Z1113,(R Z5257 u63 63),Z1113,Z1113⟩,⟨Z1863,Z6192,Z1863,Z1863⟩,⟨(R u56 Z2737 56),Z6879,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4384,Z7647,(R u65 Z446 65)⟩,⟨Z1304,(R Z5520 u63 63),Z1304,Z1304⟩,⟨(R u45 Z2089 45),Z6402,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2978,Z7058,Z2978,Z2978⟩⟩,⟨⟨Z573,(R (R Z4708 u48 48) u63 63),Z7843,Z573⟩,⟨(R u29 Z1474 29),(R Z5696 u62 62),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u108 Z2292 108) u124 124),Z6592,(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,⟨Z3339,(R Z7199 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3653,(R Z7401 u80 80),(R u65 Z68 65)⟩,⟨(R Z959 u20 20),(R Z5126 u63 63),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1762,Z6016,Z1762,Z1762⟩,⟨(R u49 Z2530 49),Z6797,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4148 u32 32),Z7503,(R Z296 u72 72)⟩,⟨Z1139,(R Z5293 u48 48),Z1139,Z1139⟩,⟨Z1950,Z6247,Z1950,Z1950⟩,⟨(R Z2786 u120 120),Z6930,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z497,(R Z4471 u32 32),Z7695,Z497⟩,⟨Z1353,(R Z5550 u63 63),Z1353,Z1353⟩,⟨(R u108 Z2164 108),Z6452,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3038,Z7083,Z3038,Z3038⟩⟩,⟨⟨(R u108 Z611 108),(R Z4955 u32 32),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1496 93),(R (R Z5733 u32 32) u48 48),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),Z6682,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3432,Z7243,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R Z7423 u80 80),(R u65 Z116 65)⟩,⟨(R u84 Z1025 84),(R Z5155 u62 62),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1818,Z6064,Z1818,Z1818⟩,⟨(R u49 Z2579 49),Z6826,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z347 u72 72),Z4194,Z7534,(R Z347 u72 72)⟩,⟨Z1171,(R Z5438 u48 48),Z1171,Z1171⟩,⟨(R u103 Z2004 103),(R Z6305 u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6953,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z516,(R (R Z4535 u32 32) u48 48),Z7736,Z516⟩,⟨Z1392,(R Z5601 u32 32),Z1392,Z1392⟩,⟨Z2189,Z6494,Z2189,Z2189⟩,⟨(R u60 Z3061 60),Z7120,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z714,(R Z5001 u63 63),Z714,Z714⟩,⟨(R u93 Z1535 93),(R (R Z5781 u48 48) u62 62),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2357 109),Z6736,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3465,(R Z7293 u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3539,Z7335,(R u65 Z22 65)⟩,⟨(R u8 Z782 8),(R (R Z5049 u48 48) u62 62),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R Z1654 u128 128),Z5956,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2424 109),Z6759,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z189 u72 72),Z4050,(R Z7448 u80 80),(R Z189 u72 72)⟩,⟨(R u29 Z1057 29),Z5223,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1851,Z6148,Z1851,Z1851⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6857,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u8 Z373 8),(R Z4328 u32 32),Z7618,(R u8 Z373 8)⟩,⟨(R u84 Z1228 84),(R Z5489 u48 48),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2029 103),Z6354,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2921 113),Z7014,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z559,(R Z4654 u48 48),Z7785,Z559⟩,⟨(R u84 Z1444 84),(R Z5654 u32 32),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 Z2269 108),Z6552,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3261 u128 128),Z7182,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,Z7368,(R u1 Z39 1)⟩,⟨(R u84 Z921 84),(R Z5097 u48 48),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1729,Z5988,Z1729,Z1729⟩,⟨(R u113 Z2516 113),(R Z6782 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4114 u62 62),(R Z7477 u80 80),(R u8 Z262 8)⟩,⟨Z1118,(R Z5262 u32 32),Z1118,Z1118⟩,⟨(R u109 Z1906 109),Z6200,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z6889,Z2768,Z2768⟩⟩,⟨⟨Z460,(R Z4402 u48 48),Z7654,Z460⟩,⟨Z1318,Z5526,Z1318,Z1318⟩,⟨(R u109 Z2116 109),Z6412,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2991,(R Z7069 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z582,Z4904,Z582,Z582⟩,⟨(R u93 Z1484 93),(R (R Z5707 u62 62) u63 63),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),Z6610,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3357,Z7207,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z87,Z3674,(R Z7406 u80 80),Z87⟩,⟨(R u84 Z969 84),(R Z5136 u62 62),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1774,Z6030,Z1774,Z1774⟩,⟨(R u113 Z2550 113),Z6803,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z4155,Z7510,Z300⟩,⟨Z1144,(R Z5302 u63 63),Z1144,Z1144⟩,⟨Z1957,Z6260,Z1957,Z1957⟩,⟨(R u103 Z2827 103),(R Z6935 u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z502,(R Z4511 u63 63),Z7702,Z502⟩,⟨Z1357,(R Z5567 u48 48),Z1357,Z1357⟩,⟨Z2171,Z6460,Z2171,Z2171⟩,⟨Z3045,Z7087,Z3045,Z3045⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4965 u63 63),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1500,(R (R Z5741 u32 32) u62 62),Z1500,Z1500⟩,⟨(R u109 Z2321 109),(R Z6716 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3437,Z7257,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R Z7428 u80 80),(R u65 Z126 65)⟩,⟨(R u84 Z1029 84),(R Z5160 u48 48),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1824,Z6080,Z1824,Z1824⟩,⟨(R u49 Z2590 49),Z6831,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4212 u32 32),Z7542,(R u8 Z357 8)⟩,⟨Z1180,(R Z5454 u32 32),Z1180,Z1180⟩,⟨(R u103 Z2009 103),(R Z6310 u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6977,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z524,(R (R Z4548 u32 32) u62 62),Z7743,Z524⟩,⟨Z1406,(R (R Z5607 u32 32) u63 63),Z1406,Z1406⟩,⟨(R Z2212 u44 44),Z6504,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7131,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R Z720 u80 80),(R Z5006 u32 32),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5800 u62 62),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2361 109),Z6740,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3491,(R Z7297 u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,Z7343,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5060,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5964,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2496 49),(R Z6764 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4062,(R Z7455 u80 80),(R u65 Z221 65)⟩,⟨(R u93 Z1083 93),Z5237,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1855 108),Z6170,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2682 49),Z6861,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z378 8),(R Z4352 u48 48),Z7633,(R u8 Z378 8)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5497 u62 62),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u56 (R u8 Z2049 8) 56),Z6366,(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,⟨(R u113 Z2934 113),Z7029,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z563,(R Z4687 u62 62),Z7805,Z563⟩,⟨Z1451,(R (R Z5661 u32 32) u62 62),Z1451,Z1451⟩,⟨(R u108 Z2275 108),Z6564,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3319,(R Z7189 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,Z7375,(R u1 Z44 1)⟩,⟨Z926,(R Z5110 u48 48),Z926,Z926⟩,⟨Z1737,Z5996,Z1737,Z1737⟩,⟨(R u113 Z2521 113),(R Z6787 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z282,Z4122,(R Z7484 u80 80),Z282⟩,⟨Z1124,Z5268,Z1124,Z1124⟩,⟨Z1936,Z6214,Z1936,Z1936⟩,⟨Z2778,Z6896,Z2778,Z2778⟩⟩,⟨⟨Z475,(R Z4418 u63 63),Z7664,Z475⟩,⟨Z1327,(R Z5532 u32 32),Z1327,Z1327⟩,⟨Z2133,Z6420,Z2133,Z2133⟩,⟨(R Z2995 u124 124),(R Z7073 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z593,(R Z4916 u48 48),Z593,Z593⟩,⟨(R u93 Z1488 93),(R (R Z5712 u32 32) u48 48),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2303 45),Z6654,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3393,Z7230,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R Z7412 u80 80),(R u1 Z91 1)⟩,⟨(R u84 Z1017 84),(R Z5141 u32 32),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1791 u39 39),(R Z6044 u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2554 113),Z6813,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z326 u39 39),Z4166,Z7516,(R Z326 u39 39)⟩,⟨Z1148,(R Z5420 u32 32),Z1148,Z1148⟩,⟨Z1963,Z6280,Z1963,Z1963⟩,⟨Z2831,(R Z6940 u80 80),Z2831,Z2831⟩⟩,⟨⟨Z506,(R Z4516 u32 32),Z7709,Z506⟩,⟨Z1368,(R Z5576 u63 63),Z1368,Z1368⟩,⟨(R u108 Z2175 108),Z6472,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3049 u124 124),Z7095,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4977 u62 62),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),(R (R (R Z5752 u32 32) u62 62) u63 63),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2325 109),Z6725,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3454,Z7266,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R Z7432 u80 80),(R u65 Z130 65)⟩,⟨(R u84 Z1033 84),(R Z5176 u62 62),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1831,Z6096,Z1831,Z1831⟩,⟨(R u113 Z2603 113),Z6839,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z361 8),Z4220,Z7553,(R u8 Z361 8)⟩,⟨Z1193,(R (R Z5459 u32 32) u48 48),Z1193,Z1193⟩,⟨(R u103 Z2013 103),(R Z6318 u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u56 Z2853 56),Z6984,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z536,Z4555,Z7754,Z536⟩,⟨Z1410,(R Z5615 u62 62),Z1410,Z1410⟩,⟨(R u108 Z2218 108),Z6520,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7137,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z729,Z5012,Z729,Z729⟩,⟨(R u93 Z1582 93),(R (R Z5809 u48 48) u62 62),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2365 109),Z6745,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3498,(R Z7302 u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3570,Z7353,(R u65 Z30 65)⟩,⟨Z883,(R Z5068 u48 48),Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5972 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z6769,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4079 u32 32),(R Z7459 u80 80),(R u65 Z233 65)⟩,⟨Z1102,(R Z5247 u32 32),Z1102,Z1102⟩,⟨(R u108 Z1859 108),Z6178,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2719 113),Z6874,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z429,(R Z4368 u63 63),Z7640,Z429⟩,⟨(R u93 Z1286 93),(R (R Z5508 u62 62) u63 63),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2067,Z6378,Z2067,Z2067⟩,⟨(R u60 Z2950 60),Z7044,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z567,(R (R Z4703 u48 48) u62 62),Z7815,Z567⟩,⟨(R u29 Z1468 29),(R Z5671 u63 63),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2286 108),Z6580,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3328,(R Z7193 u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,Z7390,(R u65 Z64 65)⟩,⟨Z953,Z5117,Z953,Z953⟩,⟨Z1756,Z6008,Z1756,Z1756⟩,⟨(R u49 Z2525 49),(R Z6791 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z292,Z4136,Z7493,Z292⟩,⟨Z1133,(R Z5276 u63 63),Z1133,Z1133⟩,⟨Z1945,Z6228,Z1945,Z1945⟩,⟨(R Z2782 u120 120),Z6912,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z488,(R Z4462 u62 62),Z7689,Z488⟩,⟨Z1343,(R (R Z5537 u32 32) u48 48),Z1343,Z1343⟩,⟨(R Z2158 u44 44),Z6434,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2999,(R Z7078 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u108 Z601 108),Z4927,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1492 93),(R Z5719 u32 32),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),Z6668,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3413,Z7238,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3718,(R Z7418 u80 80),(R u1 Z102 1)⟩,⟨(R u84 Z1021 84),(R (R Z5147 u32 32) u63 63),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u103 Z1808 103),Z6054,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2558 113),Z6820,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z343,(R Z4183 u62 62),Z7525,Z343⟩,⟨Z1165,(R Z5432 u32 32),Z1165,Z1165⟩,⟨Z1971,(R Z6296 u80 80),Z1971,Z1971⟩,⟨(R u56 Z2841 56),(R Z6944 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z510,(R Z4527 u32 32),Z7724,Z510⟩,⟨Z1380,(R Z5587 u32 32),Z1380,Z1380⟩,⟨Z2179,Z6482,Z2179,Z2179⟩,⟨(R u60 Z3054 60),Z7112,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z693,(R Z4989 u62 62),Z693,Z693⟩,⟨(R u93 Z1531 93),(R Z5772 u62 62),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),Z6731,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3460,Z7278,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z150,Z3841,(R Z7438 u80 80),Z150⟩,⟨(R u84 Z1037 84),(R (R Z5185 u48 48) u62 62),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1840 u44 44),Z6118,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2613 113),Z6845,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4247 u62 62),Z7575,(R u8 Z365 8)⟩,⟨Z1198,Z5466,Z1198,Z1198⟩,⟨(R u103 Z2021 103),(R Z6332 u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6995,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z544,(R Z4583 u62 62),Z7763,Z544⟩,⟨Z1416,(R Z5636 u62 62),Z1416,Z1416⟩,⟨(R u108 Z2223 108),Z6535,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3202,Z7146,Z3202,Z3202⟩⟩,⟨⟨Z748,(R Z5020 u63 63),Z748,Z748⟩,⟨(R u93 Z1592 93),(R (R Z5845 u48 48) u62 62),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6750,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3506,Z7309,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3533,Z7323,(R u65 Z19 65)⟩,⟨Z776,(R Z5041 u63 63),Z776,Z776⟩,⟨Z1637,(R (R Z5862 u62 62) u63 63),Z1637,Z1637⟩,⟨(R u109 Z2421 109),Z6755,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3868,(R Z7444 u80 80),(R u84 Z181 84)⟩,⟨Z1042,(R Z5217 u48 48),Z1042,Z1042⟩,⟨Z1848,Z6134,Z1848,Z1848⟩,⟨Z2626,Z6852,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z370 8),Z4316,Z7597,(R u8 Z370 8)⟩,⟨(R u56 Z1205 56),(R Z5476 u48 48),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u103 Z2026 103),(R Z6342 u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2893,Z7011,Z2893,Z2893⟩⟩,⟨⟨Z555,(R Z4615 u62 62),Z7774,Z555⟩,⟨Z1440,(R (R Z5646 u48 48) u63 63),Z1440,Z1440⟩,⟨Z2231,Z6547,Z2231,Z2231⟩,⟨Z3209,(R Z7173 u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,Z7362,(R u1 Z36 1)⟩,⟨(R Z907 u20 20),Z5092,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1712,Z5982,Z1712,Z1712⟩,⟨(R u113 Z2513 113),Z6777,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z250 8),Z4088,(R Z7474 u80 80),(R u8 Z250 8)⟩,⟨Z1114,(R Z5258 u32 32),Z1114,Z1114⟩,⟨(R u108 Z1864 108),Z6194,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2744,Z6881,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z447 65),Z4386,Z7649,(R u65 Z447 65)⟩,⟨Z1307,(R Z5521 u32 32),Z1307,Z1307⟩,⟨(R u45 Z2090 45),Z6404,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2979,Z7059,Z2979,Z2979⟩⟩,⟨⟨Z576,(R (R Z4730 u62 62) u63 63),Z7844,Z576⟩,⟨(R u29 Z1476 29),(R Z5697 u63 63),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R u108 Z2293 108) u124 124),Z6596,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨Z3341,(R Z7200 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R Z7402 u80 80),(R u65 Z69 65)⟩,⟨(R Z960 u20 20),(R Z5127 u32 32),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1763,Z6020,Z1763,Z1763⟩,⟨(R u49 Z2531 49),Z6798,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z297 u72 72),Z4150,Z7504,(R Z297 u72 72)⟩,⟨Z1140,(R Z5296 u62 62),Z1140,Z1140⟩,⟨Z1951,Z6248,Z1951,Z1951⟩,⟨Z2787,(R Z6932 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z498,(R Z4472 u32 32),Z7697,Z498⟩,⟨Z1354,(R Z5554 u48 48),Z1354,Z1354⟩,⟨(R u108 Z2165 108),Z6454,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3042,Z7084,Z3042,Z3042⟩⟩,⟨⟨(R Z612 u80 80),Z4956,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5736 u32 32) u62 62),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),Z6696,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3433,Z7245,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R Z7424 u80 80),(R u65 Z117 65)⟩,⟨(R u84 Z1026 84),(R Z5156 u63 63),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1819,Z6066,Z1819,Z1819⟩,⟨(R u49 Z2587 49),Z6827,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z354 8),Z4202,Z7536,(R u8 Z354 8)⟩,⟨Z1172,(R Z5441 u62 62),Z1172,Z1172⟩,⟨(R u103 Z2006 103),(R Z6306 u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u56 Z2846 56),Z6971,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z518,(R (R Z4536 u32 32) u48 48),Z7738,Z518⟩,⟨Z1393,(R Z5602 u32 32),Z1393,Z1393⟩,⟨Z2209,Z6496,Z2209,Z2209⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7123,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z715,(R Z5002 u32 32),Z715,Z715⟩,⟨(R u93 Z1536 93),(R (R Z5782 u48 48) u63 63),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2358 109),Z6737,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3467,(R Z7294 u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,Z7337,(R u65 Z23 65)⟩,⟨(R u8 Z788 8),(R (R Z5050 u48 48) u63 63),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5958,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u108 Z2466 108),Z6760,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z194,Z4051,(R Z7450 u80 80),Z194⟩,⟨(R u93 Z1070 93),(R Z5233 u62 62),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1852 108),Z6150,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u84 Z2664 84),Z6858,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u8 Z374 8),Z4334,Z7621,(R u8 Z374 8)⟩,⟨Z1229,(R Z5492 u62 62),Z1229,Z1229⟩,⟨Z2030,Z6356,Z2030,Z2030⟩,⟨(R u113 Z2927 113),Z7022,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z560,(R Z4666 u62 62),Z7788,Z560⟩,⟨Z1445,(R Z5656 u32 32),Z1445,Z1445⟩,⟨(R u108 Z2270 108),Z6554,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3263,Z7183,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,Z7371,(R u1 Z41 1)⟩,⟨(R u84 Z922 84),(R Z5100 u62 62),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1730,Z5990,Z1730,Z1730⟩,⟨(R u113 Z2517 113),(R Z6783 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4115 u62 62),(R Z7480 u80 80),(R u8 Z263 8)⟩,⟨Z1119,(R (R Z5263 u32 32) u48 48),Z1119,Z1119⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6202,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2769,Z6890,Z2769,Z2769⟩⟩,⟨⟨Z462,(R Z4403 u48 48),Z7655,Z462⟩,⟨Z1321,(R Z5527 u48 48),Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z6414,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,(R Z7070 u80 80),Z2992,Z2992⟩⟩,⟨⟨(R Z588 u44 44),(R Z4910 u32 32),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1485 93),(R Z5708 u32 32),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),Z6612,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,Z7227,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3675,(R Z7408 u80 80),Z88⟩,⟨(R u84 Z971 84),(R Z5137 u63 63),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1787 u39 39),Z6034,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2551 113),Z6807,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z303 8),Z4156,Z7512,(R u8 Z303 8)⟩,⟨Z1145,(R (R Z5305 u48 48) u62 62),Z1145,Z1145⟩,⟨Z1960,Z6262,Z1960,Z1960⟩,⟨Z2828,(R Z6936 u80 80),Z2828,Z2828⟩⟩,⟨⟨Z503,(R Z4512 u63 63),Z7703,Z503⟩,⟨Z1358,(R Z5570 u62 62),Z1358,Z1358⟩,⟨Z2172,Z6462,Z2172,Z2172⟩,⟨(R Z3046 u124 124),Z7089,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4968 u32 32),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5742 u32 32) u63 63),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z6719,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3439,Z7259,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R Z7429 u80 80),(R u65 Z127 65)⟩,⟨(R u84 Z1030 84),(R Z5163 u62 62),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1825,Z6082,Z1825,Z1825⟩,⟨(R u49 Z2591 49),Z6833,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z358 8),Z4214,Z7543,(R u8 Z358 8)⟩,⟨Z1181,(R Z5455 u32 32),Z1181,Z1181⟩,⟨(R u103 Z2010 103),(R Z6312 u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u56 Z2850 56),Z6980,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z531,(R (R Z4550 u32 32) u63 63),Z7744,Z531⟩,⟨Z1407,Z5608,Z1407,Z1407⟩,⟨(R Z2213 u44 44),Z6512,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7132,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5007 u32 32) u48 48),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5801 u63 63),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),Z6742,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3493,(R Z7298 u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,Z7344,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5062 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5966,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),Z6766,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4071,(R Z7456 u80 80),(R u65 Z226 65)⟩,⟨Z1091,(R Z5242 u48 48),Z1091,Z1091⟩,⟨Z1856,Z6172,Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z6869,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z379 8),(R Z4362 u62 62),Z7635,(R u8 Z379 8)⟩,⟨Z1254,(R Z5498 u63 63),Z1254,Z1254⟩,⟨(R u103 Z2057 103),Z6368,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u113 Z2939 113),Z7032,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z564,(R Z4691 u63 63),Z7806,Z564⟩,⟨(R u84 Z1453 84),(R (R Z5662 u32 32) u63 63),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u108 Z2277 108),Z6570,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3320,(R Z7190 u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,Z7383,(R u1 Z45 1)⟩,⟨Z927,(R Z5113 u62 62),Z927,Z927⟩,⟨Z1749,Z5998,Z1749,Z1749⟩,⟨Z2522,(R Z6788 u80 80),Z2522,Z2522⟩⟩,⟨⟨Z283,Z4130,(R Z7486 u80 80),Z283⟩,⟨Z1125,Z5270,Z1125,Z1125⟩,⟨Z1937,Z6218,Z1937,Z1937⟩,⟨Z2779,(R Z6902 u80 80),Z2779,Z2779⟩⟩,⟨⟨Z478,(R Z4426 u32 32),Z7676,Z478⟩,⟨Z1328,(R Z5533 u32 32),Z1328,Z1328⟩,⟨Z2136,Z6426,Z2136,Z2136⟩,⟨(R Z2996 u124 124),(R Z7074 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z594,(R Z4919 u62 62),Z594,Z594⟩,⟨(R u93 Z1489 93),(R (R Z5715 u32 32) u62 62),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2304 45),Z6656,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3394,Z7232,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3712,(R Z7413 u80 80),(R u1 Z92 1)⟩,⟨(R u84 Z1018 84),(R Z5142 u32 32),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u103 Z1796 103),Z6046,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2555 113),Z6815,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z340,(R Z4170 u48 48),Z7517,Z340⟩,⟨Z1154,(R Z5426 u48 48),Z1154,Z1154⟩,⟨Z1966,Z6284,Z1966,Z1966⟩,⟨(R u103 Z2832 103),(R Z6941 u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z507,(R Z4518 u32 32),Z7710,Z507⟩,⟨Z1369,(R (R Z5579 u48 48) u62 62),Z1369,Z1369⟩,⟨(R u108 Z2176 108),Z6474,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3050 u124 124),Z7107,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z671,(R Z4978 u63 63),Z671,Z671⟩,⟨(R u93 Z1528 93),Z5754,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),Z6726,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3455,Z7267,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z139,Z3827,(R Z7434 u80 80),Z139⟩,⟨(R u84 Z1034 84),(R Z5177 u63 63),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1834,(R Z6110 u80 80),Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z6840,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z362 8),(R Z4234 u48 48),Z7555,(R u8 Z362 8)⟩,⟨Z1195,(R (R Z5462 u32 32) u62 62),Z1195,Z1195⟩,⟨(R u103 Z2015 103),(R Z6326 u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6986,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z539,Z4556,Z7757,Z539⟩,⟨Z1411,(R Z5616 u63 63),Z1411,Z1411⟩,⟨(R u108 Z2219 108),Z6524,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7139,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z745,Z5014,Z745,Z745⟩,⟨(R u93 Z1583 93),(R (R Z5810 u48 48) u63 63),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2382,Z6746,Z2382,Z2382⟩,⟨Z3500,(R Z7304 u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,Z7354,(R u65 Z31 65)⟩,⟨Z900,(R Z5071 u62 62),Z900,Z900⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5974,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),Z6770,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4080 u32 32),(R Z7462 u80 80),(R u65 Z239 65)⟩,⟨Z1107,Z5248,Z1107,Z1107⟩,⟨Z1860,Z6184,Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z6875,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4370,Z7643,(R u65 Z434 65)⟩,⟨(R u93 Z1287 93),(R Z5510 u32 32),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2082 u72 72) u120 120),Z6380,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u60 Z2961 60),(R Z7053 u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z568,(R (R Z4704 u48 48) u62 62),Z7833,Z568⟩,⟨(R u29 Z1469 29),(R Z5679 u63 63),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u108 Z2289 108) u124 124),Z6582,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3333,(R Z7194 u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,(R Z7398 u80 80),(R u65 Z65 65)⟩,⟨Z954,Z5118,Z954,Z954⟩,⟨Z1759,Z6010,Z1759,Z1759⟩,⟨(R u49 Z2526 49),Z6793,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z293,Z4138,Z7495,Z293⟩,⟨Z1134,(R Z5280 u48 48),Z1134,Z1134⟩,⟨Z1946,(R Z6234 u80 80),Z1946,Z1946⟩,⟨(R Z2783 u120 120),Z6914,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z491,(R Z4463 u62 62),Z7691,Z491⟩,⟨Z1345,(R (R Z5540 u32 32) u62 62),Z1345,Z1345⟩,⟨(R Z2159 u44 44),Z6440,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z3008 60),(R Z7079 u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z605,(R Z4932 u48 48),Z605,Z605⟩,⟨(R u93 Z1493 93),(R (R Z5720 u32 32) u48 48),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z6674,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,Z7239,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,(R Z7419 u80 80),(R u1 Z103 1)⟩,⟨(R u84 Z1022 84),Z5148,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u103 Z1809 103),Z6058,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2575,Z6821,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z344 103),(R Z4184 u62 62),Z7526,(R u103 Z344 103)⟩,⟨Z1167,Z5433,Z1167,Z1167⟩,⟨Z1972,(R Z6298 u80 80),Z1972,Z1972⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6947,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z511,(R Z4531 u32 32),Z7725,Z511⟩,⟨Z1383,(R Z5596 u62 62),Z1383,Z1383⟩,⟨Z2180,Z6484,Z2180,Z2180⟩,⟨(R u60 Z3056 60),Z7116,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z694,(R Z4991 u32 32),Z694,Z694⟩,⟨(R u93 Z1532 93),(R Z5773 u63 63),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),Z6732,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3462,Z7280,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3847,(R Z7439 u80 80),(R u8 Z159 8)⟩,⟨(R u84 Z1038 84),(R (R Z5186 u48 48) u63 63),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1844 u44 44),Z6122,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2614 113),Z6846,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4248 u62 62),Z7576,(R u8 Z366 8)⟩,⟨Z1199,(R Z5471 u62 62),Z1199,Z1199⟩,⟨(R u103 Z2022 103),(R Z6334 u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6999,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z545,(R Z4584 u62 62),Z7770,Z545⟩,⟨(R u60 Z1417 60),(R Z5637 u63 63),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2224 108),Z6536,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3205 u128 128),Z7158,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z750,(R Z5024 u48 48),Z750,Z750⟩,⟨(R u93 Z1593 93),(R (R Z5846 u48 48) u63 63),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2411 109),Z6751,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3527,Z7310,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3536,Z7333,(R u65 Z20 65)⟩,⟨Z778,(R Z5045 u62 62),Z778,Z778⟩,⟨Z1643,(R (R (R Z5868 u48 48) u62 62) u63 63),Z1643,Z1643⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6756,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3875,(R Z7445 u80 80),(R u84 Z183 84)⟩,⟨(R u29 Z1044 29),(R Z5220 u62 62),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1849 108),Z6138,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2628,Z6853,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z371 8),Z4318,Z7606,(R u8 Z371 8)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5479 u62 62),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u103 Z2027 103),(R Z6343 u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u49 Z2895 49),Z7012,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z556,(R Z4616 u62 62),Z7782,Z556⟩,⟨(R u84 Z1441 84),(R (R Z5652 u62 62) u63 63),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2235,Z6548,Z2235,Z2235⟩,⟨(R Z3258 u128 128),Z7177,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,Z7364,(R u1 Z37 1)⟩,⟨Z908,Z5093,Z908,Z908⟩,⟨Z1723,Z5984,Z1723,Z1723⟩,⟨(R u113 Z2514 113),(R Z6779 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z259 8),Z4095,(R Z7475 u80 80),(R u8 Z259 8)⟩,⟨Z1116,(R Z5259 u32 32),Z1116,Z1116⟩,⟨Z1867,Z6196,Z1867,Z1867⟩,⟨(R u56 Z2750 56),(R Z6886 u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z455,Z4388,Z7650,Z455⟩,⟨Z1309,Z5522,Z1309,Z1309⟩,⟨(R u109 Z2110 109),Z6408,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2989,Z7066,Z2989,Z2989⟩⟩,⟨⟨Z577,(R (R Z4731 u62 62) u63 63),Z7846,Z577⟩,⟨(R u29 Z1477 29),(R (R Z5700 u48 48) u62 62),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u108 Z2294 108) u124 124),Z6606,(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,⟨Z3351,Z7203,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R Z7403 u80 80),(R u65 Z70 65)⟩,⟨(R u84 Z967 84),Z5132,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1765,Z6022,Z1765,Z1765⟩,⟨(R u49 Z2532 49),Z6801,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z298,Z4152,Z7506,Z298⟩,⟨Z1142,(R Z5297 u63 63),Z1142,Z1142⟩,⟨Z1953,Z6252,Z1953,Z1953⟩,⟨(R u56 Z2791 56),(R Z6933 u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z499,Z4474,Z7699,Z499⟩,⟨Z1355,(R Z5557 u62 62),Z1355,Z1355⟩,⟨(R u108 Z2166 108),Z6456,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3043,Z7085,Z3043,Z3043⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4957,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),(R (R Z5737 u32 32) u63 63),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),Z6704,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3434,Z7249,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R Z7425 u80 80),(R u65 Z118 65)⟩,⟨(R u84 Z1027 84),Z5158,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1821,Z6070,Z1821,Z1821⟩,⟨(R u49 Z2588 49),Z6829,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z355 8),(R Z4210 u32 32),Z7540,(R u8 Z355 8)⟩,⟨Z1173,(R Z5442 u63 63),Z1173,Z1173⟩,⟨(R u103 Z2007 103),(R Z6307 u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u56 Z2847 56),Z6974,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z519,(R (R Z4546 u32 32) u62 62),Z7739,Z519⟩,⟨Z1395,(R (R Z5603 u32 32) u48 48),Z1395,Z1395⟩,⟨(R Z2210 u44 44),Z6500,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7128,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R Z718 u80 80),(R Z5003 u32 32),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1553,(R (R Z5788 u62 62) u63 63),Z1553,Z1553⟩,⟨(R u109 Z2359 109),Z6738,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3488,(R Z7295 u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,Z7339,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5056 u62 62) u63 63),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5960,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u108 Z2472 108),Z6761,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u1 Z195 1),Z4052,(R Z7451 u80 80),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),(R Z5234 u63 63),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1853 108),Z6154,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u84 Z2670 84),Z6859,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u8 Z375 8),Z4336,Z7624,(R u8 Z375 8)⟩,⟨(R u84 Z1232 84),(R Z5493 u63 63),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u8 Z2043 8),Z6358,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2928 113),Z7025,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z561,(R Z4667 u62 62),Z7789,Z561⟩,⟨(R u84 Z1447 84),(R Z5657 u32 32),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u108 Z2272 108),Z6558,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3317,Z7186,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,Z7372,(R u1 Z42 1)⟩,⟨(R u84 Z923 84),(R Z5101 u63 63),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1735,Z5992,Z1735,Z1735⟩,⟨(R u113 Z2518 113),(R Z6784 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z267,(R Z4118 u63 63),(R Z7481 u80 80),Z267⟩,⟨Z1121,(R (R Z5266 u32 32) u62 62),Z1121,Z1121⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6210,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2770,Z6892,Z2770,Z2770⟩⟩,⟨⟨Z471,(R Z4404 u48 48),Z7657,Z471⟩,⟨Z1322,(R Z5530 u62 62),Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z6416,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2993 u124 124),(R Z7071 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z590 u44 44),Z4911,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u93 Z1486 93),(R Z5710 u32 32),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2300 45),Z6614,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3382,Z7228,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,(R Z7409 u80 80),(R u1 Z89 1)⟩,⟨Z988,(R Z5138 u32 32),Z988,Z988⟩,⟨(R Z1788 u39 39),Z6036,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2552 113),Z6809,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z306 8),Z4162,Z7513,(R u8 Z306 8)⟩,⟨Z1146,(R (R Z5306 u48 48) u63 63),Z1146,Z1146⟩,⟨Z1961,Z6272,Z1961,Z1961⟩,⟨(R u103 Z2829 103),(R Z6937 u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z504,(R Z4514 u32 32),Z7706,Z504⟩,⟨Z1359,(R Z5571 u63 63),Z1359,Z1359⟩,⟨(R u108 Z2173 108),Z6464,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3047 u124 124),Z7092,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4969,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),(R (R (R Z5745 u32 32) u48 48) u62 62),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2323 109),Z6720,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3451,Z7260,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3787,(R Z7430 u80 80),(R u65 Z128 65)⟩,⟨(R u84 Z1031 84),(R Z5164 u63 63),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1828,Z6086,Z1828,Z1828⟩,⟨Z2600,Z6834,Z2600,Z2600⟩⟩,⟨⟨(R u8 Z359 8),Z4216,Z7544,(R u8 Z359 8)⟩,⟨Z1184,(R Z5457 u32 32),Z1184,Z1184⟩,⟨(R u103 Z2011 103),(R Z6314 u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6982,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z533,(R (R Z4551 u32 32) u63 63),Z7745,Z533⟩,⟨Z1408,Z5610,Z1408,Z1408⟩,⟨(R Z2214 u44 44),Z6514,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7134,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z722,(R (R Z5010 u32 32) u62 62),Z722,Z722⟩,⟨(R u93 Z1580 93),(R Z5805 u62 62),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2363 109),Z6743,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3495,(R Z7299 u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3568,Z7345,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5064,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5968,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),Z6767,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4075,(R Z7457 u80 80),(R u65 Z227 65)⟩,⟨Z1095,(R Z5245 u62 62),Z1095,Z1095⟩,⟨Z1857,(R Z6174 u80 80),Z1857,Z1857⟩,⟨(R u113 Z2713 113),Z6871,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,(R Z4364 u62 62),Z7637,Z406⟩,⟨(R u29 Z1255 29),(R (R Z5501 u48 48) u62 62),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2058 103),Z6370,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2942,(R Z7038 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z565,(R (R Z4701 u48 48) u62 62),Z7809,Z565⟩,⟨(R u84 Z1456 84),(R Z5667 u48 48),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u108 Z2279 108),Z6572,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3325,(R Z7191 u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,Z7384,(R u65 Z62 65)⟩,⟨Z934,(R Z5114 u63 63),Z934,Z934⟩,⟨Z1750,Z6000,Z1750,Z1750⟩,⟨(R u49 Z2523 49),(R Z6789 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z290,Z4132,Z7489,Z290⟩,⟨Z1128,(R Z5272 u48 48),Z1128,Z1128⟩,⟨Z1940,Z6222,Z1940,Z1940⟩,⟨Z2780,Z6907,Z2780,Z2780⟩⟩,⟨⟨Z483,Z4446,Z7680,Z483⟩,⟨Z1330,(R Z5535 u32 32),Z1330,Z1330⟩,⟨Z2156,Z6428,Z2156,Z2156⟩,⟨Z2997,(R Z7076 u80 80),Z2997,Z2997⟩⟩,⟨⟨(R u108 Z595 108),(R Z4920 u63 63),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1490 93),(R (R Z5716 u32 32) u63 63),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),Z6660,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3395,Z7233,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R Z7414 u80 80),(R u1 Z100 1)⟩,⟨(R u84 Z1019 84),(R (R Z5143 u32 32) u48 48),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u103 Z1797 103),Z6050,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2556 113),Z6818,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4172 u48 48),Z7522,(R u103 Z341 103)⟩,⟨Z1155,(R Z5429 u62 62),Z1155,Z1155⟩,⟨Z1968,Z6288,Z1968,Z1968⟩,⟨(R u103 Z2833 103),(R Z6942 u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z508,(R Z4519 u32 32),Z7718,Z508⟩,⟨Z1370,(R (R Z5580 u48 48) u63 63),Z1370,Z1370⟩,⟨(R u108 Z2177 108),Z6476,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3051,Z7108,Z3051,Z3051⟩⟩,⟨⟨Z682,(R Z4980 u32 32),Z682,Z682⟩,⟨(R u93 Z1529 93),(R Z5759 u62 62),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2328 109),Z6727,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3456,Z7269,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3829,(R Z7435 u80 80),Z141⟩,⟨(R u84 Z1035 84),(R Z5181 u62 62),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1837,(R Z6111 u80 80),Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z6842,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4236 u48 48),Z7559,(R u8 Z363 8)⟩,⟨Z1196,(R (R Z5463 u32 32) u63 63),Z1196,Z1196⟩,⟨(R u103 Z2016 103),(R Z6328 u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6987,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z541,Z4563,Z7760,Z541⟩,⟨Z1412,(R Z5620 u48 48),Z1412,Z1412⟩,⟨(R u108 Z2220 108),Z6528,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7142,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z746,(R Z5016 u48 48),Z746,Z746⟩,⟨(R u93 Z1590 93),(R (R Z5816 u62 62) u63 63),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2395 45),Z6748,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3503,(R Z7305 u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3575,Z7356,(R u65 Z32 65)⟩,⟨Z901,(R Z5072 u63 63),Z901,Z901⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5976,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),Z6773,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z244,Z4082,(R Z7463 u80 80),Z244⟩,⟨Z1108,(R Z5253 u48 48),Z1108,Z1108⟩,⟨(R u108 Z1861 108),Z6186,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2731,Z6876,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),(R Z4378 u32 32),Z7644,(R u65 Z440 65)⟩,⟨(R u93 Z1292 93),(R Z5516 u48 48),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z6382,Z2083,Z2083⟩,⟨(R u60 Z2962 60),Z7054,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z570,(R (R Z4705 u48 48) u63 63),Z7834,Z570⟩,⟨(R u29 Z1470 29),(R Z5691 u62 62),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2290 108),Z6586,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3335,(R Z7196 u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R Z7399 u80 80),(R u65 Z66 65)⟩,⟨(R Z957 u20 20),(R Z5122 u48 48),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1760,Z6012,Z1760,Z1760⟩,⟨(R u49 Z2528 49),Z6794,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4146 u32 32),Z7501,(R Z294 u72 72)⟩,⟨Z1135,(R Z5283 u62 62),Z1135,Z1135⟩,⟨Z1947,Z6244,Z1947,Z1947⟩,⟨(R Z2784 u120 120),(R Z6917 u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z492,(R Z4466 u63 63),Z7692,Z492⟩,⟨Z1348,(R (R Z5541 u32 32) u63 63),Z1348,Z1348⟩,⟨(R Z2160 u44 44),Z6444,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z3009 60),(R Z7080 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4935 u62 62),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1494 93),(R (R Z5723 u32 32) u62 62),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),Z6678,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3422,Z7240,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,(R Z7420 u80 80),(R u1 Z104 1)⟩,⟨(R u84 Z1023 84),Z5150,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u103 Z1810 103),Z6060,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2576 49),Z6823,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4186 u63 63),Z7531,(R u103 Z345 103)⟩,⟨Z1169,Z5434,Z1169,Z1169⟩,⟨Z1974,(R Z6302 u80 80),Z1974,Z1974⟩,⟨(R u56 Z2843 56),Z6948,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z512,(R (R Z4533 u32 32) u48 48),Z7733,Z512⟩,⟨Z1389,(R Z5597 u63 63),Z1389,Z1389⟩,⟨Z2182,Z6486,Z2182,Z2182⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7118,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z695,Z4992,Z695,Z695⟩,⟨(R u93 Z1533 93),(R Z5777 u62 62),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),(R Z6733 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3463,Z7281,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3854,(R Z7440 u80 80),(R Z165 u20 20)⟩,⟨(R u84 Z1039 84),(R (R Z5192 u62 62) u63 63),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1845,Z6128,Z1845,Z1845⟩,⟨(R u113 Z2615 113),Z6848,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z367 8),(R Z4250 u63 63),Z7580,(R u8 Z367 8)⟩,⟨Z1200,(R Z5472 u63 63),Z1200,Z1200⟩,⟨(R u103 Z2023 103),(R Z6338 u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u56 Z2859 56),Z7001,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z548,(R Z4588 u63 63),Z7771,Z548⟩,⟨(R u60 Z1423 60),(R Z5641 u62 62),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u108 Z2225 108),Z6538,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3206 u128 128),Z7161,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z772 u80 80),(R Z5027 u62 62),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1594 93),(R (R Z5852 u62 62) u63 63),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2412 109),Z6752,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3528,Z7312,Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34561 ok34561)
