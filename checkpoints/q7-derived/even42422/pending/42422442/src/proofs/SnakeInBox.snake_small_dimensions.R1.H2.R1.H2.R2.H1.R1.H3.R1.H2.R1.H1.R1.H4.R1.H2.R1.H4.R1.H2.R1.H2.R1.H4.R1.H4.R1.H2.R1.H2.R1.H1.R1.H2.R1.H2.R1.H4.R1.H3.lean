import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s36841 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2015470) (lf 9076626837863919976486) (lf 57349)) (node (lf 101716705222823) (lf 878301993364799516) (lf 101716705222823) (lf 101716705222823)) (node (lf 581699) (lf 1008901980485435416) (lf 581699) (lf 581699)) (node (lf 680011) (lf 9002641686692668473352) (lf 680011) (lf 680011))) (node (node (lf 1155085) (lf 3244337) (lf 7674728341350577111096) (lf 1155085)) (node (lf 1433647) (lf 954862082686738484) (lf 1433647) (lf 1433647)) (node (lf 119311039013063) (lf 9297933718055750565916) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990819) (lf 1153035862943596552) (lf 1990819) (lf 1990819))) (node (node (lf 46731190542357) (lf 3178841) (lf 9002983999846767853648) (lf 46731190542357)) (node (lf 29140480991253) (lf 1135023662652096579) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644900102929465414) (lf 8264925065921484406828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 8707800028486463782924) (lf 15906726059) (lf 15906726059))) (node (node (lf 319523) (lf 878307490117713936) (lf 319523) (lf 319523)) (node (lf 35737953443865) (lf 7379517363785671557136) (lf 35737953443865) (lf 35737953443865)) (node (lf 134705007206597) (lf 1008906378532208694) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566579) (lf 1153012775078117412) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 1153051258119880742) (lf 2483101701)) (node (lf 8560118009301034123428) (lf 963856087936163868) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125908377215173) (lf 1008906378532012056) (lf 125908377215173) (lf 125908377215173)) (node (lf 6241755165) (lf 7969732104954111623176) (lf 6241755165) (lf 6241755165))) (node (node (lf 95118293082253) (lf 3391803) (lf 8560262128882793775160) (lf 95118293082253)) (node (lf 16040452267) (lf 918839882200670272) (lf 16040452267) (lf 16040452267)) (node (lf 8560262142083443769540) (lf 7527136358968959959068) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 8707529812508821061644) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230220957683957892) (lf 3162467) (lf 9076861061328427384936) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 918813493921251344) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396644407632502292552) (lf 8265042159511796252716) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 15906480301) (lf 6493992585651732906004) (lf 15906480301) (lf 15906480301))) (node (node (lf 99517145063557) (lf 89620666875928) (lf 99517145063557) (lf 99517145063557)) (node (lf 499739) (lf 8265060158517142978576) (lf 499739) (lf 499739)) (node (lf 12618104422856315822150) (lf 1135012667535769664) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9298262528114529304756) (lf 8707691955289546227748) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13221798021) (lf 3424537) (lf 8560172052492199690288) (lf 13221798021)) (node (lf 24741897609229) (lf 918841537642201128) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023060679) (lf 963882476215304216) (lf 127008023060679) (lf 127008023060679)) (node (lf 1843297) (lf 7305703361494888349704) (lf 1843297) (lf 1843297))) (node (node (lf 1433739) (lf 3162439) (lf 8707800059272789360708) (lf 1433739)) (node (lf 11215908654132681310224) (lf 918844280247222339) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51132727140421) (lf 9298077833243826683932) (lf 51132727140421) (lf 51132727140421)) (node (lf 7986798663) (lf 7674593209172499939340) (lf 7986798663) (lf 7986798663))) (node (node (lf 10330573028832560971784) (lf 3375481) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11437260579666835947558) (lf 7895909104260166680592) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 5839167571) (lf 8265060175009817395246) (lf 5839167571) (lf 5839167571)) (node (lf 16040960209) (lf 1153018271562596372) (lf 16040960209) (lf 16040960209))) (node (node (lf 127005875364007) (lf 107215269134360) (lf 127005875364007) (lf 127005875364007)) (node (lf 4094074909) (lf 85767141687320) (lf 4094074909) (lf 4094074909)) (node (lf 48934106603545) (lf 1135030259721961550) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986815033) (lf 7969930278730879074340) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 92918464454789) (lf 3211559) (lf 8560262124484747264048) (lf 92918464454789)) (node (lf 130304007577771) (lf 94568939372588) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259986953) (lf 7084306414808068325404) (lf 57729259986953) (lf 57729259986953)) (node (lf 827459) (lf 7674728314962298044424) (lf 827459) (lf 827459))) (node (node (lf 14026940557) (lf 3490127) (lf 8707800060372300988486) (lf 14026940557)) (node (lf 106114751733905) (lf 963882476215304259) (lf 106114751733905) (lf 106114751733905)) (node (lf 130306155323533) (lf 7379508369780556333096) (lf 130306155323533) (lf 130306155323533)) (node (lf 13282128667113555558440) (lf 8560117989505461846028) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1946361873) (lf 94568939282476) (lf 1946361873) (lf 1946361873)) (node (lf 35737953558581) (lf 7822194185559232315408) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762089264516544363790356) (lf 8265060178308352278580) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 15638077617) (lf 8707800032884510294036) (lf 15638077617) (lf 15638077617))) (node (node (lf 57727112241161) (lf 123151745310744) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592311) (lf 819749693805658136) (lf 4362592311) (lf 4362592311)) (node (lf 119311441764553) (lf 972886379418288198) (lf 119311441764553) (lf 119311441764553)) (node (lf 14020088513050675347516) (lf 1153052357497307172) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1204357) (lf 2105569) (lf 8707745999584586399782) (lf 1204357)) (node (lf 128105521160359) (lf 900809546141335580) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630403) (lf 900818886352863256) (lf 1630403) (lf 1630403)) (node (lf 1810635) (lf 6789068426640514777096) (lf 1810635) (lf 1810635))) (node (node (lf 42334217805837) (lf 3375413) (lf 1153029269094957112) (lf 42334217805837)) (node (lf 61026184060967) (lf 1008905279020490804) (lf 61026184060967) (lf 61026184060967)) (node (lf 119310502125705) (lf 7527055294175667142684) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315726437) (lf 8707908112678497615880) (lf 7315726437) (lf 7315726437))) (node (node (lf 83418980840614172431630340) (lf 3391835) (lf 9003056057440805912656) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 1135024762163740739) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879407095878) (lf 7822230229749414133804) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 1941613) (lf 1153035863212032012) (lf 1941613) (lf 1941613))) (node (node (lf 1466531) (lf 918841536031588368) (lf 1466531) (lf 1466531)) (node (lf 106115288719541) (lf 7527136352371890192400) (lf 106115288719541) (lf 106115288719541)) (node (lf 8117540287063797563540) (lf 7822320312737077985344) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329169461) (lf 7674638258362913259556) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2483200005) (lf 3178761) (lf 7305739412282139934768) (lf 2483200005)) (node (lf 8560118009301034107016) (lf 1134996726765027356) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 125907840311429) (lf 105558351282200) (lf 125907840311429) (lf 125907840311429)) (node (lf 16980386013) (lf 1153011673687425032) (lf 16980386013) (lf 16980386013))) (node (node (lf 112710479093893) (lf 3350935) (lf 9003056044246666379320) (lf 112710479093893)) (node (lf 26941189365801) (lf 107215269249088) (lf 26941189365801) (lf 26941189365801)) (node (lf 8560262142083443769480) (lf 8265006121918684200988) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 6493992581253686394892) (lf 15906676901) (lf 15906676901))) (node (node (lf 1761463) (lf 3228009) (lf 9076870070726705397868) (lf 1761463)) (node (lf 134702591025301) (lf 1008885487810838544) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556937) (lf 9298077842039919706156) (lf 123709085556937) (lf 123709085556937)) (node (lf 61029808201775) (lf 9002749779680795328532) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 125906229502117) (lf 92369915805720) (lf 125906229502117) (lf 125906229502117)) (node (lf 1007667) (lf 9298113855443775946768) (lf 1007667) (lf 1007667)) (node (lf 135804250415303) (lf 8265105220901695832128) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 7305793448880598712356) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4765048839) (lf 3473693) (lf 7674737344151785357360) (lf 4765048839)) (node (lf 26941055082509) (lf 1008913530189774888) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575462789314) (lf 117653516173336) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 123709890961617) (lf 8707655911099364409352) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 26939175837705) (lf 3293511) (lf 8560262135479863541828) (lf 26939175837705)) (node (lf 11879702701) (lf 954873085252239432) (lf 11879702701) (lf 11879702701)) (node (lf 59928551661581) (lf 9298113862040845713436) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 7305703363693911605260) (lf 16577798375) (lf 16577798375))) (node (node (lf 1946329101) (lf 3506553) (lf 1946329101) (lf 1946329101)) (node (lf 11437512784544570728486) (lf 6420223621556246741008) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16309215443) (lf 9298167915131978907694) (lf 16309215443) (lf 16309215443)) (node (lf 16040927409) (lf 7969822183543728963604) (lf 16040927409) (lf 16040927409))) (node (node (lf 1035927981128999074) (lf 112161125400600) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8389107741) (lf 1134992876326060056) (lf 8389107741) (lf 8389107741)) (node (lf 48934106505241) (lf 936825696562053132) (lf 48934106505241) (lf 48934106505241)) (node (lf 7852466233) (lf 9002947946860493013028) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 92368641532036) (lf 3391789) (lf 1153040263674527792) (lf 92368641532036)) (node (lf 103915728511141) (lf 1008900880973979692) (lf 103915728511141) (lf 103915728511141)) (node (lf 57730333745221) (lf 8264898035527627112476) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925349) (lf 9002893888271801679880) (lf 1925349) (lf 1925349))) (node (node (lf 97316510998665) (lf 3293521) (lf 8707836089169320017990) (lf 97316510998665)) (node (lf 7084346957107568115856) (lf 1135019264605519939) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 130306960629901) (lf 7084369471799921393704) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638241481) (lf 7674728317161321299980) (lf 15638241481) (lf 15638241481))) (node (node (lf 6509797393) (lf 734172510832263184) (lf 6509797393) (lf 6509797393)) (node (lf 35737953558569) (lf 7084333429808762830864) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400518164) (lf 7379562420672666271798) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1071986469257216176) (lf 8707908119275567382548) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 31338833158153) (lf 138551552344088) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362543153) (lf 94563234840600) (lf 4362543153) (lf 4362543153)) (node (lf 1008925627905638600) (lf 1108015258960576620) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304224719085) (lf 7305703377987562766374) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1335435) (lf 17249050817) (lf 8707800042780114944038) (lf 1335435)) (node (lf 101716168319113) (lf 918820090991370268) (lf 101716168319113) (lf 101716168319113)) (node (lf 46734412161093) (lf 963869282075574296) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321749) (lf 7969660047360073564168) (lf 6510321749) (lf 6510321749))) (node (node (lf 86321394720907) (lf 3522869) (lf 9002902921859335503928) (lf 86321394720907)) (node (lf 91277957943850287122169894) (lf 954863182198366262) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912455598217) (lf 7527082315773431414812) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852630117) (lf 9076861008551869251592) (lf 7852630117) (lf 7852630117))) (node (node (lf 99516339626117) (lf 3539291) (lf 1153055658985029712) (lf 99516339626117)) (node (lf 93091568025198314593222676) (lf 702640708586242064) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750412365) (lf 7527136367765052981292) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484331) (lf 8707908114877520871436) (lf 16980484331) (lf 16980484331))) (node (node (lf 29140078338053) (lf 954870333050617872) (lf 29140078338053) (lf 29140078338053)) (node (lf 864792845495992488) (lf 8265006115321614434320) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9003002018649834291348) (lf 918839882334961728) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664461525) (lf 8781442902787499622436) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10000343173) (lf 3326217) (lf 8707691961886615994416) (lf 10000343173)) (node (lf 11611234443) (lf 774711499381112872) (lf 11611234443) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 1135012667535654936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832803997) (lf 7674593206973476683784) (lf 14832803997) (lf 14832803997))) (node (node (lf 7526974222789667537028) (lf 3522881) (lf 7674737355146901635140) (lf 7526974222789667537028)) (node (lf 26941189333009) (lf 963875879145463872) (lf 26941189333009) (lf 26941189333009)) (node (lf 5302214667) (lf 7822320292945868685340) (lf 5302214667) (lf 5302214667)) (node (lf 9003074085041038983332) (lf 7674584201973245181964) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5972893717) (lf 3178861) (lf 1153055660998295662) (lf 5972893717)) (node (lf 6936804533563976614036) (lf 6420169578360718196752) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556881) (lf 7822230230848925761582) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040943791) (lf 9002758786880050085908) (lf 16040943791) (lf 16040943791))) (node (node (lf 8412526037914533249156) (lf 95668450738200) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1466539) (lf 756690501989793816) (lf 1466539) (lf 1466539)) (node (lf 14430134471) (lf 8265096218100487585864) (lf 14430134471) (lf 14430134471)) (node (lf 16577781975) (lf 8707745998485074772004) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 40134926016521) (lf 3244321) (lf 9002902917461288992816) (lf 40134926016521)) (node (lf 90671650296583557193433100) (lf 810742501865848876) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166964805) (lf 1008922871206674456) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153045214430691536) (lf 7305739390291907379208) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 44533509398541) (lf 3391821) (lf 1153040265016705092) (lf 44533509398541)) (node (lf 12953460911) (lf 1008916280780783688) (lf 12953460911) (lf 12953460911)) (node (lf 100344827939107644646129676) (lf 6420241649148895789096) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911047) (lf 8707655913298387664908) (lf 16040911047) (lf 16040911047))) (node (node (lf 121506572181645) (lf 3375485) (lf 121506572181645) (lf 121506572181645)) (node (lf 135802102669479) (lf 9297915697060171284496) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158341) (lf 864790089736650804) (lf 64327135158341) (lf 64327135158341)) (node (lf 17248919785) (lf 7305793440084505690132) (lf 17248919785) (lf 17248919785))) (node (node (lf 31338833174565) (lf 13086867480) (lf 31338833174565) (lf 31338833174565)) (node (lf 16980123837) (lf 864783491727163416) (lf 16980123837) (lf 16980123837)) (node (lf 5973385289) (lf 792714906532446228) (lf 5973385289) (lf 5973385289)) (node (lf 1693418338862694456) (lf 8707836070477622345764) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 109962438246537) (lf 3359023) (lf 1153049059767681072) (lf 109962438246537)) (node (lf 130304812884133) (lf 1008901984982138926) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933703852041) (lf 6715389547731715719196) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925351) (lf 8560181037701221892104) (lf 1925351) (lf 1925351))) (node (node (lf 1220755) (lf 3490133) (lf 8707908146763358076998) (lf 1220755)) (node (lf 12282405043) (lf 123156241842254) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 8265006128515753967656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1049465172316979368) (lf 1153029266142167052) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6510092313) (lf 878294295977984016) (lf 6510092313) (lf 6510092313)) (node (lf 3825655849) (lf 7084360451406527102992) (lf 3825655849) (lf 3825655849)) (node (lf 134704470319301) (lf 7527172402059630149686) (lf 134704470319301) (lf 134704470319301)) (node (lf 1990771) (lf 1153055654958497812) (lf 1990771) (lf 1990771))) (node (node (lf 57728186064937) (lf 774708756574732316) (lf 57728186064937) (lf 57728186064937)) (node (lf 141300197728433) (lf 1135001672419213336) (lf 141300197728433) (lf 141300197728433)) (node (lf 123159866671304) (lf 6493884492663606050824) (lf 123159866671304) (lf 123159866671304)) (node (lf 1153060609204125884) (lf 9002803832771928522790) (lf 1153060609204125884) (lf 1153060609204125884))))) (node (node (node (node (lf 873787397950750852) (lf 3187075) (lf 1153040263003439142) (lf 873787397950750852)) (node (lf 128105521225897) (lf 954852741669879836) (lf 128105521225897) (lf 128105521225897)) (node (lf 97926681115943859833552900) (lf 900819985864507416) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6241820749) (lf 6125057697579801018376) (lf 6241820749) (lf 6241820749))) (node (node (lf 112710479093899) (lf 3473719) (lf 8707800052675719594040) (lf 112710479093899)) (node (lf 131403519221927) (lf 900825489529700416) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668971721) (lf 7527091322972686172188) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564517) (lf 6051198665889813790732) (lf 7852564517) (lf 7852564517))) (node (node (lf 810733704834072708) (lf 3440993) (lf 9076861052532334362712) (lf 810733704834072708)) (node (lf 99517816152213) (lf 810727101253746704) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412305) (lf 8265006130714777223212) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906676941) (lf 9076861010750892507148) (lf 15906676941) (lf 15906676941))) (node (node (lf 88255274378863047984037892) (lf 1008913528579162128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105565532897448) (lf 8265042144118633463824) (lf 105565532897448) (lf 105565532897448)) (node (lf 103367511432038939215151174) (lf 9298077853035035983936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513980628) (lf 7305739405685070168100) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 11074117765) (lf 3195149) (lf 1153022671488221232) (lf 11074117765)) (node (lf 15771984011) (lf 810740302842593320) (lf 15771984011) (lf 15771984011)) (node (lf 43435608825863) (lf 963880277192015896) (lf 43435608825863) (lf 43435608825863)) (node (lf 9298167940976408625308) (lf 9002758780282980319240) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 7527046286980976582788) (lf 3227973) (lf 9002902928456405270596) (lf 7527046286980976582788)) (node (lf 35737416605713) (lf 1008913531800387648) (lf 35737416605713) (lf 35737416605713)) (node (lf 15772246155) (lf 918820091125661724) (lf 15772246155) (lf 15772246155)) (node (lf 7047274567) (lf 1153011673955860492) (lf 7047274567) (lf 7047274567))) (node (node (lf 3825410057) (lf 3285391) (lf 3825410057) (lf 3825410057)) (node (lf 9002857884217955877012) (lf 7379400270195359711248) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027399313) (lf 8264961095818015064110) (lf 14027399313) (lf 14027399313)) (node (lf 16040943791) (lf 7674638249566820237332) (lf 16040943791) (lf 16040943791))) (node (node (lf 88859811084653856798556166) (lf 100066497314840) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575917) (lf 819740897712504856) (lf 4362575917) (lf 4362575917)) (node (lf 1777753) (lf 8265096220299510841420) (lf 1777753) (lf 1777753)) (node (lf 7986913385) (lf 7969885242734605287460) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 79791760605864921497911300) (lf 3227941) (lf 8707800048277673082928) (lf 79791760605864921497911300)) (node (lf 90673421238057828838834188) (lf 900814494413422636) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874311) (lf 1135030259721961496) (lf 57729796874311) (lf 57729796874311)) (node (lf 140752589619408) (lf 8707691939896383438856) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 5436219409) (lf 3359055) (lf 1153051260133146692) (lf 5436219409)) (node (lf 11879686313) (lf 112155421147203) (lf 11879686313) (lf 11879686313)) (node (lf 130305886871693) (lf 8264916056523206393896) (lf 130305886871693) (lf 130305886871693)) (node (lf 15503777959) (lf 7231952416195958210572) (lf 15503777959) (lf 15503777959))) (node (node (lf 120956816359564) (lf 3473789) (lf 120956816359564) (lf 120956816359564)) (node (lf 16577388723) (lf 7084324422609508073488) (lf 16577388723) (lf 16577388723)) (node (lf 64327403610133) (lf 7822320306140008218676) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248919729) (lf 1153029266679037972) (lf 17248919729) (lf 17248919729))) (node (node (lf 26940786663433) (lf 117658683621400) (lf 26940786663433) (lf 26940786663433)) (node (lf 12684992669) (lf 954855485616750616) (lf 12684992669) (lf 12684992669)) (node (lf 6510288921) (lf 936838887815544859) (lf 6510288921) (lf 6510288921)) (node (lf 1024123) (lf 9003056033251550101540) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13624254603) (lf 3506479) (lf 9076870037741356564528) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 864790088998453300) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614661) (lf 774704903049543708) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990891) (lf 7969930263337716285448) (lf 1990891) (lf 1990891))) (node (node (lf 1728659) (lf 3424599) (lf 1153055658313941062) (lf 1728659)) (node (lf 16308953267) (lf 963886874261880899) (lf 16308953267) (lf 16308953267)) (node (lf 52232238784583) (lf 8265096200508301541416) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315742763) (lf 8707754992490189996044) (lf 7315742763) (lf 7315742763))) (node (node (lf 1297089473536000016) (lf 783715955024183312) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 4362543157) (lf 7896017190651223769104) (lf 4362543157) (lf 4362543157)) (node (lf 121510599237781) (lf 8265042165009354391606) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880275) (lf 7969741127546529169444) (lf 16577880275) (lf 16577880275))) (node (node (lf 97318121824421) (lf 810737553593761820) (lf 97318121824421) (lf 97318121824421)) (node (lf 140750441906360) (lf 918829986595848216) (lf 140750441906360) (lf 140750441906360)) (node (lf 1007709) (lf 7674476113383164837896) (lf 1007709) (lf 1007709)) (node (lf 17181884654) (lf 7969822193439333613606) (lf 17181884654) (lf 17181884654)))))) (node (node (node (node (node (lf 155659) (lf 2105597) (lf 1153022670817132582) (lf 155659)) (node (lf 97318121824393) (lf 864780749122306076) (lf 97318121824393) (lf 97318121824393)) (node (lf 614467) (lf 1135002771930857496) (lf 614467) (lf 614467)) (node (lf 1007699) (lf 1152998479547695112) (lf 1007699) (lf 1007699))) (node (node (lf 24740957921293) (lf 3260721) (lf 7969876246530466807864) (lf 24740957921293)) (node (lf 26941189349415) (lf 954870335466537012) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035271) (lf 6641611578635998052380) (lf 128107132035271) (lf 128107132035271)) (node (lf 1597603) (lf 8560262102494514708488) (lf 1597603) (lf 1597603))) (node (node (lf 46732801155093) (lf 3277145) (lf 9076770976141740277840) (lf 46732801155093)) (node (lf 31339638464533) (lf 1008923975214694486) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322848423588720623686) (lf 7084360466799689891884) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16040943819) (lf 8781587004781436207116) (lf 16040943819) (lf 16040943819))) (node (node (lf 1351843) (lf 900799095143686160) (lf 1351843) (lf 1351843)) (node (lf 4362543145) (lf 7527091316375616405520) (lf 4362543145) (lf 4362543145)) (node (lf 121510330671253) (lf 9298167919530025418806) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566549) (lf 6789194542823244169252) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 1153052357631524902) (lf 4630585349)) (node (lf 8560081976655523119240) (lf 1008895937198424092) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 117111478853765) (lf 1135007169977434136) (lf 117111478853765) (lf 117111478853765)) (node (lf 8389369885) (lf 8560027915313891016712) (lf 8389369885) (lf 8389369885))) (node (node (lf 112710479126669) (lf 3440955) (lf 8781623057767711047736) (lf 112710479126669)) (node (lf 16040452263) (lf 918841539252813888) (lf 16040452263) (lf 16040452263)) (node (lf 7969930299079227113608) (lf 864776895597117468) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 9002677717688710758412) (lf 15638241445) (lf 15638241445))) (node (node (lf 954862087519248516) (lf 3195235) (lf 1153051262549065832) (lf 954862087519248516)) (node (lf 134702859493557) (lf 79170071887888) (lf 134702859493557) (lf 134702859493557)) (node (lf 12396576851988690042896) (lf 7822338316140471222316) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 139104127393965) (lf 7674584206371291693076) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 125906229469349) (lf 85766403489816) (lf 125906229469349) (lf 125906229469349)) (node (lf 1007677) (lf 9298077826646756917264) (lf 1007677) (lf 1007677)) (node (lf 12618104422856248672326) (lf 7896161332227578953792) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1135041811574325428) (lf 8781478931584518651940) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 7231862348606289805445) (lf 3490073) (lf 8707746005082144538672) (lf 7231862348606289805445)) (node (lf 59926403964965) (lf 954870334661230632) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575462789314) (lf 1008918473160097816) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6510321745) (lf 7674638242969750470664) (lf 6510321745) (lf 6510321745))) (node (node (lf 11678122122) (lf 3211591) (lf 8781587035567761784900) (lf 11678122122)) (node (lf 11215908654132547092496) (lf 918844288233209928) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 59928820162629) (lf 963856087936253980) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 8707610877302113878028) (lf 7986798631) (lf 7986798631))) (node (node (lf 237595) (lf 3408249) (lf 237595) (lf 237595)) (node (lf 93696104730989123407855654) (lf 8264843985735028801552) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 1008901980485697582) (lf 14430150867) (lf 14430150867)) (node (lf 16040960177) (lf 7231952420594004721684) (lf 16040960177) (lf 16040960177))) (node (node (lf 819750800968704162) (lf 109955994902552) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 8389107765) (lf 954848888546885656) (lf 8389107765) (lf 8389107765)) (node (lf 6510288983) (lf 8265105231896812109908) (lf 6510288983) (lf 6510288983)) (node (lf 7986683961) (lf 8560226089090658467876) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 110510650499205) (lf 3309863) (lf 8707836077074692112432) (lf 110510650499205)) (node (lf 95119232770189) (lf 94563235029036) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852101) (lf 7379454319987958022172) (lf 48933703852101) (lf 48933703852101)) (node (lf 827427) (lf 7969876220142187741192) (lf 827427) (lf 827427))) (node (node (lf 11879456905) (lf 3178833) (lf 9002947965552190685254) (lf 11879456905)) (node (lf 12953460905) (lf 1008918477656555596) (lf 12953460905) (lf 12953460905)) (node (lf 130306960629957) (lf 7822230227550390878248) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638257865) (lf 8707691942095406694412) (lf 15638257865) (lf 15638257865))) (node (node (lf 4362313753) (lf 89619861536784) (lf 4362313753) (lf 4362313753)) (node (lf 31339772813353) (lf 7895981161854204739600) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726248130400632852) (lf 9298077846437966217268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248690353) (lf 9002947938064399990804) (lf 17248690353) (lf 17248690353))) (node (node (lf 31339370061861) (lf 123158389325848) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362592303) (lf 864785690750451736) (lf 4362592303) (lf 4362592303)) (node (lf 123709622509769) (lf 140750776483867) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020088513050675216444) (lf 1153055656032239652) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1335429) (lf 2105537) (lf 7969885243834116915238) (lf 1335429)) (node (lf 128104447402121) (lf 900805692213452828) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663171) (lf 918833285130780696) (lf 1663171) (lf 1663171)) (node (lf 1728715) (lf 7231790284410349322248) (lf 1728715) (lf 1728715))) (node (node (lf 80999653353768227677749252) (lf 3391797) (lf 7674737348549831868472) (lf 80999653353768227677749252)) (node (lf 61027123601455) (lf 1008913530995081268) (lf 61027123601455) (lf 61027123601455)) (node (lf 128106595147913) (lf 8264925057125391384604) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852597349) (lf 1153049057083326472) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516339626131) (lf 3440987) (lf 9076843033735778336848) (lf 99516339626131)) (node (lf 93089501971846011145191444) (lf 1135030262339436640) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920488879339946054) (lf 8264952087519248678956) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68726792233005) (lf 8560262104693537964044) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1351717) (lf 79170072240144) (lf 1351717) (lf 1351717)) (node (lf 101717107974313) (lf 864770298527350800) (lf 101717107974313) (lf 101717107974313)) (node (lf 9003002018649834406036) (lf 7896107289032050409536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576213) (lf 7969786163542802956324) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630683653) (lf 3211529) (lf 7674674293757002055728) (lf 4630683653)) (node (lf 1400875) (lf 1134992876326379548) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 954868679756480536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101304989) (lf 6494001586253917896712) (lf 15101304989) (lf 15101304989))) (node (node (lf 112711552835717) (lf 3375425) (lf 1153049060304551992) (lf 112711552835717)) (node (lf 35737416622125) (lf 954868685058244672) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560262142083443753096) (lf 9298023790048298139676) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 6789140486433576091660) (lf 16443547845) (lf 16443547845))) (node (node (lf 14362787986) (lf 3309929) (lf 9076897092324469669996) (lf 14362787986)) (node (lf 103915996881045) (lf 1134986279256260624) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432137) (lf 8265096202707324796972) (lf 14027432137) (lf 14027432137)) (node (lf 1648378493627318318) (lf 1153011674492731412) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 6641602578041397330052) (lf 107213658325016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 94905178124558540946620442) (lf 8265105194513416765456) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14564384967) (lf 9298122889031309770816) (lf 14564384967) (lf 14564384967)) (node (lf 65428660084791) (lf 7674728330355460833316) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 1122313) (lf 3490077) (lf 7969885249331675054128) (lf 1122313)) (node (lf 59926672416805) (lf 1134999476013858856) (lf 59926672416805) (lf 59926672416805)) (node (lf 126458200121538) (lf 123151745400856) (lf 126458200121538) (lf 126458200121538)) (node (lf 141302345474265) (lf 9002803816279254106120) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 44531361882121) (lf 3342663) (lf 8707836088069808390212) (lf 44531361882121)) (node (lf 106114751783081) (lf 963880277192015939) (lf 106114751783081) (lf 106114751783081)) (node (lf 100344827939109294114947140) (lf 8265105201110486532124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257863) (lf 7674638245168773726220) (lf 15638257863) (lf 15638257863))) (node (node (lf 6241361941) (lf 3539321) (lf 6241361941) (lf 6241361941)) (node (lf 101717107957927) (lf 7084306408210998558736) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134419) (lf 7084369478396991160372) (lf 14430134419) (lf 14430134419)) (node (lf 17248936145) (lf 8707691946493453205524) (lf 17248936145) (lf 17248936145))) (node (node (lf 1035927981531652258) (lf 112155286855704) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953559221) (lf 783718697226534936) (lf 12953559221) (lf 12953559221)) (node (lf 5973401625) (lf 140746883817484) (lf 5973401625) (lf 5973401625)) (node (lf 7047159865) (lf 9076734923155465437220) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 109960827576452) (lf 3440941) (lf 8707908134668730171440) (lf 109960827576452)) (node (lf 97318390243469) (lf 1008913530458210348) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166948361) (lf 9297915703657241051164) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990885) (lf 1153029265873731592) (lf 1990885) (lf 1990885))) (node (node (lf 114908697043081) (lf 3375445) (lf 8781623065464292442182) (lf 114908697043081)) (node (lf 1466419) (lf 1135019269370642508) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 8264961092519480180776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638241449) (lf 7969876222341210996748) (lf 15638241449) (lf 15638241449))) (node (node (lf 6510092317) (lf 702640711203520528) (lf 6510092317) (lf 6510092317)) (node (lf 35737953558553) (lf 7527055287578597376016) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311307530437) (lf 7527136373262611120182) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153052362329948336) (lf 9003074038853966594068) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 57728185999397) (lf 756694358065217564) (lf 57728185999397) (lf 57728185999397)) (node (lf 11806208975238779568176) (lf 954857684640038936) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123159866687700) (lf 5460866824533992112136) (lf 123159866687700) (lf 123159866687700)) (node (lf 141304224719069) (lf 7674638259462424887334) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1597579) (lf 141304224555201) (lf 1153035864956862502) (lf 1597579)) (node (lf 128105521160357) (lf 918841536836894748) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926090784102505085681668) (lf 1008905279020367896) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321741) (lf 8559955857719852957704) (lf 6510321741) (lf 6510321741))) (node (node (lf 95117487743115) (lf 3359031) (lf 1153030368606601272) (lf 95117487743115)) (node (lf 11142328850567662002218) (lf 1008906383028650038) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 128107668906181) (lf 8264952078723155656732) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693637) (lf 1153051256106614792) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108525670533) (lf 3318163) (lf 8707908156658962727000) (lf 117108525670533)) (node (lf 101716973740197) (lf 756683904919994384) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523155985) (lf 864785691690139692) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906726093) (lf 1153049057351761932) (lf 15906726093) (lf 15906726093))) (node (node (lf 55528894341157) (lf 963849490866397200) (lf 55528894341157) (lf 55528894341157)) (node (lf 864792845495992488) (lf 9298023783451228373008) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1761367) (lf 7822338327135587500096) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 9002803831672416895012) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074084997) (lf 3391755) (lf 8781478938181588418608) (lf 11074084997)) (node (lf 15772000427) (lf 878296496611885096) (lf 15772000427) (lf 15772000427)) (node (lf 8412670172895966150788) (lf 918844280247222296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16980353229) (lf 7969741112153366380552) (lf 16980353229) (lf 16980353229))) (node (node (lf 7527046280383705464964) (lf 3547567) (lf 7969885260326791331908) (lf 7527046280383705464964)) (node (lf 35737416622097) (lf 963877535526600768) (lf 35737416622097) (lf 35737416622097)) (node (lf 7181262859) (lf 7896107269240841109532) (lf 7181262859) (lf 7181262859)) (node (lf 1892455) (lf 7969732107153134878732) (lf 1892455) (lf 1892455))) (node (node (lf 31337759285257) (lf 3195245) (lf 1153056760912593012) (lf 31337759285257)) (node (lf 9002857885867424759972) (lf 6641530507245635469328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432081) (lf 7896017207143898185774) (lf 14027432081) (lf 14027432081)) (node (lf 1958119) (lf 6789194534027151147028) (lf 1958119) (lf 1958119))) (node (node (lf 8412526040113556504708) (lf 98966985670680) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12617924778) (lf 774704900767711256) (lf 12617924778) (lf 12617924778)) (node (lf 16577650899) (lf 8265105225299742343240) (lf 16577650899) (lf 16577650899)) (node (lf 16577781943) (lf 9002893903664964468772) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 40134926082057) (lf 3277089) (lf 1153030368069730352) (lf 40134926082057)) (node (lf 90673421238059478307651620) (lf 819749701120606252) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259987013) (lf 1135023662652096536) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709823844560) (lf 7674674271766769500168) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 3288473609) (lf 3457357) (lf 8707908145663846449220) (lf 3288473609)) (node (lf 11879702673) (lf 1135017065582231619) (lf 11879702673) (lf 11879702673)) (node (lf 114912724082885) (lf 7084324435803647606824) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911015) (lf 9002803818478277361676) (lf 16040911015) (lf 16040911015))) (node (node (lf 121508719730837) (lf 3391869) (lf 121508719730837) (lf 121508719730837)) (node (lf 16577405111) (lf 6420241635954756255760) (lf 16577405111) (lf 16577405111)) (node (lf 46734814781461) (lf 7822284277342989189172) (lf 46734814781461) (lf 46734814781461)) (node (lf 15906709713) (lf 7674728321559367811092) (lf 15906709713) (lf 15906709713))) (node (node (lf 22542605918217) (lf 116559171977240) (lf 22542605918217) (lf 22542605918217)) (node (lf 12685058221) (lf 900812289282998296) (lf 12685058221) (lf 12685058221)) (node (lf 48933972287513) (lf 828743699054944276) (lf 48933972287513) (lf 48933972287513)) (node (lf 13872483031964266987576) (lf 9002983975657512042532) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 9814001136677395988491) (lf 3408175) (lf 9003074054247129382960) (lf 9814001136677395988491)) (node (lf 130303739076749) (lf 1008913530592428078) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874249) (lf 7084324429206577840156) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990887) (lf 8707754990291166740488) (lf 1990887) (lf 1990887))) (node (node (lf 12013707411) (lf 3539285) (lf 1153049061244076102) (lf 12013707411)) (node (lf 12148170899) (lf 123151745400899) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 7527172394363048755240) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1925227) (lf 7674737324360576057356) (lf 1925227) (lf 1925227))) (node (node (lf 6510092305) (lf 774708755769425936) (lf 6510092305) (lf 6510092305)) (node (lf 3825655833) (lf 7379508356586416799760) (lf 3825655833) (lf 3825655833)) (node (lf 117112149942421) (lf 900819986267308086) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896691) (lf 6494001601647080685604) (lf 16577896691) (lf 16577896691))) (node (node (lf 57727649128457) (lf 774704902311346204) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197695665) (lf 810743593928343576) (lf 141300197695665) (lf 141300197695665)) (node (lf 778333) (lf 6789032397843495747592) (lf 778333) (lf 778333)) (node (lf 1153060608667254972) (lf 1153018272770555942) (lf 1153060608667254972) (lf 1153060608667254972))))) (node (node (node (node (lf 1089541) (lf 3195139) (lf 8707908129171172032550) (lf 1089541)) (node (lf 128104984289417) (lf 954848888547205148) (lf 128104984289417) (lf 128104984289417)) (node (lf 117111747322053) (lf 918834384642424856) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369941) (lf 6493992579054663139336) (lf 8389369941) (lf 8389369941))) (node (node (lf 86321394720901) (lf 3506487) (lf 9002947957855609290808) (lf 86321394720901)) (node (lf 16040468655) (lf 900825483422752832) (lf 16040468655) (lf 16040468655)) (node (lf 119311039013001) (lf 7822239228152575868956) (lf 119311039013001) (lf 119311039013001)) (node (lf 6778560549) (lf 6493920523659648335884) (lf 6778560549) (lf 6778560549))) (node (node (lf 954848892909928580) (lf 3473761) (lf 9003083083436616695896) (lf 954848892909928580)) (node (lf 134702322573477) (lf 819734300642705424) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395977) (lf 9298023798844391161900) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906676909) (lf 1153051256375050252) (lf 15906676909) (lf 15906676909))) (node (node (lf 88255274414891845003001860) (lf 1134996725959720976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105565532881064) (lf 9298059812248247402512) (lf 105565532881064) (lf 105565532881064)) (node (lf 12617996333166656897094) (lf 954868679756595264) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1135041812513980596) (lf 7674674287159932289060) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 13221601413) (lf 3490065) (lf 7305793455477668479024) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 878300894658461736) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821735768226848834) (lf 1008916274136809496) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6510338135) (lf 1153012773199069192) (lf 6510338135) (lf 6510338135))) (node (node (lf 1187979) (lf 3260741) (lf 1153030369411907652) (lf 1187979)) (node (lf 35737416572945) (lf 1135012670153392192) (lf 35737416572945) (lf 35737416572945)) (node (lf 1053954476615417994) (lf 7822338307344378200092) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047274535) (lf 6789149493632830849036) (lf 7047274535) (lf 7047274535))) (node (node (lf 5972893705) (lf 3342703) (lf 5972893705) (lf 5972893705)) (node (lf 9002857885867424645268) (lf 7526974222785304559632) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206673) (lf 7896071250339426730030) (lf 15101206673) (lf 15101206673)) (node (lf 16040911023) (lf 8560081965106489327636) (lf 16040911023) (lf 16040911023))) (node (node (lf 88859811120682653817520134) (lf 107214597963800) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575901) (lf 864776894657298456) (lf 4362575901) (lf 4362575901)) (node (lf 53332287348821) (lf 8265105227498765598796) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913369) (lf 8560181053094384680996) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 79791760605869319544422404) (lf 3309861) (lf 9002947953457562779696) (lf 79791760605869319544422404)) (node (lf 90673421238059478307602444) (lf 918828892922937388) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120453641) (lf 6346436651858344083484) (lf 44535120453641) (lf 44535120453641)) (node (lf 843877) (lf 9002839845076273135624) (lf 843877) (lf 843877))) (node (node (lf 10035389090457605734408) (lf 3408207) (lf 1153055658179723332) (lf 10035389090457605734408)) (node (lf 106114751766673) (lf 112163272900684) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510062301381) (lf 7084333443002902364200) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870068535266164902) (lf 7305739392490930634764) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 120958896808084) (lf 3506557) (lf 120958896808084) (lf 120958896808084)) (node (lf 16577388711) (lf 7379472327789397770256) (lf 16577388711) (lf 16577388711)) (node (lf 51132995510293) (lf 8265042163909842763828) (lf 51132995510293) (lf 51132995510293)) (node (lf 15906513073) (lf 8560181044298291658772) (lf 15906513073) (lf 15906513073))) (node (node (lf 57727649128487) (lf 117653516083224) (lf 57727649128487) (lf 57727649128487)) (node (lf 16980091053) (lf 1008898681950502936) (lf 16980091053) (lf 16980091053)) (node (lf 5973286937) (lf 936838890701586468) (lf 5973286937) (lf 5973286937)) (node (lf 1007723) (lf 1153049058962374692) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1400971) (lf 3522863) (lf 1153055656837546032) (lf 1400971)) (node (lf 8707709976289488486540) (lf 918833290969448500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502125765) (lf 7822194192156302082076) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925315) (lf 8560226073697495678984) (lf 1925315) (lf 1925315))) (node (node (lf 1220629) (lf 3473751) (lf 8560262142076933308496) (lf 1220629)) (node (lf 8929043885775664726162) (lf 1008922871206674499) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806791) (lf 9298113868637915480104) (lf 61028331806791) (lf 61028331806791)) (node (lf 109412288176133265261412394) (lf 1153030365653811212) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10625756967207180632080) (lf 810737552788455440) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 31339638497305) (lf 8264952072126085890064) (lf 31339638497305) (lf 31339638497305)) (node (lf 134704738771141) (lf 9298059833138968330294) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880243) (lf 8560036937906308562980) (lf 16577880243) (lf 16577880243))) (node (node (lf 101716168335525) (lf 810733699330375708) (lf 101716168335525) (lf 101716168335525)) (node (lf 140750441906352) (lf 95662746484760) (lf 140750441906352) (lf 140750441906352)) (node (lf 761883) (lf 7969624018563054534664) (lf 761883) (lf 761883)) (node (lf 17181884654) (lf 8560118003799113007142) (lf 17181884654) (lf 17181884654)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 17249050849) (lf 7674728331454972461094) (lf 77978150488493595035746308)) (node (lf 128104984289447) (lf 864776894858919964) (lf 128104984289447) (lf 128104984289447)) (node (lf 680003) (lf 819754091852234776) (lf 680003) (lf 680003)) (node (lf 104576584825608356753915930) (lf 6051198663690790535176) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42333143965709) (lf 3309873) (lf 8560172056890246201400) (lf 42333143965709)) (node (lf 61026184060971) (lf 963869282075697204) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912455614601) (lf 7084333436405832597532) (lf 114912455614601) (lf 114912455614601)) (node (lf 8929278100447367282850) (lf 8707836055084459556872) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 46732801187861) (lf 3342681) (lf 1153040265822011472) (lf 46732801187861)) (node (lf 64325255864357) (lf 1008923970718318659) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920481182758551622) (lf 7527082324569524437036) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040943787) (lf 9002947933666353479692) (lf 16040943787) (lf 16040943787))) (node (node (lf 1368227) (lf 900827137522073616) (lf 1368227) (lf 1368227)) (node (lf 4362543129) (lf 8264961079325340647440) (lf 4362543129) (lf 4362543129)) (node (lf 134704470204565) (lf 7527172407557188288576) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566517) (lf 7231916400593078714404) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 1153055656166457382) (lf 2483134469)) (node (lf 8560118005452542083208) (lf 1008892084880957468) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 125908377247941) (lf 900825483422728216) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305045) (lf 8707601867903835865096) (lf 15101305045) (lf 15101305045))) (node (node (lf 112711552868493) (lf 3506491) (lf 9002983986652628320312) (lf 112711552868493)) (node (lf 1071953480082866342) (lf 105564055650368) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8560226109437932765320) (lf 7822284264148849655836) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 1153002877862707212) (lf 16443613413) (lf 16443613413))) (node (node (lf 1499283) (lf 3178857) (lf 1153055660595642472) (lf 1499283)) (node (lf 101716973625493) (lf 954842291477086224) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396644407632502259728) (lf 7896125292435443646508) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9298226494919463764140) (lf 8560027921910960783380) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 125905424130181) (lf 107212852920344) (lf 125905424130181) (lf 125905424130181)) (node (lf 516147) (lf 1008885487811280912) (lf 516147) (lf 516147)) (node (lf 119311441748167) (lf 8265096213702441074752) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 9002839860469435924516) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617319431) (lf 3391773) (lf 9002893910262034235440) (lf 2617319431)) (node (lf 59926403964941) (lf 963877533915988008) (lf 59926403964941) (lf 59926403964941)) (node (lf 117661167575234) (lf 1135019264605519896) (lf 117661167575234) (lf 117661167575234)) (node (lf 6510288977) (lf 7969786148149640167432) (lf 6510288977) (lf 6510288977))) (node (node (lf 1187857) (lf 3227975) (lf 9002947964452679057476) (lf 1187857)) (node (lf 97318524526761) (lf 109956397858883) (lf 97318524526761) (lf 97318524526761)) (node (lf 44535388872717) (lf 1008892084881047580) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 1153012773467504652) (lf 6912794663) (lf 6912794663))) (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 11437512784544570728498) (lf 9297861653864642740240) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 16309199059) (lf 8265096203806836424750) (lf 16309199059) (lf 16309199059)) (node (lf 17248936169) (lf 7305739396888977145876) (lf 17248936169) (lf 17248936169))) (node (node (lf 8486322024707362447522) (lf 109955995164696) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4094009373) (lf 963856087935844376) (lf 4094009373) (lf 4094009373)) (node (lf 53332287348761) (lf 9298167936022699835476) (lf 53332287348761) (lf 53332287348761)) (node (lf 7852597337) (lf 8707800041680603316260) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 110512261111941) (lf 3326247) (lf 9002983982254581809200) (lf 110512261111941)) (node (lf 130303739125925) (lf 963864884029186092) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874309) (lf 7527028272577902870556) (lf 57729796874309) (lf 57729796874309)) (node (lf 106994141370981130044981282) (lf 8560172030501967134728) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 14026940553) (lf 3211601) (lf 1153035867104346182) (lf 14026940553)) (node (lf 11879653521) (lf 1008918473160097859) (lf 11879653521) (lf 11879653521)) (node (lf 121509793800333) (lf 8264952085320225423400) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638257833) (lf 9002839847275296391180) (lf 15638257833) (lf 15638257833))) (node (node (lf 6509797401) (lf 79169333690384) (lf 6509797401) (lf 6509797401)) (node (lf 31339772813337) (lf 8264916043329066860560) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974708232082422267924) (lf 8265096207105371308084) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1153052362330144976) (lf 9002983966861419020308) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 26940786647049) (lf 138549404860440) (lf 26940786647049) (lf 26940786647049)) (node (lf 4228309039) (lf 900814488306286616) (lf 4228309039) (lf 4228309039)) (node (lf 123709622493385) (lf 1098997064119549979) (lf 123709622493385) (lf 123709622493385)) (node (lf 14020088513050138345532) (lf 6789194543922755797030) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1597573) (lf 17248821441) (lf 7969930279830390702118) (lf 1597573)) (node (lf 101716705222821) (lf 900827138327379996) (lf 101716705222821) (lf 101716705222821)) (node (lf 1728707) (lf 98961281417240) (lf 1728707) (lf 1728707)) (node (lf 14765670602) (lf 7305577260705321746440) (lf 14765670602) (lf 14765670602))) (node (node (lf 81000834017446539126980612) (lf 3424565) (lf 7969885253729721565240) (lf 81000834017446539126980612)) (node (lf 61027123585063) (lf 1135006073083625524) (lf 61027123585063) (lf 61027123585063)) (node (lf 119311039013061) (lf 7084360458003596869660) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258181) (lf 8781713103371979554824) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108525670547) (lf 3473755) (lf 9076861048134287851600) (lf 117108525670547)) (node (lf 93091568025198314593337380) (lf 1135030259721961539) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 7379517379178834346028) (lf 1712209) (lf 1712209)) (node (lf 13429720636300764741676) (lf 8707836057283482812428) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 29140078370853) (lf 107212048023568) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115288719529) (lf 7822284257551779889168) (lf 106115288719529) (lf 106115288719529)) (node (lf 9002984002601856041108) (lf 8265042170506912530496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576181) (lf 8560081973902582349860) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630814725) (lf 3227913) (lf 7969822198936891752496) (lf 4630814725)) (node (lf 3154485291) (lf 1135014318951071772) (lf 3154485291) (lf 3154485291)) (node (lf 7822338331541218279556) (lf 963875879145439256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832804045) (lf 6789149491433807593480) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552966797) (lf 3408193) (lf 9076861034940148318264) (lf 112711552966797)) (node (lf 26941189365777) (lf 954868679756505152) (lf 26941189365777) (lf 26941189365777)) (node (lf 1663051) (lf 7527172387765978988572) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 7231862344203410636812) (lf 16443547813) (lf 16443547813))) (node (node (lf 1677893641) (lf 3342697) (lf 1153055660864077932) (lf 1677893641)) (node (lf 134702859460773) (lf 6198808649475800924176) (lf 134702859460773) (lf 134702859460773)) (node (lf 114912724066449) (lf 9298167914032467279916) (lf 114912724066449) (lf 114912724066449)) (node (lf 13503516619794991923246) (lf 6789149498030877360148) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 8412526040113757855906) (lf 94568939094040) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1548467) (lf 9298122862643030704144) (lf 1548467) (lf 1548467)) (node (lf 16577667287) (lf 9298167925027583557696) (lf 16577667287) (lf 16577667287)) (node (lf 16577880279) (lf 7969876235535350530084) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 22541666230281) (lf 3522845) (lf 8560181059691454447664) (lf 22541666230281)) (node (lf 59926672416781) (lf 1135014319756378152) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 138546787237912) (lf 1646665) (lf 1646665)) (node (lf 141302345474257) (lf 1153018270757289992) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 3288473613) (lf 3375433) (lf 8781623064364780814404) (lf 3288473613)) (node (lf 11879702697) (lf 1008916278633300040) (lf 11879702697) (lf 11879702697)) (node (lf 100344237589254090412032012) (lf 9298122869240100470812) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257831) (lf 7969786150348663422988) (lf 15638257831) (lf 15638257831))) (node (node (lf 85837127663780156267462668) (lf 3187075) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12416639155) (lf 7379454313390888255504) (lf 12416639155) (lf 12416639155)) (node (lf 8929188018558074372242) (lf 8264961099116549947444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248936113) (lf 9002839851673342902292) (lf 17248936113) (lf 17248936113))) (node (node (lf 1384489) (lf 112163272884248) (lf 1384489) (lf 1384489)) (node (lf 12953559213) (lf 810740295393411096) (lf 12953559213) (lf 12953559213)) (node (lf 6510288981) (lf 140746884603916) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338862825560) (lf 1153035864822644772) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 900812294115631236) (lf 3457325) (lf 9003056039848619868208) (lf 900812294115631236)) (node (lf 103915728511117) (lf 1135001675037114412) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259970569) (lf 6420241642551826022428) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876163) (lf 7674737322161552801800) (lf 1876163) (lf 1876163))) (node (node (lf 936845489248239752) (lf 3391829) (lf 9002983994349209714758) (lf 936845489248239752)) (node (lf 3691421747) (lf 116553870327875) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 7379562412976084877352) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108474212521) (lf 8560172032700990390284) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 4362280977) (lf 878287698908119056) (lf 4362280977) (lf 4362280977)) (node (lf 4362543159) (lf 7895990169053459496976) (lf 4362543159) (lf 4362543159)) (node (lf 134704738771155) (lf 864791189248278582) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153052362061512880) (lf 9076861015148939018260) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 57727112224777) (lf 756690503801831452) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115557171377) (lf 963864884028997656) (lf 106115557171377) (lf 106115557171377)) (node (lf 119311374647496) (lf 6051162634893771505672) (lf 119311374647496) (lf 119311374647496)) (node (lf 1153060609204256988) (lf 8560081975002093977638) (lf 1153060609204256988) (lf 1153060609204256988))))) (node (node (node (node (lf 1335443) (lf 17248821441) (lf 8560262118987189125158) (lf 1335443)) (node (lf 128104447385737) (lf 85767142006812) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681079912863791333380) (lf 1135006070465789976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389402717) (lf 8707529810309797806088) (lf 8389402717) (lf 8389402717))) (node (node (lf 112709673787531) (lf 3408183) (lf 7969930289725995352120) (lf 112709673787531)) (node (lf 11879702699) (lf 1008906378532118582) (lf 11879702699) (lf 11879702699)) (node (lf 119310502109321) (lf 7084369465202851627036) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693605) (lf 1153052355618258952) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136348821) (lf 3375457) (lf 9003056061838852423768) (lf 117110136348821)) (node (lf 101716973740181) (lf 774698303697911824) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750412361) (lf 7822284272944942678060) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726061) (lf 8781713105571002810380) (lf 15906726061) (lf 15906726061))) (node (node (lf 88253503491431971867082756) (lf 1008895936393117712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105565532897460) (lf 7527172381168909221904) (lf 105565532897460) (lf 105565532897460)) (node (lf 48934106587207) (lf 7896125303430559924288) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664330421) (lf 9076590807967389319204) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13221568645) (lf 3490059) (lf 9002839867066505691184) (lf 13221568645)) (node (lf 11745452171) (lf 783718705078321192) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 109956397858840) (lf 1630279) (lf 1630279)) (node (lf 14832738461) (lf 8560036922513145774088) (lf 14832738461) (lf 14832738461))) (node (node (lf 7527046286980976582794) (lf 3178821) (lf 8560181070686570725444) (lf 7527046286980976582794)) (node (lf 35737416605737) (lf 1008911880586788928) (lf 35737416605737) (lf 35737416605737)) (node (lf 15772262603) (lf 8265042150715703230492) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 8707601870102859120652) (lf 7449944167) (lf 7449944167))) (node (node (lf 48929945329673) (lf 3244397) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002857885867424759956) (lf 6715317483540607893520) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206729) (lf 8264952088618760306734) (lf 15101206729) (lf 15101206729)) (node (lf 16040911023) (lf 7231916391796985692180) (lf 16040911023) (lf 16040911023))) (node (node (lf 1368103) (lf 98960543219736) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 783712100156669976) (lf 1548349) (lf 1548349)) (node (lf 16577650887) (lf 9298167929425630068808) (lf 16577650887) (lf 16577650887)) (node (lf 16577650871) (lf 1153029267752779812) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 79790579942186610048679940) (lf 3178789) (lf 7969930285327948841008) (lf 79790579942186610048679940)) (node (lf 90673421184014633310388236) (lf 864785697394393132) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 40136939708425) (lf 1008923970718318616) (lf 40136939708425) (lf 40136939708425)) (node (lf 140752589652184) (lf 7969822176946659196936) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 5435957257) (lf 3490125) (lf 1153049061109858372) (lf 5435957257)) (node (lf 106114751766697) (lf 1135017070347386952) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912724082829) (lf 7379472340983537303592) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781959) (lf 9076590794773249785868) (lf 16577781959) (lf 16577781959))) (node (node (lf 121508719730829) (lf 3416479) (lf 121508719730829) (lf 121508719730829)) (node (lf 12282388647) (lf 6641602564839673528336) (lf 12282388647) (lf 12282388647)) (node (lf 64327403610181) (lf 8265006135112823734324) (lf 64327403610181) (lf 64327403610181)) (node (lf 15906709681) (lf 8560172037099036901396) (lf 15906709681) (lf 15906709681))) (node (node (lf 57727112241189) (lf 116553870237720) (lf 57727112241189) (lf 57727112241189)) (node (lf 12685058205) (lf 918826688060915736) (lf 12685058205) (lf 12685058205)) (node (lf 5973385241) (lf 828743703551475732) (lf 5973385241) (lf 5973385241)) (node (lf 1693418338057388088) (lf 1153040262869221412) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1155211) (lf 3440943) (lf 9076861030542101807152) (lf 1155211)) (node (lf 6936768500368374268044) (lf 819754099167117364) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745161) (lf 7379472334386467536924) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892547) (lf 9002902895471056437256) (lf 1892547) (lf 1892547))) (node (node (lf 14161191059) (lf 3359063) (lf 9076861042636729712710) (lf 14161191059)) (node (lf 16308936883) (lf 138546787237955) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 7896107275837910876200) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976939) (lf 7969885229540465754124) (lf 7449976939) (lf 7449976939))) (node (node (lf 1297071878934036496) (lf 774698305241579536) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 35737953542185) (lf 7527082309176361648144) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510599237829) (lf 7822320307239519846454) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443662547) (lf 6789149506826970382372) (lf 16443662547) (lf 16443662547))) (node (node (lf 57728185999369) (lf 783715955829489692) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115490054320) (lf 819750793317302296) (lf 106115490054320) (lf 106115490054320)) (node (lf 761939) (lf 7231754255613330292744) (lf 761939) (lf 761939)) (node (lf 1139544861982818492) (lf 7231952430489609371686) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 872488965) (lf 3219847) (lf 1153049059096592422) (lf 872488965)) (node (lf 128105521160329) (lf 954870333855924252) (lf 128105521160329) (lf 128105521160329)) (node (lf 125907840344261) (lf 100060793061400) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241820701) (lf 6789140484234552836104) (lf 6241820701) (lf 6241820701))) (node (node (lf 95117487743109) (lf 3522871) (lf 9076734934150581715000) (lf 95117487743109)) (node (lf 11745452199) (lf 900827140743299136) (lf 11745452199) (lf 11745452199)) (node (lf 128107132035209) (lf 8264961085922410414108) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 7231790286609372577804) (lf 15906709733) (lf 15906709733))) (node (node (lf 954862087519248530) (lf 3490145) (lf 1153055659521900632) (lf 954862087519248530)) (node (lf 134702322573461) (lf 864770297587499024) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535388905489) (lf 7527172396562072010796) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980484301) (lf 1153055654421626892) (lf 16980484301) (lf 16980484301))) (node (node (lf 99517413531813) (lf 1134986279256612880) (lf 99517413531813) (lf 99517413531813)) (node (lf 499763) (lf 7822338300747308433424) (lf 499763) (lf 499763)) (node (lf 12618104422856315822162) (lf 963875879145553984) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1135041812513849524) (lf 7969822192339821985828) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 11074183301) (lf 3195157) (lf 7674728336952530599984) (lf 11074183301)) (node (lf 1417261) (lf 864783498371137576) (lf 1417261) (lf 1417261)) (node (lf 98531217785703672605851654) (lf 112155421147160) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510338127) (lf 6789194527430081380360) (lf 6510338127) (lf 6510338127))) (node (node (lf 11745239179) (lf 3293509) (lf 7969930296323065118788) (lf 11745239179)) (node (lf 11215908654132681343016) (lf 1135012667535679552) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1679437) (lf 7896125283639350624284) (lf 1679437) (lf 1679437)) (node (lf 7449927751) (lf 7231871351402665394188) (lf 7449927751) (lf 7449927751))) (node (node (lf 5973155865) (lf 3482023) (lf 5973155865) (lf 5973155865)) (node (lf 1499191) (lf 702640711941718032) (lf 1499191) (lf 1499191)) (node (lf 1008921229187940496) (lf 8265006131814288850990) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16040960233) (lf 8707655917696434176020) (lf 16040960233) (lf 16040960233))) (node (node (lf 88859811120685952352403462) (lf 105564055535640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8389140541) (lf 900805692213133336) (lf 8389140541) (lf 8389140541)) (node (lf 48934106603593) (lf 9298122895628379537484) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986913337) (lf 8707755005684329529380) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 79791760605869320014209030) (lf 3326245) (lf 9076734929752535203888) (lf 79791760605869320014209030)) (node (lf 97318390292645) (lf 918828887084392492) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333745223) (lf 6420223628153316507676) (lf 57730333745223) (lf 57730333745223)) (node (lf 876645) (lf 1153022668803866632) (lf 876645) (lf 876645))) (node (node (lf 9731940489) (lf 3440975) (lf 7969930297422576746566) (lf 9731940489)) (node (lf 12953460909) (lf 954875276826345539) (lf 12953460909) (lf 12953460909)) (node (lf 130306155323589) (lf 8264925063722461151272) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908841) (lf 7674674273965792755724) (lf 1908841) (lf 1908841))) (node (node (lf 120958896808076) (lf 3539325) (lf 120958896808076) (lf 120958896808076)) (node (lf 1107986675685277862) (lf 7527046280379342618640) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 64327135043605) (lf 7822338320538517733428) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248886993) (lf 8707754996888236507156) (lf 17248886993) (lf 17248886993))) (node (node (lf 31338833174537) (lf 117660831105048) (lf 31338833174537) (lf 31338833174537)) (node (lf 16980091037) (lf 783720896249823256) (lf 16980091037) (lf 16980091037)) (node (lf 103971162662587912732344344) (lf 140749300523056) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072701) (lf 9076861023945032040484) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1663115) (lf 3178801) (lf 1153056756349190192) (lf 1663115)) (node (lf 8707709974640019669132) (lf 98961281540148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147973) (lf 7895981168451274506268) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925283) (lf 8707800026287440527368) (lf 1925283) (lf 1925283))) (node (node (lf 46731190509587) (lf 3490135) (lf 8707836094666878156880) (lf 46731190509587)) (node (lf 1482805) (lf 1008922877850550356) (lf 1482805) (lf 1482805)) (node (lf 61028197556295) (lf 9298167911833444024360) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040960235) (lf 7969930265536739541004) (lf 16040960235) (lf 16040960235))) (node (node (lf 1335331) (lf 864780748316999696) (lf 1335331) (lf 1335331)) (node (lf 3825639465) (lf 9297969740255699828752) (lf 3825639465) (lf 3825639465)) (node (lf 119311307415701) (lf 7896125297933001785398) (lf 119311307415701) (lf 119311307415701)) (node (lf 1108019665060905138) (lf 8707610890496253411364) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 92919941079177) (lf 878300893853155356) (lf 92919941079177) (lf 92919941079177)) (node (lf 140750441873584) (lf 954858784151683096) (lf 140750441873584) (lf 140750441873584)) (node (lf 778323) (lf 8559919828922833928200) (lf 778323) (lf 778323)) (node (lf 2097398) (lf 8707691956389057855526) (lf 2097398) (lf 2097398)))))) (node (node (node (node (node (lf 1138821) (lf 17249050817) (lf 7969876236634862157862) (lf 1138821)) (node (lf 101716168335497) (lf 878307490923020316) (lf 101716168335497) (lf 101716168335497)) (node (lf 1614019) (lf 864790088797028376) (lf 1614019) (lf 1614019)) (node (lf 1810643) (lf 6493920521460625080328) (lf 1810643) (lf 1810643))) (node (node (lf 42334217707533) (lf 3195187) (lf 8707746009480191049784) (lf 42334217707533)) (node (lf 34637904994343) (lf 1008905283517022260) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107668906183) (lf 7379481341585722294300) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876069) (lf 1153040260990173192) (lf 1876069) (lf 1876069))) (node (node (lf 83417800140907063963435012) (lf 3359067) (lf 8707908152260916215888) (lf 83417800140907063963435012)) (node (lf 64325255864341) (lf 1008923977362178134) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879407095882) (lf 810742496161595436) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 1071986469458493610) (lf 9076734909961325903884) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1400995) (lf 918813493921603600) (lf 1400995) (lf 1400995)) (node (lf 3825541145) (lf 7379562399781945344016) (lf 3825541145) (lf 3825541145)) (node (lf 9003002018649834406084) (lf 900825483825446976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852433461) (lf 7305703376888051138596) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 7231952435987167510576) (lf 4630618117)) (node (lf 8560118009301034123400) (lf 1008913529384468508) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 117111747289221) (lf 918839882200645656) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305037) (lf 9002749773083725561864) (lf 15101305037) (lf 15101305037))) (node (node (lf 95118293049477) (lf 3522875) (lf 8707908139066776682552) (lf 95118293049477)) (node (lf 1450033) (lf 105558351306816) (lf 1450033) (lf 1450033)) (node (lf 8560262138234951729288) (lf 7896071240443822080028) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 6125057699778824273932) (lf 15906676933) (lf 15906676933))) (node (node (lf 1761427) (lf 3211625) (lf 1153056760107286632) (lf 1761427)) (node (lf 134702591025317) (lf 963849490866044944) (lf 134702591025317) (lf 134702591025317)) (node (lf 12396644407632368042000) (lf 8265060173910305767468) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1957999) (lf 8707601874500905631764) (lf 1957999) (lf 1957999))) (node (node (lf 99517413499013) (lf 92361661374488) (lf 99517413499013) (lf 99517413499013)) (node (lf 417835) (lf 8265096187314162008080) (lf 417835) (lf 417835)) (node (lf 14564384979) (lf 9298113881832055013440) (lf 14564384979) (lf 14564384979)) (node (lf 7986896983) (lf 1153022670682914852) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 4764803079) (lf 3440925) (lf 1153029268558086192) (lf 4764803079)) (node (lf 33538393350181) (lf 1008898686447255592) (lf 33538393350181) (lf 33538393350181)) (node (lf 126457260597442) (lf 116553870327832) (lf 126457260597442) (lf 126457260597442)) (node (lf 12986944728738600517712) (lf 8560081958509419560968) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1140957193) (lf 3260743) (lf 1153035866970128452) (lf 1140957193)) (node (lf 97318524526737) (lf 954873077803057219) (lf 97318524526737) (lf 97318524526737)) (node (lf 59928820162573) (lf 8265096193911231774748) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 6789194529629104635916) (lf 16040927463) (lf 16040927463))) (node (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (node (lf 11437512781245968695334) (lf 6346436645261274316816) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14295916691) (lf 8265105211006091182126) (lf 14295916691) (lf 14295916691)) (node (lf 16040927441) (lf 7674674278363839266836) (lf 16040927441) (lf 16040927441))) (node (node (lf 1035923583082487970) (lf 109964249595928) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 8389107757) (lf 1008892084880637976) (lf 8389107757) (lf 8389107757)) (node (lf 5973401673) (lf 9298167937122211463254) (lf 5973401673) (lf 5973401673)) (node (lf 7852597305) (lf 8781587017975575740452) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 110512261177481) (lf 3522857) (lf 9076770958549554233392) (lf 110512261177481)) (node (lf 130303739125901) (lf 1008900885470511148) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120437257) (lf 7822176177757792567324) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892581) (lf 8707745983091911983112) (lf 1892581) (lf 1892581))) (node (node (lf 14027202705) (lf 3244369) (lf 8560262136579375169606) (lf 14027202705)) (node (lf 12953460881) (lf 1008918479804039244) (lf 12953460881) (lf 12953460881)) (node (lf 130305886822541) (lf 9297969753449839362088) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108608430249) (lf 7305793435686459179020) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 4362313745) (lf 107212047581200) (lf 4362313745) (lf 4362313745)) (node (lf 3825655861) (lf 9297933711458680799248) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726246480931749908) (lf 9298167918430513791028) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153052362330144944) (lf 1153040261795479572) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 57727649128485) (lf 138546787147800) (lf 57727649128485) (lf 57727649128485)) (node (lf 1581121) (lf 918828887084204056) (lf 1581121) (lf 1581121)) (node (lf 1008925627905638600) (lf 1108015258624950299) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 114852565098911132447113276) (lf 7231916401692590342182) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1204363) (lf 17249050849) (lf 8560226090190170095654) (lf 1204363)) (node (lf 97318121808009) (lf 918823944650850332) (lf 97318121808009) (lf 97318121808009)) (node (lf 1613893) (lf 954862082686615576) (lf 1613893) (lf 1613893)) (node (lf 1810525) (lf 7674512142180183867400) (lf 1810525) (lf 1810525))) (node (node (lf 81000834017453136398098436) (lf 3506485) (lf 8560181064089500958776) (lf 81000834017453136398098436)) (node (lf 11142112670088899674150) (lf 864791194952532022) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 128107132035269) (lf 7379508363183486566428) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258149) (lf 9003074032256896827400) (lf 7047258149) (lf 7047258149))) (node (node (lf 117110136283283) (lf 3490139) (lf 1153051260938453072) (lf 117110136283283)) (node (lf 93091568025198314593337364) (lf 1135030264486920288) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523156041) (lf 8264961094718503436332) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429788191944845393964) (lf 9002983962463372509196) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 24741763391493) (lf 954842291477438480) (lf 24741763391493) (lf 24741763391493)) (node (lf 106115288703145) (lf 7896071233846752313360) (lf 106115288703145) (lf 106115288703145)) (node (lf 9003002017000365523092) (lf 9298059838636526469184) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706483601589) (lf 8707655926492527198244) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 9463472261) (lf 3293449) (lf 8560118009296671146032) (lf 9463472261)) (node (lf 11745468587) (lf 774711505823563816) (lf 11745468587) (lf 11745468587)) (node (lf 8412634141899923931268) (lf 1008911876090232856) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353237) (lf 7231871349203642138632) (lf 16980353237) (lf 16980353237))) (node (node (lf 6346382602072256233604) (lf 3440961) (lf 1153055657374416952) (lf 6346382602072256233604)) (node (lf 35737416622121) (lf 954870336271843392) (lf 35737416622121) (lf 35737416622121)) (node (lf 5302231115) (lf 900805692616146972) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 7305649320498383061004) (lf 15369543845) (lf 15369543845))) (node (node (lf 3825410069) (lf 3539307) (lf 1153056760375722092) (lf 3825410069)) (node (lf 134702322458773) (lf 6346382602065745772560) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206733) (lf 7084360467899201519662) (lf 15101206733) (lf 15101206733)) (node (lf 1958123) (lf 7231871355800711905300) (lf 1958123) (lf 1958123))) (node (node (lf 8412490009117514285188) (lf 94562496643096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548459) (lf 9298167898639304491024) (lf 1548459) (lf 1548459)) (node (lf 135804116164807) (lf 8265060189303468556360) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 8560172045895129923620) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 40133852274697) (lf 3178785) (lf 8707755012281399296048) (lf 40133852274697)) (node (lf 59926403915789) (lf 783720904101576748) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453701) (lf 963886874261880856) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345441489) (lf 7231952413996934955016) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 5435957261) (lf 3457353) (lf 9002983993249698086980) (lf 5435957261)) (node (lf 106114751783057) (lf 1008916274136809539) (lf 106114751783057) (lf 106114751783057)) (node (lf 100344827939109294114947084) (lf 9298167905236374257692) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577847527) (lf 8560081960708442816524) (lf 16577847527) (lf 16577847527))) (node (node (lf 103914386137229) (lf 3219847) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416639143) (lf 8264898028930557345808) (lf 12416639143) (lf 12416639143)) (node (lf 1744981) (lf 7527136372163099492404) (lf 1744981) (lf 1744981)) (node (lf 16040730801) (lf 1153022669609173012) (lf 16040730801) (lf 16040730801))) (node (node (lf 26940786663461) (lf 5235040280) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953559197) (lf 819747494782369816) (lf 12953559197) (lf 12953559197)) (node (lf 53332287332377) (lf 738671711003901972) (lf 53332287332377) (lf 53332287332377)) (node (lf 1693418338862825528) (lf 8560262117887677497380) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 109962438189188) (lf 3506477) (lf 9076843016143592292400) (lf 109962438189188)) (node (lf 103915460010125) (lf 864786796906020910) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333810761) (lf 6641602571436743295004) (lf 57730333810761) (lf 57730333810761)) (node (lf 1876131) (lf 7969885227341442498568) (lf 1876131) (lf 1876131))) (node (node (lf 1204243) (lf 3424597) (lf 1153040265150922822) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 117653516173379) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707800064226900869260) (lf 7527136365566029725736) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638012073) (lf 8707745985290935238668) (lf 15638012073) (lf 15638012073))) (node (node (lf 6509764625) (lf 756694357259911184) (lf 6509764625) (lf 6509764625)) (node (lf 31339772715033) (lf 8264925050528321617936) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311307530389) (lf 8265006136212335362102) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153051262549885104) (lf 1153051256911921172) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 31339370061833) (lf 878294296783290396) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197728441) (lf 1008900880973791256) (lf 141300197728441) (lf 141300197728441)) (node (lf 123159866687688) (lf 6124949611188743929864) (lf 123159866687688) (lf 123159866687688)) (node (lf 1153060609204256956) (lf 8707655927592038826022) (lf 1153060609204256956) (lf 1153060609204256956))))) (node (node (node (node (lf 1597587) (lf 3162371) (lf 9002983976757023670310) (lf 1597587)) (node (lf 101716705222793) (lf 107212853329948) (lf 101716705222793) (lf 101716705222793)) (node (lf 97926681115941660810297348) (lf 864791188308672536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510321693) (lf 9002677715489687502856) (lf 6510321693) (lf 6510321693))) (node (node (lf 95118293049483) (lf 3424567) (lf 8560226100085774745656) (lf 95118293049483)) (node (lf 11879702695) (lf 1008913531129298998) (lf 11879702695) (lf 11879702695)) (node (lf 128106595131529) (lf 7379517370382741323804) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564549) (lf 1153055654153191432) (lf 7852564549) (lf 7852564549))) (node (node (lf 117110136283269) (lf 3408225) (lf 1153049062452035672) (lf 117110136283269)) (node (lf 134702591025331) (lf 783705503086870544) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535523123217) (lf 7896071249239915102252) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980484325) (lf 9003074034455920082956) (lf 16980484325) (lf 16980484325))) (node (node (lf 88255274414894044227608610) (lf 1008885487811190800) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 101717040857256) (lf 900799095546380304) (lf 101717040857256) (lf 101717040857256)) (node (lf 65426915254343) (lf 8265060184905422045248) (lf 65426915254343) (lf 65426915254343)) (node (lf 134705544077493) (lf 1153018272636338212) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 10000375941) (lf 3522827) (lf 9076626843361478115376) (lf 10000375941)) (node (lf 15772016811) (lf 810740295393411107) (lf 15772016811) (lf 15772016811)) (node (lf 47834058006599) (lf 954873077803057176) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353181) (lf 8707610875103090622472) (lf 16980353181) (lf 16980353181))) (node (node (lf 7527046286980775231620) (lf 3195205) (lf 8707755023276515573828) (lf 7527046286980775231620)) (node (lf 26941055115281) (lf 1008911876090257472) (lf 26941055115281) (lf 26941055115281)) (node (lf 13758980235) (lf 9298059818845317169180) (lf 13758980235) (lf 13758980235)) (node (lf 7986815079) (lf 9002749775282748817420) (lf 7986815079) (lf 7986815079))) (node (node (lf 48932092846101) (lf 3309933) (lf 48932092846101) (lf 48932092846101)) (node (lf 9002839869819446395028) (lf 7084252365015470014480) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085524113) (lf 9297969756748374245422) (lf 123709085524113) (lf 123709085524113)) (node (lf 1958063) (lf 7305703368091958116372) (lf 1958063) (lf 1958063))) (node (node (lf 30239724216359) (lf 107214463729688) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575925) (lf 810733698323546136) (lf 4362575925) (lf 4362575925)) (node (lf 1108004270019068102) (lf 7896161338824648720460) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1112522164304265398) (lf 7674737337554715590692) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 79791760533807327459983364) (lf 3195173) (lf 8560226095687728234544) (lf 79791760533807327459983364)) (node (lf 90673421238059478307651596) (lf 864785690951942188) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933703852103) (lf 1135024762163740696) (lf 48933703852103) (lf 48933703852103)) (node (lf 140752589652176) (lf 8560117987306438590472) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 44533509398537) (lf 3539277) (lf 9076861041537218084932) (lf 44533509398537)) (node (lf 97318390276241) (lf 112161125417036) (lf 97318390276241) (lf 97318390276241)) (node (lf 112713566560397) (lf 7527046293573482151976) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781927) (lf 1153018271025725452) (lf 16577781927) (lf 16577781927))) (node (node (lf 103364630315148) (lf 3441021) (lf 103364630315148) (lf 103364630315148)) (node (lf 135801968418983) (lf 6715389541134645952528) (lf 135801968418983) (lf 135801968418983)) (node (lf 48933972254741) (lf 9298023803242437673012) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248919761) (lf 9002893894868871446548) (lf 17248919761) (lf 17248919761))) (node (node (lf 31339370061863) (lf 116561319460888) (lf 31339370061863) (lf 31339370061863)) (node (lf 16980091061) (lf 92364211552280) (lf 16980091061) (lf 16980091061)) (node (lf 6510288969) (lf 140747421474836) (lf 6510288969) (lf 6510288969)) (node (lf 1693417238545760312) (lf 8707908128071660404772) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 11476770955) (lf 3457327) (lf 1153051258790969392) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 864790095440904244) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99135164195684672269221896) (lf 7527046286976412385308) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892515) (lf 1153030365385375752) (lf 1892515) (lf 1892515))) (node (node (lf 1466515) (lf 3408215) (lf 1153051260267364422) (lf 1466515)) (node (lf 12282388627) (lf 138551552344142) (lf 12282388627) (lf 12282388627)) (node (lf 44535523139655) (lf 8265060171711282511912) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742795) (lf 8560181039900245147660) (lf 7315742795) (lf 7315742795))) (node (node (lf 1297089471120080912) (lf 878296495001272336) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 35737953542169) (lf 7822230214356251344912) (lf 35737953542169) (lf 35737953542169)) (node (lf 134705007239381) (lf 7896107283534492270646) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443662515) (lf 7674593222366639472676) (lf 16443662515) (lf 16443662515))) (node (node (lf 89464347826477860678565896) (lf 783712101566103580) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1153027620096901296) (lf 864786790262095896) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 761931) (lf 7305541231908302716936) (lf 761931) (lf 761931)) (node (lf 17249001711) (lf 7674674288259443916838) (lf 17249001711) (lf 17249001711))))) (node (node (node (node (lf 1409359877) (lf 3350935) (lf 9076861025044543668262) (lf 1409359877)) (node (lf 6789194545579406164104) (lf 963859940924637212) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 112713432342661) (lf 954863182198259736) (lf 112713432342661) (lf 112713432342661)) (node (lf 8389369933) (lf 7674584199774221926408) (lf 8389369933) (lf 8389369933))) (node (node (lf 112709673787525) (lf 3359035) (lf 1153035866164822072) (lf 112709673787525)) (node (lf 131403384971431) (lf 918839888039215168) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906121) (lf 7379562406379015110684) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 7674512144379207122956) (lf 16443580645) (lf 16443580645))) (node (node (lf 954862087049461892) (lf 3514795) (lf 1153056759033544792) (lf 954862087049461892)) (node (lf 103916265447589) (lf 900799095143333904) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750395921) (lf 900814488709169196) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980484269) (lf 6125057704176870785044) (lf 16980484269) (lf 16980484269))) (node (node (lf 95119098552453) (lf 1135014318145765392) (lf 95119098552453) (lf 95119098552453)) (node (lf 499755) (lf 7896125277042280857616) (lf 499755) (lf 499755)) (node (lf 12618104419557713788998) (lf 1008911876090347584) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1103514964915290292) (lf 8560118002699601379364) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 7969876242132420296752) (lf 13221666949)) (node (lf 26941055131685) (lf 918826693899681832) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217821732469624815622) (lf 954875276826345496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6376054863) (lf 7231916385199915925512) (lf 6376054863) (lf 6376054863))) (node (node (lf 1433745) (lf 3342661) (lf 8560226106682844512324) (lf 1433745)) (node (lf 11215841098488869093392) (lf 1135014321366990912) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 59928551710789) (lf 8265060165114212745244) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927719) (lf 7305658327697637818380) (lf 7449927719) (lf 7449927719))) (node (node (lf 48932092846089) (lf 3252619) (lf 48932092846089) (lf 48932092846089)) (node (lf 65424767508519) (lf 7822122127965194256400) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 8265042160611307880494) (lf 1728595) (lf 1728595)) (node (lf 17248936173) (lf 9002803822876323872788) (lf 17248936173) (lf 17248936173))) (node (node (lf 100617059377319) (lf 105557613084696) (lf 100617059377319) (lf 100617059377319)) (node (lf 4094074925) (lf 918820090991050776) (lf 4094074925) (lf 4094074925)) (node (lf 5973401685) (lf 9298167931624653324364) (lf 5973401685) (lf 5973401685)) (node (lf 7986815065) (lf 1153030367264423972) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 79791760605869320014209028) (lf 3162407) (lf 1153035865627951152) (lf 79791760605869320014209028)) (node (lf 97318390292621) (lf 918841537910636588) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933166964745) (lf 6641584557038233780252) (lf 48933166964745) (lf 48933166964745)) (node (lf 942181) (lf 7305793433487435923464) (lf 942181) (lf 942181))) (node (node (lf 11879456909) (lf 3457359) (lf 8560226107782356140102) (lf 11879456909)) (node (lf 11879686289) (lf 954875284275494988) (lf 11879686289) (lf 11879686289)) (node (lf 114912724033677) (lf 7084360464600666636328) (lf 114912724033677) (lf 114912724033677)) (node (lf 7047028777) (lf 7969822179145682452492) (lf 7047028777) (lf 7047028777))) (node (node (lf 990895282651824268) (lf 3383707) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1515577) (lf 774698305979777040) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632900) (lf 7896125296833490157620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248886961) (lf 7969930269934786052116) (lf 17248886961) (lf 17248886961))) (node (node (lf 57728185999399) (lf 123156241842200) (lf 57728185999399) (lf 57728185999399)) (node (lf 9298023808193998979228) (lf 810742494416699416) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123709622509781) (lf 140749837393976) (lf 123709622509781) (lf 123709622509781)) (node (lf 14020088513050675347548) (lf 1153051257985663012) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13624500363) (lf 3211569) (lf 7305793459875714990136) (lf 13624500363)) (node (lf 8707709976289488437388) (lf 954862087988478004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 110514274869385) (lf 8264916049926136627228) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990851) (lf 9002947931467330224136) (lf 1990851) (lf 1990851))) (node (node (lf 29139004497941) (lf 3539287) (lf 8781623070961850581072) (lf 29139004497941)) (node (lf 31339638579237) (lf 1135023665269669972) (lf 31339638579237) (lf 31339638579237)) (node (lf 61029271330887) (lf 7084333445201925619756) (lf 61029271330887) (lf 61029271330887)) (node (lf 15906726091) (lf 8560226075896518934540) (lf 15906726091) (lf 15906726091))) (node (node (lf 303139) (lf 864770297789153296) (lf 303139) (lf 303139)) (node (lf 3825639449) (lf 7084369458605781860368) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771093) (lf 8265060179407863906358) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 9002758795676143108132) (lf 2007157) (lf 2007157))) (node (node (lf 128104447402149) (lf 819744752848519196) (lf 128104447402149) (lf 128104447402149)) (node (lf 565315) (lf 963865983540641816) (lf 565315) (lf 565315)) (node (lf 778267) (lf 8707493781512778776584) (lf 778267) (lf 778267)) (node (lf 2097390) (lf 9002839861568947552294) (lf 2097390) (lf 2097390)))))))
set_option maxRecDepth 524288 in
private def p36841 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x419e31286270865097e24a84970922019492a92710cb2101c8fd927307b2419c118926d24c2494c271925704be1dba833c3d92272101c833925309c610cc357827d012e469400c5067880e419a939d27302e649d60b789bca4e72ad40b689dea4db0ebc926926d23f603c40ad506787b2419c0ae527185aa49be1e683faa4db0ebc16a83faa4ab019c92a823124d708bc06148a7875622cc4534897928e225a934c4070d5610cc318858502b5499e26b84e524cb03e43065255a4aa0f3416a873f24c709dc108916ea4c31abc20391390866496c92cc63102b5495624a8491080e019492a925107b2057492c916b20cf419c1d9525b880e1abc8ee810d0865496692883d902ba025c0ad9139080e493407a84bb0c19495639f8495092e1244203806500ce494c92a84330cde0b64357925924be0f4c3fb925aa4bf09dc13f82310161496e81b8395024a0064926807504f14966032840724a6495421986af0cde1aac3338495092e12441ec827704fe0ec4926822f02a20ce492d9258a4bb497492f817318b2304c3c48c50a4bf309c28f8c2ea4bb05bc0b68da51aaa1e246d6525b824a0e5292cc22103960d6c81b525784fa49340788156a4ab44e431391faa4a718c431291faa4a3194c8fdd1fb02e605bc0b48bbaa49f01d4058509d8a8a1df2833c09702b603cc00c5037a13a036481b9066a49b061c1188018a45b011c916524ba27e046219fc33f037549263629247880210f20ccc021033149162008049087d490e17883b2a48300fc08d523f924220a291ec0f90b4e153291dc45b245148e60968b109753081c36981c696fb2ea45be878316ed2ea63c28787175106660bf845b03a601140cc805910ae48de4a7882a910324fc44052358ad61832919c6e1037248c6490892491d3244c474522f929a21f2914d22124520162471d21511c548b6200843d00b248ae4609229929a20a2913c55f244b255c477c94711dd488e2038495006a10c2910c4010302217c46081bb0f5210fa90fc373070a35a290ec3e307d525164ab87d1104320844a2521b877a1f8290cc6150fbd485e1ff84148877100421d5215929a2302909c17f03311f863ec87e0a423033406c8efea41f031c06a80d31d951f7e3ec87dea41b0ffc34684650829482e0a48bc2a41304c42ab8c508eeb1dd4306520786061a3c014819a817303c408d40b5816a001c05c52058c5a106c27652038f6a1ff23c5c7910f161a12900c3c70e161f928ffc80d0ffa1b3c1e886290fe61bf409151fd901a1ffa8fdd1fb178e059c61751fb82c205b465451f98c661fca091c7f10fe61dcc3528684823b04740048122a3ef060c01986ad064e08440d851f5807e10b240ec005103a206a8f9c703097547c603c84d5016521064a38840a3df10242da86d5089541be2da91e6a0cf418481787c320dd40de81b902d0f82419a81bc7cb0f7e40da8f6c6a1085547ae0c2834f041207228e3c68f0331160620491c68ae315c42c0860ca3d306143668205038d479e1ad91cea3cb1b548f1c77306a61eda2bac56b0aea18328f0c2f90765442e31684f086bb0bc41ae5103807e047a84ed103212a425c3df909ca207440c87d87c32215440e3e587c12205477e078812aa39b10248e651dd880e060c0208018a3b7150c30651d986360cb41d951d788fa4722271c6a709c610ca41ec94f107947563578041085d474e48988bca3a3253c42b51cf8ee61eda8e6c5ab090211128e5c48323931b2c8e051c78b56120422451c581e60eca42ec03d065e047a40fc81f10b9465e8cb8416920724e448150798d6a1adc83c51c3881211128e0c409088d46fe36886d9054946d620491b4a37b067c00c51bba33225428dcc1cb0da646de36b8800a36b1b6422351b38dae07228d8c185039546be2948652a35b18ac89b48d991b2257c48a51ab822646a60868018a34f18b42c451a581ee0eca8d1c40908954686204919f8db2112a8cec3cf07f520fe41f8108a33720244058d96a333257c46c5197821222ec49c883e926b24fc49a48918ee61e62413c82711214656314919387ae1fca8c8c94f116d23d636c81c891bf257c47a48239046237a434c95510d1463e8a08916a31b23d44af895091fb247c47e518b904223e28c4c8fd123e226a8c3c897128e23728c2c63523070f3c0ae5181917a244c42d51398c6a44e2423c88d128e211a8bfc63722f545f645b894f124d1f363eb833f0f9945ee1ee815ca2f31e141e187e2a2ef22344a38956a2eb208444b8344a2e708bc15251719096256a8b7c3cd07e9459e1e09166a2db02a40ae516b830e06241d95169845e09ea8a4c7d92291459e3ec86230f0a1f8a8a5c3e1229521164aa88449077454c1f54825904a20ea8b2c19d07a609d28b1c8ad11172554445516188161034306515f85da0c3a8aec5bf0a82158a8adc5410b3945661789157845e0f4c1d951558fb20de43c283eb0fc2454e8a088aca2a345440b1816d1671454658f81671779453e0ae815907aa047a8a6c293074e0d128a5c2ed0689452631187e2a28f1aac2184921929a217a458c827116121ee413887a90332064490866490ef24f443b487192be21c28a2c0f10031450e2a1858aa28325544a945f78bee141a89fc38f227b0f2c1fa513b87a609da89cc0ad226f0f640ae484b904a212a89ac4b509d5) (ReplayFast.packedGroup 6 0x3b44aa8081106601ca96cd2d91f961b049108f77030a1b340e482051f124b6e1f486cd030a07241028f8903960a0416052d988021b2496a85ad1eee1edc0c086c50ee2199437a92b8a5af153c2be84171f554b56366818506b6072c1408fcd0fee3f1c37a86bd0e554b4600d8023003e4b423d5cfcb0d8a0604200882b106220bc4a788a91226248c4658863087e06ec3d586650dea3f1c969c7450ff94b467918fab0afa101c35092c3892610c294bcfb71f8a3f049618f9b252e4b3e7bb92cb8d9a47aa94bcfc11f6e4aec02392cb1f124a5c966c6c90d8a0604200882b106220bc4a788a912261d2449188cb10c63f1c95e86f50ee21992965c6c50302011c09d805d259320bc489886303724b1e14492c59f8e1d147e652c3808e04fc3e187c900ba3f347e58fc9106220bc36487731152244c4658863257a3ddc95fc35b257d4b063fb8fc6a57f10043db87f70b263f1c35e843ea57b10040c086c5037610fc19e85930f6d4aee7db8fc1008e3f2c95a88c1129a20a494b52b99f8e4ade3fb8fcca56b10043608597087d4ace10b8070a5632534957c9250dc14ab6355857b08614aae02d92a9906222a449686e0a54f464446152a59152232a951c57f0652047a950c3f31f994a7e3db86cf23f94a7648988628b4f169c306529ba42a249294cc3531f954a5e09d805ca52b031400f8f2301e2008c7d584072506006c0698f8900ea00640c48187076609b61369293829e49c2948c28903714a3e1ff86970aaa105a946c7c91f914a2e3b986ab0d094a262ab8416a50f1aac2bd9222a28f101c8a352858d1a3eaa941c021003a3ac2940c913105d49fe01780dd24d949f634f86f0a40f05fc90344438812110a19dc21d093e01c219bc33b075a0cda939c6250ca549ae2d48442a4c700bc034525d86ea3c1a928c183007206aa783c3870706301a772c0f102311e8e31285e50ca51e763d1866b0f393b560078099229d3b2e314853512a7203c32b486d8fb2187c04392010e16156612b84e392b20b2e49e886c84bf1e143c38da682ab0564078914e82a701940338491092e125412f82cb0ab2085c0a9865907e2498a0a9c2e323f60f541ee927302aa054c8fd840702b218c431a84e308661aac76a80cf24ba3c3c7728f071e2d05568fd9273080e0552149c22d05251566165825f092a11fc24b849100ca019c22681cd24a2254c2ac4d098d5e06ca42bc35b06a608822acd1fb07aa0f74939840702a615640aac15500ea006405984d724c915668fd840702b218c431a84e308661a1c35586af10ae1564067925d1da515667658f3920aa416c82c8f890ab20c241278d0882a7101c078815300fa006242bc0cd10ad054e1ea8153023e40de2b9860c92a70f441e783cb12a649ac3fe4953879e0f2c1e883ef206d21ce149895312aa21ca81bd03724d749a4938926aa4f31dcc3cd52698ee61aac3cd5263875a194c31586250c52419c1ef86ab0d5e02e419b5251892a1244767505d824a03dc19c83949dfb189c329485781b2215c77e8eb11e023a7c782824b026215645f542cb892212541658ecf90121962165c25f092a125c248806500ce3b3c10b905d24e2417492882cb24e6101c03a82950166498c00c5251a4c24172908c8d112aa236a82ed05d05c647ea8e2c5cd17854426454892ca0bb101c0ae86310c6e18d427192691daa033c82e91091dbe1f147725109819e44243e38f16a2133c1c3e38f0ea0bb3b847858f111e0f04f43228bef18b21c2c6214ed59daa442487d87c9212d3b5676a91010f8e425276ac7cb0f8a426a767c49508fe125c248840700ca11340e691c51d9e3b540ab815d0c6218d4271926908661a1c357925110af03349088eb11de63c0435c817f04961b84493894f10ae065c17e927a9dab47ec1fd913f20ba03349088efd0f8a1efc7828f070d563b5282ed1fb20ae415492887bf0d56417476ac77310221e6a767c0cf01b23b3c766927923f60fec89f87c50f7e3b4c76a86ab0ee61e6c3f4927ca4f3057431a9278a4fb3b3c3b4876f0f7e1fdc76a5279819e03647668ecf24d249e293dc0f1023d49ae93580cf01b23b3c76692798f8a3b4a935d251019a484477e87c51e09499e37e8724a4c301d406151c584be125423f806500ce101c8e2927300ea02cc9338018a38b44fc1fa838d24c249ac93c926d227e106c272815b238a047a93cc0af24ef003c095526ba4d649c603a80aea4d749ac938811f02b6181c2db916b07661dec17d5271883649b603a80b2a4d7003c059926389ca47140ad5261880e061c03b8019016602bc26b84e502b603d4306525f90160fea8d2c10d24b1097e8d282d504be125c248880b0ed9495e36b81caa4a7203432c5251a0b6415c3e29054a34b1254248840700ca019c8d29253075e0f6492886250c4e419c27186af249e0b6413c5253892212548d2806500ce101c329862b0c4a189c83384e30d5e497c16291a9818608c403a827ca34b101c03291fb22720f648d2925309c610cc357925700ca101c8fd913900ce469492984330d5e138c1ec8097235249ac13b51a9a3f6025c03382c5018546968fd83d924e6101c0ae815b012e451212fc4950922101c032825f0cfa19a48d2925523f644e41ec84330c6205740ad8097235149563299067880e419a8d2c25f0dfa1c1416a83cd24c5)) (q (ReplayFast.packedGroup 6 0x4af464352d78d8a01240c086f9037a4af614482a91f8e4af404752c78b264a9e2f785ed0c4a4a96404865690373f0c1028e1f0d2e08747db881b093e125c7e08fab254a01a40048031005e3c8c7588557164a4a6459385430b1218b459084c90d214a662c98597253204aa952cfc3040a387c7db86971036125c7d5849f1f82087406e92a501c63e22952d2cb1eee1b140248eb1004e1004952839707320f2c963832925823f2421f92a7251d4b1e7588f2302ae05245d88bb9036e02fc5da52a580924b1c3628181067a0d4c0de8fcb10ca4a9495a481b843a01bc01a8031005e3eac7918eb10f5605247e08bbd0aae05643188c368f573c8c7588149177a0564318862b0be11b9e20384308d2f3edc7cd86970dce1eac40d52bd899247ae39e8fc4903701bc018812f1e451b9e7cd820b1eee1b9c3d5c49f027a3f02373c1cd1f361eac03086e701ba04bc09e8f231f82199407885f1017218ac8a747ab80d60dcc1c2837f00624bec5c046e780920374758812f027a3c8c7e080f10dce1bce37c805f067a20cc7e546e78d8a0124200886110ca253c45488b7119610fc2c985ed25ae15f40138faa8d2f1bcc34386970dce125c8f546e79f361bc4366930e8d2f1a1c7cd820b04363ddc7c487ab0dce127c24b80671f823eac4b389630d261a5c3e18fc51f923f2c3b986850dfa1c047e38289054a2c5a3d5c21b25fa4c0a379cf9b1f6e100440d92bd261a127c24b8fc11f561eac7bb86f325c54c2631881588de73ac40eb89ab13521f243e18fcd1f923f2c34f87730d924c2434288bd0ea21bcc4898fc5126e0934264870c8f57127c7e081850d9a1eac0e4530da61a4c3e7bb8bd303ae4b8a986c1850d9a0724378835b0d3e3f2c985c7bd1f914af67588f9b08020734105821b1eee012498186e7093e125c3768fc11f561f243e18fc91f9a3f2c3b99309117a22d4489894d10c6230495e5309804e105420b84c90a9e4c1e3f48fc4a6073ac49818b1ea60b0f3c0ab530380c23e6c7c483e9184a0fd489f83cf177a3b940a48f22a5f72dcc5c382f107960cc240dcf9b1f6e00bc97d81cd10363ddc0eb8f8901d201a240dcfb725f607347cd81850d9a0724981849f10354c0e0e69301805e037403652fb9f364bec7bb818100921b147e6875f0e8a3e247e383e9051206e4160922fa45e217a97fc80b07f94bf606e8b1ea5f700bc0c2820b0d9a07241ad8fcb00de127c3e18fc0a5eb1b3410592eb892e4baa102cfc325ea081297cc353025548de203803b246d19962be857f0cca3eaa190c32107354bde2bf879ea5eb034c97152f3852a0eca18ac321062a0eca978d29700bf060402f52e78dea1c32972c0c501854b3e3af87490ffd4aee01b9144a3d30a5c8f4529d8502030a94bd29d119148de273842ea453139494b48338b5a04aa2f3c55d1f9108167e185e70409098614a826100f608ea2f3c5e725ca179c36692cf106547ae7d586930d2347ac7e246658d2e3f22330c0472569072e140833d03950d5e1ab83b28bcf47ac7e286931f56101c2f386cb246d179e32d8fb7008e179c36686c91eee3f2c95d92d12451179e0238fc50d263eac3488fc90d0e198432d85e71f824b9c41888a911964ad47e587730cc94b9e09d805c8ccb198432d8831105e22a448988cb10c610fc95e85930cca3dda2f3c047080e012c96884930af61b0402c843123da3c8c418803b11523ac4465843f0b26179c31381590cae05243af80ed167108167e192e704094bbe0c281c8a5db1b2c23e92eb8d421bc2973d2cf25ce3e6a974c58506521e7a973d2cb25cb3ddc0ec92e39f124b863af8fcca5bf0ca496ec12d1e454b6e03a80df01854b6600780b6a59f07340ee81ef1eee3e240c286cd067f0a5c0e3405f8d860cfa02ec05d0002017a966c35103914b0e1ff8023082d4b062c991de840b3f0c8f582048d83101c36047e98ee61fa43cc51eb8ea23f32332c35b0f6d08167e18fc50cca1bdc7e082051eee01148f58f9b258220ac4a788b7239211f47d583ff0046105c20a928f0aae153c2648fc91e463ac4194803724f54b06365840900ba016409a801b00464a0c7918fab08fa1a84218842f0892150c2c1929789ae18328f5c6f71f82011409f805d1056253c45b882f1226218c02287c31f9a3f2c8f5833d0b6a4a5a8f5c18103761afc96042058d960814419d1eb1f3508160c2883311ea08147c486f71f8204fc36591c108fa3eac011805f105e244c44292daa52f1b2c20484490f6e11f43b98fab12463f2291bc47d088d270e91b88b6934f053c090492380464a3a419c6f710373f043d5c7c306b63f2a37bc6cb0812121c22346659f8a3f0c7db8047252e4b4402c882f1226218c37b833d0df23ddc332834f1f3519963328fc28f4f0fa416046c1807e4b0a332c04725a20164417891310c61bdc19e86f91eee20c4454893b119620ac4a7892308024b547e586c1087e3f343d381391036269c3d5866490371eac33286ef13851eae37a87451f8d1be60c086c503751bde02392d100b2012c4178913110a20c4454893b1056253c4918829129a4b647cd86f70f564b3a37bc82f1226218c41888a91276232c415894f1036248c2008dd90d924b542d68f770f6e04ac0c086c524924b343b8800f01de199421f81b9000a1bd437b86f90c7e0a0428380c311b6) (q (ReplayFast.packedGroup 6 0x387c04681510dba03c468384a50afa00fc08f83291f924be43dc8fca9a0f011c046846103e617b42be8d071f56034c01180589f87023423081f32532341e0c08047011a118435c81f3054e20bc4148913129a218c91086f903723f2c19e8289072e0e647e383cb0fee0fea442c7730d564ba22f3c2c11eee387c7db8047011a118435c840103e6179c2d685931f964bc421f45e79c3e3edc0a8808d03e61b742f384a5011a1f1c3e08fc91f963f343b986ab0af61e6440785ea8bcf0234230813917a50b067db8e1f008e023423086b9080205440f981851a0e3e6c2f38593087e23244898885069e0e640e183e70502034c160487d8dae4b322f3cd071f363edc70f808d0dba179c43e84a49a0f3edc70f8139008e0234230865f0f8e1f047e48fcb1f9a1dcc36b92be92771b5c1a8872da39e1cb2499c7c11f9522f604686e10f8e1a1c3448fc9260e3f32443cf23003e04b402d4151854e023436e822302a21eae20486d90b56112a0a8c2a7011a1b741148223030a387c0f98fb708021ae423080470bce129420387ab10fa164c2f0843f11822534414812d1e4603c401f80d30172006402c928302a201e42d3487d8f560d3c386484f883617aa3d5c407008e023423086b908020d3c0f9865f087e164c095800f001203c407c8f23003e016c418882d115224fc496885101a61eac2f5864102ee05247588fcd0c96183426b84bb0cd210ca3d5c08d0af61cb67e4870f8d161b822f3c047011a118435c8401069e06140f985e70e1a164c21f88c1129a20a40968f2301e2034c02c801b00463eac203857d085a00642f880b90c4e3b52386c12b01e24b722f3c047011a118435c8401069e07cc32f8c19138e10fc2c987a90bce17bc2f6812b1f96189400480f90dae1edc8e7860d0b1e19ac3d584d7085d1bce06980588d83023423d8fab0d1a1ade22686918d6e1b82332d1091061198e00f92aa8bcf179c2f6465f811a11840f988c1129a20a494c45e7811a1184200854f0afa19947d58023082e15be4e1805a888f48fc02a44318d960a2e22691c0840b15bc306417b881216d4224408d9f8602343658409040a113422341338c5a162a046cfb7040a11347e1808d02663f0422f84511c3e3eac10e803500dd04ce09992e11f8504ce2008205089a3f0c7c48133043a10e40378f23006a00bc7d58eb102f60a1636386c9100105ee102844d1f861bc4343869d1f8a0934264828b117a244c49b870d0dea4b12099cf89040a3f0c70f804708aa4b447d581cb1e4604cc35986cd0d8e3ddc7e3818103b20a240dc885f129a20a40698137825a0152099ce1f1f12034c7c48e1f1f86081422684551f561a8437882091eee1b140c081cd03963c8c9688047025a4b2402a408d9f6e3f0c09992e11f8608147e084511f561a84226840708be387c01a84311f36179c102844d1f863f042288fab1f363c8c09b8f8908be387c01a808d1eee01ac06280dd050a3ac444183e9029224e442985d702f5179e2c2928c82673edc7e192e1026510e6018806e85df1cb443288a91275072e35081ca85171a847d586870bce00ac20c4133811a04cc70f8f771f363e240eb8205089a3f0c14580f10d2e0bbc42f894d10fa0a12177c0490de50a2e04681331c3e3ddc7cd8f8903ae0124102844d1f863c8c1458fcb00be217c4a6884f10fa0a14035802f1d620fa40978149019a05d2145c5ad254d0a160eb80c501ba3ac41f482c105860a2412691eb1f8d04ce7bb8f9b1f12075c0248205089a3f0c0258455043e3eac20386a10de21b1c3648fc71f960a2402f885f129a21f4963843107d200ec16080c91d6102367cd8205089a3f0c0c286cd02663f0404680470872387c105806f23d21bc40e3927d006200bc7c4869d053a3f2479183371d623f1413c8307049a341a099c2051f86117c2288e1f25ea3eaa046cfc325c23e247e18f9b0d223f2c046869f261502367e186cd1f36081422686f10416387c22a8fab011a04cc79181cb8afa1b02046c4071f86081422686cd0de2082c70f92d1039a06147cd92c7086247b401d84bd1d62032402a882b105e253c48989331072221c44283e90582072c3de8ddb1bb23f343a887451f8a3f1c37a824d0e1a1c3c15f808f011a0b0c32f866307920a2c142914900060de44a882ef113f257c44f83aaa58f4b1c7cd46919f861b340c28205089a16b41ad81c9039a082c70f845525a23eac069869100aa04cc2f6857d1e451a4641888a912764b5434852c78af64c2a95ec66524463eaa94cc0d300b91cae43288a912761caa2f3c6a10d3e179c7d54c87a5723f2a34bc03100d5081634b82051c3e3f0c0629299190e01a294cc0c504363e2494c86ef00d54a6601780cd1d61321e0178eb1019a4b8a34bc2051c3e3f0c34b8c6388121b2c24584468b23061447a458d8b1a181c2c8481b9e463e6c7e48337060e302234bcfb7040a387c7e18697043a206c9658f7718c6127c24b8fc11f56321c034803102623c8a643c6c50092100403181311e4603c494c843f1186253c45b80dd1d62009c9478fc906523b941cd811f0c62460a631c21d00de00c47918c6302623f02631d2cb1eee087403880e31f1201bc0178eb100623c8c01a8fab00361b14024840102924b1c21f88c31192253c489883910c64b5c19e8397073202fc1e5815718c6) (ReplayFast.packedGroup 6 0x218493581bc905f0234346805f116e10540748eb1099220ba935c28100be038c92bc07b018524b60c0808d0d7224b40dd523380be02341cc8bcf0256076c0048f8905ce01a2225c181011a1ae402f81cd042e3e242258fc90d161ee47e592b71f8e48c61449232a3d748c4370444b80be07347e0808d0d7210049438fab0d1a112c0a8843e8897017c10b8f89039a060404686b9125a1be40dc87a9089524b602f8fc1250e3eac04686b910ca22a4496923ea36700d424a806ea33f04ac8bdc00f01854426360881b80be081c43e8185069e072436988008de7017c0958009017e01a2360c6c11f3602347db805f1036114c7d592870de5206e2dc8f9b1e4602347db86b91bb6376440d8fab0d1a467c7bb81df0f82156c370443d805610044308865129e22a445b88cb0879156e0158401124e24944a7894d116e230421ec415082e10fc21e855b0aa640de31f84af11f3181447c859c92673e6c32fc65f1a0e24ca76ac0691c3f001c06140e981d2498a683c18506b646ca32fc08d1266017c101808d0dba16b442b86d70cbd206e02f9287092a206a0a8d29b0dc1017e0468e1f00be07847bb818503ea3e6c0e681511f120d3c14b81c291db18d476a487d830a21f202fce1f011a017c2368fab08ea3f042308fb7089a16ac2038444910f1b54935470d92aa23b202fc70d110e017c6838fc09f8b0ffc34692888e1b1c34443859300be3f0470f808d1f6e100435c8047087e230c460894f129a22dc41487c51f9233d4791808d0f7e3f2c4428fab0d1a008c02d85d5082d24ee1008bd2910f1c3402f8fc102a23e2470f808d0f7e1f147e58fc91f9a1cb47bb86bb008a0d4c8ef8f2319ea20c4454892d0dc21a24417c7591f891cb636b8351239d1c3602f86c18e5a3f022c1c7750c1a03e42a644498b0640da02fc4490b56017a224c05f02a23e2470f893b0892011436082011eed1126224893b1c3e02343868fcb0f723f347e4888701e215fc19485eb023e04743ce864b006e45ea386c44900be24ec70f86d506a61c34884444980be387c046882b106220bc224894f1152244c7bb88b7125a218c0c086bb03760cf48ef812b1e46002400f91eb1f96102404687b91f9248fc7d5847b255948fe3f4808ca3d7477c791808d0daa05ec8e7847b1f923eac34588f58aba1a461ff8416889320c4454892d1276017c20481511f1202340c286d90402112447a847b06a23eac7e5868d0d2124ee0468f9b126605447c48e1f127601147bb8297190d24ee02f86d51276387c09c910980be102470f805b00463eac23d8448927705447c48e1f011a24ec02291091eed24ee02f808d105e244c43189330daa023432f92b7067a0d6c7e38f770d6a22f60c081ba8fd31a34370405f9c3e3edc023805f011a1ae420087e90b2610fc460894d10522324489886302a23e242d691eb1f961ee47e48fcd07e622f47bb818103760cf496f839484c31c0413047e99f6e017c3f48fcb1c3e011c04686b902a23e2436e87b91f9a3f241f988bd1eee48844a6882923d604b4791832901e215fc2f69103094922f6100834f07311fa67db92b700be0d4c70f87e90e1a24ea3f4c831115224b404686b90dc21a1c34586890d1a3f247e28fab0af61fa43ff405fa33e3ddc7cd8e1f008e48fc41788bd12263f2c431805ea47f3e6c70f813923d724ec70f48bd811a1ae441888a9125a02343e38fc9117a1b842bd9284a33f3e6c04689330b5a3e6c046919f126524ee023893aa33f1b5c1ad865ea2130a5c4998c87830a0d6c92b465f811a1f1c3db87731f91112e1448c8682a3387c0a8844b0b26197c7db8d078b6a48fc046472d9a0e023232fc08d08ea100435c8047087e04ec32f444b811a387c0a8847503e61cb4884919f0d822f4c7bb844b10be25344148cf51e46477c1a9923e97a706148f5444b811a1aec20481f317a6112a91fc7bf1f95467e3968409011a0a9c36e919f044533d600f813500b524ee02e929500b51cb60468e1f02a211d42dc81f3054e1b747db84a90d72011c884893b1eee088c0c08cf50b2e3f2c1a9923f1e46007c09a805b106220bc4548913125a218c0dc82891f8e1b3c396523f811a07cc23a8cf50b2e3f2c1a992c09277011c04686b908ea07cc91f8f23003e04d402d865f10624ad44548fcb125a24ea91fc34f23bd442604681511a0f1f2c7cd4bd38db21b447bb8fc705830604948415185823f042d58151089a470c16046f38f8e3f220a8c2c11f8216ac70f82c11a0e3c8c3798f9b003e04b40a846c1808a48fc0c28f7682a30b047e081511c3e02340f989a917a648fc02d8fc310623f2c454892d0d811bce7e0808d0de644243e0808c9217181447cc8f9128e242a683c2c11f8216ac7e08d071f360b0470f808d03e603c4095833d069e0d4c7bb8fcb03021aec02281bb10ca22a449686c10bda15fc3dc8fc88d8302340f986c0a47f01147bb91eb869e23d2884cfcb1f871b548d14d07858210247e081511c3e02340f982a701e204e406989a9162603b405d803700311bce2d489328bcf1ad437042c19f82387c7db8047011a118435c840102a207cc1608f770bce3e6c6838593087e23244608913129a218c41486f9067a0e5c2d68fcb0f723f241948f23003e1bca683c5e71f360b047bb8fb71c3e05447e192dd0bce3e6c1608f771f6e)))) (q (q (ReplayFast.packedGroup 6 0x3eba8a5c5230dc212f48a55197806a45f6350842ea2f31b24378516d879e056a8a5c687085d45262ab8fc6a28f20441fd494f929e3e7c7ba81db1f05442631a8158a0bb16247e6c60b09d93f2e47388b89f9316148a34fbb898a485a7d5d17d0fd13ea67d58fbb08ca3ea27e3c7e90d1a00ac49391910d2130e62e185d918713f1635c92469f832ea447185249f6f4a5c37c4faf898a48327d5c459089e3eba4aac9551751024604880189f3720341fe4f898c5605624afc6270cad2556465885f0371253e4a78f8d03ae3dea4a7c1df03e23dca14cc299129b1b4c0e34947928e3ee42278fac928f118c22b8fa8927f1b64221493d81e24172361c6c32475160e8b08582882f1aec20b486d878e21b249cc04124b524be0c291b8811b101c046426d81be09b248fc407251524761f3925c82ff05fc8e349118fb24802487d1ff23f9243631a916c8fcf1f643f3419782fe065a0cac17f0329066e0bf819a829b050c0a6441387fe104a20cc3ff083124261b0914a887f100421f41b9830206e2459c7d922f11f8e3ec87e28fcb1f643f2443d88d210f2039c8b300e52276459889c90cf22cc433484d91662132451c91f1145205e48f881691e3247c48e48e1923e23c246ac91f11c122a648f88d49087247c4214831915220c2469c93d11a5233e49e88ce911b251c44648a192aa228241ac955106923464aa88d0914b257c452489392be224a429c93910a5239e49f88e690a324fc4284839929e20e2002c94d00091bee49786fa8c0b24443024907921a1812452c9070c09228e48786049143242430243ab914a0eaa41bc8a3075520d645083aa80e720dc0394817906a01ca002c81700093dde36884429e4718ac3294ddb8bbe49ca37cc0490df1198622f86609a13060c6844dd9881a48f25d4c049249124ce20591f2925b07ac9034865880e47d2417c40723d908ee0c3823a838f06140e341c5830a071225dc40b097506ce0c181b28363060c0d841ad830606b20d7c183035d070e0c281c2885b101c2164433880e10ca17dc18905f51536206854c8357060c0d5465f87924522217c407085d10ae203842a82f71b540bd4261830e09820ddc40723a9023626f842e80bf02347db81bb00923ddc0c2882f00be197c7cd834f10c923061cb83cb0731197e0468fb70376012432f8f76916f006433a81c6910f0614432c0bf0385017e0468fb7037601247bb805f105e341c034800701860a8c400482f811a3edc0dd80491eee017c103882e907f150c2db482f8cbe3e6a222c0e300d9023602f8409011a3f0424485ab0889206e05d80188de7081c5e9408d811a1f2c3df87c51f363f2c7e4833f8b6a479213fc18504060cfa13cc279075e09fa360c47f2381197610b80e300d1112e2348fc4887b00ac7e2441783b6112a20ac489052b1b448e041c9891206f620488868377017c0468fb70376113422e84531f8220fc7d541bb9f6e017c04681bb1f3606f47e087bf0cb906f602f81bd1f12038c0dd8f9b011a06f47c481c91f961ee47e4805f042e3f341f9839b06460e641a682948393017c10b835307324adc1f987fe837b206c0468fb70d7206f47e581c91eee076c9589220839306ec7cd86c11e46017c04687b91f924a1c7d5802b1f9a206c7db8401030a2304103834f11860e641cb81c30392253c1f783170ce619d43338671116e0ecc20b8415046a1bcc2a784bd0f3212ec3f585a6837b206c0dd8f9b011a3edc35c805f10ca3ddc0ed882e837706f40468fb70d72017c6ed8dd90f961f1c3e0838706e63f047e4881b250e3eac32f8f7703761be421e8f228cbf02343e5865f1f810a561d9829524ad1cae3539236853f081c0c28ba90da60a7c395432187de0c82460c05f040e06140468fb70d72100421f8593069e1bcc0e1481b80be0234345868d1f924a1c7d541bd9f6e017c04681bd1f8211743e587bf1f3619767e58fcd10ca19747bb41bd837a3edc02f808d103611342298fab080e15f491191f50cde1a9c4964865840e21f240dc1bd1f6e206c7bb81bb0d823e6a42fc8a910c91b0602f8031011a03c49518fc90f723f2c1a985ad23bd06ee04681df0d82023435c80f1256206ea40dc08d103624ca0ddc1810802217c46081bb087e3ac619e8593025524b6018806b01e202e400c80a30c6a244e25b84f08e5707241a583b28d83017c04686870d1a4af20dec08d1f6e1b048848f77037a11743df8fcb1f9a19761a9805f011a1fdc7e3865d1f12085c1f983988cbb060435c81db0512112c0dc865d0e5506f67db808d1f8206f422684531f56023402f883fa50e3f247e687b9107e3f2a464c149020d20fe2d688090bdd06f636091091eee06f47db482fa572112e0c09230837b017c7e08f230802023422591b31f561a3401581bd1f921ee42ae8fcb082e0d4c2d688bb072e04ac49c82fd01de20fa0decf2300be3f0422591b31f5600ac04686b9080206f421f88c31192253c4898863125620bc19e8399125a076c9508f88925b017c8d9923f1f5520be02f91b31f56023420086f903b63e244178fcc837b017c7e0844b23663eac015808d0d1a10042c981bd067a1ea41cb839902563f2c17e80ef0ee64a7c2f5854f232d06f62c9805f1f82112c8d98fab0056060404686b9080248cc1a68fcd125a076c7c483f307360c8c1d9882f129e) (ReplayFast.packedGroup 6 0x83c83a850d09424b7c351901f036206bc1e991f7215a075c06e8f1909de04f42628bd4a3ef2f9486b843d042e3f7488c91f7064a44ac7b6858d0aba03740ab8f190262482a5f2c49714b3448410b8fdd22321f1489587cb23ee42b210bc43d2232083c83a821701ca03748868f19004a092494890f508ae296424b912103ce1a3c0bf86b9258d296688c843d01ca443410b80dd041e062c13c90751e32092494890f508ae00d42038a5917ca04c440d8f6ca523083c23f9181852a47243b44be5a21a4af45f24eb18a1a435c0c590751e3209e42778249098a2f9a10bd0d7087a085c06e8f18918708740374217841e41d4950802d0d3610f4124921310b6474c10b9217098a207e072910c842f085c88c443da232083c83a843d21ea4ba49788fdd103e006c01a8031005e435c7b68f1908a2155c1249180903f207c45fc44d00d5207e88c843d21ea4bc494891211fba207c34d9302903f4a448908fdd25d23ac497d88c321ae03c40168f6d1f5e22fc40f819b06064b5c0344eb1a52244847ee82fd1d613ebe2ab86909d634ba4034806b0416125c80f90d700921b14016819b1f5e2152461d2e925fa218446180690416407c02486c50df23ac421f52fda3224bf4981d2fb21ad4bf601686910a9e155c08f8f6ca5f7125c03552919fba4a4497d925ca523083c83a801b006a00c401790d71eda3c642ab824925214bee347845d0d724ba40348207203e012497d86e0a58b464496252f1a23200cc97891210f9642b41088068a5f724947d7d2151f5e164c21f52f18066085403452e9841e41d40e692a1252a3f72950c1e7039e078c89086f3a03e4b2c856443da232083c83a843d003600d40198031005e435c7ee8f6d1e32155c12486f304924a84948c1e708d24602379c20f20ea1134245918103ce448221ed11925221024379901f00d6113423f848b090a435c890910d0d1a1aec3708579124e3c648c88075251a10f47ee8f6d03064512950d1c922411bce36c91c10de642b424592a084df09bc0d552e38a222c8a970d10d21ae1a84046526b889a083c83a847f0916121486b9121221a076c93551818d36484c8c08690842f118c2348451221a085c89052df8d9a1a8c97781c7036245640d752dd8d5e06c296bc21d21594b5601a849100d94b4635781aea59b0fcc89752c9806606aa963d1d1258b249c37052bf8ec2443295ec46f08ae448495cd1c921e94ade3af912ea567072c86b52b18e9a44ba942d1d1033509fe245806c841f038c10781cd04fe435c01a806884ff083c0e680e300d209fc80f9285089a083c0718007003600cc0188fdd1eda1a6c0ea9121093e122c24e911921ea44342ab8691116a48545d484fb01860a6c894427f84fe42b410781cd253f0a5c1a781c284ff083c13f929f1fb94a9e12e83b2a53f083c0e680e3252b00cc0345285841e0734071806d00663f7495990ad04ff07ac0e8912123d2407a10bd1cb21e9083e13f821b2242085c86b820f08ca11a4229910d223249ce8e690f4841f085c86b820f04fd085e13f8217215a086c890929f251509fe071827f24e6435c01a849500d949ce13f80e3252a01c42268489093e126c87a9121221a1ae4939427f81c644649538f6d04fe44848f4901f255a435c0158557252a001c0198fdd0d3601c4226848b0d224a1487a529581c601b42269294a55b00d424b806c84ff4464945827f21594526234914884ff4a9c7b6827f01c64acc2268069006a452486b52a781c64a8e0188068a5431f2c890427f8d661aec13f901ea52b038c034820f8436083c8905285a47622d2107c0e3250a3c641018217041e4a547ee529b8c9e44ba94ac0250d1e407c35d90ad0af21fa48868927124a46448e88691125a066c2a78f6d05fa00c494a9297801e047a94ac031247643d4242806aa50b038c03a9285221a4a5494b8203042e083c80f8fdd0d764a6c86b846525194a6e856929b08de446494fd287253b1f1c895529b8d1e1aec85686e1124e24948e8923b125a43d47b6847f0d2d4a5e94a8075005e038c036844d252e3f74347929b21ae101c23f90f50d721b84492923b203e061414b870103854a6e94b8fdd005e038c036844d252a4a14886926b251a407c359827ea52f00bc071806d089a4a54942910d00ea09ac05981af0cce107413f90d724d6407a94ac02f01c64a460e68068a50b038c017928500d54a36016868f0dc2249c8c891d1242e484c25e823d24fd4a16017849b2232038c9428068a5171f2c88c52898536030a942c21724b949ae35d927324d60374034528385364b6a939c02f24d715e478c525d8f9642b292dc7c522554926226847b247f1fa486b523d8d7607840dc44f5912a0d12277c4ef0c1213d27d7c92124761be40078fae92ab1b14024828909f62552209c02b082548ee3628049246f2484919d29d0371452e35c8459248e231490a88e7124a452a8f3c2a30da646c240dc0f110353eae151894c8e03049400c45799f56009a102c57904091b5e36b91e684cf099c3808076a46303c4881522185e20cc217cc2f92139481e11b8684a4031c1403bc077047547fe2a785ea8827155c20951f58c521fb21a6c34d025547ce45c88e70a4547b636891a2a3cb18942c451d58bb2170c59351c78fee3e420a8c151248d46e631384ea9f5f0cf40954027804e)) (q (ReplayFast.packedGroup 6 0x15614f9129041e3a448e5910d00aa0004022901f0dee230c88c847100ba20ac8eb919123a2435c09a8fdd0d7e00e401e8f19042e3db209ad1cb221a083c74886f7223211c40c2840919c2318c78c8fbb1ed901562189129053e4adc83a820f1d223ddc7b6801f026a015441489210582407c41591d12322472c88691d721ae085c78c8c631fba00e435f4c63841e3a4400f86cb0d36066c7d78c6306124464856912b090e46ce104927c9eef472c886820f1d2246cc7bb802323ae435a8d9c20f1d2211c423392b322313dde95b90752252472c8868409053e083c7488059105620a48c889210582407c0c28f771e323eee03a92ba9eef3ddc01e803f1fba338486b4f77a39211f486b8ce11fba1afe0ff92de85831afc160421384261a8c19281b09d631a6c90b4cf38276016a670c69b1f752f9635e88f5803a032c45cc4fb24591bce25a8706883304ec88c426f841e3a4413784550076435a20ac20f02723a42209c6a109261bc214fd129041e3a4414f88b9224210542098f1900721062209c8b92242083c74888f520ea07640f786f2842f083c7488217082643d247ac8b92242006c1078e9123d2407c0e98fdd008200f486b8f6d11ea43d43b0910d025a085a47ac20f1d221b2c47a80cb221a120c8e048f5826a083c748804511ea015a52cc6cb090e1bc209ac20f1d2204d437b911891eb20ac8c88413a39647248868487098a104c88c48c3841e3a4496586f7215a04fc88c48b9839a083c74881e103ea07cc80f90ad253e41d221ec8f52255105620a8fdd0d4611340e6820f1d2210f483a81d9203e1b34378443d841e3a4421e876121ea116c8864415841e3a4422681ed03ca448483a8415257110f61078e9125da1d8486b8467221910561078e9108b64afa14fc20f1d220a7c890841508333f740e981e90de510560e6820f1d221a8c0d881af07a64b7c80f81dd03b242b420a9074882f0c4c1d9429f841e3a440e6829e882b0c4c953434b8db2071a14fc1e103ea07cc0f6901f215a41d47ee82970386071c1a58667036206bc18f92a6842f1af4023801d09f6032c10b924684df083c748844d08b611549704217a456015a107c20f20ea085c20a90ad082e00bc20c81cd087a127c89081e703b63f7480f826f053e22e2137c31f04dd22e610b843d041e127c24d8768887b10640e69301082d106620b802f042e10f487a8489083110f620b802f042e1054856843d0d72448440fc49f118510f620b8217082a42b421e912101ba0cea21ec417005e106452c8417042e126c24a910d21ae1acc21e8925203e248402481b90502037493046b388b21b8220bcf19082a42b410b820f20ea105c8d990d70d661134244849b093e43d488691210d7203442628027117215e447381db0a46407c27d834f23ce44a2359cf19042e105c8d990d7041e41d4038806f00663f7413c92a10492207c28684c509de335a20bc415215a085c1079075039a084410e82071fba448480f868f04921aec91b885923a222044938417221a034437082bf089a116414490f5225216ac7bb4417842e126c0728be524e5105610b820f20ea105424f8417221a1acc7588f1901a2338410a8fdd04f2092437b806b16b643d401a844f21ad33867588cf319c13ac63598217082a127c682c02f00d51ace3598cf301ba3382679d1b3042d338678c8ce1082e443410b8415093e435c27784c519e6113c37b90f48d67105c8868415041e41d410a8fdd01ba3c6413c824907d21acc86b84ef1d621314688837f227e3412359c415042e1a840e586b32445338620a820f20ea078c0eb8fdd24b6407a359cf191eda4c2409781491765105e32d8415842e44843e3912b250e435c20b90f508a6105220bc417203e448410b86b3221a126c8da4415a24244bc10b86b3221a193c3e3912b250e435c107907503e2105407282170936296434b853d1eda12f4015885ba58a485a20bd121225e085c359910d0f8e44ac94390d714b2083c83a885b21ea114c02484170e9644a242dc2170d66473488646b3842e1f1c895928721ae083c83a81f1082a11943f48579124a3c64359848921ea10f480f80dd00ea48ea21ec4650af23c6401780dd08791ace107907503e2085c3e3912b250e435c20a84650af23c64017841981ba01aa20ac2170832448435a86b92252105487a44198d66085c1079075093e196c8868419039a078c37886a31fb9196e3ae912e8833085c24f8419203e1b1435f90f5052a44a220cc217093e1acc32d835f25ea082c92d90d7087249f47ee802d1eda0cdc8958c6306061574670885b19c6113c8e990f5083224fc28d85df19c948de0128249242547de3a2912e98c700ac181819a97cb0124107907500d6001c00d8033005e3f7478c8249242648dc42a4a59842e1a3434590d7250e44aa21ed28d00d207f47ee4217a232085c7ee8033087a2964631912124d6407c2c88be50db2071c8ac91f697cb318c8908a59042e3f74019911917ca06c2935c43d257a296493552c78cce470295eca59042e3f74019806ea5230f4c8b44c6398c610f292ec0a509dd296610b8fdd042a448488c821124b910f652c82171fba0854019843d00dd496e10a803325bd482e35181ae97ab496c88c443d887a2f5440f51f7835e2f96356925a97ab2f9486b843d00ce085c7ee80332232) (q (ReplayFast.packedGroup 6 0x15436991c08bcf01542d2d1f7224116068d185ab251513fe35c846100421a3c14b44fd8e0a08ea20cc74922410d56011805a853f4ac402a426b8afe1e743f5860d042e1dd407a854c811b4a04495820f1d22118435c86e080ab44a414f8055224209ac1aa8fdd09fe09ac0468f192252015489086b5053e083c748892b250210641078e91053e023478c826b12564a0427e44ff8d1e179a27ec01d0b490d5627e91190b024a04495826b011a3c64894805522421ad414f820f1d221fa4370835521ae1a1c345910d008244ac47a857b21ea492437344fd8b024a044958829124209ac894805522421ad414f820f1d221eac80f8045058241d427f90d70d5e0104370868b0f9613f23d5c581250224ac135912900aa448435a829f0fd21b8486b86870d161f2c020912b215a0c9c0fd81b08d7f07ec5e9458184d6023478c912900aa448435a829f041e3a4435f8419808a031c023901f00ba43d42c0910d0af2435c20c85ab08f624fa2c0c6d9041e3a442c084188d7f09ac1078e91011a3c6400e829f0b4b031c02c44ff90564644135820f1d22023478c801d00aa44843468faf251e3db43e5912b007a0cbc85686ad041a06c227ed0ad2256083419381b086ab09ac894805522421ad414f86e10fd21a1c34590d7225612342bd830380821b9a14bd2a900b109ae02a9121041e3a44239910d08c243d423a84fc842f1694306408d80aa44841078e91042e11cc230847508da443487a911921ae02343338580842f44a402a91210d6a0a7c1078e91042e43d41358fdd0d1e13fc35f8045203e0a5c49d90750dc224ac9409298852f085c87a820f1d221afc022901f0db213fc02a912104d63f74347830322521ad414f90ad052e08a42c881c70dc20d5414e892712560ecc8e8928102fe24b402e823d1eda031401b9292852f083c74886bf008a407c14b92da8d7f13fc02a912104d63f74347830322521ad414f820f25563a4227fc055224209ac7ee868f22521ad414f86bf255213fa35fc21721ea083c7488045203e04ec3d5911889ff0c0c14f820f1d2213fc02c455b81a641d227fc20f1d2213fc06a910c89ff085c87a820f1d2204ec27ed1cd223109ae27e8f6d0072060c181821721ea102402a9121053e083c7488075003213fc291855b00b620a4490812704d5156e1078e91008a407c09391a08a47083c0968e9089ff015407080df0ed113f601c8183042e43d42048075228909ae1078e910186468c14086d904d509b601c8409030601d400c80f3041e3a4406280c301a641d413692f2882b083c06a8e908607083c748802321ae00847ee801f1eda01d407891dc811b11e40464217a252015489086b5053e083c7488435008e085c0628415248e48b4462801b0042008c00f88e71fba435c7b683030d5e44340a8852322961a2c25e84a9225615fc219441589f603848864217841e3a44023912900aa448435a829f1bce37a410b803b006e435c7b6868d0dc23f1c2ab855a84d748f480f4217841e3a4403a826b221a085c0108023003e3f7486b8f6d09be24e49274217a252083c748804700aa448435a8415248e13fc27e843f04d64434040829f1bce37a435f8f6d025a016c415919123a2085c86b84df249e49b411e83d902fe056c7ee86310d5e10ca35fd12900aa448435a820f1d22011c20a843f0b2609ac88680750d7e22e488c857f253617aa10bc68d042d22e61078e91008e44a402a91210d6a0a7c09d805b10524a04078892b2476407c0c28019080e48fa35fd129041e3a44023805522421ad420a924709fe13f421f826b22561afc431c7c522311afe02a912122561a2c88680811bce37a435f89272322085c86b84df091a1e9e2be88648d7f0154890912b0d1644a435a829f0dc11056135910d00ea083c7488047053e232c418830300b2016c0698139025a05b40b7813b20ea42b47b6911901e244bc32783f3156a2ae400c430380aa44841078e910042008c00f8fdd21ae3db435784df011a10cc246826f8b0a2f52135c20f1d22011c894805522421ad414f84fb02a209ac06a92470d0e1a34345801f118a435c8958f6d11ce161429184bd086509ae1078e91008e44a402a91210d6a0a7c27d8151245a491c343868f01ae232c7ee9075106209ac02d81af032b083420a90ac82a31ad427d815080ab083c74892b720ea034c02a41378d36485c90984bd047a49b209ac6a1091e023202ad2b720ea0a7c894820f1d22015487a8047026a1134137845f08aa3c6488c90d7003a072c7b68137105620a48e889210582407c36686bf1fba092491b81950d320c0c89591b3215904de0e58f6d041e3a4478c801d026d04d6894805521ea1af41078e91008e4adc83a829f026a435c35087a7203e0a244aa81b9221a218c2479281011a016400e8f188f4f04d486b912900aa43d435e820f1d22011c95b829f0d7e3f743d380211172443235fc0410d7d1e9e350848f011a3c6483a820f1d223f7401080591056474413c8249246e065466a8699041244ac85683031eda10c601f8fc8811b00ec0464135a252015487a86bd041e3a4402392b720ea0a7c6f38de9004648b402c84fd09fe13ec4158829105a46448e88921242a2204160843f203e04d47ee869b246e085e34892170c32150426788d3120d04d636681ff038e0a0496587a72159) (ReplayFast.packedGroup 6 0x23e0a4820f1d22034c89084610d7206647ee841902ea05dc15586e10fd2023c34590d70b8612f489591190af61faa090c4191242407c37c833d041e3a4489081991fba000c02a835f0f8e089c89592830d5a3c6409080c703f23db401e832f0366097413489a683f305241b681748243000c20c800f001203bc078923b1eda0b5c0d982fd119102360cc8fdd041e3a44890846100b620a449086b9242a10fc0ca882d10a2000c02a91e7054607e40fd9075215a02347b6812503323f741078e912242118421a818301a6048478c803900ea030c8ee801901c212944e3412187d205240ba408d83323f7420c9121000607ec85687c722561ab40fc8183007a0cbc078808d03661a3486b840712aa1614926827b07b204820cac59303323f74001820f1d2206540fd8c62832b106480f86f9067a477c291405b8832083c748805900b6156c0ca80028427015436891a3041e3a442d591190426011480f812923cd084e20c820f19e63a420ccc055041e062c001829f054e08a409fc223026f0d3c8f34003827e083c74880551f56407c022841900063f74010813700b24a0449585a50d761a3c370413780aa066414a813f041e3a440018fdd00423eac80f80450832031420a910d239611e4240912121ae446418d8f6d04260a0414d923d20ea2184064919123a23c6401b8136842703141078e91018601d40638f188333091c0cc90f5042601547d5901f0d8a098c8868499087a4482131c20f1d220354123c19921ea091c10980551f56407c362813f041e3a440018fdd0042011420c8de71bd248b402c882b105246448e88921242a484c0cd86f9037210fc1df82ed07ca08b431f83ab09fe448424c8493221a435c27b92170d2213042a088a2833343d412380551f56407c362813f041e3a440018fdd0042011420c8de71bd206640628059105620a48e889212426066c37c81b9077e0bb41f2822d106e225c1b38344833343d402a8fab203e083c74880031fba011420c81990cb6448427f824700aa3eac80f86c5027e106495780551f56407c362820f1d22011420c892103720a0406980c720ea4b6c78c4199a23243d412380551f56407c362813f041e3a440018fdd0042011420c8de71bd2443420a922d00b2066427c84f7105620a48e88921242a066c37c81b9087e0efc17683e5045a165432283ab169e228c3078652848f000c7ee868f0bcd084e0018fdd00aa084c89086c7048e1a6493e912a848f015410991210e9241d47d5901f0d8a083c7488045083204fc0018fdd0042196c88680d700b220a449081b905060a1c37c882b23a21d146f38de90332066c12382ab05da20dc676889707fa0d7c1a2421380aa3eac80f86c500063f743478263221a084c21ec0031fba1a3c09f820f1d22008402a8fab203e011420c874f0dc241d4493892523a2248490982ad2479098e0018fdd00aa3eac80f820f1d22011420c80d509fd084e09f820f1d22000c7ee802100aa3eac80f804508322d3402c80e701c220ac83a8f1923a248da09fc055041e04fc748400380aa083c7488003027f113414a90f508c2116c51b91208007015400190f50da2468c2d582631eda24e4895820f1d2201547d5901f008a000c87a8295027e218c890413f807a10641078e9108fa121c10990d7223242b4011813f0ade4a3a131c00321ea015436891a304c6435c2d2820f1d2201547d5901f008a106418d85ab22310c6e00f8cf51386112a131c00321ea015414a80410d5e11f423d81b1224244643e2912b064e2f54856408b807203b2001c0550b4a083c74880551f56407c02284191276098c0018f6d007a24e4192912b03621a2c35790d70046016c41591910d221e1c5e6400384c624ec02a8fab203e1b14200820f1d22011420c801f00b620ac41492811242485449581b9175210fc1408003064e1c3c89540038c7e083c748801f232210f402a8fab203e011420c87271bce37a40d88007008200e406190d71e3203143468691004e022c2a080031039098e49d80551f56407c1078e91008a10648568cd51eda007c02d882b232220f421e87c72256198c34690d7008206c40d782fd06360cb4670820f1d22007c8ee80ef0766041c13181491e31198e20c80551f56407c36290ad041e3a4449d804519aa198c7b64ce1800e01ec8ec81b099ab24e494e493b841e3a4449d8c63827242b249dc20f1d2224ec192812d1ed924ee49d85238a463db249dc183007a03c449d81b1035619b400c924d00ea09ec966839a903b4644022818100461a3440e8691242e12c430c89078a0e208c483441980aa07347d5901f00aa083c74881e103b2106483a4bd58f8e1f2c89591190af611ec373429f853e41d2181c6af06052f4e8c4859c946f1d1c88649a787661dde3bb82fa92ab00dc2038585003210cc04c81208d0f00dc4d340fd838e4564977408ba322083c748801d087a20e40d681b1047a010404590d707fe1a34348810501fa28dc40e443d8d0e1abc356843d21ad24fe1a792ee927700f419581ab07b23b9249cc03d0d5a0cbc0d8492d91ee166247ac03b0859230e34792368fd71abc02084328f570154369912f21ae1a3436e87ab1fba07ec2c0c58121591eae02a874b0a9e083c74890d700460734369819b05fa1e1c895879d0fd61eac25591a3042e22e603c89328f57))))) (q (q (q (ReplayFast.packedGroup 6 0x21468e53018eba128a14bc0470d1207cc23086b9052d4bf68e8887e8fd31b340e3466580b219943f452fb80ce4bde37784a4a5eb1d1c11152f380ce088a978c7130e321a12974c7030c194b86318807d0c194b7e8bf803724754b6e295841f09554b5e0b5817116214b360938018a58b150c2f08588a57f184c67052bd8e2e1c44342478d8f1a1e4c34252bb8ce6199c3cf52b98956128c95bc6cb23454ace281839f904623ea12dc0a902bd095612d839f04a94ac6501816912f94abe85f8e7b08aa437a955c5d70b8e3152954c44f08ce3942953c6670ce21c943b452a18c361e243f3922525354a7e37f84baa53b0f743f8529b8a8217042b15299917218320a5c61f0296379a67ac63719e948ee31b923aa51b0ee4155928c9faf38947eb81e11ef933b631b83dd19d94a4e2888d869223184c2608910a51f0aa4946c22d04ad4a2e38e84eaa4fb15044525273901249ae39b87fea4b7202432a52498c564a9291fc7a51001254e3148952a4770f740ad52378c522552916c0a302b148ae81a81951f05460e3149182a44721c414751f7862221ac12851e98c2a22ca8a3c3d1228d21b611682ad10d947763c4830ea3b30b8c97f51d781123c6a8e9c3d10fe54736044825697532ea44ab51b3900e0fe2188c3bf031a0df41885189878a098c3c4884d12ba379a8c1c8130fe545de3bc854ca2e30f2c1fc514b928a197a89ec62b079e47f492f874f254944be39391fca257203432b51298d5206b2890c1b7051d0c06180814ca2330f3c886c2e724bd43d66f391710299435e2978627254942b640a82138c4a084a83ac1bf0549407e4378fdd909605327e4c2e307f93eee30885cd0c8d3ebe35686a90fe93dde38e91f89edb028c8c24f1985a20fea748c5d50fa137a62e685629bcf1c2c30f87e699eb0f743f94cf38c3e2442435c88d10d533b640187f2847f0e9c11f830c99c312bc2674cd58a8216fc2ce4c638c5625525eac62512a92ea64778562946f1ea41a249c38f5e1ecc4d3c71b0e2a1a124aac53b254905de298817692771e1440b4939833a0bcc198492990220ff2479c2dd07e9232604e8093003122f641185069137228c4ad48638f522422430c83b0fc521761878827904e23ca428c2ed0f12196a424c61b0fa2083c3f1483d87d6454c3f2481d8c52207241cc0a501d92076402865489ef0f6c27b481785da196e1e1865a89ef18a427b47ab8d5610ba331c3d90cc51c3e40286588da3074c7f646bf91e6209c18844f7901e13da359c80f0b291abe29d8ece8cc718ac090465b861e22344ab87e28bcf0f3416e83fa868706dc1a145a58142055a2cac53b0cb1161625785068b031e0c3c28d588adf0f3418d455b90ee2262291c3cd09fb0b7492f44f78e3e1fca260c95b11e2191a258c721014a09ea243c61b116511e6271825288971b54221443d85da0f0c3c288b301fe10668bb830e882b450445943ab86720c9e1d88276864b02040a6431b901a0fea14fc61b0f061f8a14dc7830cbd0a2e08a815a84df15b4306426d886e1682135c62b22d909a6176889e84c70efc30c808904bb04140a642478c4a19520fcc1f90299084e2ef8654838b1b340e2420f9042255a0fcc8d310910666454895a832b1ab40d64177897618320bac70b122202240a5c95911a6133a090c0a102b904261c4913c820f15fc3ce40ad807a06aa047c6a30359016e315918280ab06b433381c6803718ac0ae400380aa47dc02a820f1d2244840cc8fdd00060114023901f21ea1afc3698580800706647ee9121000601541078e91003643d436882950516016c7b6801f042620ac8c8808f221a02b483a820d250642b478c87cb004e446423d90d6815b006c87a912100b63db4047910d00aa1b44145820f1d22007c1099281125620ac8e89191052a000c20c80ad08f6435c34692170d22009c3f484bd1e321aec3d5901e815b448400d90f500b63db4047910d082a06647ee80550da20a2c1078e91003e084c41688811052248414a80030832446425587c50f96010489590ad03f60c9c80f8d090d7622f411e833d05860f9c1ca408f80aa1b4414582950832083c74884790902042202dc1991fba00f400d90f500aa1b448d182952242016c85687cb0f8e4464897912b08f612042f086ad065e217497b826b001e19e425d808f09dd016e0cc8fdd007a448400d90f500aa1b4414580030832083c74881fb041a0c9480f90750d76016c4928929125624844409281117a0cf41ca83e70426008c00e90d71e323424136823d0585016e890800303323f740fd901f0d76006c87a912100aa1b4414581991fba10643f486e121ae1a2c895858501e2217200dc20f1d22016c00d8023003e007486b8f6d1e3206647ee86af2242041c0908325015904862be826e820f06647ee86af224242b43e3912b065e1614056c7eb011f06cc056811c811b13f41d9405ba2421ae41078e9108c206647ee805b1052485421f859308322484046901f0df20cf491e882b107220f44168851250224ac0ca8121215a477c7b68003041a41d404781070255042686b831b2231041e78c820f1d22248491e82830d72118490a843f0b26106437c833d23be3db41f28181248e10046f3800f01de48ec00284b100e6205c07088f3113644341a286b305da1fa434581070212052c2df85410abd) (ReplayFast.packedGroup 6 0x15042b05383911a20da8ecc38d23b10a861509382914f0e341fe47e1914e25743f0542b901649aaa13c6a9284d50a601c86a38d4606c2a13c03303615096426895d1165508e1158834a6bf14ac9af53cf831a4f3a8eec10523b950860188118a83f199c3cd52dd80824b72a0ec69f0f35506e423830ea833002403454178c46196aa0ac011001602c2a09c039006e0cc2a08c80324d5503e1689146a81b0f5ca05c8031eed50260418ed6a80f0cd401e8332a80b00c410f54038026003405753f9884e045c8d344f38c5a13cc305858ea7374e6c9fc5401806a13ba758c44d1d614ffe9ff85db0baa36c29ffcc510ba230ea9fec2d124bd4e6e9b0939aa7f70f2c16883f4a7f34d846b753f78bea16729fac5c91b51090e12187e0a7e719e433887b6a7e317842a1841b234d4fbe6cf81991b2d4fb644e894aa7d70adc67853e9830e061415253e7a0623e0c1278ec689c70cc49ed81ae84b3138c12c53e58c5a476a9f1c3cb24bd370e2ea8dc2a7c318dc67a93b70dfa1ffa12dc63507aa096a9c4c3d502224e229a7c28b07aa18d49a753df95c62b9c00c53dda2c218d457353db86621ab419a53d1878e095c27187e6a68f4d1c9e88d3ca7b303ec91d53d7878e0a7a12ac0870e1609529ead1b104414d269a483b2a7a700c408d53d185660ab468c53cf810608b412846018c7e466446f85070c0216729e6c4c31d614f2e31684eaa7930f1c6f384e311514f1e17183f4a78b06d410f53c383d63fb29e0d33507654efe7168e1903d638d2379c72f0de54ef61e5880b07f14eee38f87f4a7730e144f153b380fa030a368d3b31f1a1b4472353b3a76607840f68f72a75b33ac9d68cf0a76f1ff43ff86cf02454d769ae8cf1070e30ba99bd33719e20ac469e53b59c9a3fcc0e98f96a767386c0ea8e2aa7630f4c0d39396a75f003400b811aa75b0dc41c38c20a75707bc0f981d91ff538be0eb8e2ea753114c73653a79c7639340ed8e8aa74b0f4c08880a702ad4e8e3728684a7430ec413a5395a72a38ea412c82510f14e7e8018e3b03d23e029cec3d3034e0444198539b86e630ba193c1a9064d07060e082a4a7330b5489f47358e361cd29cbc0a704e9456e2e0915aa72b38a40ea8e8a874f0a3c1d38340a72704ac17980f106614e069c08d82a29b1ffc3fe87270f4a45329c8c3bd0fc54e3e92b83b2a71b0eec1dc8c7e8de71c4c379473b8e7620029c5c72104f1048e8b08122a713068419853878e7646dc15253859fca071481753838e5e4cd29c0ccfd036e352291fc727247d4dfe01d8588a6fb10dc2e3904aa6f706249a85379899242029bbc23307654dd62309096a6e7145c21b8502a6db224c43881b706d24db20fbc0510dbe07da9b8c2f322ad21263c185d510910666679819919c1096e088825aa6df070c7f2536d86860e9c147536b88364b1213ec3d30e3606a413e53698c7218329b3c79906694d96085811100314d8e3cc8336a6c30e141b68c2099d70e0c1b68ceaa6bf106c277535d87060e145ed4ce18c3e1c2c670535b896e030a903c3b1075e481a9acc3b1075e0cca9abc0c100314d56932812a8efb0bd43be53538c3e188c65f535185e60062748c7831d214cc63d99330a69f24340ad88ed021600629a6c2bb057233629a5d2ef05494d2625a84b70475213e252884f0951481e8b5920707654d1e15982b91a01482e01c920aa6830f8c9a0534582ba056c01b926ca6870674111534187c234e299fc2f50765108621087970d614cf633586670f6d4c9e9938338a6770ecc8b582330d094ce601d8432a66f0aec1598cdca66b01ec11d5333834e09e2998c7af0d094c8e318932299c3021c2898ce091531c2c454532f8e6e1bbc16687688e731ce4379528d85964a32145c3d505154ace1e9819d05b24acc19c532d8c1613aa995c1a304514ca616687310ecd4c9e1d8827ca6270c6413e48a9810e095a437c8a910dd4b661ea815a8e6b0f4c16481a9045e09da398c7310e6a1a1296bc633264d111e0ec84469bd318446f4423f877e08fa0a8c45902a123b600388eca57f18ec96c52ab808e4c4a950c3c325414a262ed92aaa367144495f4c3982e64b5a258c2df096113fe0f684fe8fb7039c944434d81ee0d3237dc5d7187105163ed86fa80e705140394eb1805a3ac28aac3d12365248e23589229bcf0f1c6f3412187b20482145c63105151b5e2d686d6863b0ef48aa42738d5209ca079c31d01e54b4602092d0a3070f448c1529d8c6e4a728cbc497232d34260208d08a64f134c306532582ba4b7c059532382b6057403a91aaa643044c0af531f8c4e14bc328531d90161ffa16dc2db07f54b662dd915a8c0b12bc30c8604a5670ec41d6819d04ed0c9e1e98327066547e61de829e8e4718d40ae43a58e4647e21a4c7370ff509ce01c827303650d1e1a483a5068d1dde31f85412566166a343c037029e4b6434340f381e61dda91ec04524794c6e2ed85d90b9636ca98ad191262947ae8f581b8a63300b434d9212a62f4c5c58c810116654c5e082810316214c563469216a627115492353119f96485a987c62307921f92986c8c3057f4bf415f4be588b62f92950c10325414c2e5ca8b3901122d6a223c045088e0b02332c0230cc913fe02384fe9187079c4615307834e09d226ec6a7091a1374217457988ca15e2981cb5b18ea)) (q (ReplayFast.packedGroup 6 0x10c43f654f7809608a40dd8f1b052e008c77854f5839a3eaa369c6c70da6088a7e6c62d1f9a163a8f5c6bb23d553c6390876aa9df53bca788e76a1cb53d487290ef08b64412872c45f08e24392a7ace871d02115c73b539fa73e07740e88e28a9c7538c87290bb08c643baa79d06920a6114482354f1a17611ac87754efa9de3a1c22a90d0a9df114422f8e6aa45f012414482c1245e0af2a71d4e321a2113c88254e3886a115ca7154ed814613baa75c1d11fe553a648585a2a48b1b1492254e7a126114484454e5a116114484054e3a18e11448724fb59f6a3f8c2aa8fd4a9c338fc2288e40a9bf06341bd8f829efb3df47128e5903a238da7bed4df03d207747be54df9f42074c7fe54dd8c5a161aa6dc8130fe1450e31285df228553663118647231e197aa6bc3d110260feaa6ac945272112fe2e687830c3e1f642a0863b1f76245448b870d2282157c3f187df074212fc45254d387a220447bb54d186c20faa4a4c8fd1291533e38e88030fd92ea6243878917515306a60846d08c240ea9f0c3dd27c140561dd90148e7308dc39c53538c2a4d4a361c0490d8553361ea936526f60ce2193c69f064d532e2d58442a993529c9df94c79cc6119474154af878e1f8a80ac3c5295d22de0c288b69feb390c0e98fea943b28743c18a2c9c5f38bc7fa81d91c9d38be0f78e2e9fcf38fc7f381dd204d139e2739014a98b08e438354c39c9e114c72854c1a082115482654bfa10a11548474041808210b2a5ed4a72953398ca548e82a977391c71f84531c815286a50858ea973182c304858aa96f1c2c78054b5801e002405954b381ea046a718c1cf03ca38c2a55c183295551ee0b9947aa96318dc3fa441d894a101c20e8684a95f0f2468d54ad8bae176458f457785ea15da7f6c46d217907c60f88feca94f529c864845521cd52ae0c38276a953114c73754a788c211b48594b5396a62f42a52c30309dd4c9e0b7816917611b9e35086e69b474c9c61585c51b454c9e2e785bb185901060209326a8c737cc71e80d11ca5483e51782b914793de6a31920f019e03646f841f1a7563de40ed81f11c593de69d58e3503ae395a719c3d526f60cd4199818326c938867bc8e33039e38827bcc1e503b23de2a51c63509d5087e0c1821ea94306ec19b549f92f225f453782ad14a925e6a4f8979055625caa4fc2b90566293aa4ec09f00314276337867d0e490cbe0dd832e8aef1e3c84e432f8b120cbc2c3426f8aee09baa4dc6a70ed152660bd8800a92f0cdc19a83d3035d4cee1e9933aa6f34de484c421f830a087a9dfd0dd21f6118473c43ab87a60eaa99cc6a708554056353933885e70bcc19c4c4f8bb2170c2e68c4e882f00cc036431f863e105a7cfd33d11212f3e5e7836d17a13dee7bd90151f3e07540f693bea02b3dec0fa81df277d3e7e70e81e11ee93dee7bd8f9f03a207a49df4f9f9ff6074c72b4f7b9f3e3dec0ee8e229f9f3f3c80a81d503da38ca80ace2103c23de27e7cfcf1d06074c80a548f8c8230e48fd8b3702ca2c72993c3d3007600fc9934feda91e3f947f681f51c55523ea478e4703be38f2a47c1e103ba40baa3fc78322954d463c1910099a30ee41de8a6c968f2d1c6684cff8c2a184c6cc4cdb87aa334e8b5935107653346668947f291e334a668ccff19b60adc5b44b4799a22d1aa4ac6730cce1e6236fc6df0fad1c8e0518722a9271e0c38593d09d9b3b341278f8aa9230f5433c9335267d52362ec948ca14740b47fc828921450d0e1f28342a91f0aa41568b4aa91b17346155367866a1dcc5e5d3db26cd2d4e15982bb17952d264a088df0b312d1e5a38b53056a2d22668c2b905660aec668548b8bb21f52a44c36d1635521e1dc83bd16cd521631d8598a9070dcc5bf414b8e160f1c0a54b4785560abc5a354818cfe19d43db547f85620aa45ac547d878e2122a3dc16f138151e68c692be824318c409042db879a0b6a148c2a905214fde9fb88b2852308b41485477a4a213baa3ac62f0f161fc2a39c195215d5196a32919ca82f1e14a0b486b90d60c2aa38c6ad0f35510e217858c85ff0bfca218d6685ff1e1417f546f8c620572a36c3cf07f151ae17d83b2811b003c17b808ca72f067c9cb546987ba45ac9f0546786a60e5217dc35905f551963fe83cf07f20d4c3ff82fb07660a8416a8396a8c7483c6fc80cd1c855186a3080cf01aa37caa30cedd018e394aa2fca2302ce2ad2a1ed41902550bee07b877b05f509761e0825ca6430634678425d8c3a09728a9d1532439226e2a0889aa2e30e3c8b8512983c23fca3f0c63107b2029c99044f381fe50f2182c1952252494468480ad09e50bfe3c18d6484830efc120830505fe1f82a2ec19522521fbaa2dc3b7061d51661de87e4a8af45fc96f926ca8a300ec936441988325142a2ac5490c19514e7228e4708ba390294dc103253520d611683bf106951461e187e6a7ab199c35493d4a52f001c94b43a587b60e92a27c3db07654e8e37593a2a89b1ea42df87d0a8970d941a254498a8a1edaa23c62d0c1a511626b858ea8871e1c6e2426987ca09a2186c2ed061951063c4861b0206196aa1fc365061550f60818cc6a877060c0c28220a87312bc2898506a8370414a0d5437833e02ac13c54358e6e0a92122c245113d50ce377876e87ef0e341fb5431820a50be3c3830ea85b) (q (ReplayFast.packedGroup 6 0x2ae4336867f0f3217349a8466584162ae4326c1651381181642686048437102c203928a8417082c29a8ece84174584767866d02fe1894564862915aa1e0c33f87990c4e2b0c3158a0d001a004c326853b130a02c40428f1c840718a48b041fd83fa031c0698ed083fb39240668dfe83f3413c7c3824f1d9105fe101817f081207f40fc845108d2118c86f41fd83fa05fc541820b08c653bc10d821d080e1024a72813d13820ff440a85d713c5082e22686750cda1bc4204820b080e2a0c10e907f043642c40fe817f0c8a04f44f18f9b1381082e20484070416538a270c2e707f9082e22686750cda1bc4203817f08ae1d44860874521862a0c3af903d03fa073410a820b128e4014125922e83fb13840bf893508ae07f410181f9080e10242268a830cca53943af83e9207924d6101840703fa10242268a8309c205fc0fc875f207619941f4907e8ccb19d433688c283fb07f40bf846308d2114427084090ebe1d8c86f41fd83fa13840bf845108d2118c2048665126a0fa43ae904c926b0fa4824466582fe118c23484511506113433a866d0812199486f908b11870874378466581ca2a0a270c4e1089a2a0c006806e89c305fc54184e1043a101c33244e182fe2a0c204840709c20fa4a79821b0ccb1994228845d21a919962048407217611a487944e18812101ca7342bf8c5619520fcc409080e07e485a846f216107e622e8457217d05fe5418409080e53fc0e6817f040653e410d820b20aa0afc80394e3217a53e43a2875121fe432c27d86f503f10b0610e83fc857f05fc2278203057e43f420394f908121d44a7142bf82fe080c54194ff080e53e4105844f201a1b14024821d058208544a3821b20aa0734009824b057e215442c8921110206e414083e925ca0b0a160d083089e425215fc24b2631080e54180e503fb0034226806b150507e635e82c082ff102420390b3150653fc0fc900b0416439c23290dd03fa3ee434d802d0406412c103908d039a003400982bf0cca230c0bf91ff1dea08f42704665881243bc2048a83080e42cca7f81f92016081c8468203209607f47dc820b21ce11340e6846521ba0afc42c89350d361d2c3ab864d21d643a41259500857f03140758ef507d2092433288c283f3102420390b329fe2a0c226800d03f2423410e90e708ca540c86e41f98812101c859950529fe2a0c0fc904b0436439c23290dd0ec643ba0fcc35f08123ee40da8407216607341538221057e0fa434d802d01b243743a3875321d643a4144824b03f247fa15fc409080e42cc34d802d21de1d143a890eb21d20a2412582bf23fd138605984e121d154162048407216653fc541821521ce119486e844d001a540e072806aaa034b9c25e853ca9ff113433a866d081253fca8086f121cd540620494ff080e42cc0068a83089a01b423280e521b9415682a844f207d53fe22686750cda1bc4a7f49478812101c4a3805ea9ff0034541844d00da101c07294f8a9f7092478654f9a9f242f422990faa9f3116422790c8a9df113433a866d0de143fe87f844f21994bf681f8455209507fe80581ff1f712a0e203840915064bf4a53875d29dd529ea53845f08ea11ac85a4a83a5fa53ec3ae8a830812101ca7f94a988a2117473252fda5fa53e2541c409080e52a22aec55d06122a0aa7fce5f29fb11a473854fb8812101ca7754f98812101ca7c8e631cde113c73c54f98812101ca7c845b08ce42caa7cc409080e42f422a90dca9ef18ac8b0464d88161034177c64d0c190b06024828905de0b0297ed2fd0812101ca7b53a988da4ea2a7bd4f51cbe115c73054f588c6114473652fd88d64bf2948c2c925214bee204840725f5536e3c194d88c97192c8b054c1901652ee173931187960fea3e7c409080e10342c6877f0f9e1f5c3d285cb0b6e2c1a7f3c9cd0a222742717ce2f1fcd4bf6204840708e2117c85852c3820603fc6334c5f99c6317c0808bcca48b5304a5d521f879e4c8a3d5c5890f56162a909c02d0d2107ee31481faa3ff092c0f192129f6f083c32f4f138b2647fa777d1fb291e2ca45c8816316853ace346846d2585347e90f8c1906da309268ecfb724890d562368354972b16ac8e148d789861a4c988852683f70f44a6d41978a5e14ec3a58747016a3c4c0fd853b0a5e02d43a581971c050a5e0ed804923d5065e29d852f016a0a5c3a0874b0a6a0a540cb8f1b016a235c3448efb1d8a01240ed91eb05020af6061800700d507e697e82bc832f14d414a853b0a5e02d414b87410e962ce446b8efb1d721ae405a850d03ce1a3c370892723a2065c1258f1a832f347463a8d1f032e484c98c84af0c420f0401481f90999235e77d845311ad2d6e1258eb2967300cc0fe806c91af01ac01a8ef08ccb4bf416142978e9e1d2c76b41fb8a7614bc05a874f0e963b5c0fd853b0a5e02d43a387410e9e1d2c29a850d29ea53dca7c80d30d7207cc023804b016a2d6c5cb8b9516722d3425783c5044606ec3328621099a3bbc46b8297109a007c0a654f98a5e14ec3a58747016a3c4aa7bc4611e2553d629d852f016a1d2c29a82951df510c6355914283f714ec29780b50e9614d48da8efb0a5e14ec3a5874f016a3b5c29a852f0a761d2c3a787410e8e02d4a7a8f1301a6118427f8b4d16b62e54a7b81fb1d6a0a5c3858023003e2e6c7568e990c52) (ReplayFast.packedGroup 6 0x6bc5248a6b05ce2664539840b080e21b49ca8ae70eaa1d84a51430b81fa2ae41678a2705c30f3c92f40fd95aa2b4458783bd22c2183c17087e312ae2084477830b151603f4204840d05162bf48ae8b070252278c9dc8a9702da3a441f089990f4a21842db8dcf0be10b861708ad5161d0b8618582e11515373e87f8a49055e02fc53947a18eb21d0c3ff42e193c6058c513828b05c10c2e5688ad5161e0bf407e867b0cda005c006867f0026373c6e88afd0f421e2408f830b245a1c949ef900d1ed538d616f82789ba318c48b04dcf933205b44f14ad5a1862b423fad29d0eb21fd2568d4e3144d1f3e30e878722b9086e299863304351e5694594bf1cad0c2e00b800d07b20c2a27ec40b080e18d429980a309d90c2e0508121023e055a170c78315f90b3e1678147002e003408c830b09fa0b84a1582cf15161f3c54b82ed0f291f3e54580fd0cea19b4006838d149206c40e387cf15a23cfc79881cf1e512b46336867f0f361e7c31788110e3e474a3cac30b1d9e0b841af82cf151603f44089417161d0c2e27e82e106be50ac53982cf15160f040a3814301fa19b400b800d14d606cc1168795071a046454b82ed07ca0c2c3e7830f1112223c44f884b0bf23744124814c8f9f101c206877f0f0a1e1c58791ff15f90c2e6e7938306151e56336800d036629ac5398a8b01fa005c524818d0552046479044fd859e2a2c0a380fd0cda005c00682e305ce0b7452481b11332500c535818d0106046474c42e189fa0a9c1708b0f285629cc1678a8b078203f417182e705ba534c524899914d62b9c9e780830c42407a27ec2e112522c3a170c2cf15161e1431183c101fa22cc4ab895b111a212c0a692ff05c20b7453542e1859e2a2c07e831101062924170899886271ea480042cfa9820c4a07ec9e301fa289c07f83131516530407e9259144d03f607d923b13c619b433f8407081a03f4545879b020651ea07ec0fb24762c3c4f1812d01fa19d4336800d0cfe004c1ea828b25b2055c57e87990c6a1e0c1678999016605b455c904f0f9e292403492ef1c72076c16e8e4a859f03ec96c93dd24762c3c1458afd0f0618d433f866d0f320f540ab89e3025a19ec050900d0e4a2b4474740fd93c603f4081879515f903f61678313144e03f400680691332278c07d8a8b09fa18d43e7816d15711f3e0068013079e055c9cc80b28f2b0b3c1898a27133218c427e42cf81f6101c71a8a2715aa44342c6877f059e29244f1838701fe2a2c3ca8b0f1f6e1f3a886c9e31c6a289c07f8a8b001a03f4167806f29c62ae456a80170bc20b9c084812a9c6b03f48868ad181f6278c57e810315160f5406e8156859f278c07d82cf151603fc0818a2715fa10342038e34859f03f403392e515720e3c8ac8ad101f60a2c7b6930515fa2b9c20882cea5cb03f40338ad102fe538c513828b0be10b3e57389e301f619ec3368407014248ec392900d025e421a07ec9e301fa29241678a2701fe0c4c8ac8a8aa4b3538c55c5159944e278c0b18ab91c470b8489f42cf81f619b433f8407081a0b3c57e86311c46163a886c0fb081a101c318858f0cda19fc711c28b1c450b3e8868999059e1024203915925ca03f4524910d13320b3c37791598a9e17c2167c409080e0b3a886c9e3025a03f452489e301f6101c206915913c603ec336867f151604bc0b6923b05162ae45878afd0f320e3c3c18e5a8933003400994d31022443405940fd93c603ec203840d01fa0c4c513849922b30bf40818afd1c6b18c471a858ea21b1c7c67a4e358cda19fc711d23b0f3513f64f180fb02da056c1e78ab8893303f41898a2713c6266407d800d00262a2c1ea816d25b2055c55c863509f90c4e4cc816113c503f6204840701fa0b3e0bf8ad10a72128a07ec9e30812101c07e82cf00a64bea0afc3dd02bd0b3e07e89e3070e073472b910d0be20b3c513828b09310b3e0e680fd13c60e1c72b910d15a219d43368409001a101c07f8a8b29c62ae41c48a9725de38d40db8a73059e49140e78e230626455c0d7510d8812101c972449993c603ec545839b02060f3c92c8afc81fb278c07d867f080e103407e8a8b01fe040c5138afd0c62163c91d941c81fb530c33681cd0cea1bc424c94e5144e443455c9159039a19d420387510ebe1d14a768ae729ce0ad41578a6b14e603f48b954e79c8638fc2618e48a2b32ae433a866d039a1bc422689e3070e03142038e5d1cd63a041cc802b11ae3a4c3aa8e4d056a0abc535915914e544361ea910ca9cb538ca608ab8a9c7058c4f154c3825a278aa3dcafd0c62163a9a8c3cb209d20ce00b835310654bee56892e58a721292916c63524594a2ea61846108da41fa3cac407081a1e548ffc62f0b1d43fe29c92faa18f1e0c4304e279f263dfc0ec8e2689fb13f40594861877a218241dc3c31076121a861c63722c1415686384c91e11413e178838906694036587870b14d5402e28889109f732b9c509816513993b3e76789e302c2058c4cc82db15713b3e0b4816b02ca259c16d89c09d930b9c1fd4adf87b61c7c3f74ad595fa04044f14ac995be04044e64a9d840e4bba541c9c7141a059456849478e9e1ffa426c3cf079627f2332c20b157205fc54e8665140e18c431b86351546251c29c884d130b1444554494784162ae449ad47b1301213655f8aaf0416)))) (q (q (ReplayFast.packedGroup 6 0x2624009800d0162284c4e68ac9275e01a40268dea805b005c016817f01fa20540068013035e080c93780b6840705fc07e8815036219ec336820305b61c920d7c1b1031e262450981611399063e0bf80fd002e20542f3817f01fa063c1388625005a005c40a867b0cda00342038013016e1c9410184090e920b8c14c81af0cea021433f896d0986271c4b3467f801a19b40d7867b0e4a004c05b84071e0226944cc4675801a19b40d7867b0e4a004c05b84070fbe267c4bb89710e162692204c20302fe03f440a820b0cda19fc1fe876f06761e647bc899f12ee2644044870b06b31e0c78b420382fe03f440a820b0cea19b417380ed07fa080c3b7427182fe4a9407e4203893e230a0c7c18f036305fc07e820b0c9245820c7c18f005a05fc07e8017102a06c4312912a836319b433f84070f32287489690db098644420c7c02d02fe03f400b867b0cda1d0c2b78724805b05fc07e801723060f443a1925e802f05fc07e8017005a284c311820315d500b600b817f01fa187c31082031459005e4db8017154605fc07e853b155212bc0bf80fd1012281c0a1820b12a64a9455f86250fb22abc3fe87a5138216b4559863f0a82242c8ad4017936e23640c7801702fe03f4404853b04164a943fe86250b5a17b200bc9bb11b205fc07e820b0bca43fc4d593af04e21cdc00b800d002643fc45b817f01fa082c2f185e5089a13dc404853b018a19b4204867f080e1ff4a4080dd10660d642528e2f0e7a275c0d8891d1efa277401688d693bb3dd47c181d91c39275e1e98bca84e305fc07e84f710121cdc29d820b0cda005c006916101da1ff43128c87275e16b4419812b0bda43fc24f876f0e12275c4d5894f04ca09c492181b0935727bc0b189aa93af19b433f879903160cdc4eb8a43149a26ac52292a11475275e48e89d103ce42aa4e8cfe503aa40ba4ddc17f01fa202429d820b0cf619b40068013016e080c8b080ed0ffa1c94312876f0b5a127c2f6418f82fe03f4336800d080e004c3a1874905ca0b7c14c8203035e02dc4dd8967031e131c26189c79dda3af40ea8eac831f003416f866d05ca06bc14c874902fe03f429d80c50812101c52f818f1f522b0c07184a4831f05fc2048407031e093c4e881d51d7a271c75f49d182fe10242038eed1dee271e22788d69377003400980b70cda06bc0bf80fd1012101c4cc89a51426058c4e649a5934a26ec0ea8fb1098a3ad24ddd0d3098a3c424d2d009098a3b0a4ccc00d002602dc52089ef23ae28ca46cc17f01fa202429d866d001a004c4a988d90e861d2417282df053206bc05b805f12da40448838f0103aa29044f78089146525b6006866d035e017c203896712da093c52f84c9200a075485f496d9d82075477f4967948229343858a3291b3236449ad09f07d2417a46cc20b10661ff2426c73701851f7e4b68013001a02c44cf89890cf619b44bb8725011252da341d0972102114c84546659f2e3f6c0ed8f808c9b0adc0c68ea8881739ac2058e768abb1a3401681e710b513f60bf80fc8817114c74543f5a53a15fc91d430ba2821f7a10dc3cf07e9071e2308e6082ff1a0c10d817f10064f820bfc21b109a05fc0e381711399071e4cc817f043645841858511038d0c2e0b889d0859f236432341c782e218c431e81c713ae27a4323918f23f1086e0bf817102d626920bfc2cf081605fc10d880b05ce19b400683fd0bce06cc93587ff0ffa26146438747072e039411142cf8c9a086a0bfc40b0436202c17383fd0436102c173914702fd071e2ec85cd13ad05fe205821b09fa202c173864102fe17c42f590ff240623041fd417f89fa19b433f87990436202c20582e7233a4ebc185864102fe0b3ca6081c715050b3e405866d001a101c0849203071a06c4167805f217a3d7c2ae910089fb102c27e821a8c9b202ca5d840a89fb202c173919d0cf619b400680132982458416d898507fa451c31680b70e4a03b43b7821d072d086e8b086650b72102c10d8aa90c7a0c2c49a8aaf0c9a281c27e863715462afc25784bf1566191c2d68915100246643938506926b45843188966843718543098abf04362a8a20ac647082a245a205c40b126926de39b80130185266630a861315d516de7f1907b039e4092185c30b0b6e102e405801309310c2e205830b131b202c17389858ffa26061a983fc86170c2c27e896688170c2c27e840b12ce086c27e880b1302285c28a8a0d21fe269450089ef06de28b417e866d0cfe1e6c1cb8785215d2606405821b05fa19b4204867f080e261457b879b13021e1487c844f21b5261628a89819016086c17e866d0cfe1e6c0b289e91376271c1b3878521fe0e5c85749678c9a281a206c38907f1102e205830b081a13f450394c113f91036206830b12ce05bc4c649678a3225b4426c63522c116de2db8aa8881b10344e045b78a322602206c80b109a3b24206440b802605944e0880b0816126693580c2881b274428c8966881753044db430b8c820c2c405840b15b614644c482e7233a3ee2205c30b1016147c288898d05ce467450b81651fcd0c2e4c28aa2859f17642e189dc838f43fc1cb40fd81fa2ae440580fd15720b3c51383cf038e45fc7648498838f278c07e8ab9001a2c3c18582e705c626645248069009a19d407e8ab9059e289c1e78f1905c6071c00682dd0cda) (q (ReplayFast.packedGroup 6 0x3f8c8128021088e1cf48984419950e277c72f8a2316162a4c07f862305da106213fc27f07f91a3e34789f893d727ac0b289a8917f2bfc0b28eac832345ac97f8191043a09fa42dc183117e05944f5885b143122fe0c189a913a6216e0c68fb48d371a6c4fc472b8e5627c20c8d16b25fe064413f472b94ce05944d641db830a060c7908f1f03b63c92360c18d0ccb06140c186648d372a1c347c165136509fe1f78985118106468b583cb079e009497f83ef04fe0d7c33e866f001600540e68067071a492c0c889f9136605945438a1301ca1c943b741918cde1a043cd916b076a19f40c1855d03221a3c57f8ead032603fc3928f268d1f060c7f1455d93e229b457e8a530c460bb43c28418832319f4337800b0022064457f83091e82092475681930e4a0a5e05b8ea0832705945098e5e832306440c9866f0d021e6c33b8185052e3cfc8398ff120da427435d84bd0a66416c16090450d821cac8288ed308b2052450442c188ca216a14bc66f0d021e6c12480dd1e3909fe337800b002a1a040c18011015e25a44bd897304fe0a5c92589630f3638e407f8ea31e52092479f429792f619bc0c28681030625bc0c6879b1c723e5c7ec81db1efd09fe4bd866f0d02060c10e879b12de063471c8fe283fb3e8481882491dc5054e4ee806d9c7a074c7f24025a2d60f3c0058011018a02bc0c2801503060a5c01281fd1da23e3c7f780cf20b2054c821869b00da41ac35d81d515aa492c0358ad11e7a113450e406d80161274036821d0eba0ff20a9c00b092201aa012d16b079e002c00880c5015e06140c1855d019e3b3c7bc805f1fd6009481e827f20ae075456a815300d509fe16092ac804b002c062909d097a1a3c012827f05831d4416040258306017c34d8025030a3fac062800b20ae1aec0ea88bf10b51a3e0089049018606147f580490306017c34d818705020a9439e905703aa114c8f5455d818a06140c380111e221cfc76b4297a2d60f2c1e78ebd0016004406280af019a0364761909d097a3b3c7bc8f030e7a3bfc78a8281117e061476086bb0306017c34786770aba0a5c77486c11de53c560628aea9e0703640c280cd1d82061c1528f311e053b3e0c2818700221d047884ec381b203347808ecf030a03347618187054a3c54798c28914e205a44fa4ecf8e963c6a75ec00b002203140578185030e3b3c75e80cd01b23c040cb8f11854a030a767d09d1d7f189c297912a9d7b19bc340879b0016004406280af1da241cc0678b0720b2021c041852f141d3ab63c28a289d333c3406690629d03061c0c483cd0765397e5438785161538e64cd878512f538ce1e8916a9c6307940e78e389ba337444d94e2f9c5e05c40b28a029c5f288c0b18ab49ba304144d04dcf9b9e04c409d813d1c11373e6e78e55025e38426e7c139025a3d226d1c0ff1431337e1ec80b299a7336c66989bc99b705b40b08a0299a7059c4d04c5f820a3a8a5e6c101020627e21d2c00b002202bc1d2941497532ea41b2836113792ea64d9836b14ed2e1e2948658961f0f748b54b0794a21e145364aff93661e144f24afd94a226b407f89f095ef28e43c28a4a863b0f8c18e4aeb8022030a573ca8d0f0e2bfa56dc78314fd2b56517808313d52b464d0808313592b26176944a958726ac3fd4abf8f621fe255cc73710012ace2e694da955f529ca6494f5155352a472f4aa3a7d226ea54bc3d12306204ca6b83f9151709840d74a838fb2186c45045098c7e145c21b850894e70aac90e4a6b890e297e8c78fba949b1a7c448412382461ff2524c7b10f5a1a12522c12b001201aa521c80d0ff929063c2837929a928ee364877b0d0928ce22c852111c63f12516c075006e0032513c62907ba056c00d92df00ea0032091c6cf0fe61bf40914a1d80521b847e3892702064a122abc69b0aae484a50bc5410c76166a509c6270a62195a506c0e124d9281e92187b694031bfc03c84ba801b00348a249fd801a487a4f7c00d1c6527a600694cc93c7003499d49d7801a4dea4e8c00d19a527360068cda938f0034a3a49c3801a4d92380c00d0e012706006934e937700349ab49b7801a481a4d5c00d2661269e00689c2934b0034991499f801a269a398c00d0e6126660069328932300349664989801a4af24bbc00d25e11e36006878c92e300348d548c9801a232240dc00d103525b6006924c8f1700343c5490f801a243a342c00d0d090066006801892cf470433884ba929f15f4918491da2a230945c38161193d236601a842c843f003410f93a2918703ac68248b78c56169c79148338a86177c2c347df801a09ec13b8075237919fe1e4808921e919ee1d883af066119d60f3824926190256006809529390246006809b012119b67288e5708b2394a325c64b17a20de45e6464b86fe0e1466f44fda586317a204cda31b4a36a42e08c2e880f01bc076420b8c56195a006c4fd001a192c1054299814209d2138c8070ffd003600687fe84071e0ca5741b1a72a074c0f6901c835f0d341d9418f929e063c0f181e7039e3fea0c7c9d103a24f0a0bfc8b30b86130207ece8103a6404a016c45908e6397a00bc05f1c623fd2006c17f01fa53dc00640138c3615040818ba8801b05fc07e800d0c4e4582006c17f01fa005c0d8818f142600b417382dd05c6262452f8083001a1894138400d9482) (ReplayFast.packedGroup 6 0xb7c0c9468f8c4a1a3a514c8030ffd06260c48a3a907f177c41f4a27961e289a419c6251065288e34f9278940313645004a1f87ca4532120c24f048127d6157936c80834ce402049f18d3a4f524dcc373146d25e631f937291530f1c45443278d3a0c9a441ca490ff9048e1e88807024609c2429c5470b111996145946482f30a9c332879902f21994153916b079a0f64429487f92fa25a414b816b1329216e42d897d24ea2ad2429c74313ea29bc0b5829714e105e61538183030e19944f882991d0205e44cd479987b626e20c9c0a5271505e6332897913e214ec32c82a70306061c14c84f7052e190474086770cde002c32b90670c4a05e40e681e70de22aac55d866f030a1a040c1849f0f321e0c0c941798cca3a0455582a70306061c4f88299140603144bc800b002a0b0c43f888323a2214c0bc810102363cac98c8f5893e30a04575497992f227c41598a1f12d205ac4ca84f7052d27c6740897913e2287e1ec916a93e325f4404896292f30a9c0c1818705323a04404899a8feb1d14400429987b20a62332c2a7004229543fa897913e226b40b88c630d81079e0c2866503ce3fcc0ea907083cf073c0f3901c9337266c71789bc943306140c189e593ba073c0f28e2c93b33a040104325961e0c924e9c36105da516a4dcc71f295526861ee940a864b38cc1928963a8be03140b992b08feb0a9c3a1c185030e50d2223c3dd0c6e1fd21d2d20f05760adc52a4325818a0044314832507ba13dc4078f7726490cce2b58dd8864b334c192918306661d0c8fe4333830e060c1e8827500410c96062880507490a5e4d08297064a16e40b18a2313ca26cc3118a40864b276414b85df0b722684192835f0666058c511947f13a50a5e4ec89a114320a5c192816302ce05dc4b143258cde002c00a86810306046c9b14297852e0f9c1ef916a852f27641f38325088e04a414b444787a645aa192c333143227644d08447064a0f840b181291371111e337800b002a1a043cd8119228600942234a19943a27641f387b510120e643ff8659141f061400581830a7614d4035874f25e927664d0916b141e27641c18379135226cc1e989ad001600440b383e912c6202486b82e5016e27240448ed693b3283c4ec89a10666059c4b18a1d0f4a27fc5ea89d2941f058c4d04447888e3d32199c9a102c62792192c6230776061c0c4818307a60ccc198877f01f61f8c430895b054e212c192827494132a8c06149a1941228a44d08385077a0f9c5078a1f19b625a40bb8a191092288e3d28a1d90121ff20bbc67d002218942a181771bb5283e5048a2913420e1440492730ffa1e944ff8a190c4a25545754a0987ce266a4ffc61b0f0616fca6a49f990124c7a4f8c9ad02c627c24f5c5e30cb1266e71789a102d6277a4bdc9e502e22c2a42dc85b02da05c44ca48bf85da510242dc96302e6277a3e6c61527211cae2e587a90fa11b0653382ab14e11a6e31994ce8d1f177c32845b78ea2088a2c6c80525391576251821d0941076e0ed9072888f111c6e889d2888f2f346d18a7e883316b42f743ef870a176c8164359a5a620020afc63702bd0a5e5d48a75151e0ddc4dc427f830a060c7cb94eb2071064639e8f9081d715ac9144021830e062401083d10765008633786810042064497f835922d60f2c1e783ef0f36106433b866f0016060c008827f03b602bc05b80eb088e087437892eb093e15745c382970d36060c0c6885b1e523f4c9048fb284ff1064384800b15fe009413f870b0aba1dbc2c6806b0a6614ec5718165141d1636248849b0b19157633b866f043a1bc4975849f0b1909fe514827f0c4a05844cd80e50cad111e384876e86b3061c0c4835907960eca1acd2ff032200840c3818907661c243378681079e0fbc4f8879b160e0d64517821d0ede26b439581610a7625ca20cc00b002a04621acc185030616da13fca2902ca2c2a0edc1db049e09347c941db9d6e092c76941918042202c92f83cf079606440ed827e852f27ac523427f8cde061434081830f36064c517907b04963f8a0edc18503062c1c57b93b5049638a40ec8f80832319bc00580150d02060c925879b03222c1c57f81db1e56092c7a041db83b6092c0968e2883b704b47264191830641ec7f18f7104962bf2012cae70f0a2b6a010d16b004a064440580208327389c7188ff103a6392a010c3cf079619f4337800b002a1a0408c80210f36064c4fc896913423ab450987251ed604b474741938796008400a83cf001604641fe835f076a06140c1827f04460e340ed83590aba064c4f28aff1372188c3f382ed12ae22348ee89d3042604aa0c9c193213a1d4c313912a832703fc33786810f36002c0088f6b1e7a38e40c98249052d0d6633786810f36005400581190cfa00444bd8a8d14a2284c0958725016e29ec8a1808906b229fa0edc0150016046433e866f0306004420c81db12f629445098725016e29ec0448eb48833060c33786810f362bfc7f141db8cde1a043cd818301fe3ca47938e3903264272010c015079e002c1e58119030a060c39580210446106454389df148e288c0c680ff03b510660c28183044627ac360868e80430ff41af83cf07960ed433781850d021b743cd827f071a106434788bf0042059451489ff0c2a1f9c2ec8957204a20843e64021830a060c74b907b225a))) (q (ReplayFast.packedGroup 6 0x3e1c7f481d12051005607e8f41004a061407e8183276a09fc0f38ff31f2e073433b866f002a1bc4975844d093e122c823906920a6155c02486c5116a485421f92b50b264be483e402583a605dc50c8499004a053c05f817d02f20fbc8b583d5052e0aac1d2429795762a645528a77036318542eb863d0a2a10520bec14f004a12640e981770c82286407e818703060a6433e866f06420a5c1ea87230e4a41dc0be81b0852f03f433786810f360a5c83d43218c82286407e866f0d0245ac1f783d50f360a5c190943b072a04a42f786fb20c90c8632087450eba200420c905b0c8a419214bcaff02e20a5c55d414f82ee00943208a1910b500960bb8a19004a053c55a841306422652209c0fd030e060c14c80bf0825053e0bb8c63029d0fbe07e818503060c9637792f283b708142f6414f82ee28640bc823d0649009624c81d302ee0fbc8b5855903a603f40058015002200945078a08804b19bc24c868103a605dc1ea879b07b2156431580fd030a002c0c186570d2a00940a78e9500d6088c7bc875112e638e40ed40258cde1a041ea879b0c5603f47c48b071e7e16dc012860b28891a560bb862b0cae19bc24c868103a60f543cd855901fa061400580150306004407d8f89160e12f42db860b1402135ca2380c3004a2a8c7c98ff120b641cc822874500521a5483686bb058116de31586571e4603f40c2800b002a1a040c1860d116e15343d1856b00d616dc9e5455998c605da1f7ca1901fa06140c183ef0dde088c033885a87df2ad44ef838501fa19bc34083ef0be217bc14581290f36397c1ca903487df277c5668ab501fa19dc1f7916b23822bc41ea937d072a04a45814499961e05da209c6c115690e96537817113610c9607e8743293d0a5e3c28a7682ef0a5c0bb832501fa1e64010855912f905de14b817703da0e920bbc0fd13b20a5c55d8a030792074c00a899b137a104c5478373143a04ac3d2817710922aaa14bc3e7052e12641f38559a46e266a24cc55907ce21fc4b4816b132a203c24c455987ce0c944b1441381fa060c094899b143a215c37789550d5e0fc631285ec874b334c4be4297852e266a190c2b902f1074e0e98321064a48dc4b7432183a60c8451e829708260e9407e866f0d020fc41ea8a390f362bdc1bc8439873640d21d2ca2f147a0e94155896f017e28d21f8c1d3064228f414b801b0102292c2098a2f07720fc405f8723146a28fc116855887e30c841f88a3c88270c8451e81d301fa1e6414b866307e325bc0b689a88643074c07e856f0041074e52381d303db276407ec7a107e20b9417380fd147a0c843a781ed12a6104c952432187e20b9417380fd147a07b429d88090eca195c19084138c560a5a0f6c0fd07e20b9452382e703a728f40b889a881fb0fc407e80e303a60fc40718cde83a707b40c2818303a507b63af8e3283a73f5c0f6901b03a63a220f6c1ed03aa38da07ec0fd100603f438483f105ce33d43ff874f12a6266a190c3f105ca19dc33786810d6618a437887f30fda17941eb879e81fb1c241f880fd0642104c071875f0ec610e42778809030606141f882e705be295455a86f50e4648b41ea8a77129e06347e7864500bd1bd61f882e713350c86190843981be0fc20bec17d02e225ec4d6870b13910c861f880e301fa0c841f882e713360fc407e81830ebe06147bd82e705ca0e6c1ea916a86431d7c3b183f105ca06140c1829700363e241ea8e9508720c847bd441387e20b9c16f81b194aa2aec3858a9e82fb2c2c533870b15c503f61f88185030603f40be874901c606c20bec3f101c638ba07ec3f101c61c241f882e50cee19bc0c2818303621d8407e817d01be374420984fb1f7e470452c847d1c621964277864515c5104e0c1818503621d8407e83f105ca19dc56b84ef1426104c57886451c6105f60c1818503621d8407e83f105be1bd40be8eb714b6131c75a46f587e20b9433b866f0de105f625e8695030606140d8876101fa3a041af844d1d6e1bd41f882e705be0b4c06282a702fa29545308a6d12c2293c9738cd1243a1ca44988937115a206447491410f021f342934eb7830a0fc41278eb581be380c0e98ec49d5b0f5439140fd830a060c07e805e9d2f3dec1c9c35307253a5600580150f46047a740d39f20063e9c0e98e5c9c6706140c190211fbe074c74945598e1615646794e31830a060c80c8fd503a63a1a717c1850306408c7f081d31d2911e61e38cf30e1611e2713ce03049e3a4a6e8c05f1d72131c7ef4cdf830a060c3ac8755036306c49ca8f8103c23f6a328c6250a6a179432843f18932337c1f8916a8933004424c44c18c2a13042434da38706431a66fccdf10b533b61e9924299bf004466dd27301852f3631586530ec60afa5d4c809057d2c1e315800b0022056c66f8f8892c70a5c4b14a19879e45aa4eec37910c101b60c2818313ba28640364afd8bc6194a575c1a713ad2b9e113803304412b6e26191f32799135603c84d512652b561649168928b18543c2894511652b461ee94b095271a7c34e87ec951b189437885e50a6a20243284a8789b6134c91a4a7f801204aa41cc2d7107129ee13c8a75a5ba13ba538c71f19d9294e29994ec94a345ac9db49f587ca27d250cc2a71431285e2dd8a168cff188433f47cf820a1f3a51dc45f295128de23293a88327) (q (ReplayFast.packedGroup 6 0x435c56048cd8c7e2b123ccc39f0a151c8e4e581631421112e391896f07aa2a12197caf915da145c31f84010806172423b88cd2332140a03fc5d11435003e22588090f3214dc15f86af12fa01fc007868e80ff1e6415f8973125a25dc4c7400f943a1ec440487ff0e5e1eb4010926b240624bc35782bf097a14dc31285430c1a24cc003800f00fe01ac197858901fa450a197c6250e8e1d3c3a084bd0a6e046418a832f22764cac0c7819713da0224518490b885e20ca225c979101249ac3cc8537143a0afc3ff87a508961abc4bd84050802100c4be8983131e262c4b586190b7a18fc0a185991bc2242a4c1c40102ce147450d89f70b7a0acc86e874f209525f64c18167141525ee4c98167144125e63cc8809048d25de0b385db134525ce3cc84bd0a6e0ffc20090d121de25c6963842a92df0ffc20284870f12489a496c5d312ca059c4d147f9832e1ffa3ccc7f90f3214dc2f68625125a268c0b3895512c924b629b87990bda18943fc816312aa05b44b547438e8624b24b4d35524ee24ca45bcc6324ee336a23bc3ff0802013c23b47f98f3212f43fc88a9901218ac29b87ff0e66110c454857d0ad64a6498448a987fe100485d47f98f3214dc2f647998b7212f42ef87990ff227544b2878d02ce279c2c689a28ff31e643fc816d11511fe62dc85df0f3212f42c6816d131e1e344ce458d8c5620242c68cf50d4a1c4433787f90e66078c0c28775140212ec94b815e8f33177c2dc879913aa058c45b479998c61e6245bcc6314351e6645b88a9246e1e343cc48b782ce22da49bc42b26721aac3f648a9926e25aa40dc113029d1e664b48a2a8a6f206c35785e3103614dc3d189530f32318c35785b912de22a4515496f92d21e340b189d492d3058c4f349638c5625861ec91ad129f19f40ad481b8a6a206a48fc4232589206e3cc881b123e24de0b189649037206c49b899d144e25aa49bc799249222de0b689a29037206c45b85b90bca247c3cc878d2492286a45bc799116e24dc79189a31bb6286c2ea878c916f24dc3d188b6926f206c48fc1670f31243e159921c916f1e6479188a99442286c2df878c90371e643d1898f126e1e323ccc535123e206c48788a9133a1e643d1898f116e24de2ea896491d31d0c47b859a915324dc3cc853711d2188c3ec891f0f46050c202840115da2034521865913d61e942dc8af90b3e18fc45449378a6e247c49b85b924a524de29b88e90f061e6430e83ff080a24dc2af48e9923e23a43cc493791de255c14d488395c2379c5324799923e1e6489e881b145521fe679870b12b2234c2684799923e243c1ff8405227a25ac29b88830c3621fc3c1855f11de255ca57879905b627ca48fc90f07fe10144bf85370f462ab448f8a051e46198c2dc8a5712a62af430d83c70f06489c14f491f921e25fc29b891f12a62af248fc9bf121e25fc29b87a3155a040430e83ff080a175414d92250ac1243e29a890f123e24c65028161137d247e29a890f144e18ac7918abd15fa16e42f28ab1155a26fc0098a7907aa4b6433e801a921f0ffc2028401004a203452187a5121e44ac3d186590c1e18ac50d85b90bc628842cf88df14561e0c475855e921f23a452187a5101a1e8c32c85b90bc6247c487816113a9247e202840111d6237c2cf816113b5243e31183ff080a1e0c2af48e994861e94406802507fe1014200912b0f4619643078b010b72178c58489e70b3e040447b88c98e1a158245bc62307fe101414d88b58f06489a454c74311ed220e89e87a3143521fe2ea89a290b720542f3481b902618a432a85e3152d1f7e15f8a148f37189c8d74799901a28123c6c3ff080a1e0c30d922723f11e2e3c1861b0abd15a61e592428acb15942fa856885ef08bc1d682f704ee2b5401c80188f031e0486a845521e51e06236846121751d0e201840511411cc61b6837306ce301a394c2a324c11c06156822d19c221bc45446f59c9a07747f946c194fe01ba359c0190232047c04b946e8d2b1a543598bbd020a30da359c0ff020632c234acc8f181204046ac468581ba498a091c6a50dfe0082005c00b02451a0600588828cfb002c516467780162b0a337c00b1491191600587de8123002c048409580160252006c00b001916de00589fc8ab3002c4f4441d801610722abc00b138d126600589c2882b002c3804413801627021f7c00b13750e9600589aa8643002c4d342998016269214bc00b133d09fe005873083db002c4cc41e7801626420f1c00b1311061e0058976830b002c3c64183801625c20bcc00b1191053e005881a81fb002c48f406d80161e2a012c00b121d008600586848033002c00c4015895e25e2008c2b302ce2ed2005c00b10120052005c025039a00840f6839b03da002c0c38011139a266a010c0fd0e8603f40c280250306063c00a8751030e0084036838306fa0e1c4d981e71379008607e817903c608f4010406d801600940e680fd00da01a406281850306063c33b866f0de2122c24b844d002a1d143ae87511f0640c48159033204e053c27d8ada83cf44ec01041e383c629bc01282a902f1078e01282b502f1074e0f28e3a82fb0764714401581fa276400a417783ae078c70c4015802a009407e8179056a0aa43a18a6e802b00940e68187002a05dc18a839a82ef009407e827e829f009407e81850306) (ReplayFast.packedGroup 6 0x2c322dec80319ea4a74388806d0ac31ccc55f447788ee0e842cc844b0b7a158455e817113cd16f603f85988b1717842c5447787421664225807f1611112e0078477160a18542258ab10b6e2be43c5878312de23bc54289570826148c441444b801e2c1430a878d15f216f44c9844b02422bbc53285658c7a402a23bc4770aca199430a83ff08061ddc040807503ce02a4053898710fe25d23bbc8c90cca1ddc984898e919319943bb898f1153150c3efd2e103051dde20086650abe1e34405897e8ccb04a409380910176135429b86150cca4c140ab83d50eee27540b88aac8eef1e344b78a788ccb1f741ff840101f600fc088879d0cca1e0c86785ab217119964ea8a9115020dfc49d456588ee16f42b2880b02de26fa2b2c4010abd14163da8ab888ef003c282847715f6150c2b28997024e024497085368acb003c2de8ab68a0b003c200840310161594935931d15e6265c393866515f61e2c47591990a0a144c5728743a4c24612225cae1132624cc2258af88b7b003c0b9816d13c1166e67982ab22a516662cc8a05001e28940b889a28b330e8451085618802202c2afc7fd0b5a16d487744d5817600621d0c4d51346003c4f083a10c26272c30a89a113cd0e8600789e10c76101420085610f4a52142cc89e70806101447b87d911420e848a0829f13aa16dc2af89be8b33003c4f08401080a15843d294852316246431d83dd0c8e273c00789e10a22502c4e54561801e278431d84050802100c2cd88fb10462004393850b139d157e00789e102e6259409089af139e24cc80589ca8ab30e8445244d589aa15642af8401080a18ec2cd918b123223dc8a0816f02e201fc2b044d18e1613422b0c561155a2af44bf812114ae33cc4998aa08ac318ec2b086470b6e263c7b68add0a222bb22b0c6130c2a25e22afca1b0abe05c4502455f8802101431d859b11ee45042af800b145622cc0b789fb298225aa005c62f0015157e30986151422534c515455989aa003c5128afb001e0ffc2028401080616dc14c8ab707b20f745348b0d02da265c49980bb15e62b940c1863f0c3e1c2c984859b010223dc46884d08a6f060c98444d58a6e156420084050ffa1e942cf88fb10461ffc39384d50802100c31d81710a162a9a2acc401080a1ff43d2859f11f6208c47b870d0ffe1c9c2a78593001e0ffc20185990c76184428585610abe03ec096877f142a17aca329305082615622ccc00f144a51a42cc4537801e14dc512880b001e01fc23b8b0c8b331e2c58645378c2205c431d83ff080a100450b88f723161c3448c85610c8e03ec2cc880b0a6d156603a935114fe27bc2ac838f0fd61a147314599940a201c4bb456585ce467229bcaa70a3214444bf922d15411406a609261260913563ff87270ffa1e9400784050802100c579863f0f32166223bc00f0f1a2ada197c1b7068d01fe8bf867d2475016e0818564801f016c2a7807f0a6e003c2f68742801f16f4197800f00b6153c03f853723fa290c39387a50a0217b426a84770fbd16f626a847700b614dc2dc87430b7a0afc505474389aa11dc03f82bf1441135602d807f0a6e135456585d109aa1ddc02d861d07fe101446487428eef016c03f810113b51d0e26a807f001e47f4393832f11b62bbc20084030a09135602d85bf001e016c200832f08061ddc30e83ff080a290c3d2859f11ee1c342b08101139d11de406800e865f003c286832f0c1e44aa197c00f101a01fc29b832f1596143432c85b9001e0094521912b15a61e9431587d91416050c46684d4865f1434007912b0c56189c19786290a1a19642dc800f08ee1d0c31f850f15d2290c3ec87a509a91d0e3138ad90c5618a4007805b0a3a285457a898b0a460b9c1fd8a630796462453e447780fe2b842878aee865f050c508850f1151003e00789bf001e01fc558832f140a050c02d861d02020ffc29b8a9b0b7a10142b088eb08061d0c55e87d908ee22923a1c07f00b614dc2a785ed10390cbe197805b00fe003c5588537153616f41ff84050802289c55e861b0ac223ac46f859b08ef18fc553432f8c56016c00780fb02064b6453c405b801e016c553800f00b62ab4312832f12aa25fa197c00f0a6e016c54d851700fe2ac431f84050802100c28188dd2316171c2cd405b80b60cbc312880d0cae19542dc807f08ee28844ed853b02c2264a23bc50d14861e948fe87270a0211dc4e74501880a1004201863f0a020e7c2cc447794861e9429b84050802167c47d88cf158a143423b853b1315135620284010e850cbe02d880d0a6e2b1c03f89d50bda1954313832f1259016e03f853700b620342f682be80b7203415f862b225618ac8b6805b23fa1354102497b8b5a290a4bccae91eda26724bbca2b0f170ffc202878a80ff01fc2d68a1c926312d4010407f975225dc06289f9001e14dc49891fd004a2034109865912f2282c5088a2b00fe148c3a78741016a27cc3858e9892f347f42918197010a020c52e497793f224b6496880d0b2a19644c3896b0a461ffc4ba8089032d24b600786af12fd23a640a8594902718a440986549153050c50a4723880a100447445658f0e1592007c00f21ae1c8c4548a2715d122a639190d7125a003c4bb8add10120afc10988a892ef17443c64723a1ae003c3914973852a5262499c0bb030648b2496c537001e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e024c3c3b126251e0616c93428ac71e0c2b141c7a55e28dc0e390b08d67025c359440b8f02102a4bec75704f11ace05381e6858b08bc16286b292ef001c08f815e8d670f649cb465b812e25da2e7c51f1879156609383ee8aa3146428f8d90868306dc1a044cb8c7a14447dd43198a222e2a185c97d07b20c2c11780c103ce029c0ab803d059209d2185c97d0616049c2658319101651b2265c3d90186498400386b326090c6609393a512da498418a930486170c2c4be913907b204a4265817116422c6c309807f05322cac592855116322c8c9c792610c7a14440ab831923521c2452f94588aa30a64592807f0cb62caa265d13907b204a458e8b7f1712184c03f829917262e343ec88bf0b9e2dc4930938f1716055c18c863d0a2212bc8d486470e12245448b88d12282132c90c87e50aa2156245fc365117d0c2e4be817302de44e461386130a3e0f6403f8299186230aca468783130649849c78c2902ae0c6431e91a91f761c241858916930730c460384c10c7a30a24bfc075226d25f6291948e83a7074c7c049798b32201c466492d874a0d22407cc4f1b8631522ccc8cd0b3218a4280897912ca203c32b852f125a1fe24bcc59909ee23324b0c38506f230422ccc8cd0a0216646d4807f12c125de05380188a9b1de407c854c92eb313c2f59068923f247c0b9816f185925be1c5819d05e2490c33d939d0462042c00c496b8f0e040ca2d496580fe23324b0c17302ce332a266c411099924ee20f84ee91e70f34479492d925a021c0428c7c925b34940418cbc919b003c62b8501119a05b46d548cd801e315c3cc850102c244f4666400f801e1e6442e8501119a435c62048cd82ce2f1431588cd12c22fb2466c19918911e8e29a87a2916f0e943fe400f90ba05b42804005801e001240cc00f103115be1ec856e90bb1e64939885d185a1e6475f850117fe310442d8bed0e02312242ec8b710ba23343cc8ebf0f32140465e88150bce330c0cc8c7c90bb22dc4668ca68e6b1c841e9822f05921cd4948933f01562172466c1610a01219647a88651f1122de3cc92730f3244f42808d3b227a22dc68b886d21ae365245bc3d90ade22da3ccc5010f32233448fcc5502da36a2467c72126bd23363cc85998a0216640b98c2c86af08bc1648ab90e6e4e1c1d991730ef60d5c3db48c987ca2b2243fc2c9045e0f6439a933f2762217613f937115451e66280879918aa10140b08cca86870bb41a147ed8c7a31223dac2b729bd1e662808599080a05a45e24791883617bca5c478b8bb21c8e1bf89448b3305bc280450ba67e281a280cb270a0201fc5a0816502c616645d545018a1614045c7872317562c9c4b1816316811c8e3c585018a160b74280450b8a162e3c3c58bab1012140459381631682251c10545a38f0a2772285cbad16c60f1c28082a705a22db4116850b227a3afc5a08b9f0e16022412b82cb12b24c3a285cbab080a168c5a045018a161c8c2808b8f164e058c5138b408a172eb43918501171e2c9c0b18b4112c62d8c315850a8adf18ac00d815b006e157e03a84148a031c8c18d83cb16f215bc5b1855f168200945d68b2701fe1e1433f85008e472eac391878b971e05c4593465b8f120bb41b0865b01f649840ab47238e460b845a047239756168e0b28b2684370e3410d4599804a2e3a2afc3cf06350c4607f83108a17202493990d7254a1ffc5b68b9f0e9e1d04155870b20ed140675f8b9e880b0f3c4058523263a51b4a328f1905420c5428043a7912621c41f082af036e0e9a201c62d012a109c82e44018a8618bc3f687910d024ba43ff43a18d5610aa007c3a1001e05940b58617028610142008403137e273c31e85a313b6142c46d88a10fb2279c403800b0b32157a2d1c00f074205944e7863d02d626fc2d18723100e279a285c00f0c7a1004201850b0e4e4c7234ec6e90edd1876317806d0fd910f611a841487ff14cc41c400f801e0ffc582843d161a2bcc40185a38c7e101420084030ffa1ffc3d287270f32168a2b3c7af10010ffe007843d161a200c3fe800f0f6a2a541ff8a89087a2c342b38afb00162adc3c583a087ff0e84007843d161a0f5c2da85ad0f621874337818507fe1fbc403887e8c3b003c21e8b0d07421cbc138887e87ff0ffc20086a70d3a42e485987c52169159e1d0861d07820bb43c38367020a21742b348838e5e28a221ec00f074210f443fcab70f17058c4f0443d801e10f45828af30c7e1c8e1d08623080610143ec8143114a25441e4878b0e461eec3f1478b8742188c3ec8143080a100420194e88acf0e841ff8405020a159a21ec3a1001e27840b0899702522a541b983a10c46003ca60843d1511134607f837f22bd0e8600784d10f162bec1d085d513c11e2e268800f07421e2c58285cb13c11e3640592028f17134400783a113c2176c5678a250c62150c306807d0cc91dde8b189d28e233dec0f882df25a1134626883a10bb2268a268c3a109a216622d2c09901520062268c4d10b4a0e82332c63103ce060c48f45a58bb2279c2d2923a89a30e841ff84030c2a1664318828b0bb226d433285d70b8622cc984815b138a276c4ac808107b24dac46989af09a2272a332c5990b4b170c45489da8b3317642e689d48b170f642d244778c62150c2c5444b85ce451a1d0c5990742003c225847700fe) (ReplayFast.packedGroup 6 0x9c43fe82a10f620ecc32182fa9453184c1e3870b0fca21b44ac8b1111a602248d98b22944f04a4185816502de2cd459783e506e6176451383d1100e451c13887fd054e1c9c15087a505260ecc43a82eb22e9289e1858a25965e2d142b28b3c9443010c0948a18943717642b245d78bae254250cc80b1355285e3c2814a85230f940db8290942b05940b78b3094232edc0b48b18941f2d9c5ab8b55117e2d82504cb1502d22eca4fecbc902d22caa4d5d31d130e0b9c49783fb07fa049c46089ab09a927de03082228a3f147c4c5451b8a36144461a49e786de0cba4ecc405177d26ae03081a50dd6088a4bed27b02ad175e8cc85848b9b01840cf897d01d915462ec85d70b9a30da049c09313ed0c662a8831892df0f4c4b7496b870a25aa1d3c369074d00460b68010930f202c4f345858a22161249cc3d913b113461e084d091530f4c4c345c187a624e202dc5d500b5004e2e080128efb0e3c3ce42418fb20902160c68d05811cae1b9872a8e630f6c9dd46439006220c1eb87f1030a181c3f7871703c619bc3be40439152010c39889ab0c8605ac0b98171177e2fe4590842318160f8c62285a3055627f45f349ab8e6222a40b5817100fe2efa398c8a90086147c28889ab02d605c40948bfb189a2c8c5e08c1d084627f4398859b17d126ae0218511115205ac0b8807f178122a602188a91356364428a8d849357146c94948a99412010c50281650aa20c6409480bb115214446cc8ca11ad6108c33289aa9153328c2118665115109ee049827a9417018c0f347f187ae06143f84a098086281e502807f02ca32842888ca2940b309c2888c28846708c411984ba940706741cc46118c26184461f498381122d6248dccab23d23232049c09d0126079a13dc3d313260b7c4fb827b034e08c40f3479387ae1e4c3f744cb877229ca021c04302e605c448d812900fe132c4c149fb8f3a42bc3c28783181d260e1858b1716362c545908b2b06da166a265c127008605c448d807f0252108c05d809113320e5429b898313fa132c61e8c3f181618f453544cb93f633cc2cd895b17fa2fec47884ca93fb049c04883d902ae264c16f89a293f72fa44f78bea93071e743208c1518a61e1c2e689829237010c0b8816b291e2f045df8bb50252184c5dc836d123602ec0938bc903ce166c5d9817913e627de4c98e3493e70f8c0d3819f176e2ec415785a28b370ef42cd49efa3f2463c265491b9006220c3ff86810e4e1c5c2c2840110462f0c48d84ca9357353c45f8d92915336846cd8d6d117e3542211c1270122049c167c7f509a9010e09488a9008605942118cff059e32846c88d990bb218f4093864709aa024448b87f5228222cc6a742cf82ca190405d812703ce0b3c2ec80910a6e1fd44cc825f072a1e744c1d09b214a14e42f842cf824e24bc6428cab19463254167863d06e617643938911100231cc3d285ad02f20b7c4c98945214609e464681a10731108e401804302ca22a42118983194235ac6cc83730bb21ff409387a509aa02444a287f51a9d260e0b28cff0ffe1ff439387030b5a02ec09385b303ce183416780910c6252343fa825f0f3a26aa3fac3d50222055a167cca30c7a16142ec82ce8847010c0b288a9084601fc650442382ca184c4f98ca30ffe12bc31e85d90e4e0b3c28340439152309c61487f5130630c431e84af0c261ffc39380bb0a0e079c46d88232282246c4598cf30c8e301c5f1948d0bae045c0d3809d184a018c2118042930730a431e8c27095e184c3ff87fd0e4e1c0c2d985070c1a208c317891b13dd1fd6614863d184e200c61889f7186202ec09381e701221fd429b891118562f8c9d2898293ef2eec05d81e70fea2444a6c8be30f0a0b7c04e89932666301a3fac5b9291a175c612853900c6108c25184ab0b6a1fd24f9ccf50c6e45fc96f8a0124ca13524f7d48d0c8d22a64f788a9131605c418c48a993de0c2c70f926d291e45fc4548b1d17122e2c5ac8b930c7a176448848a9a2fe0c2c0b88b2b16462c54590863d12222624454930893df0c2ca47816f02e6515c5f18c2717ee21b4618431986322e2225cc4b9298927b60d9803d0072057a358c1a50d6200d411146f58442089c019806a858b0b142ac41d783ae40e480181d91cb9075e37a81ef03ad27a601a843283e707cc0ec901c93cf1cbc34049e18e5e00824efc41f0949161631e858493bb1bac01049db80fa4a7a4ecd1a50cb527562a1806b006a00c42c449cf91220cda322ce1f12da19124e5c2230da646c24e4c3cd24bd075602f81d503d6074480741d5a12e07547fb49c79c3e079c03e85a6938b18543098c4483af075c71d49c388ea11a473049c18c0e4cb24dfc5ad0ff9010621586ab008126f620784ee937718f425785110a05251e3b18946936b0c0c13c49b3845e513a055c0ab286e29ea4d8d317167e2c9407f8b76935f1d8c3ae81f0935b1fdc3b449ab93320e5485249a9a9122c724d3c38529052696400874d0ff9268e13d8279007a25b24cfc3d902b51c0e381899b80fa12ea4ccc99b0e6226624cdc731133526760ce82d92275266e1c283791809266660b837f1a95097e12f8d570f06354a4cbd35904e92656a1c923f0fa1264e38a871b0cde1a044c8c73f1001263e1b98ce893174b8c5904477a58a49a423b49898b9a176459247818dde)) (q (ReplayFast.packedGroup 6 0x1cbc1d24a618a6a50ca47ec09102b916f63808bc083b720243ff87fd0c56082c15f853524c205642d6870303b516362de858c90f30aac31f85410526167447e887891371f645f18bb317d22fb45f58143095e18fc44d91f894bf2ca40ccc199189529761548bda8d5b200c3564a598b7e50b251cc2f1067128be11393430729286e85f90fb08d639ea4ddd4bd294e2aa24a4cbbb18560414603464b8c960df47834807900e021c0428bb2900f2c440448b148fe718fc46647f19472309a046ccf50e2e29c431b888307ba1fc43f9808c8aaf155c3fe47f58ab60a423ccc79900fe26ea3ccc64100861c8c3cc863b097e1fd417b816f14360a2c5c18ba3100e2e72391c4bf0fea0bdc021817102ca1c8c6508d991b2a35ac145851f0f520dcc6c9947d1a21201e3d4837322b625247484723a98212fa2dbca59047512fe391807f008612fc39189650b8a1fd417b816f17062dd45d1837314a912fe25f807f05ee201c0b88165194112fe3fa82f700861c8c25f80bf24ee29fc095814f01ee05c42db85c505ee010c51789991a9e35ac6cc8a558f522512517c3cf260a0ecc11d920112f916de6de8d7d1abe365445f85b71b6d28964be84ba8e470bdc0b881650e4632823fac2f7137605c40b78a2507aa0bc49218a0700f62e2420a83890fe928964dd807f02de05c417b80430c8228943cc8b7517122e8c00985b7173928964dd804305ee05c403f836f080a36546cc8d4f0026364a503c12501220b3a500c61528b11fd6a0987f48fe3200c44187f10cef199c33b49bb85ee05c40b28a1b19425304391c2f7008632f42e288071922330439187a512ef202c3fe47939006220c3ff87fd0e661ebc1d281e30f25201e17b80430c82201c00585d90bd604747b3892d925a32440818cba925b03fc0808d5c8cef1ccc33b477b8f4a16821fbce271c510b5616a83f68e3f23dc2ce46ad8ffe1ccc39787fd05be1c7c56f81850c3a1dcc3cf869f0d5a1dbc07082788aaf1edc3ff872f24d61ff43b9877b15be4f02163c2ed058d023633b8733011a155c0f191e1240225dc11d43519e320ff41d7835105490dbe05d836f0a6d24663c4929a83830b241ec822f03811fce4418803125a1c5c3f9451f87b2028452a42f782e20bda1edc3d905310c661188ced24ed0bde0b7861300860c640b28a2505ee281c03f8ca70c7617141ed864685ef0c645128043145e29742e282f716b22e4c2b28b8a85ef010c18c8a25145e297405d82f70a22147c6d0895111be24646a883d5051612646cd8157257e026c3d484151ad924662e280130e46366c3d485371ada0dbe04d841485ef02ec2e2863b0c26191c48a89171232466446f91411042147c2c289bb0e4e10dc40087a519aa167429f8a0105ee0a2c1b789111b4d2806391837f1b4e363ca4586310a6e14e436e860d01be28043b44a5d8c2619042808d171b5602ec3858cf31b3a256425785110aca234c2678409010214da517c165194e31cc65585c50aca328a512c405145e1714021827102ca2894a6080430c8202ec138880b05ce4c743fe898507fa1ccc3818a7f23be478c9aa80b70c724cf41cb8a2d0bde510a517c5d9008609c40b28405145e333252dd33514b30a844be43db922a466440187ff19461c9c2c2427187a209c48aa82a1035d0c66021852307b629641458a5b171a01fc5c980430632166252dc04314b20d069d283d301420d0252cc3d302ca184c3208eef194e02fc31d85c51946321405d85110c8e245448c91991126237c41085850e4e20043d2915b194a294464a8a7f0e560dcc1a3814f13ae1dfc0db8339033a3182528c91b14a10f6e291804307b60f6452c859916e201fc14c8b9300262e3252cc3d9008602840ab84bf029e295e078803105be268c07687158e361c543ab87410ced0f6e0b28613191a329c31d85c51946144432389170e1a45041ed4a5594fe0d060a78156858f0f941a0418590062b7c44187fd0ffe1b3c0c240bd858e4dc411783d3017a05e498389d092fb4fcc40044bf81420f640908a7f12f90c6618c84be94a30f4c921823105e24ddc52883390f1e1e5c4f183a50e662002528c1170829246e1e992430462069c20a47ef86fe2dc21edc16512360f6c441871f100629443f7862f0efe4a6c6524a4f8d9e142a11ac23524850e761ce88931371292e05082d7071606748b2867b04621262524c3b1075e0cd221ec43d24850dbe68d84bf1a290bde68189111aad070617b91e10e360a5c13f81c085ef0b2411783d915aa025c17b83b286830dbc1a04a478f521672517ccc30aca31f228fcda119e6344a021c51f13b2010c6138a2f02e62c82021c17113b2147c021816f017e2e2251fc3b9077631da50dc16502de2cea28fca1b145e147c517830b1436010c2ac8007282250aca478a3d147205cc5918b2b0c7a24444c48665295928e651c8c28947b2c540b98be294732c740cc8c309437010c05f81712856504451c816f1726286c5c54a39a85602fc185816f16b128d61b983bf05da040ca174a31834208a211bc703046e12ea517c0bf008528b629c8a2780ce03b211bc23705492886325837b1e0d2766a1580438086289c5108a2d164205a44ec4a2d82ca05bc2028b3a944f010c5108405061628ac5138a1514532c5c0b48bb4944f0c2c5138a09145227f2515c3d1100e) (q (ReplayFast.packedGroup 6 0x86c89e885b04c62c845df8be70106065a131d13d10b6086c4038197902a47f4521819704c509f6a0786291025098e2d6865884372054131827d1642310461e913d10b62efc3d191c3016a2f9c6198083043509f61318625227a47f429183a92255098e131913d177e2c8442d8be701062a5c62280b5187e50ac66d92571c3e49dc2b480b90f06302c3ce8c5e84c709f41314349a31a0a7a13ed13d10b60d2493983e710ba1f7406185bd00f649dc0a183e90a8209f4257863f1506236c897943884fb15a413e434990b62c945888b1523fa336c8c482a124ee15a458c4263a27a00945958bc923fa50ac2918cdb010a065c9309257189a299493b8dc90ad21fcc13143198c7e241a147c1990c320a3a131cc4d18ae2fc45e48c5304c63052147c1990a7600548958625102a0b9c1fd83cb246e216c1fe88150b2a17b4173898523fa290c99e83970e5e1c94530427d97822fa48c48c0c84a715042b140158332094c13e8014843710dc77d4015901249cc00a8213143a1ffc70f85ad23de196429a8747184a10b4035840a802b30a46138b1d0b3218fc10d8535184a171c21b801511ba462c3bd8a1c843730a49398bf7163a166410d8c310e022f8c28992a50c5618945dd8c2b19b602143c1926106321e74782421b89ee2c745f18087101220744a98ecb1852143461284af0c7e10dc28188db11a2086c61583f50ff109f60cc861904a6066491b8c31185a309c6318bbb028618843ec8a1d12aa1abc61487a50c4a16e4257863f11f230aa129c19906b6094c590816703b62efa129c28f03b6187c3ec827d0c4a202450e92a50426194412991ef0a1a166448e84af086e378c1a443518a86177c31280c10ab2060c9bf853684fb0a3c0ed835123f2256c3c1861f0fba1f644049273143a1ffc70f925704a61e948f780b924c21cbc39984f90cc61664094866f099a09f41b6839513f513e62578807032e3c7477d8ea51b963c2407e84f91146154c77843e997d621b45fe41dba4e6076a147c80924e61ffc0ed828f09ee254c1d4c807032d0d6e0cc835b07522f5461f43a9a46e311461e8a1d0c321e943318c4086b706645ea81990c0a0ea430c861f077a02fc16f853b018a202450e86af1f861e9464385b90bda290422683e906b62ff21f4c78329aa0d7c1f4836d070624d48298ff31a3a3f04331c63f0cc50d6e16f8c0f0f022f64157838320720d6c1a98c1e8cc747e48c68cd4875302fc16f866309ee2f246018c53028618841f18c4d0752315c30cca1d0b5a1aba1d4c4af0b7e150431f8809143a1e942ce88f711fe228444e83a91bba0fa46ef834506a6308a302c199246e318c05f8605176a2f7460181430c421c2c9878951246e02fc60187d9143a25543578bfb0b5a18942578bff058a2ff22e0c70b0b8233ca302c3e318c648dc4048a1d12aa1abc3ff87a50c1e18942dc85ad0e4e181430c889b045a0aac4398cf28c330f8c5f88c5710f2314a302cbc117d231346238089045a0aaca4945cd85ca28b22e0d28d12b10d6e1ad921c899b2c6c0b38bb886a32c940b38bc2869318fc21b85c70a06236c46e88a1231614fc2d0860d0f4a1c0c40042c58c7e49f2147cbc902ce2caa129cb2302ce2f0210dc619095e143c26641998332148c1478c5918862fbc52f8605188606641478c5917de086c140870b101644644d594c10ffe1ff45e380bb14fe304c3978733267a022405b8785239e1c9478b421b845a0b9c0848c130f0a094c10d428f833209ee40885e704e328ac13842539016087c1fe8c01071a297210fc80b0e6e0d441a4421b9bce256416583c70e16187c12993d1031a02245ed821b178d0666621821f18b2187c13d8eef16520a3c0cc8bef07b230bc61083e116524e6c14c8c5123f21e0c4ab886110420acc15d944d18022f6c1628c54851f30bc0948c551652187c092819917de0f6432d829902ae314407d91f90f0648948ae427b9886087c62c8c2f051e09ec1f485c10c3e30bc05f8c01055e2f6c05f892f184230bc2e68c1307a60d040ce8bc701264e4c62a812b0f5224f43bf914b251230ec3c0c0670f0117361de88b30f0a25444ab8893111a242418687a90316024c62a45c185be02fc60080bb024a0abc20a817917b601840cf85cd01da09e43a087fe84f70a3c621821f18b21f9430f80bf180230bc61083e1077a4e6c2d1886107d6304c3bf88ab07a60e9c13d8bdb14fe04ac0ce814f127a17023f2c12918aa087c62c8c430c3e0a3c3f282df185e02fc60083e30b46304c5288ced18a218e42f582330f0616fc2c190648fcb30bc0908c51017e30041f18c2f138e431a147cc2f043e31646218bef051e0aac302428f851e181605f8c00851f30bc05d822d07c61c2c1de861f0fca166c23c939b26ba25441af818b082a0b944388061278a0a3a10fc21f0d5a29c477742638286098c2a08604843f087ca2b8eee843f50445f78c01100630bc155821f18424d84265835b915621c44498a1e843f310c5f78c01100630bc155886905ca2fbc6218883011a2f1c04487fd1dae0d6c93f87af06a6087c1134869985e0aac11683b917b64d7426588ad10d202345e380890f2609440c68c12938f30bc9b0935d0b46292c6094813938e204a2decbb3176a2c442de8bc894cb299459548f98a8223e2532c51318991c7e541871e94c7) (ReplayFast.packedGroup 6 0x4cfc70f86330ffe1ff41fc83fb22e21b3c8f785ad0cba0c7c3978947259e10742a88fcf264e43945a6469d8a561a72319c3cb0c66495c8bd8569025520f692b80c3291e0f542099243008649da101cc311856080c5f145f791e223542fb864686270dc40db831290231e0c633463393b218d48b6867d02b9102e03180ec830b0db42054133826606140b588110c66010c25f8c0b18222edc2e1807f051e27bc2b28c0f02422f7a319c5330c6620ee051922d029e00c401f80ed0f42294a408c1711819069640181a48d37109c0f3463382e22eda147cd6305ee30520d2c7ff0ffa1b3c319853311061a6c147871d034a1dcc06f879f15261dba3fdc0a50e4252940c94133830a04cc0b587fb0f322fe45da828b17fa01fc60189ef17f51fee756816b02e22ed23e6c30d0ffa2004399873f084a1e3c17c4133826606121b4c5d9238904ce162816b06d204cc39187ed10760d044088bbf17922f143fd89ef122a245c5e1914114a21f345008a7f17721dfc384814f0f5227d49598bb0907702ec391883b106b281c24c8834907720445df8bc9178a2ecc2e18564906b29fc4eb83d5051652442db8bca826705ac1b482c507c61904756881102e22f245e28615106a04cc15582af17662ec40ce8192906b14cc0928095104e1e9418686631785209e092809501761054403c8070ff904ce1de8bc5177229fc095836d0f52053c07c8861107a27fc3bf8709178604cca23935f0bdd0da62118043025214cc258817117722ecc05d812703ce0da404a8bb105ca204e03080ec902305c45e048078a6620044d2873f280203b23fdc043178a2efc5e085c30c26144432345bd8a5a135404a893a880f14cc9af840689630f4c258823105be1c842de81e68fdb18ec3f647f98a6602ec09381e700c64b6c96780ec88074f9425b81e7024e045c2014369845a0aac1f18369036e132c91188aa830b06143f2440b8f5227fa0c2c7f9030a0f5c441840b100613323fcc17318721fe40b8828b16462c944f7841316411fe60b88b2a8fe723b406147e582e205cc58c477b8a6602943908a75032516de1a685b707650c0631187d9077e022412c8cf312a2256c44f884b060113d617683e5106a13d2356c7850fa225044a188df22824fda186c7b30f5e061c212424385da0efc456824311160c3212ec80b13090966385808904b233ca121c7d9115622b444f9141048506b617381ad05ca1ab412e8ce48d5b0b4c17281ad054e016c3568cfd19e233741f181990b4620ec3118cf9126631a2356c1ad04bb14cc17282df01c626943d092cf1a0e097474b442589de442c212893087e71e0435641ad81c606b21c9ce59025a3d2a18ec3f307da07763fe87ff054251aa0d6d2cf0f4226944a382d305ca0b9c16f80df054e0e4c683805b03ba1f9417d8d0700b61c447bd81ad035602b4334800704760ecc1ef930923de12943bd8aaf0b5a17a20eec1dd06390e4e4d282e505ce0e4a3f2ccfd19b21c2c67b477b9a4236d43858dae83bb1dec0ee81df03ea38da0eed01b03ba3a223c0c7811386286a3c0c46308de11c4732477ba14e39640f08ffc8d7f39ec9df845d1cd91ab6a638e788c8700fc217431d99b233dc67e870b0639018e0318018863b33f46788ce5063a337230ec0f1248118169fa8d8c8b7b02749994557822e053a2a9c6cf0041100653f8ee480b71ab402d42c590061e4c200405b80b6200c162840187ae1ffc20587330aad0fa6172839886b7126491d42c58f26016a147c71d1006220c30e87330ff61b243b2425d9a1251da122c7b91f29069627780fd0ff9016e225805b17de01fc63f81631a31016e03f805b1aaa304c0b18c9280b706941478245034a0e54617807f195203fc6b782ed06ca04746d285d5146a09747a4888f0102098c2f888e11b2e14e402d871d1379091603f81a50b7a4e6c1ca8245051f18bc40187ff0aa6100438e8968848b0bb41f083bf023a09140b184f3198e374c6ea896b1112227c11682c4848b0bb41f083bf051e2f1c628871d02860fa41ad81051e9622246ea82448b7b30840b18c9c8803200c44187fd08021c5c33745539006220c3fe87ff0d9e1872200c8030801069622581a4888f32fc662850f19690696a0881a50b7a34646aa8c2f19e20dec0c68447025236a46548d19077e154c6d2806d9006220c33b806c888f16f468c8d55034a33c40c68d3d055230bc11683bf04360e6ca6f8447247645fc3bf80fb010247da2dec1a526ba0e6c046938d025218142de8bee8c0b058c6498ccb1006220c2e5867700da047427985eb1e9116f66098bc717b631544018883031a19dc2a9806d18a1158e15a82ab19b91586040855b809603b2278c09509e10696401888305ca1ff405d83a5082a1bac0d28856811b200c046426d8b8e09b22a9c1050f0e1afc3e745038b96203a27cc7cf104e0fa2278c4ef09e2109c25b801880af113402b419986f20662162c0bf1915086e1ee86371f5e27b20f1c4af058901b644188030c3a01b438b821b03c513363fe87ff266a293a205c8030ac2190a1fad18706890fa61e0943084bb0f0412e878728350e9e1d38369055e22ac90e437586ea20ea1d4c55b065d0d6e1ad884704b90d6e082835a86bb0d744a6880086b71e1c4e942639a320224654421b874a0be20ccc38319c900560cc8015051e)))) (q (q (ReplayFast.packedGroup 6 0x2ec39387a5016e201c40c87d9050e2f9c5df8c1b028613d2143c4b502860fd4116808906023b141438ed687eb2fa45f0858505da0f941fa44b5978212d45d9481997e2308c5e481430c2e13d2403c79917f2300c5fd8bdd096b16148dd8cf280db1e6400281450f9a01b20a2c0430c620dbc93b93550a6e22e4512406d80861e6425a87ed017601b43fd816b028905fe02187990fda12d40a2c14502fe30c23fdc0430f321fb425a8bc50ff305fc5e4462f976a05ac5fb406d8c5e01b444184bb26a91f565fc851117f51f363e6816b14091f365df851117811e3e0218799180605fc5ff47818dde50a20ebc9af03ad1dde31d817e83ef06340fb47718b96291a0a2c043028913c631684f084b30f1c12c426d8c7e09b20edcc6303b5094e30d82528e87186c428458d93421632319c3b70c650cb619681c28337010c0cd418187ca0602391c5330ff51a7638c869c834b50340d2451b8b721e0210fc2d1043d0bde17b851a8e23186c48c43cd879a00522a8c55127fd18463088014896b1e6425a46778ce219da383c9c500291b7e0028d348db70bf400242f7897a0bda23bc63108ed1b160e687108d330df436f467b831a0df47d346738ce63b341268b5a8ce73f44a7d90628cbb1ddc319c3e129a107de15b837d03ed18764c887fc8c2f375c0a48dcc8c0714340bf45c387ca0bb431d83670b861ea427a83450c062f4a309c51102fd16de2e185b68c1716ec28884af0c8e24548cc88df0a0e48fc95f45cf825216622dbc36714a9163e15585a289f30bb41b384f881df14542c7948f051616dc3cc8043147a0f343f6859900fe1fc40b98b25164203bc59545b78826523a2c7c2fd0aef02fc0024569936e1c1a2b2c4bb26d1145617e83cb27fa0012206cab924d61cdc99787690dd21032271c75b0ec633d20f0cff11c96078483644e1883a16a425544bf812a13ba206c7f70f5a103225ac6170c262efa259d4bd1376529c51d94fc8963106c29684a0893346fc8d1444b88b6439a214c685280110364db934a83e74e9c0f9912920e1101e0308a3087d34f4c19b43cd9316173c28c898a86d315dc010435da3be0c4a1a4c1a1280a19ea19ac7a52295043e2f093f10586043a196c2a3236e4bba191d1b50de9043e087801885ab26240b483688587150c9fc429b8932055a147c6150c2e2f22141c3cb081909761c493bc841f029446742038e321dba08bc3cb022d066e3cc8c40830308b41549120828b1e6461641339016138208bc38f278d03be2dd891080e70f3416a4005800a190403980ef2982446440582e708964c741fe8bf319061e643fe825d1a6e1ccc3d28a191a6610048f18313041e34c2077c073000a04cc6978bf7058a1c8c7568165190901ce0028073080a28a42028a1480e700140998b6902de2fda014c673283d0016101829b022e04cc88c880b05ce112c98e8523130a1c9c50c80050f320a3c6068bb717be302c38580890b0a48448d9400590160b9c4c2812b01de29fc88c84010ffa0ff498e8733239e47bc8f3872707f6148c0628641267a23043db81b3039a1dc41898c4f0c8217ac4ba901921de3d9c7ea911d03020a0c02486c500521a640cd885510b22064002888109660b0c125824900e60512189c62d02464d5214dc133022e0a6c60382f71a9d0a6e08b81330406301c130828582ca3232130c533107508ee299877b0326084441c4203822e080c08b813304762c645b88743097d08ee099811702de10146034203942205940b78b32834f3f0c8f68800822f04cc31994c1022e080c0d38c290fda0b141a08c31177608ec48d8a51032630ac6138511156508ee1628c3106822eec61685c318521fb41e980bb14fe305c0a789d70f52083c615823b184e1444a6c877f066a280c19c423b85be02940c98721033a101a107d4790535069e08b820307a602ec16282df06821e6405281930e42246c0ce81a715d6070c8ef8399080e4d9c3058165192a0c4c65342038962010a08bd4c1022e083c61685c307d22eec30b8be318520b146188565184e14cc11d8125104e02543d287cd040508ee6148c2d0b862f8c6188565184e0fa45dd86170fda02ec320892f14fe305c0a789d70f52080c3169355096a4d24091877f0f2e1e3c196832329b2452c010851506e2347c1428bd100ce0892101cc2b28f2080a107c0bb022e1e6410783cb1c46534c1a482f1071215a408484152692501c1ae823b01ce098433480df221622421a4c0bb14fe16dc0a789d709c5083e08b83490f3214cc20183e90f320b1431680bb0c8229fc9aa814f13ae048c9a4877f076a05946558c95194e18543f1820f0e550fa603f83e88693045c05d82c507d21e642998349024a105441380950f661ebc1a981870b7a13bc21483030c3a273a1a4c5d902ca328c6558c73194a18f41e383490b1d0fa605d8834822f5304094892f0086049c04a80bb03ce04a421182c5022e14cc40387b10f5a16b40c387f909de10a4181861d006a224419b83e901d9182e0b28c608b1f329464a865d194d100e09280950f99048e305858e822f18b429993e5080612dc25a85ab03ce002404f8117084e13c47e687190f1e048c33782850e661b6a3c8c7a906e20cbc9f687d48cbb150452346338c6620f22c7c62d0f22163a319c80b018601f492b856924ee27649f2892f0796) (ReplayFast.packedGroup 6 0x7f615381fd04960934755423b8c564b6210ac80903b902ce002923700b501e603c80b28407001468c93ef1b5907de0028d191b5a365c4368d3c836700149a641b187e6146c0d88a1b08ce43220d8c4731fd9069671e902b01963b1a0cdc0051a324c846aa417382e600149a34199800a34649f58b9082ff00140cc8d5506fa33c20b9c00517222d941558b6e82e305c467d878519c505c63c1878719cd05be0028b7b175e2e143a18ba682d70edc32e415987c205620b4cce110de09520b2c78502b30f0c1f588610bf6090a0a2c5c703ee1a64433894a823f16fc9128252823300141458ba681e7001403f8bae81df16fc12940bd800a367a007c6370e62070407989b2801708bc1e9915715d609d2002c00b01de0f4c00280bd06160d5a002c00f0009002e0078577001e1f94007800b16e205bc603400f801e051408c800b291d046603f800e81ef03d408f400f8232003c0b281710f320bf400585d906fe1e143c591e90f4a25444ab889310421f5c36e87fd10022ae43a6874b0e7e05641308827017603dc6428395192a24bc65382c703ce2b9c6304159a91e030c9ad9261221623b208cc00f02de05940b88799001632ac1308b9280db222c4b540438a6613c2007c00b001e05fc30a83c302320f6489c806d0086166431d8299189e1e143f1895b11e20f3432341198c2a002ca47806d034a02fc25a862f025202ec0f3811902d627cc0c9411985fa2664a4781a5096a01b430a8c29182e1e140d88817184a03ec9f88284801f05fc0078119017e01b4005878523d20de44ab895d111a22c40ac84cb04c2184a0acc1a500da18bc5ff922d025203ec4e98bf48233003c05f817f001647a44a88be3001e01b41e187d9034a30b4094816904c2050c5dd400f82fe1854005948f147a003c0b991e906f2257445884cb162e2ae406087a5148204648ea86651311003e0058a3d291e05fc3208b1d0fe247a44ad88f102b212dc614863d0a3206c47dd800f184a30ac332891e82b347a44ab88ef0c6a1e1430a800b0c1a499429f85a502b203ec6f48c2b0a8611242cc84ed0c76180a0bfc00b186205fc0b98215165505a65fb835d182d046659594ad1289003e30a87768017002c405851528c9002e28a880b0c82003ca69879900da010c1e6800b0bd6313c8828947228d003e40586410ffa1ffc9358733000a003c03682e7034a0b6c4c683fd07f62304101840104764cf453f91cf101e17ac0d98fd5223a0c247b3400f901649ac00287ff0e4e1ff43d285230186077470f917b00fa0ed408c8169001e05bc3c58b44801f0a3c5da8b1117922f045d991e910da146431e895b177e1fe42fb800f27ca0b520b4c80b24d6030c03e92610a4600143ff8727028605940b4861713fa282458b8b2323d21e1411681b112a20a1c58f8269164214ac58d92050f1a066a1b1c39707f90d76116826886031fd41804343859245ca180c363068502b692880ad02b1080e17387ff0086261c29986eb04050bde381860c851b3e2c684903e850f175c6f3428592920a1407f8103194909067e187fc834b15dc07bc06d04c201b407b81a5002605942c986410482263411d85b7193509060b281710b6e1e2c64a87a5104d06960d2821584c201b20d2c0f70b8a164c0a282fd00da19040b881651956202c11d879d0bd633243c3911c81ef15dc320806d0b2603dca69880b1eda0bf40d28215033608ee173880b07fa26343ff87fd06ba1ccc8f1421597922fc40a180bf131a300c2e18c22834b0b9c11d916e81ef01b413080f683370bf4320879d189e17ac3c2911c81ef051417e859300da02fc0cd83df034a04ac07b8a5b0765069603682fd03360f7c0ee8613017e18bc0bf85330c82209c09287f7190e1ebc3d99467012a061c21284ef0b7a10243ce85eb0f0a0c0c6f290171fa63c3c88d90a5051a09020cdc1a7017614cc32082df014a1c840c9877b015608ec07682150b9a053c20a86fb0bde266484a8edf1e924234850814908b22ef20a2c1a500db01b4173819b00da0b4c002814505be0b4c17282a700861e6403f89a50f4a0a1c62782f7188230fc62292bf231a121a17bc0430f321fb417b80430f321fb4308870718ad0bde2608511188e30a45eb83e306e90a1e02187990fda18445fc8bfd17fe182c5fd419b8f320fd403682a705be0b94169861303360014317822d031a11e40bf88030f42037c07387cd221e3744968905483372ec40b58bd082ff2f240b58c3080db01b405f8287000901b605f806d000a05fc03f86db00861e642c282f717da2ffc6168c57033625842cd42f780861b6c2c2807f05ee1b6c3cc86110086190462785eb0f3a0e544cc83010b7640b485282ab04bd0bde02186db0b0a1e643f6807f0c2204946278301012216ec17b8c45184e0f8c2c742f781761c1c260850d08160bda383cc4d0c16314a2ddc0430f321fb43ea878e8b0b162c05083d90a3e295c93d44c1898224445f5417f8f320fd402184b50c76184420487cd0c8e24548cc88df0b0a200c3fd816b02fd16163ff87fd0e4e1e942c292bf188d102625a8641081216ec0b58bc28c272f8c0b58bb2896b30b40b58bc487eb2efc0b58c268603010c3cc87ed0e0e2f9c5f4861317e101b605f800500da0a1e40583fd06be148c8a391190db6010c3cc898d0ffe1ff4497840114fe)) (q (ReplayFast.packedGroup 6 0x20c65649c7898a009c7e5852692171b2c95348339066242a4e2cb8d02c62cfa419c833007e450a4e1cef521d2132485949bd810a4c2a4ddc08916c126de37289dc936b19242d349b38f3a04744d88b7d1e9926be840908b08aa394a403c36b06ee201a45fc6990eee1f5445f87f4934301444d049ab86161e141ba48c1907623043e649a1809e182a36dc1010db50216042808704d922e615688b8932351740db818d1d4d104e062816d1dde104c00a498f9046058431e498b901e0584323498991b6058430541d383a63fca4bac28b1ddd25ae17f903492d321cc40c8847055e14524b0c74d0e620d843fd403d807a162a296c52d144d25366838fab1001252e4a484591d05252635f844b08de115c738444b88e611c422546bf8d7e4efc23a845f21bd25161c2898e927b0f4c51c493b94423d3c0968e5c926b1ea43564917873233b41cd47eb87c62462219c45b26e9071e2988efc805b245c0e38a3700590ce63f583390d4e10ca498d08721321314771491f8bae058c28d49198c36368a48bc1c7122e119c2278e70922f399422d90b4922b182432b49118c12194a484c54306a24b84061490787aa006c33e823a807b00f40a748ff8eee208c0b1863c91f723eca708e4491f74bf4235845f207523e6a2988f9209611d482648f988be11848304363a6220d8a470d3391369170e0708f1a8a17185c02d863687f314ec5ac43178f06186ca6a426d8b86238440691fd148600943678c81054209b43288c7b11f21e0c6378283079645c45d98c7123ce3c641d9850b07f2316c2ea8c6d062e16b40db901691f3170c470880d04da194463d80251902290c3d283c311f221245d948f986fe2eca136c5c311c220341368b2f11e3186429d82c684db03142e188e1148605ec63a87a523fa1c9c40692731d7e094c63c82bd04da31f42d682130cb210b43a384b291c331cc2e18a1d18f21e944708b2f0c3248dc4aa8c7d190218943318c7a91c331cc0b68bb291bb116c233909325da422246bc2d111ad236e202851a91af0b9c46ac405108e0fd40b0883a90d714bc3b743bf902a3c62128c3bf045a0aa40c6886b04a1234679e812d1c9123064608838919f031c78048c1902622fc36f48b985621762436cdff019e39f2413c10b07dd0e4e1c98139025e3852379d1391ddd0de617680ff287d0d2644081ff0f0e0de437d88a110da0d7c00a82e5017602fc4138c87082a23041d283490de522860ff80150f0e0de437d84d588263bba0ffc881070a0dfc34c886d06be13540ff88a089ab0bc48fd938907aa101e20a807b248507fe1c2837f0d322204436835f05ca233c0ff8745080e049426a41ff870a22041bf869905e20d7c094878d0b9602fc1da8a0710da0b943c987771002159c3d988c113c6184c468874d0a66061c3b480bd034e1bbc45c85ef086e4df487490eb0512092c0ff48d18c2616f431183c904c633cc4ad812f1fb9233e05f87fd0ffe298c460c2e50dd6068c643822091730e143a148a38dde0b9411348a1870a206225fc187097d227e35086a70edd0eb61e983b313a22bac04e83ac886700fc219489d876a06dc3fa43ad875a4e82441c467110514260e6823d05fa06341cd922a84db09b41cf850889e71e945214005800a13ca223c005088d181600286048ac700142b141ad800a06b202dc00500b50056002801484c70014131489b800a28ca441c00511ad0bfe00282fe910300149cd4879800a4eb2439c005266d21b6002935c90d300146754867800a4e0242ec00526812166002919a90ab00145f74851800a2e12423c00516dd20f60028d00907700146004839800a352241ac0051b7d208e0028cce903300145c84817800a2e822eec0050bb9149e00285268a4b00142924813800a34e2407c0051939201e0028d4c8ff700146bf47f9800a35e23fac0051add1fc60028d828fdb00146d847e5800a2e9a3f1c0051b711f5e0028c508fab00146d247cd800a35123d8c0051b891e6e0028db28f330014665478f800a36ea3c6c0051b511e2e0028dc68f0f00146174777800a36b23a6c0051b2d1d0e0028d8c8e7700146854731800a3582383c00516f51bee0028c128db700146b24699800a3552332c0051acd19760028c548c8f00146104641800a2f1a31ec00518b118ee0028c3a8c6f00145b2462f800a343a30bc0051a5918560028d268c27001468c4611800a34aa305c00517b5180e0028ce48bef001466e45d9800a33622ebc00519e117160028cfc8b87001463f45bd800a32a22ddc005196916de0028cbe8b1f00146494585800a331a2bbc005168514860028cf88a3700146344519800a33da28ac005169d14460028520898300146e044b5800a3312243c0051b0111260028ba4881700145944409800a2eba200c0051a810fd60028c8a87e700146a343cd800a350a1dac0051a790e8e0028c4a86eb00146da435d800a36ba1abc00517310c2e0028d5a8613001469f42d7800a348216ac4a9094a17943f542c78cb20fc432b428f85ae204a143c7b10e750a162f1879a84ab001412a89551b5909560028da11b5a095430c8daa84ab00146d6862b1956050c3138d99095e18946d3860f0a8218fc61888090ffe287408087270f4a335447b88fb108a1c34450882314b20e8c28384c50299094e9358e1e848740bc81384532051) (q (ReplayFast.packedGroup 6 0xe041bd8698820b175c1bb8602800b001432086fb020a1f5a002c0050db6163a18dc4c9098e3d4a18ac9cf260509f62dd831b196e0c5413e891c86370d1c18e8c9f0b760df464783cb101a47f418d82c7050649dc3ed437d863a327c2dd83471966203452187a5177a004c65886250caa16e41bf8caf0c7e1ab21a3c5bb063a327c52185ad13f20d1c6568523137a065a1a3c8e90b750c761f3891d062b16ec40488f086231864163429185220c546bd83111ad21fe44aa8619143a35cc3128d770f4a198c6ba43158ff218a44aa829086231fe418887f905220b9c40a853b062a35c4202912b05b64c4464b86251a1a160434a867e862b1fe414886270a6244aa148c2911ad22e042028c9702c23062188c0251af50a465c0816d183109f613e8a96840310bc218842c836b06d41a7892f050e2a74100834f036a0a4496580bf23ce20042da844b095249cc3a1841306ad0a461a7838f125e0a1c49f4201869e0804a15892e84030d3c1ca41b5a3420d3c196820125960c442548291069e477c0da835f062a1cdc939876d0ed21e6c3fc806d1006202c38487a90e860d1c44a914128b24c3c90d860f0b764b644d54315869e24ba188c34f040e04ac443941885234b2c1a7844d0896081c360428da1264224227909e849f07cc1da883b02c60fd43ee82fd049e0a34460854302da4b8442381e7013614da146c129049f0fcc41d81f3076a058c1fa80130f9a1e14127836f02da211a127c81310ba0bb439593ed137107ce41d88d510160bf40f985f91026235c3c283c322320fd431184d101fe223c445888d1096210c4a1895724de0d8c0a687e7107a09cc3fe824d049e0c243d284190bb605043e9846d051907ce20283f5107626340b08846838710140d4ceef038606a447986368353070c0d481f310161c1c3c28fc9047a1c1c28a837d28e619ea0f9c1c322aa10220e1c1a90e0e15dc0e191470812188c459878512ae22340f985230c6d07ce0f9885109a2102a0f9c38d0a2a0c4420541c383520b7418e41a98aee0c54a15931d1016045c423872f0ffa14543d2838910a2070c49783710792102c42487e503520b7414886368353102c28a8851036e3fcc154863703521a0428085cb0f221b74a1e81f283531c6c0d4879707550e261e582f107124f6c45b4315a8564ef492b83148e0b235c0844527889a149a131c2630e991afe2c483410ccb0f5421180bf14fe49dc4e6829b00ee1c144be465b877a0f1c30945898b12206442883e108160dac1de83eb115a45048fc89750fc91626777858908261f740ab92d90222209a2c4ceef07aa1f742c4801502da055c0ae92d90216196c0fb45899dde25d43f9406d80da070c2c48167802a503400a94d30f0e03140b382b90de621520b3c01529a61e1c37d86470e3a059c3208ad10efe4f640b54167802a534c0b387868783146c15883f487770f0434c83bb0b1d0f061db83c10b79185e309816704d90f4606283d08bf3204c1b386de8b1301b431e41c380da070c31e44c1817e24ba214c7a50ff9070e02d840b00db070c036805b00fe3bba0d9c1c323f5003e007923a833306cc0cc43d1810a274c30a406d83861ddc036816d08110de607d812284e714e403385cd0dde1db43b780bf04e6272a036c7f103861ddc1b58379017e24bc05d812703ce01b43d289a506b20f440b1882287a302fc2118091072a14dc573879d05fe219c7ff406d86f2070c09380bb0fe21ddc1f083d108460244332853705da2b243d8806d11290f460e188fe86f3070c3bb88ff0fe21e2c3d4836b0a3e02fc2608617107218fc26588ab1126237c431915b0cca0a2c3d841c39016070c3f885e70c2e0f443328365080a208c1e080ff028650ac3ff87fd10721c9c3d283e509ea2b242fc8895113221144458877029a0de4124829287a310141e58ec9131e10221d4c40504d90946202858e8387534c1e8805b1e32179c16281c310a2211c31b84050e0e274c2bb82ed06ca0fec07f82e304a214520e1c2c50bce0f4478c94d300b60584202898b0b1e0fd413680b50b6e0fec04382e311b6070c4c842918ffe1ff439387a507520a42203c07d040906fea1580bf1ddd051640c91fb0f0e101c094878d017a20640e088a10b96080c0a282cd037e1d0c2f791c3009e10dc8468e6f0422087442b8ab8837f06fc16680c10a561bbc21482231ef209cc997442980ca10520a2c819080e070410181290f1a1e1c2e587770d321e14450861302ae02b42eb839b0336013433d81451f3a1ed470e87590e86126ca0c842907dd101e3c38699080e22fc3c387f50f1a02f431f836502ae1ddc14c927702560f6429b818324ca151ca5a84d70b1216e449a44079032156400384070a6e1f840548202880f22fc3c3439d8f0616fc8a5415782ae47ec40c41578f0e18c43ea86350eee20640ab878d00261a641ea820311424e9443f83b5073a101c3fa439d8f061ea439583e510920e744a041578f0e18d431888190d7e0f5410186b310fe264c9c788a902ad1afe09488be88971afc4a4844b129639ba045c061011525ae8df91c0848f0474102824683a71e744b541cf839e0dfc1be860a839f180c1c386fa82fb074c9da81cf02f927660d59251006603b20fec1fd27cd275e27d8f9893a7274c40b80890aed274e04380830b6d273e11e89bd2616) (ReplayFast.packedGroup 6 0x65c29580bf0e6e2ae419683ef06861a14938933d24f203c407c863524ca048c91485eb2571090e03680bf01e64fec39a81990b1107e611581fd017e0e641cb84050e6a07e211fca7f045703440cb852b045608d42ac841f094616b41ac42398f3a0bfc0e780051e9908d60688197045614ac4ef8558845700bc2ac41fd81a2065c295932e83f349dc53f80ae81a349cc06841a983f206a4757824b1df106a6124824d1f790346068942b072a50ac05f84d481a30344939942b1101035e2a885f10f3a047417f80051ec9034693980bf01e606a40fe822b089a01c40358d05006a13bc11a80d701a21d4414640d18d06034477084591db508d68e4832281af40a4815844f204d032606b80c91db906a60fe822b089a49cc11a8973035108d606080bf01e63de4272803b09ae499400c41fda4d61d740fe844d157225cc3ca84d309b6499430683ef0b66109c8bb41fda4d61d5c3ae874b0456113405f8d05089a02fc34b942b0a5e01b43ee9109047e07f4152823507620ebc20b8331047107f60798b3903fa185a11fc0bf06862ce413c4239889a25cc05f80f307be0ecc14e823503324b541214235817e1bd2115c235089a4704143822a846b0b341688399038602fc2268071046a14bc3b180f313423972115c2cd05a20e640e1844d017e01c48e18947259e08aa11ac22b0ebe397446e909e845719b421982912115070e0e1838707060dc460b41c3928a2f3a0d4c9af2552393c22d907e8343269c4d4405380a6065a0c2c64706c21bea0b7c4a90896065a0afc9311db2130c76e402d894a00b40cb41198152105208ac4b3032d04363ee806d07ae0434140823506b61c14777410d87ae495c92141038822065a079c40b0352040c0af81150fca1754079810d07161e4c08c415f821a040c079838b081606a414581290a0648ec08cc1a902060a2c3f281c31142206420483bd23f20c5c4ae87a511622ae44238969243903ce0d4810307aa043417880f327b64884921822b08160a2c094891b0bd6140c31b81190316070c40c81030352096c0d08039102e14540af82b508f2102208cc103021a06a41ea92430386228421e841502e608e481683a5134903ce0d480f30352040c08a87e501f604340e188190c361e0c8fc895711de45740948964821b040c0d4810d0231044e2d085fd0b3d04360898409038620641de88a10816212408687a50c3904360e188190226102442883e10c36228486382a7030a16641de81a902060f5442487a51572049c4b4864502e5040e38381c31032102c08687e502060ddc089840902de004c2e7410d821a0f6c0d44165927244da089c07f035104360b281c310321c1c205837728222ae420487a50f0a043428085cb29aa17cc356410d8352059431b81c310320c2ca08840908161c1c1db837715721e9442487e5054e1cdc2828851047e176c0cb847702260434551423f87c20bb43c287d9076e1f44a6a8943104217ec445823f106d0c2e185851502ca18dc0e188190e0e06a42058377076e504439b8ab9059a10243d2878510921f940ac8851063341d41d782988617059431b81c310321c1c0d4840b06ee0edc0e6818d28221cdc55c840907361e943c288490a121f944a38631089202b47d1805f23de275a0b2c6370386211c0b981c310321c1c0d4840b06ee0f8c03f840906161664094816510a10c2e0d4807f08121c1c0e1881908160ddc26588af104222ac43883e306131e142e587d10f4a20043938292852311cc22d908e84fb176c0cbc19706ba1d0c404835d032e1d0c1c4827d0612363c31187d902861ffc393830b13f2195432c8d850c4a14346c48d87095e0c646c5861905210c662a0831886170d740cb874307120c2c6c28a1312390c2e0cb835d0ffa16b46c585b90f4a1d0c1848d8f071209f40a1830b0cae18946c48d870a8212bc31f871e86170d740cb87430ffe12f438187fd0b5a362c2dc87a5071209f41848d8f0c461f640a186490c1a361c29f903686130d740cb8743100a18a41848d850caa195c3ff87fd0b721c0c28687270f4a16b46c3860d1b1612bc31f853f0a0e0e7c2ce430986ba065c1c742db8ad6270216bd19302390a460cb83891239065e0cb838904fa18ec0b0835705ce202c988830b07fa0d7c16d82d700b60dd43ec81430ffa263405f87a5052213d41844197901a0d1c29d81970cae0fc42ca4347832e00944668a430f4a2034163850d068e172c8fe8727071209f40b08b970c0225445cd916716e60f2c40a83bf0506467a0cbc12905220e2413e8143032e18ec0b0837306ae016c05f837506121f6440587fd0a4653043d282d709ea0c2a0cbc19712f627e20cbc97b071220540cb43479d7e005218ad495068d065e32c853b10b60c540cb4389880a0e221c7d0d70e850e261ae874321ae076c1ae84050e850df6390886a86bb0d741f3837d123a0e0686b81da86fb0d741bd816318c609f21bdd0d700290d761ae837a86d724bc4f8822701ca1dba1aec35d02520d7431d879b06d6016c1ba836f140e1fb4009830a86bb18ec1ae836b82c609f21aec63b05220dac02d837504c202fc1ae83090b360b5c01ec2df0142147c4c9803d04f10dee31d816d06ad0d1e1bd9125068e44ca1bdc37b0f721f1488f437ba24e1eec88b43478f7e447218ec0851976020c6914105820a))))) (q (q (q (ReplayFast.packedGroup 6 0x6f470f8445085a00b20d6c70b0c3e06b4437846e80f7095c17381dd01e62054328853505a20b8c4f58ecb01e6195c315801501863b5470f80b900f649dc1418b7d13621e7470b813913660fb40d7425785ce077407988150a6a257a0eec0db21ae073e40581ab05fa0b7416882e305ce251c0ee926107da073c76a946083570b4417182e7035609744d292cf1016251c06191ef1daa49dc4df816e835707ac37d418181fe0ea206dc18111ae101406d82dd035600544c7816104da1c0425a41eb82c209420d5c2dd04e1060616e80db080a0b4417182a7004a251c8958625030206aa0efc77f02e20f2c141812b23be0bca0d5c01502c209b462e8c6b045a20449e44181902a251c06d82dd05ce101405a808503d60b4417181811bf211244f581ab1bda4b446fa81df098637cc43683ed151506ae40a80db128e0b741738405016a02140f581811bf211244f5865905a20b8c13181ab28c2124c12b426387da0d349c741eb85ce0b8c1688ed483bf37d412b87610a6a37f40ef83d703d637ba12bcdf51bf2130c6ff87551bfa00b40ef834b1bdd07ae1a58df683ab1d248fe41ab9be607ac6fe4181809a005206dc405002a0b8c06d816118c903be08080ee81b70b7400a8263102a013417380b505960b44171802501863b540b08cc10356036c286844113d61e8c93b8cbb0f060a0c3ce8e0081b706ac00a804d054e036c41281808357005413182e305ce0b4476a8e1f22f601340678947102a005432c912b0c4a046c707892d050626fc095418184ae0b7400a816104da0b4417382631c3e2054171818119320a0c5218947259e25340d5835303a90b2e00a840502c232e2131c1610b6d095e16888d704ae44f4644425782c200520d6c3c52399037e06f826307ce095c0d682cf08ed037e1c1801504c60f9c1a4816305a60b9406f826304ae0e0c0d682cf065e166c1fa40df84c6037c16f80c5054e142c17282d30bb21fac41e4263835a095c1c1805b05be031417382e505a609543a686130bae196c3858cf312b20b2c167847484af0e0c0d682df054e0b9c036865b08e21d34309870b19e602fc4ac83b5059608b412b86bf04c511c623882e510d111c603682a701be186c169885d218d0e0e1c181ad05ce3ab423b438381be06b416f82e705ca0b4c23884790c26175c3c384a510f60e0c2de810109521e3409481810fe912a616f82e70cb6047c06f44a581be0b7c173865b12ba0a7a23cc2a7035a037c17382e505a611c41f1838308f22464305447985ce0f8c17280df054e246448f4471876a20ec0b18ead07e9047e08f829e87073ab40d640df85ca0b7c06f861100b61ec429081ad017e1f3417387d50706166c3f18ead0b0a058c3eb40df835a0a2c17380df01c6039c96789a508f2341c00a839908e111e600a83531a0e11c6238891e88ef016c47f40df8a6618b407180df259e1e844d2935f09de244c8f7869b0bde05ba197c2d305ce0b7c15385190e9a28fc2008383243a22ac44988df05ce1d3428c838305a6100407180e7259e26943d28d07065e1fec09483530f1e005436285cb022610d40164475876a098c947447387920f1c13642cf824a037c16744718d8a47bc0164369874a0da2237c0890e16133a236c7730aa511ae36780fc88d322d48fc42f78ffe1ff41ae82f688cf239c2284465949e1ffa231c03508c610b21a1c34308ca43141df910088cb0fc41db90ce868743b485c834321c5118e31287aa88c3182432a445fa08241341df9060889b40fc204903a855f0abc48c4059889a016222ec44d0dc1116e22685dc88b311342924457889a1a4222ac44d242d10fe226843e80bb113402e4453889a491a21dc44d087511462268510832f11ac0cb444f88da065a225c469032d01460288196889314740cb44418a2e065a21bc50f032d10ce2e881968863119c0cb442788ca065a20fc471032d105e2e481968823171c0cb440d88c2065a205c45f032d102622e819687f3116c0cb43f388b2065a1f8c457032d0f6e22a819687af114c0cb43bf88a2065a1dbc44f032d0ec623a8196875711cc0cb439f88de065a1c7c3d3132d08fe22c823e87170fe4309432585ca0c921c4c465138d06660628198870f23d4470429b87aa0a6a1bac02311050dc603388a2851f0274147425584aa2e4a1aec5b30a990d6e26681dc846f01f411b431b9ec20c6c74f43578d42190a1a3c19711f620bc47c434388c6065a0c2c80703090cc630d86230b09093e12786de865b158c41e82af0bb10c8e2e98196862f25e42cc91d31199013e027819686170fd415785bc834b19f46e740c9834a0324a3142f1870a1fba16bc2d719ae0ae467742d7856e0aec68842b580c2006214ecdcf00290a4636c86cd00590a361199264836306c42558196850f29244e8425b898e4de2086c05b0219093667a82d6849749140cb4243886e065a11fc51111362394000931483e707cc41c423984da058442a42359e9a04b472d41fd8f3a13f40b88f4c81830344a1580bf1dde03048848a7f0019034607480d109b213a49aa40d181d2136427480d1032e07f43718441046907f6a2a818681d307e40fe81f901a203a40cb422b872e047411c40e9888214ac55c932f0e721eb420685af01d24b3c91484e083fb3f0c55c41f9845607f411f81f924e6090c03687dd01a2) (ReplayFast.packedGroup 6 0xca40e4c1311e410646295815180023e2c0a88f8708123e341f8832e82a347040008f8b0d961b547c687bf1f2901962c980011f1610442e580651f1a3e5c3df87c50f963e547c98f8302a21cb47b987f7002a12f4294805f1f863e1c02481b882a3164c00080651f163e343df8f950f963e0c2e584110b7e1f5c00a841b0c5a0d4c09591df10a501960008f8b0b9610440c8806509163e1c2cb8f950d923e5c3fb8150832300047c585cb002a00044fc406580ca00047c585cb082216fc2c987d7002a106c31681910d9207247c1834910163e5a0e4d1e306a651242c3419180023e2c2c98f950b2e4adc7c340659c3600047c585cb082216fc2c98f8d0f7e1f143e58f951f263e0c3968f7304461b44022801517b2019420d8f8482a3164c0a88f8d00023e2c3e287cb1f26478c7c14151802a3e440008497093a017c27d83a3170e24443a891b8827f035402b41378f963e0a037c43f0d7a471a02ec8e308b101660008f8b0d5600742a7845b1202485421f86b90d7a3e343a28f90803b1dcc00e8890803f007c06a80f2803f031402d80570f3a007c1948f20803b04343cf400180de3e340c880010936386c2468f8509023e1c023801d00ca008c35c805d00b220ac4149191242a3e5c759843f0c9e3c4a032c0230d1a0d5400a882b097a0b4202ec1910002126c70d80c7025a098c75440278a52005200ec1910002126c70d801d009a14ac00a401d8322000429c800105c603ca000c001004e3e1a000c06f1f1a000400e86d1039a3eac032887d20f23e4470d819100be011c0dc84fb097a114c00a82cf1189009e000806f003a1b440c880270bc6468200ec191004e178c00e8f7300ba46847c3405d826e3aa400e8f730002386c0328191004e179402f806f1f1a10d4023802d09ce3e3c344815100b904de00e8f730002386c032805f032201bc7c680cb07123e1423d8f8717ca017609b8f90803b000470d805f032201bc7c686bb008a017475480cb003a15e402c8f85105a4a0423d88e712563e1c293845d17ca131c34586c31f223e3c7c98f950dfa11aa02ec0011c3601140378f8d0d76064402f805d1f0e11ec7c2868d00461174495928105a5017603a800100de386c7c686bb0322009c2f28435005a139c7c7868908ba24944958921250248f414080c3018a09c402e400180ca064402f806f1f1a12542448f851f0e1a3435c813f0af211747548927124a1a1406e8075232224841038f73000248ca09fc06f1f1a064424a8f8500be07343428ea907121a140678ea880cb064402f806f1f1a04fc24a84891f0a3e1c03281cd031e1a147d58ea91f2213140e4406580de3e340c8813f09123e1c35c84951f0a017c0fa868500c907d60378f8d1f0608843e087c71f2a1b5c7c9413f9f0601bc114806f1f1a386c0fa8191004e179402f813f005a035409c8b1301da1f042738f97135a3e520dccf9109f6226a09fc06f1f1a07d40c880270bc6017c23d91ed1f0a3e4416e80230d6a0b02013c13f1f0a06440138f870912386c011806f1f1a1a340dc89272322115c2a785ab0bd506e60dc80271f0e01bc7c6813f1f0a1a340c882451f2a16a48f68f910d6a1172122c06f1f1a04fc7c2868d03721adc0c841b98322009c7c38489027e01bc0e686d1052216441a585052345009e09f8f8500be01bc21a802d004e06e411fc6851d51072627d823e837301bc7c680cf071101962bc8ea8804f01bc7c686b90d1a06440e6806700ca07244938925232224840138ea900ea006400081511f2245ec394828103723dca000c0271d520004024920d1ee612f433e8207002a3c840978f82839307340378f8d0d721a3422e8190827f06440378f8d092a386c09f8f83045207d409c860a827f064424a8e1b08f63e1c023806f1f1a1ae412285930bc210fc465885f050604fc70d806f1f563dcc368860b0a421be419e8397021a17143c18f9306520722141c191092a386c23d8f87008e01bc7c686b90b2610fc46288e70bc2017c7c884fb0ed2116427380cb1d5109160c884951c3611ec03785eb109e15f400a81c9825a3c820c8c06f1f1a072470d840d032107260378f8d039216ac2d68f871f2a0f5c7c292870f723e4a0e4c1c905c617ba0e4c06f1f1a017c21383f31f0a3e1c94381c9048a3e4a0c8cb951f0d01be37b8f870322386c24f828300be0edc7c281cb250e465c01a8f211f2601ac06e806f245a3aa410e81491f060cdc0978307176d0a0e17182830322386c24f86f71f0e017c1db8f85069a064470d849f0dee3e1c02f83b71f0a4a1c7c981cb1e420cec7c18337060e1bea19dc1911c36127c37b8f87078a3e141db805f0706039419d43839f0604bc79081911c36127c2f8857f07063e4a1e2c1911c36127c9438f93069a3e0c1c1c7bd08323e521a6c1911c3600d440f419183220cbe141805e85c7193c7cb42dd897a04e400a42d381aa0162168d19108a90b3e473804d08b1064637b8f8707f2124c7c280d506ea0b3c7c786bd03210b3e1fc83751f1e1cf47c884fb08b2238c95542cb8e8a3e5a141c75d1f2d09c670d80ed025a098e33e8f2084bb00541cd8a211f05095e0b1801483ab07545ae81dd82da00520eac61518c600540b1826c837b040408f41af85ce077407981d500f60b9c0ee80f305a20b8c8fe8a430e9e435c89592530c4a)) (q (ReplayFast.packedGroup 6 0x5402e81050bae02341c8889d128e4dba046c0f3002a023493080d480bb005408683d500ba1ddc0ab81110b12057421e9260812f4d4c2d140878a6a14e40538eef014e025c00f85390a6a03cc2958015019205b4079850d0c261d3405e8699010e12bc50b94570eed023604681f6819303cc00a810d07aa032402e816d022210f40fb40c98b1201b2053c07b012e007c29c853501e614ac4058405016a0f4476b40978a46007c29c853501e614ac04b810d002a05b4777877712de1afa04bc5390a6a14ac0a58165014e025c53884150191003e007814482cb14e429a8eee829714ac00a85350a720356079816d1dde44dc8bf815681a71ff43a58800816306143fa83650d31011639788b6803f007c29585390a6a03cc02291fb00ee202c058407781e600540b0942b0781011620285390a6a14ac00f804501e600540b68077028a0704a2b407782e60f64538815724c20572022c0f3002a04340b6800b12de080a00fc52b0a7214d40798015054e01b43ee807702da034c1ea82e1008a080c00f887f033a1d5c92b8276803f007c3ff40d38a5614e429a807700da1f7415382e101930054079816d02ae22fc0b2820280ef14d429c80f323f64c7400fc5390a6a03cc03b8737003e148c06a401f80ee14ac29c853501e600541538405003e1f74494838d0365007e03b84050a7214d408b873701e6007c1568523047102c615388a6815710141fa82ad075101de29585390a6a03cc00a873702e605b4777807f109a055c4bf405d81e605b4777815725b1014635e84fb00b9011e33c8077267d009e08e81fc8023090c737400b801603140138873168e15bc008804702c20142013c00b018a49cc0cc81c11ddd002e013800b0a6a011606289690332031477786f3002a01fc0b6887f0289002e062804512d2066411782a700160e4405893b11ddd002e0058685015502c60228199018a25a41c8937107dd002e0228199018a25a4153800b00d23de2005c22f10f20314003800b252a09d41ec8eee808b49cc0628ed5008902ae0e180aa808b070c022405197a20ac45fb4027836a070c0138045873202aa013c3990386011400a804f036a01440b680cd0192143406280b1168e283416b80b528a24b7c01b862b1c9e0a7496c810314fe26d41a884ad004e34540a58da6816303240da81c3008a014403a8015009e05840b680c512c602c402b8ca114fe19f4727829d0206177c65240c9808a031429e4045818a011437981988157034c06c8e5280a3034c0668df2801703240058390808b011415381c3036a14bc0dc839101921c84055918103f201447298e5107e20fcc1db8e551cae393c075c0eb0dcd06e640481b880a301440278b52837314bc153837d29e21b1c3788399064d05461918150836b031403841919d16112c73541518206398a09fcdf51bee0efc6fd413d826e3c2c77b83bf1dd904de09b8eeb07ae3bd209bc40908963b9a06ac8b90bee0adc41e406f84da0adc28d40659bee0f5c6fa405f9cea0edc73f4059916e1cbc3ff40298052110a02bc03b09be493a023cc6105623212022c0c524e62d1a013c1710576097a011c0d3019a37ea00fc1f30dbd00060008f8b026e386c00e83b1083e0cbc7c6401d803e04dc70d80011f1604ec00e401f826e386c0008f8b008a011c7b98f87003e3e0c9658220803f04dc70d80451ee6011c7c386d900023e2c3e487c31f2641bc7ca401d826e386c0008f8b004e3e3400e8f950f861eec7c18f9300b200540118f85091e11f420d805f1f0e19844658831003d008e00a84bd026e386c011806f00be01940628057105a239c293406f9f2e009c3ae8f8c80cb0164079813701aa386a02cc0591f0e00540138f8d08fa120c31380011f2e1d4448884ea80b33e5c0138f8d00ca0054294805f0e8a3e4427d8285189100760138f8d0dde3e5c00e8f87002a12f40138f8d00ca0164247805f0e8a01bc7c888c509f6119a02cc13700024c0200ec0271f1a019409b8e1b00023e2c23e8f85003a3e4c49185551176240c22d401d804e3e342418001003a01643878a4c80b31a7c3648a8c803b009c7c6869f026e386c23e8f850046120c02f806500023e2c00e854f08b62414418813e804f00047c587c51f261efc7ca87cb1f060cfc0008f8b0f7e3e543e28f930dba3e5c03281371f0e129c0b7802700b1017602e8452826f04dc0008f8b039204f40a881f5092e3e340008f8b0f8a1efc7c988851f2904f609b80011f1604f47c1413782a207d424b8f8d00023e2c09b815103ea11fc7c384971f1a064402f80011f1606d400a8f73097a01240dc8f970f7e1fdc7ca41f582a200047c581f5091608867c687cb0f8a1efc7c18f93067e3e520fac2451f0e00040a88191094207d4032805f04423e4427d843b118a239c7c2819100be054422884c5047d09167c3800102a2064425081f500ca017c1108f9109f610ec46389031f16019c2ae86ed1f0604f43e187c9002a116c7ca8f931f2e153c4bc8285003908860c8800102a20b2c25041f58d7a0b2c7c8419180023e2c0a8849d1f1a04dc0c881cd040e3dcc0a884851f0e012424e8f8d09223e1434686b900023e2c22e9149124a3c8449092150df210fc19e92c08323054424e8f8d00023e2c0c887bf06a63e520c8c1510322005424e8f8d00023e2c3e283971f26) (q (ReplayFast.packedGroup 6 0x3bbc08680190286025c3c387770fb2188c094891b14a21e340c987d50e9a03bc47581e30179025e00c810d00e7058c005401980e616f405580bf07ea0f8c02d882301be006413680af101e02c428d830b055e1614528858f0ef6025a058c12502f202ec20a819f051e1c5413c40af896a02bc3cc863f015602fc1fa80730b7a016c41183bd003209b419e836d0f520e9c28d86410256172c07886ad0b1e0f4c0ce819305e64d4c3bf94d4815f02ac05d80bf07ea01cc2de805b10460ef400c826d012604a40f3880f074e067c28d401980e63bbc00c80bf07e90066057858f021a208c00c880f00e616f432081ff0996166c45685b7228214cc9eb84030b0902be05781bf07e902be00c880f025202ac02d882300e616f41f1864106ee132c15588af104222ac43883090f3102ae0398eee80330cf403680730b7a0db403985bd015e03cc05f83f505560f8419e83b9047a02ac2cd83eb0b1e16dc45588ad115e224c46f914110424f5c2c2892f003212d43cc863f0f5218b405f83f500e616f41f086410ee226e42e5872b13ce14fc17581130efe146c30693490486048c1958324803314cc9f284b7024e13c408780190c3a106416140af80e647ea055c0730b7a021e3c2815880e706bc02ed3e30b1e451c411805d28560fd4291826d015e16dc29980b10f0a202c320804d101e1f641b2892f0ffe1ff413980bb0e661e9420c827d09ea37943b991cf144651c44fb81e680bb03cca1583f50a4609b415693e30b1e0174320406f803e03ca02ec04d101e0f94405931d0ffa1c9c3d2829310ea225c464404d8a4601cc4c680f300de09b428d8641009a06bc405810900ba021c2c74073901619044c680f3071a01cc0d781172856163c055837f207102c62c780df047a146c4ec80d8815f0fd425e805b10461f6406f880b096a12bca6087ff0ffa26341fe858f0e4e1e94407835f06020f9417684f50a360d142ff82731132111c45e402f8c3e16f405e84af08dd00a60c280b10f0d00163ce8005023a0bfc75180cd1e7d002e0b98015001602fc130883b0c82188c014802f0f0e052ca608118805f1f5c3c180df002a0f9c1f1834910c20abc155860b10aa02942968722805300540058533005204942788095061a1872014c00b02e600541308641079200a43c3802f034e19741a48623017e20ec3238a7f0f52053c189877f074e535430585b908221bbc258402f80521e1c05f883b002a14cc06f93e5025212dc32381e7013e03b41d380610c1500a600a85330296202c98e81270ffa1ccc27887ad030d002e00a8029005e4f94005942b26b5002e00a8029031a1bec01781290c8e0d9c9f284b70d3605cc3c280f30f0e060400584ef01d220ec15980af02b22152005c18d02520e549f284b70d36034c4a3800f0f5a10642a1862d01e627548d394dd01f6288ca38816b0452002a017c173002a00a40c686fb078603cc3eb8119023e00bc0078432831b03cc17e84d503564f8a08fc7d7005203cc0b980150df60f0c08c83490f0e060401791f908662574458890f10764cbc282800b0c66191a08cc405035e202c98e80d70d3a261a017c1730f06186c1a4878729aa47e43d2895d157222c4487883a805303cc1d181730fb200540b4865d06921e1c209863f077a1bec3c28181005e00a43eb85eb0f3a47e42a0861b0b7e047c2348de512a22294002840f095a528a017c7850c7e034c00787a50486104452087d10bea2d22014c17301e605a43c384130df61e1432e83a3005e17bc22082430822440401490dc805f0054316817301e605a40c08787083644d4275935f005e002c159932f107500be00a84b7005e2ae49ad402f82e605a40578fc3005d02be3798014805f03cc3c384130df61e141a4801510aa056432387af074a1ecc374841d005e046405741818f0e104c37d87850692005439087130e32187442a83a505720564323417386f618f20b4c01521ae052e0d7880b029600540b480c1107505a698886fb0a462154116814b0c8e05a431e83c70fb2197400a82fd05da1e141b384050ffa1ffc320933d24f21ccc0a184f90f6e09a43eb8779111218b43068379061d052e0d781090a4605a431e81af0cba005437d8785043e06047b686410cbe255c477880b0f9e1f5c1fe81730295060641d8855035e03cc156880b04a6101493894090c8105ce37d8855002a07340c6830502e606bc00041738552087c41d4169a9a600520a5c38d0c15036e339840b03510366154808681933bb41df8f0a814f39141ed903e811b102c1df8e3e80f7117c22683d70896412a00fc0db018a029c06680d9002a05848a3898f011a01ec29e801e811b16dc25a84af227e148c04640a781b6031400a8161096a16dc8a384af0a26263c06480a7227e148c1e8808c819300540b084b50b6e144c06280db0a7a013c721880b04a601aa053ceef00f701ec007801f803e01de4058362803f00540798161096a16dc2898989009a01dc0848e4324c6148c1e8801e810f0634000405da592393200fc0f303d601346f8941928424b2474d864d0301003e007807b010e007c29c85350a560172046c58f142e09b202ed3e301e600540b0898904a2148c92f914707520f3c0c684b50b6e05a4411400f810e007c29c853501e614ac0b281dd00ba02340a2800f0436138c0cd825c811b) (ReplayFast.packedGroup 6 0xe541b54091800a1f5402d87770176007c3fe835d0ffe1cbc39981470202010c2b285330baa1e0c048812703ce1eb40688035097d024602d8a7f0bd63e7c0a78f64803f00141a4805b0016035c06e867d003e02a404882ff0f3a04941ca8234803f007c06b80dd01c202ec02d8639012a079c01d80ad06b220040d8802d0e06085a056c0d700b6002c00285ad01de02b4a33409580b618e4002804301ba038405d800b0bd6069c09580e326aa05bc077828d09761bfc1ac8917133a519a00fc0d7000a0d2402d800b04c2025400c8043024e007c03640d7800a0d2402d800b01ae039407c82610032010c036810509de1c64389861d0cde007a082c0bb0692016c005803503ce007e0b1801e81f3035c05d805b020a0d6430e88010e5e046408388d900c6173407c800d0ac9046605d819d1416069a083c10510021cbc06b80e50176016c00281070086159407c82b5015a08aa082c0d701ca02ec02d80df000a47bc1ae87f7020a041c02185650c7219a433893f30c1a049c37f82b500c61bc43b4410780b6003414d806705fe1e742f88342820b465ca4d89e881af02fc06f80ed0a66003c069817b0eae1d742a885f1190e04541a3842b070e0c0c355842d1c421ac433985d881a3037c299809501d9007e3ea87f5003e1e32056c0a101520064002804300da0f2419880df058a002c1a481630faa04042ea829f1092255c4ad87a51082212c06981410ac20532054c341140e1992050c00500df03cc77783d50826028200fc7a9073900160d7880b003e4c44002401f880a02cca69806e800b202c3fe81af080a00144c280a9003e0d7491483630b9a035a002d42b035e10140799261000902a600f94d3101606bc2028533130a046406b822b07fa069c2f5855c803f1014405801f01e6016c31c82f68133149c7e5845480bf06bc98840558c4a17942be856b0af6528200dc1af1f35003602a81810c6a017c0ad890d00360264006405f8302066c02f80a90b4a157c068917a80bf060429783d503024424078815707ba0ebc0cd80ad0c6a1014329820b020a041c094805e8337037c29880a3126648b407688ed006200320cac67d072506060ed805482e705cc0c0418389fe42a20bfce4f025a3d0a0aece4f20fe10348424157a20615cc3ef410589de13b43a8935b005a1d6424c405f872204ac2ef8afd0b56266402f946116f902b695192631f11023e0478139025e381a047ce3d025a3cca02ac0ad07aa10141cd80ad07aa10140478261002a041405d805501aa02fc196805b01be055c0c185371e661a140968e3c82af0f54202810503a502b602a80d5011e02fc1968405015a055c50386bf00d9055e02d80df02fe0bfc3ce8438815b18c48d288fc811f0154079816d00fe002a02ac0d5080a023c03f877701420f540a282e900a90286202807f02ae02840ae408f880a184c2eb80c501be016c05f8255076a0aa402a8a070d7d01562eb8613076a0aa434c819b0002023c05681952592015431881e10f121f5206ac40507b244e44b1803d01e6005406a816d0143101403f8157129d00f61ec81210b1602841a09297007a037c0948415001200c401f89a301da1d4c00785e9238604520d2c3af04460c7c113419f82c205b4650419d81be039414a87688333037c07641939c123d141ed8f42831b1e14285418b8316102c0cb90ba831739dc1df8e6a830f0f6c8774185830a42f4730840b216106160c2819707b643720c2ce6d077e39e20c0c1812181029e053904a830343841ed8e7c82f30754688417382e60edc1fc8e6682e742dc2188e7282d7010c1cc4165a3da00b20afd2c70c85056674283f921d1017e02f90e31cfe0f6c862414ba20e10c47444123884e113c73e411f84da1c2c65041138226047c204840d1d09047e73983b121d1044e7449113081643c2087ce9321ee0f6c86c410981fa3a14733844b1d1103f607e90cb0762434a07ec44f032e444a073c0e71ce63a141df8e6681cf039c865840b216d039e0cb83db21d1017e02f90b907f239a202fc43100bd038e93b8a7f016d037e08780e701be254c07180bf05ce0b7c86b82e51012318c9678619134a1e843b2824105aa00b4367872f021203f41ad83df066e0d4c1cc410f81be039c4048310821b24c412d815e821300fc0a740ff88ca1ff2077c0dd034903a68e48315238102c61ed8e5c81570cb41da86130552175a04bc24f1071010e77780bf0692010c47f805b1ddd011602d80f28087006431187dd00860eec0058eef02c604a406f86990f1a03fc3c285cb284a053404091672296255c3d2884101a6156c0a04043821a006403980970c260ed4116810d0eee1e1c00c90151dde04a43c685cb0156010c022853302ca1d5c05e81a70e9a090c2f7870b21d10116092878702521e342e5810d0eee011440085670f4a1ecc8a5877f01621d340c384f0816309640c58557015f0d4c19b40458f0e1e342e5810d0eee1cbc399873f0e8a47b405e836909e21d3412c80d903161082021c0191dde043480a87770c2604a405581250cee1ffc3fe8241017a01143d780af0e9a061c02140af8ffe1e1c3c685cb076a037c00c870b015e227c058802d01b202ec03140d9886e090c2f790dc816312bc11686eb0dd2175c21b82a9035902be0b28741048617bc87440ab8f0e1e340de87d4812f)))) (q (q (ReplayFast.packedGroup 6 0x26c4b981850032058c05e84370e99007e00280f3034e01bc022800b002202fc49780630052037c1a48047003e025c1ca83710bde4c6c85190950e8a022200fc04700de0d24008812b01e2001407981a7008a002c05f892f003e018c014806d01be0a2c00c81630fea02f43c687a90b96452c3bf831310b2036437780670b9a4d0c0714047802204ac078800501e6069c0378045001602fc497801f00c600a406f87fd0ffe4fcc367933d004211b4189870326aa18c400c8163017a1e343a685cb01b21bbc03385cd04e64d0c0d2804680df004400280f3017e24bc00f806301be011408b880b00ee25dc99e827323be29fc20c92790181018e037800d00c6247c3054063801a0064002804500e600441cc8879001a006400280f3017e227403180bf01be24bc0f8818f006603740a78ebb02923cb2031c011000a03cc05f889d0f0e21e41cc802901be1b740e293850156007c05d835901c203bc03180ed012600cc0f340e1800a03cc05f8011038a037c20c85ad093e083c8ef8a7f13ca0384351406380221fd43c3800501e602fc1da81b71ff204c409d860524ee3cb471680f100c50396373808781be00d404340e187a6037c1d68287046609ba069c0bf125e037c05d81e70b5a0d644fb40c18626510a03bc0bb10161ffc01480df024e261c0f382b50dd6022c111406f800a03cc00880df00ed0016002801902c2034a002c005039e0b82002d1fb00de031400880e124ee2134400800505320f64060406f8022038406288a100de0e5453f80d3263617bc027806b1ca9030607080c5001a030c008933d27e6003c03687dd265e030439240e181a60314037801100da1f74002816d23f605142a192e11c3e079a06bc3b1209901be062806e81a700440b3800a81a347c42d340b1a19e43b41eb9114815b0ec40cb90d4812306447434089a1420fcc846402581e649cc5b588090ffa0e043d28b3b028602245c18091171200940d7885b17460ff49888b5d0fb20d7c27a8b74812303cc1c082571675022607983811676202400a87fd011206bc4c0408982c62e22043c03b01d901fe13c805b962a016c03f8b5900ba14040798805010e058c484826c810f058c13680f3120e04a4507405b80ba1404079805b04262d8202dc07f16b2016c5b39487162a0e14214884880b701fc5ac805b01e601742c6850080ff021c03f8b66810f0174280808716c203cc202812908e62d5c58a837309e62122043c0f300ba42b42804081835e0fea02ec08116b201745aa83cb0b2603cc40691fd054203fa040c0f301022d54483805a810303cc1c0805d00b62d6202ec05d162901fe01280f280bb03cc02e802516cd01761bf85cb00ba03cc89e8a43066a09b202ec0f30efe1e140fd8b6680b709b40b18b14807b105c191850104260afc59f402f97462d140448b66805314ec014801100d900a6014853b007a01fc02e80bf002218bc017873b05da03141c58361107a0f8c32d87d900b6034c07080bb05f61e9429b834500320f7c44a814328460eca017c0290a7600f4299807f00ba03141c5828b010d00a629d805d00fe14cc2868029017a1d34257861f0e1633cc4ac88d3005e133c0408090805302fc02e807f0a7614cc0568029010f095c00c4029802200a43fd82ab05161cc44b08086805300442cd85c1011200641458028815b14341e68401095e187c3858cf312b2234c267846f01020064048c81b2611017629d803d00ba0ea4056833d00da14cc06f80c5001e202ca6080d307fa1cec3d2835f031a005413e914a80bb14ec056833d00da024406f870b1016446402e80890ffe1d042e140ad812214ec01e80df0a1a446402e80110c4201b4243862f095e05d2048d119017e14ec06f805d028614cc02d88350fb200f430a8401101626343fd94c101a61cc43d283fd06be13d203fc53b0009010e8da8042809b394472b83d702b900f601e853b0022130201ec0e5007a0034291853b009a00f406f816b03ad013629980150a7600f400285230242247a021c1bb022900f606f89c9009a1d1c29d803d0e6e010c06f80e5125e28ba030d09301624222026c53b000a048402685230a76010c02d80df017e1ffc072892f012e1d749a1404d8a4614ec02180df05021ffc072892f0eba28ba008c129002210144c6804d02d2058407940118022010c002800d0e6e0b3418c4011800a010c145807f06de228404880f30252259403086990eee172c3c280110e9a187c459895112ae02f48cc88210c7e2652008c00500860dbc048812912ca01842e580f3034e02f4056800f0bde013c15e8010815b0014021836f22f618c4056861d10021ccc06882f927661dd2068c5a5084902b6021800506de49841864061800a010c1b7809102da03ca004c00900c20342054c18b21a2061c74340a1a3da242c8d140958eba004e3a387fe800b02540948095003e0014079804300fe0244009816d0eed004e00f80a1000a03cc048859902da1f540098698812b007c002809101e605b400f80a100da1f7400288bf012303cc005807f0086059a00fc05b0016024400f81630031007e00f87fd00b6001404a8349015217ac28182ff0f3a519c8524091803e1ff43d2805b000a1ddc3ea80bd0122006404a878d0c7e456c47b870d0e2202a434c4095801a1ffc39780bf01be04a434084230dd6) (q (ReplayFast.packedGroup 6 0x5dc047839b072a0d3c192808b0abd00e61ff8d08803f037c0248039003e23440bb40398072007e05e811d009200a40cc80370146037c01f8097003e1da43778050803f02f408e806d0e06007a01fc029023100e60bb80490052066401c802901be00fc04b80f102861dbc24985e700ea056c05b403f809202ec01480df07260e6c1ca834f0dde0c943b491ed005a049c0528d08807302f4059879d009202ec01d8039013a027c01f802901be0e4c05092f7073500fe05d80bd0052037c062809702421dac3b791ed007e0112028c39b005206640ca81768093127c01480df014e1dba01fc0f7007e018c07d8e930006005473e8393259638dc02480510e8a3a32031c0f702ba12f47128e7d0006124c0cd8e66807f000c01f806309461a840a040639ce6000c0cc8493216e43840968015097a4974377819b24163ef201fce730332027c0968014800701fc07e800302e603944178063010e00fc044408781ce000c07e808721c2102c87e408781ce03f420f8158807f000c03f80fd02e60394373803b007e0c0c073808701d60fe477c80cb0ebe03d2075c0d31e0204247b040e581ce01fc07e800302e6043c1fc840b21fa03ac07288ce81d7043c05580eb0006039c1fc840b21fa030418b824301fa05cc03f81cb1ec204b4591410f81ce01fc07e800302e6438420f815903963d7407bc12d02ed03d613c81a900b503ae03f804701fa000c043817281cf01fc07e800302e639cc73e83f102b2021c07340e5807645f437382db2451021e0728199010e15ac914917c81cf03f4001817300fe39cc73e83f102b2072c07a80f71d261d1474684fb01d638546ff80d301cd03de07a80fd1ce6000c73e83f102b201fc0b9886d01d700ec07540f581fa000c0b9807f105e031e05580e280ff000c07e807f1ce639f41f98e8880ff01fc1d583f921e101fe883840d21c1000e07e800300fe044c0e380c701260052073c1491679031e037812d018e1e9c2be84df09a603d430640c79ed210347ae407f81fa01fc08780e680ff024c0a580fd000603dc09a802903761d8406380db00fd052e09a81cb01a601cc07e800301ee00a47b781098292031c91c40f7826a3be42058f0d00e63c6a001c093029603f4084811301ce04d46ff86a11d0a39cc01481bb105e389400191790e8e073410482191d1a1d7471b8e4904f20924917805b03aa03cc04240038156000c07b8597062d052e07e81090226039c04983570539048e037860d0aea0ccc335842a821301cc74940f5807e03d48a794b281fb03f420791c90212048c0398e93089e01cc8914123a39203f4091814a81fb057c07e81d102a647245ca80632226107c0e7910682a703f40a9415f81fa05340a9d1c921a505368e1815f02a6001c8e089670cce10ac2b8814c83a303f48e48e8881fb03f47338b951d0a0e7c73e81d11d1e074c03181cf89a6073c8e141d38d560e84217800712ce15c20e8cb950f8a3a1207ec0fd23860ec41d58b9521fa074405585430c1a134c963842f000e259a0e8c97100c6134c0e7c5b10c1903f61d586dd01fa430403990d8838f071c8698e67081a42da0e3c1c7089e0f5c73941c981be00a479c41b5836a13720d6c0ab00c623d206bc0d70359043e039810e838f43c41ed8e888017472400541c5885a06e206bc1c50816035a0e2ce410812391a0e0c22304520d3c8d841bf80e606e2056c0ab23b5024604880ad222e113c86841b9837243cc85d844f1ced06e60dc83d7081a39aa0dec56d0b0506e674583db21a903e605e80f9025506de2a385ec836b001c94f41b381a6101c29b418f800e063a0d8c323020606c20cfc19f004906c68038289219906b68308e45081a412a0d2c1a5035905e6339827902f106960d290a1077e42120d2c43507ae06920d6c1ad211d0086010827f0ad106b683f844b211906ae0d583bf08963d6a0d5cf5508123d420d2d083081241fa0cec1a30dd608920cdc5271f963ac20cbc2cd16a10646352889082cf150c0b3418fa53e183201ec0a70119001601e80048037006c002418d85de00120c5c3810009061e8ca8004830b47d40024181842a001202ac055000905de1bd800482eb3b2c002416fa4b600120b5c4630009059e8f2800482bb071c002415ba37200120abc4610009054e1008004829b20cc0024147848e00120a2c9eb0009050e48a800482834954002413184760012095c2c70009049e16a8004824b2194002412194c2001208cc20b0009045e6318004822b336c00241078ca20012082cbcd0009040650e800481f31a3c00240f7907e0012079c2bf000903c6135800481df254c00240eda3060012071d2a50009038627b800481bb435c00240d9903a0012069cf89000903062ef8004817b179400240bb8bc60012055c6250009029e4048004813720140024097901a0012049c52f0009023632c80048113195c00240778caa0012039c64f000901be324800480db18ac00240638c4e0012023c6af0009011600291831e4e3dac70a81e503bd007e306820501ed006693980048023129c08a400b814e0044046903a80030064000800b02a500664f281ef02ed0046053808d032e3902005c1d103d238aa004c18f284e07c2002c00501e602ec00880bf125e018c01480df008a002c037801f024e079c15a808701160024076832501a6) (ReplayFast.packedGroup 6 0x105c00d801101ae39bc0dd9339070e23d412180230ce62d7a00dc015082e341446c813d00f6067c06689c5020642cc121801e803300640078093001603642d8817b238219c44cd818d015a03a200cc09500160014049800f0052006400d842d000e045200dc0ab02dd00660948093002a003c0148011007601ec0388d05033e09f409e80cd034227140d281030422081c7d690c9008e19d43a081b08017002c3a080730ffd002e037800f001618340138021003600640398767005607b41f782a30b4e06f4358402b801e01cc00580210ece0a54037860d012600a415e8e1f038a15ac0dc4027801e006c0134021801e01bc306801b00521d1c3a98021004f004c6ec402180361b943758021136e12e4061401b8a92006a010c0210b4e006e2a285ec801700a403e8114800b024c0078029012e0ff41fd83af00160014013807d13361c0c061929f0cd219c4152876704121bc2002c025012e0fec1d793110a4602d413d83fd002a01dc0ab86070156051c4d8801b1c3e25ac002807102d608743be8b7d035602c2002ce111bd60c8c002401b804a0054035842d1c2237ac0a8800593760012005c09707f60ebc04980290a4602d41fe800f00361d1c8e492cb054a030c15e8e1f00fa45f4013800b019a04fa013c00f00de169c2f6935523b2004a00dc09707f60ebc98880930052148c05a83fd001e006c0378b950056009c03882bd23b2081c52282370b4d009e01380651bf900ae04b8093001e048c0da87030ecd009e066824a803702d400a807702ae181c0558147004e006c18e832300463912013c2bd02d625ac03d80cd0279006e6fe8dfb0812112c6fb814d1be900662a581b68013024c007812500521e9c2b5802a800300b400d8001014e041c00c818b0ffe04043d0873d006202cc0bb8c8728ce0dc43258009004d00c6000818b005a006c01887170e360f7c0c04031814e0132016c001014e041c007803d01761ffc08082c5034e1cf40c8803700b21a9c354802d015e062c01880b8806f00fc053800102021ffc397803d0176003c99e8036807f029c0838001058a04040c887ff0e7a1ccc01e80bb034e1e8400d8019001e1c841e98297064203fc17a826704ca08c419c838f022a00b40338398806f037407787248037029c000897704f64c74007814501ba179c00d926706a64cf2000c0a700921ba4377805900a2037c1b180a700921ba402c86ef07321ff4053805101be012437180370dd201643d68a7f00921b8c02880df006e029c007876b0dd219e40c4846d007e1bbc083803d000202e4a4b40518092029c374804d80b21ffc080872f0cde0142024c00f014e1dbc06f81af007a02ec02a805f00920b64070818b014e041c00c800f00a2495c08a8ced000e01a43259461136501260808019190e003c0538765007a02ec0c5805f00aa1dbc0d780df0e5e041c174917b1c3e05dc06e80ef00a20d6c08d83df00b20134235819f021a04bc18d8063019e0e1402440639d3a130c750405f801e029c3b792830ec9015600780a70ede00f402a83530201015606f80bb00a349dc08a403d801e00f2026c1a307d20672024c983166d011e13c867300b500ee0b380470d2e004201cc435019a230c09b80c8806f029c007876f0ed61ba44f0401f9716058c59e4017802e04b4097804c802f2e540c981391c26382c1eb8e0c8027007c05e801700e2004c01b80bd0182470a009c0ab014e004c0714037837e00b200fc0a7003d00ae0559309133e183401d8078803f03e4049801f00be005c00f801b0ad602ac01581af01020ebc306834f0e0601f4788402b872e006a00fc57d0ad615ec05e801700e20304055859901f200ac01c8015037600dc1cd8399051624f400f860d036a000c05a8015008a0fdc02e404582da058408f8caa80732a1c07c4037802e15f405e8071002a015449d402b8ad615ec05592d7030a063c26e401f80a6013c00ecb4b02c62cb200bc029018d000602480bd0052037c062801d0002005c23d84930ede1da404d8097003e00ac19286d305460702015c0290071007e3ce92dd1f560e6c32593ab02e242440c18fa4802f05dc01481990002007400f80bd018a011400b8375005604cc325803702fd00ae06f802903320e6c07680970ed6050c29180811f56056c343812d0f3a3d5c79781d902e1005e06f8029033200ac07680970f3a1dac3b781431f56179c3c0815b002e02048ce817109fa1a1c7b1402b80520e6c0158037806e053a022c0df005202ec37781650ed100ae09681391e8d000600f80bd0052037c062819902ee000405f80ed012e1e74090876f028650a43f484930bce056c040919d0d0e011473f802b1cd1011606f817d02e100ae261819b125a3812000c0bd00560114014819901be05dc05e81750f3a014403187690dde1e0405f81710fd20002031c177008a02f43ce805101be00a40cc80a702421dbca148fab000205c2028c235025e385a022c0df0736029c090401d817a0074015c1170239007600f802901be03140158e0703920dd479a847b09263cdc79d84ff003a4b7401cc039024d00ae00f80bb0052037c062804502421dbc249802b00a20dd4031812d02d1018e01480df0736192c815405181be04b40b4839b0c96409a015c02901be03147218e3f09861a4c0158098808b00a406f80970332))) (q (ReplayFast.packedGroup 4 0xebc9a24009802610140078093002a0014027802905e20024039800d00962e5400b80610372387c1ca87470ec241d200bc09301aa283400b80d2802701b4007828b0262042c088914f0032004c2f6401987aa04c4088810b001a01b4049802901e61d5c9a2896d13390046005812923860d3c00881bb044500160c58004802f01b433e81b302a9004e03680290d660342005c2290086089a002c00f005200140058071059a0af2005c0050ec606bc3ad8093002a003c0148019002e002c09489a71cba0e6410682d91c5202d4713805a8017009400181af0b3217b400982cd05b202d402e870b003e002c70140178032003c002875b000606bc049801500360b2416680450026005c2f6401b8032003c01480050eb6000c3b181af0126005400d85ed00260b64022801f830a4ecc137401b8032003c002875b00061d8c0d78093002a04a400b804505b20e640e18e5c802f04a4060806f0ec606bc3ad8761012600540078185030e093449b92bb072a532c00b4019801e024c00a827d000a1d8c743400b805e002c04280831981002e01780851a51001600780192386003c04980150052001400c8599082e0254005801b015601dc3ab801f1a0a01ac019803502f2011c03d80391385007e049800f0052004406b81bb00ae008c023401b802a) (q (ReplayFast.packedGroup 3 0x24c00489db000601cc04a800f172a024c002804b000d002604a800f00062e540398093000a012c3b38703000f048c0dc4003812600140058029001e0024053804b00ee024405580d9002a013c0128053009606ec0a681ad008210b499c805b000e000c06d870b032e030a005c00f01260014025875d239601dc055882f0151002606c8009001e024c00a8005009e00a4005807702ae051c055879d13622df409d8f64801700240078093002a00140278053009600a404b87630eba0034005801c801b00441cd4009800a012c049800f001a10140098009020a03cc3ae800b002300441ca400980da024c01480d50012) (ReplayFast.packedGroup 0 0xc0538001011a26fc0954003928e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36841 : (runProg 6 (evenMask 217) (s36841,get4 s36841 0) p36841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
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
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h64 h76 h79 h80 h103 h120 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s36841 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),Z7586,(R u1 Z3 1)⟩,⟨Z1020,Z4144,Z1020,Z1020⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4974 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2306 45),Z6728,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z247,Z3547,Z7689,Z247⟩,⟨Z1148,Z4443,Z1148,Z1148⟩,⟨Z1849,Z5100,Z1849,Z1849⟩,⟨(R u113 Z2519 113),(R Z6862 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z472,Z3725,Z7800,Z472⟩,⟨Z1315,Z4667,Z1315,Z1315⟩,⟨Z1998,Z5426,Z1998,Z1998⟩,⟨(R u113 Z2714 113),Z7011,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4008,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1430,Z4839,Z1430,Z1430⟩,⟨Z2179,(R Z5682 u103 103),Z2179,Z2179⟩,⟨(R u60 Z2947 60),(R Z7500 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3333,(R Z7626 u64 64),(R u1 Z38 1)⟩,⟨Z1037,Z4167,Z1037,Z1037⟩,⟨Z1752,(R Z4997 u76 76),Z1752,Z1752⟩,⟨(R u45 Z2338 45),Z6799,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z287,Z3591,Z7712,Z287⟩,⟨(R u71 Z1190 71),Z4519,(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z1865,Z5139,Z1865,Z1865⟩,⟨(R u113 Z2551 113),Z6912,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z510,Z3765,Z7835,Z510⟩,⟨Z1345,(R Z4742 u76 76),Z1345,Z1345⟩,⟨(R Z2051 u56 56),Z5468,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 Z2776 120),Z7203,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z923,(R Z4050 u76 76),Z923,Z923⟩,⟨(R u29 Z1471 29),Z4871,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2214 u11 11),(R Z5730 u103 103),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z2997,Z7517,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3434,Z7646,(R u65 Z71 65)⟩,⟨Z1101,Z4280,Z1101,Z1101⟩,⟨Z1799,(R Z5023 u76 76),Z1799,Z1799⟩,⟨Z2435,Z6820,Z2435,Z2435⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),Z3642,Z7743,(R u79 (R u71 Z340 71) 79)⟩,⟨(R Z1226 u56 56),Z4555,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1935,Z5163,Z1935,Z1935⟩,⟨(R u49 Z2589 49),Z6963,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z589 u11 11),Z3858,(R Z589 u11 11),(R Z589 u11 11)⟩,⟨(R Z1381 u11 11),Z4762,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u45 Z2084 45),Z5554,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2869 120),(R Z7237 u64 64),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z980,(R Z4080 u76 76),Z980,Z980⟩,⟨(R u29 Z1506 29),(R (R Z4913 u76 76) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2246,(R Z5830 u103 103),Z2246,Z2246⟩,⟨(R u60 Z3061 60),Z7539,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨Z179,Z3500,Z7667,Z179⟩,⟨Z1125,(R Z4338 u103 103),Z1125,Z1125⟩,⟨Z1828,Z5077,Z1828,Z1828⟩,⟨(R u49 Z2493 49),Z6840,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u71 Z383 71),Z3686,Z7771,(R u71 Z383 71)⟩,⟨Z1244,Z4599,Z1244,Z1244⟩,⟨Z1966,Z5342,Z1966,Z1966⟩,⟨(R Z2651 u56 56),Z6986,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u16 Z788 16),Z3915,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1414,Z4806,Z1414,Z1414⟩,⟨Z2158,Z5620,Z2158,Z2158⟩,⟨(R u120 Z2885 120),Z7267,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z999,(R Z4103 u76 76),Z999,Z999⟩,⟨(R u29 Z1554 29),(R Z4954 u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2270,Z6575,Z2270,Z2270⟩,⟨(R Z3180 u64 64),(R Z7563 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R u120 Z3298 120) 127),Z7592,(R u65 Z21 65)⟩,⟨Z1024,Z4150,Z1024,Z1024⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4981 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2315 109),Z6753,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z267,Z3563,(R Z7696 u64 64),Z267⟩,⟨Z1155,Z4451,Z1155,Z1155⟩,⟨Z1853,Z5106,Z1853,Z1853⟩,⟨(R u49 Z2523 49),Z6869,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z483,Z3735,Z7805,Z483⟩,⟨Z1327,Z4687,Z1327,Z1327⟩,⟨(R Z2002 u7 7),Z5436,(R Z2002 u7 7),(R Z2002 u7 7)⟩,⟨Z2734,(R Z7015 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4016,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1440,Z4850,Z1440,Z1440⟩,⟨Z2184,Z5710,Z2184,Z2184⟩,⟨Z2965,Z7504,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,Z7634,(R u1 Z43 1)⟩,⟨Z1041,Z4182,Z1041,Z1041⟩,⟨Z1757,(R (R Z5004 u76 76) u103 103),Z1757,Z1757⟩,⟨(R u109 Z2358 109),(R Z6805 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z291,Z3613,Z7720,Z291⟩,⟨Z1202,(R Z4524 u103 103),Z1202,Z1202⟩,⟨Z1869,Z5143,Z1869,Z1869⟩,⟨(R u113 Z2555 113),Z6947,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z3795,Z7844,(R u79 (R u75 Z557 75) 79)⟩,⟨Z1349,(R Z4746 u76 76),Z1349,Z1349⟩,⟨Z2067,Z5479,Z2067,Z2067⟩,⟨Z2806,Z7212,Z2806,Z2806⟩⟩,⟨⟨Z927,(R Z4058 u76 76),Z927,Z927⟩,⟨(R u29 Z1479 29),Z4887,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2223,Z5738,Z2223,Z2223⟩,⟨(R u60 Z3009 60),Z7522,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3455,Z7652,(R u1 Z104 1)⟩,⟨Z1107,Z4296,Z1107,Z1107⟩,⟨(R Z1815 u67 67),(R (R Z5030 u76 76) u103 103),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2472,Z6824,Z2472,Z2472⟩⟩,⟨⟨Z365,Z3649,Z7748,Z365⟩,⟨(R u120 Z1231 120),Z4564,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1943,Z5176,Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z6973,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z682 16),Z3863,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1385 u11 11),Z4785,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u109 Z2121 109),Z5579,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2873 120),Z7241,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z986 u67 67),(R Z4086 u76 76),(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R u29 Z1510 29),(R Z4919 u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2251,Z6071,Z2251,Z2251⟩,⟨(R u60 Z3068 60),Z7543,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z3528,(R Z7672 u64 64),(R (R Z188 u67 67) u76 76)⟩,⟨Z1132,Z4351,Z1132,Z1132⟩,⟨Z1832,Z5083,Z1832,Z1832⟩,⟨(R u113 Z2507 113),Z6845,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z391,Z3694,Z7777,Z391⟩,⟨Z1248,Z4615,Z1248,Z1248⟩,⟨Z1970,Z5352,Z1970,Z1970⟩,⟨(R u120 Z2666 120),Z6993,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u16 Z792 16),Z3978,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1418,Z4815,Z1418,Z1418⟩,⟨Z2162,Z5653,Z2162,Z2162⟩,⟨(R u120 Z2889 120),Z7278,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z1003,(R Z4116 u76 76),Z1003,Z1003⟩,⟨(R u16 Z1623 16),(R (R Z4958 u76 76) u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2290 u76 76),Z6683,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3195,Z7569,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u120 Z3305 120),Z7607,(R u65 Z29 65)⟩,⟨Z1029,Z4155,Z1029,Z1029⟩,⟨Z1723,(R Z4985 u76 76),Z1723,Z1723⟩,⟨(R u45 Z2330 45),Z6757,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z275,Z3570,Z7702,Z275⟩,⟨Z1170,Z4487,Z1170,Z1170⟩,⟨Z1857,Z5118,Z1857,Z1857⟩,⟨(R u49 Z2527 49),Z6876,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z502,Z3741,(R Z7816 u64 64),Z502⟩,⟨Z1333,(R Z4733 u76 76),Z1333,Z1333⟩,⟨Z2032,Z5455,Z2032,Z2032⟩,⟨(R u120 Z2762 120),Z7022,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z900,Z4024,Z900,Z900⟩,⟨(R Z1460 u76 76),Z4854,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2188,(R Z5717 u103 103),Z2188,Z2188⟩,⟨Z2989,Z7508,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,Z7638,(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),Z4255,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1762,(R Z5010 u76 76),Z1762,Z1762⟩,⟨(R u109 Z2362 109),Z6810,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z295,Z3619,Z7733,Z295⟩,⟨Z1207,Z4531,Z1207,Z1207⟩,⟨(R u45 Z1886 45),Z5150,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2574,Z6951,Z2574,Z2574⟩⟩,⟨⟨(R u16 Z578 16),Z3810,(R Z7850 u64 64),(R u16 Z578 16)⟩,⟨Z1354,Z4754,Z1354,Z1354⟩,⟨Z2071,Z5514,Z2071,Z2071⟩,⟨(R u120 Z2817 120),Z7224,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z933,(R Z4066 u76 76),Z933,Z933⟩,⟨(R u93 Z1493 93),(R Z4905 u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u75 Z2230 75),Z5769,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u127 Z3042 127),Z7526,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨Z160,Z3471,Z7657,Z160⟩,⟨Z1116,Z4318,Z1116,Z1116⟩,⟨Z1820,(R Z5037 u76 76),Z1820,Z1820⟩,⟨(R Z2482 u111 111),Z6830,(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z369,Z3672,(R Z7753 u64 64),Z369⟩,⟨(R u120 Z1236 120),Z4572,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1949,Z5313,Z1949,Z1949⟩,⟨(R u113 Z2613 113),Z6977,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z715,Z3873,Z715,Z715⟩,⟨Z1395,Z4797,Z1395,Z1395⟩,⟨Z2144,(R Z5600 u103 103),Z2144,Z2144⟩,⟨(R u120 Z2877 120),Z7248,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z991,(R (R Z4092 u76 76) u103 103),Z991,Z991⟩,⟨(R u93 Z1530 93),(R Z4941 u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u60 Z2256 60),Z6187,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7547,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u76 76),Z3536,(R Z7677 u64 64),(R (R Z192 u67 67) u76 76)⟩,⟨Z1139,Z4402,Z1139,Z1139⟩,⟨Z1836,Z5090,Z1836,Z1836⟩,⟨(R u113 Z2511 113),Z6850,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3713,Z7782,(R u75 (R u65 Z434 65) 75)⟩,⟨(R u93 Z1281 93),(R Z4630 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z5368,Z1974,Z1974⟩,⟨(R Z2678 u124 124),(R Z7000 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u16 Z796 16),Z3988,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u60 Z1422 60),Z4827,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2170,Z5663,Z2170,Z2170⟩,⟨Z2893,(R Z7291 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z1007,Z4130,Z1007,Z1007⟩,⟨Z1647,(R Z4964 u76 76),Z1647,Z1647⟩,⟨(R (R Z2294 u76 76) u124 124),Z6719,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3207 u125 125),Z7575,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3318,(R Z7617 u64 64),(R (R u65 Z34 65) u67 67)⟩,⟨Z1033,Z4162,Z1033,Z1033⟩,⟨Z1737,(R Z4992 u76 76),Z1737,Z1737⟩,⟨(R u45 Z2334 45),Z6793,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z282,Z3577,Z7707,Z282⟩,⟨Z1181,Z4514,Z1181,Z1181⟩,⟨Z1861,Z5129,Z1861,Z1861⟩,⟨(R u49 Z2531 49),Z6903,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3760,Z7825,(R Z506 u76 76)⟩,⟨Z1341,(R Z4738 u76 76),Z1341,Z1341⟩,⟨Z2039,Z5459,Z2039,Z2039⟩,⟨(R u120 Z2772 120),Z7029,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z906,Z4032,Z906,Z906⟩,⟨(R (R Z1464 u76 76) u124 124),Z4863,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2210,Z5723,Z2210,Z2210⟩,⟨(R Z2993 u124 124),Z7513,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,(R Z7642 u64 64),(R u65 Z67 65)⟩,⟨(R u93 Z1088 93),Z4262,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1772,(R Z5015 u76 76),Z1772,Z1772⟩,⟨Z2381,Z6815,Z2381,Z2381⟩⟩,⟨⟨Z299,Z3635,Z7738,Z299⟩,⟨Z1215,Z4536,Z1215,Z1215⟩,⟨(R u109 Z1917 109),(R Z5157 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2578 49),(R Z6958 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z582 16),Z3823,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1358,Z4758,Z1358,Z1358⟩,⟨(R u120 Z2075 120),Z5527,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u127 Z2828 127),Z7230,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z959,(R Z4074 u76 76),Z959,Z959⟩,⟨(R u29 Z1502 29),(R Z4909 u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2242,Z5797,Z2242,Z2242⟩,⟨(R u60 Z3054 60),Z7532,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨Z164,Z3491,Z7662,Z164⟩,⟨Z1120,Z4330,Z1120,Z1120⟩,⟨Z1824,(R Z5049 u76 76),Z1824,Z1824⟩,⟨(R (R Z2486 u80 80) u111 111),Z6834,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R u16 Z373 16),Z3680,(R Z7762 u64 64),(R u16 Z373 16)⟩,⟨(R u120 Z1240 120),(R Z4591 u103 103),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1960,Z5322,Z1960,Z1960⟩,⟨(R u113 Z2617 113),Z6982,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z3877,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u75 Z1402 75),Z4802,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2152,Z5610,Z2152,Z2152⟩,⟨(R u120 Z2881 120),(R Z7256 u64 64),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z995,(R Z4098 u76 76),Z995,Z995⟩,⟨(R u93 Z1534 93),(R Z4945 u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u60 Z2261 60),Z6369,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7554,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3542,Z7683,(R u65 Z227 65)⟩,⟨Z1144,Z4427,Z1144,Z1144⟩,⟨Z1845,(R Z5094 u103 103),Z1845,Z1845⟩,⟨(R u113 Z2515 113),Z6856,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3719,(R Z7795 u64 64),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u93 Z1293 93),Z4651,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1982,Z5398,Z1982,Z1982⟩,⟨(R u49 Z2688 49),Z7004,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 (R Z802 u15 15) 16),Z3994,(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u60 Z1426 60),Z4832,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2175,Z5667,Z2175,Z2175⟩,⟨(R u113 Z2933 113),Z7494,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z1016,Z4138,Z1016,Z1016⟩,⟨(R (R Z1655 u80 80) u95 95),(R Z4970 u76 76),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R u45 Z2300 45),Z6723,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7581,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R u120 Z3292 120) 127),(R Z7587 u64 64),(R u1 Z12 1)⟩,⟨Z1021,Z4146,Z1021,Z1021⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4977 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2307 45),(R Z6730 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z261,Z3548,Z7690,Z261⟩,⟨Z1149,Z4444,Z1149,Z1149⟩,⟨Z1850,Z5102,Z1850,Z1850⟩,⟨(R u113 Z2520 113),Z6863,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z475,Z3729,Z7801,Z475⟩,⟨Z1321,Z4674,Z1321,Z1321⟩,⟨(R Z1999 u7 7),Z5432,(R Z1999 u7 7),(R Z1999 u7 7)⟩,⟨(R u113 Z2719 113),Z7012,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4011,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u60 Z1431 60),Z4840,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2180,Z5700,Z2180,Z2180⟩,⟨(R u60 Z2958 60),Z7501,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3335,(R Z7629 u64 64),(R u1 Z39 1)⟩,⟨Z1038,Z4170,Z1038,Z1038⟩,⟨Z1753,(R Z5000 u76 76),Z1753,Z1753⟩,⟨(R u45 Z2339 45),Z6800,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z288,Z3593,Z7714,Z288⟩,⟨(R u71 Z1193 71),Z4520,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z1866,(R Z5140 u103 103),Z1866,Z1866⟩,⟨(R u113 Z2552 113),Z6914,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3767,(R Z7836 u64 64),(R Z511 u76 76)⟩,⟨Z1346,(R (R Z4743 u76 76) u103 103),Z1346,Z1346⟩,⟨(R Z2053 u56 56),Z5474,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2780,Z7207,Z2780,Z2780⟩⟩,⟨⟨Z924,(R Z4051 u76 76),Z924,Z924⟩,⟨(R u29 Z1472 29),Z4874,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2215 u11 11),Z5732,(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨(R Z2998 u124 124),Z7518,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3437,Z7647,Z87⟩,⟨Z1102,Z4288,Z1102,Z1102⟩,⟨(R Z1812 u103 103),(R Z5024 u76 76),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u16 Z2450 16),Z6821,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R (R u71 (R Z349 u67 67) 71) u103 103),Z3644,Z7744,(R (R u71 (R Z349 u67 67) 71) u103 103)⟩,⟨(R Z1227 u56 56),Z4556,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1936,(R Z5166 u103 103),Z1936,Z1936⟩,⟨(R u49 Z2590 49),Z6966,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3859,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1382,Z4763,Z1382,Z1382⟩,⟨(R u109 Z2110 109),(R Z5561 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2870 120),Z7238,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z983 u67 67),(R Z4081 u76 76),(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R u29 Z1507 29),(R Z4914 u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 Z2248 60),Z5838,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3062 60),Z7540,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨Z180,Z3505,Z7668,Z180⟩,⟨Z1127,(R Z4339 u103 103),Z1127,Z1127⟩,⟨Z1829,Z5078,Z1829,Z1829⟩,⟨(R u49 Z2494 49),Z6841,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u71 Z385 71),Z3689,Z7773,(R u71 Z385 71)⟩,⟨(R u120 Z1245 120),Z4602,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1967,Z5345,Z1967,Z1967⟩,⟨(R u120 Z2660 120),Z6987,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u16 Z789 16),(R Z3974 u76 76),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1415,Z4807,Z1415,Z1415⟩,⟨Z2159,Z5623,Z2159,Z2159⟩,⟨(R u120 Z2886 120),Z7269,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z1000,(R Z4104 u76 76),Z1000,Z1000⟩,⟨(R u29 Z1555 29),(R Z4955 u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2273,(R Z6597 u64 64),Z2273,Z2273⟩,⟨(R Z3181 u64 64),(R Z7565 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R u120 Z3299 120) 127),Z7598,(R u65 Z22 65)⟩,⟨Z1025,Z4151,Z1025,Z1025⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4982 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2322 109),Z6754,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z268,Z3564,Z7697,Z268⟩,⟨Z1157,Z4452,Z1157,Z1157⟩,⟨Z1854,Z5110,Z1854,Z1854⟩,⟨(R u49 Z2524 49),(R Z6873 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z491,Z3737,Z7806,Z491⟩,⟨Z1328,Z4702,Z1328,Z1328⟩,⟨(R Z2003 u7 7),Z5438,(R Z2003 u7 7),(R Z2003 u7 7)⟩,⟨Z2754,Z7016,Z2754,Z2754⟩⟩,⟨⟨Z883,(R Z4019 u103 103),Z883,Z883⟩,⟨Z1441,(R Z4851 u103 103),Z1441,Z1441⟩,⟨Z2185,Z5711,Z2185,Z2185⟩,⟨Z2978,Z7505,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3352,Z7635,(R u1 Z44 1)⟩,⟨Z1042,Z4183,Z1042,Z1042⟩,⟨Z1759,(R Z5005 u76 76),Z1759,Z1759⟩,⟨(R u109 Z2359 109),Z6806,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z292,Z3614,(R Z7722 u64 64),Z292⟩,⟨Z1203,Z4526,Z1203,Z1203⟩,⟨Z1870,Z5146,Z1870,Z1870⟩,⟨(R u113 Z2556 113),Z6948,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R u75 (R Z562 u67 67) 75) u76 76),Z3799,Z7846,(R (R u75 (R Z562 u67 67) 75) u76 76)⟩,⟨Z1350,(R Z4749 u76 76),Z1350,Z1350⟩,⟨(R u120 Z2068 120),Z5489,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z7214 u64 64),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z930,(R Z4060 u76 76),Z930,Z930⟩,⟨(R u29 Z1483 29),Z4889,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u75 Z2224 75),Z5741,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3015,Z7523,Z3015,Z3015⟩⟩⟩,⟨⟨⟨Z141,Z3456,Z7653,Z141⟩,⟨Z1108,Z4306,Z1108,Z1108⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5031 u76 76) u103 103),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2473,Z6826,Z2473,Z2473⟩⟩,⟨⟨Z366,Z3651,Z7749,Z366⟩,⟨Z1232,Z4567,Z1232,Z1232⟩,⟨Z1945,Z5178,Z1945,Z1945⟩,⟨(R u113 Z2604 113),Z6974,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z684 16),Z3864,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1388,Z4788,Z1388,Z1388⟩,⟨(R u109 Z2122 109),Z5587,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2874 120),Z7243,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z988 u67 67),(R Z4087 u76 76),(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R u93 Z1527 93),(R Z4938 u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2252 60),(R Z6097 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3072 60),Z7544,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3530,Z7673,(R (R Z189 u67 67) u76 76)⟩,⟨Z1133,Z4352,Z1133,Z1133⟩,⟨Z1833,Z5086,Z1833,Z1833⟩,⟨(R u113 Z2508 113),(R Z6847 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z392,Z3707,Z7778,Z392⟩,⟨Z1254,Z4616,Z1254,Z1254⟩,⟨Z1971,Z5358,Z1971,Z1971⟩,⟨(R u120 Z2667 120),Z6994,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u16 Z793 16),Z3979,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1419,Z4817,Z1419,Z1419⟩,⟨Z2164,Z5654,Z2164,Z2164⟩,⟨(R u120 Z2890 120),Z7284,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z1004,Z4126,Z1004,Z1004⟩,⟨(R Z1628 u64 64),(R Z4959 u76 76),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6714,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3196,Z7570,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3306,(R Z7611 u64 64),(R u65 Z30 65)⟩,⟨Z1030,Z4156,Z1030,Z1030⟩,⟨Z1734,(R Z4986 u76 76),Z1734,Z1734⟩,⟨(R u45 Z2331 45),Z6758,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z276,Z3572,(R Z7704 u64 64),Z276⟩,⟨(R Z1172 u7 7),Z4494,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1858,Z5122,Z1858,Z1858⟩,⟨(R u49 Z2528 49),(R Z6877 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z503,Z3756,Z7818,Z503⟩,⟨Z1335,(R Z4735 u76 76),Z1335,Z1335⟩,⟨Z2034,(R Z5456 u103 103),Z2034,Z2034⟩,⟨(R u120 Z2763 120),(R Z7026 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z901,Z4027,Z901,Z901⟩,⟨(R Z1461 u124 124),Z4857,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2189,Z5718,Z2189,Z2189⟩,⟨Z2990,Z7509,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3363,Z7639,(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),Z4256,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1763,(R Z5012 u76 76),Z1763,Z1763⟩,⟨(R u109 Z2363 109),Z6811,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z296,Z3620,Z7734,Z296⟩,⟨Z1209,Z4532,Z1209,Z1209⟩,⟨(R u45 Z1891 45),Z5151,(R u45 Z1891 45),(R u45 Z1891 45)⟩,⟨Z2575,Z6952,Z2575,Z2575⟩⟩,⟨⟨Z579,Z3811,(R Z7852 u64 64),Z579⟩,⟨Z1355,Z4755,Z1355,Z1355⟩,⟨(R u120 Z2072 120),Z5515,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u127 (R u120 Z2818 120) 127),Z7227,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z934,(R Z4070 u76 76),Z934,Z934⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R Z4906 u76 76),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,⟨(R u75 Z2231 75),Z5774,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R u127 Z3043 127),Z7528,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨Z161,Z3472,(R Z7659 u64 64),Z161⟩,⟨Z1117,Z4322,Z1117,Z1117⟩,⟨Z1821,(R Z5040 u76 76),Z1821,Z1821⟩,⟨(R (R Z2483 u80 80) u111 111),Z6831,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R u16 Z370 16),Z3675,Z7754,(R u16 Z370 16)⟩,⟨(R u120 Z1237 120),Z4583,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1951,Z5316,Z1951,Z1951⟩,⟨(R u113 Z2614 113),Z6979,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z716,Z3874,Z716,Z716⟩,⟨(R u75 Z1396 75),Z4799,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2145,Z5601,Z2145,Z2145⟩,⟨(R u120 Z2878 120),Z7249,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z992,(R Z4094 u76 76),Z992,Z992⟩,⟨(R u93 Z1531 93),(R Z4942 u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2257,Z6189,Z2257,Z2257⟩,⟨(R u60 Z3076 60),Z7549,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R Z218 u7 7),Z3538,Z7679,(R Z218 u7 7)⟩,⟨Z1140,Z4404,Z1140,Z1140⟩,⟨Z1837,Z5091,Z1837,Z1837⟩,⟨(R u113 Z2512 113),Z6851,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3715,(R Z7786 u64 64),(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),(R Z4631 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,Z5373,Z1975,Z1975⟩,⟨Z2681,Z7001,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z797 16),Z3990,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u60 Z1423 60),Z4828,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2171,(R Z5664 u103 103),Z2171,Z2171⟩,⟨(R u113 Z2921 113),Z7489,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1008,Z4131,Z1008,Z1008⟩,⟨Z1650,(R Z4966 u76 76),Z1650,Z1650⟩,⟨(R u45 Z2297 45),Z6720,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3208 u125 125),(R Z7577 u64 64),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3319,Z7618,Z35⟩,⟨Z1034,Z4163,Z1034,Z1034⟩,⟨Z1749,(R Z4993 u76 76),Z1749,Z1749⟩,⟨(R u45 Z2335 45),Z6794,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z284,Z3578,Z7709,Z284⟩,⟨(R u71 Z1184 71),Z4515,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z1862,Z5131,Z1862,Z1862⟩,⟨(R u49 Z2532 49),Z6905,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z507 u76 76),Z3761,Z7827,(R Z507 u76 76)⟩,⟨Z1342,(R Z4739 u76 76),Z1342,Z1342⟩,⟨Z2041,Z5462,Z2041,Z2041⟩,⟨(R u120 Z2773 120),(R Z7030 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z907,Z4042,Z907,Z907⟩,⟨(R (R Z1465 u76 76) u124 124),Z4866,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R Z2211 u11 11),(R Z5725 u103 103),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R Z2994 u124 124),Z7514,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3397,Z7643,(R u65 Z68 65)⟩,⟨Z1091,Z4264,Z1091,Z1091⟩,⟨Z1786,(R Z5016 u76 76),Z1786,Z1786⟩,⟨(R u45 Z2383 45),(R Z6817 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),Z3637,(R Z7740 u64 64),(R u79 (R u71 Z328 71) 79)⟩,⟨Z1218,Z4546,Z1218,Z1218⟩,⟨(R Z1920 u103 103),Z5158,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2579 49),Z6960,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z583 16),Z3825,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1359,Z4759,Z1359,Z1359⟩,⟨(R u120 Z2076 120),Z5536,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u127 Z2831 127),Z7232,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z960,(R Z4076 u76 76),Z960,Z960⟩,⟨(R u29 Z1503 29),(R Z4910 u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2243,Z5802,Z2243,Z2243⟩,⟨(R u60 Z3055 60),Z7533,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨Z165,Z3495,Z7664,Z165⟩,⟨Z1121,Z4334,Z1121,Z1121⟩,⟨Z1825,Z5073,Z1825,Z1825⟩,⟨(R u49 Z2490 49),Z6836,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z376 u7 7),Z3682,(R Z7767 u64 64),(R Z376 u7 7)⟩,⟨Z1241,(R Z4592 u103 103),Z1241,Z1241⟩,⟨Z1961,Z5329,Z1961,Z1961⟩,⟨Z2626,Z6983,Z2626,Z2626⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z3878,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u75 Z1406 75),Z4803,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2154,Z5612,Z2154,Z2154⟩,⟨(R u120 Z2882 120),Z7259,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z996,(R Z4099 u76 76),Z996,Z996⟩,⟨(R u93 Z1535 93),(R Z4947 u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u60 Z2262 60),Z6371,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7556 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3543,(R Z7686 u64 64),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1145,Z4434,Z1145,Z1145⟩,⟨Z1846,Z5095,Z1846,Z1846⟩,⟨(R u113 Z2516 113),Z6857,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z459,Z3721,Z7797,Z459⟩,⟨Z1304,Z4655,Z1304,Z1304⟩,⟨Z1983,Z5401,Z1983,Z1983⟩,⟨Z2705,(R Z7008 u64 64),Z2705,Z2705⟩⟩,⟨⟨(R u16 Z803 16),Z3998,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨Z1427,Z4833,Z1427,Z1427⟩,⟨Z2176,Z5670,Z2176,Z2176⟩,⟨(R u113 Z2934 113),Z7495,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1017,Z4139,Z1017,Z1017⟩,⟨(R (R Z1656 u80 80) u95 95),(R (R Z4971 u76 76) u103 103),(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,⟨(R u45 Z2301 45),Z6724,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u127 (R (R Z3259 u95 95) u125 125) 127),Z7582,(R u127 (R (R Z3259 u95 95) u125 125) 127),(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3293 127),Z7589,(R u1 Z18 1)⟩,⟨Z1022,Z4147,Z1022,Z1022⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4979 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2312 45),Z6750,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z262,Z3550,Z7691,Z262⟩,⟨Z1152,Z4447,Z1152,Z1152⟩,⟨Z1851,Z5104,Z1851,Z1851⟩,⟨(R u113 Z2521 113),Z6864,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z478,Z3732,(R Z7802 u64 64),Z478⟩,⟨Z1322,Z4675,Z1322,Z1322⟩,⟨(R Z2000 u7 7),Z5434,(R Z2000 u7 7),(R Z2000 u7 7)⟩,⟨(R u113 Z2720 113),Z7013,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4012,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u60 Z1432 60),Z4844,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2182,Z5708,Z2182,Z2182⟩,⟨(R u60 Z2959 60),Z7502,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3337,(R Z7631 u64 64),(R u1 Z41 1)⟩,⟨Z1039,Z4171,Z1039,Z1039⟩,⟨Z1755,(R Z5002 u76 76),Z1755,Z1755⟩,⟨(R u109 Z2356 109),Z6801,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z289,Z3595,Z7715,Z289⟩,⟨(R Z1196 u95 95),(R Z4522 u103 103),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z1867,Z5141,Z1867,Z1867⟩,⟨(R u113 Z2553 113),(R Z6916 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u79 (R u75 Z550 75) 79),Z3793,(R Z7841 u64 64),(R u79 (R u75 Z550 75) 79)⟩,⟨Z1347,(R Z4744 u76 76),Z1347,Z1347⟩,⟨(R Z2055 u56 56),Z5475,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2785,Z7209,Z2785,Z2785⟩⟩,⟨⟨Z925,(R Z4052 u76 76),Z925,Z925⟩,⟨(R u29 Z1473 29),(R Z4878 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2217,Z5733,Z2217,Z2217⟩,⟨Z2999,Z7519,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3452,Z7649,(R u1 Z91 1)⟩,⟨Z1105,Z4292,Z1105,Z1105⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5027 u76 76),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u16 Z2453 16),Z6822,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z353,Z3645,Z7745,Z353⟩,⟨Z1228,(R Z4559 u103 103),Z1228,Z1228⟩,⟨Z1937,(R Z5167 u103 103),Z1937,Z1937⟩,⟨(R u49 Z2591 49),(R Z6970 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3860,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1383 u11 11),Z4766,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u109 Z2115 109),Z5567,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2871 120),Z7239,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z984,(R Z4083 u76 76),Z984,Z984⟩,⟨(R u29 Z1508 29),(R Z4915 u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2249,Z5845,Z2249,Z2249⟩,⟨(R u60 Z3066 60),Z7541,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨Z183,Z3506,Z7670,Z183⟩,⟨Z1128,Z4347,Z1128,Z1128⟩,⟨Z1830,Z5079,Z1830,Z1830⟩,⟨(R u49 Z2505 49),Z6842,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u71 Z386 71),Z3690,(R Z7775 u64 64),(R u71 Z386 71)⟩,⟨(R u120 Z1246 120),Z4603,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z1968,Z5347,Z1968,Z1968⟩,⟨(R u120 Z2661 120),Z6989,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u16 Z790 16),(R Z3975 u76 76),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1416,Z4808,Z1416,Z1416⟩,⟨Z2160,Z5633,Z2160,Z2160⟩,⟨(R u120 Z2887 120),Z7275,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z1001,(R Z4114 u76 76),Z1001,Z1001⟩,⟨(R u29 Z1564 29),(R Z4956 u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2279,Z6641,Z2279,Z2279⟩,⟨(R Z3182 u64 64),Z7567,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3300 127),Z7605,(R u65 Z23 65)⟩,⟨Z1026,Z4152,Z1026,Z1026⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4983 u76 76) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z6755,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩⟩,⟨⟨Z270,Z3566,Z7698,Z270⟩,⟨Z1166,Z4462,Z1166,Z1166⟩,⟨Z1855,Z5116,Z1855,Z1855⟩,⟨(R u49 Z2525 49),Z6874,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z492,Z3738,Z7810,Z492⟩,⟨Z1329,Z4703,Z1329,Z1329⟩,⟨Z2030,Z5444,Z2030,Z2030⟩,⟨(R Z2757 u56 56),Z7017,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z894,(R Z4020 u103 103),Z894,Z894⟩,⟨Z1444,Z4852,Z1444,Z1444⟩,⟨Z2186,Z5712,Z2186,Z2186⟩,⟨Z2979,Z7506,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3353,Z7636,(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),Z4184,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1760,(R Z5006 u76 76),Z1760,Z1760⟩,⟨(R u109 Z2360 109),Z6807,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z293,Z3615,Z7725,Z293⟩,⟨Z1204,Z4527,Z1204,Z1204⟩,⟨Z1871,Z5148,Z1871,Z1871⟩,⟨(R u113 Z2557 113),Z6949,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3800,(R Z7847 u64 64),(R u16 Z576 16)⟩,⟨Z1351,Z4752,Z1351,Z1351⟩,⟨Z2069,Z5501,Z2069,Z2069⟩,⟨(R Z2810 u56 56),Z7216,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z931,(R Z4062 u76 76),Z931,Z931⟩,⟨(R u93 Z1485 93),Z4892,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u75 Z2225 75),Z5745,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u127 Z3037 127),Z7524,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨Z158,Z3458,Z7654,Z158⟩,⟨Z1111,Z4308,Z1111,Z1111⟩,⟨Z1818,(R (R Z5034 u76 76) u103 103),Z1818,Z1818⟩,⟨Z2475,(R Z6828 u64 64),Z2475,Z2475⟩⟩,⟨⟨(R u16 Z367 16),Z3652,Z7750,(R u16 Z367 16)⟩,⟨(R u120 Z1234 120),Z4570,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1946,Z5181,Z1946,Z1946⟩,⟨(R u113 Z2605 113),Z6975,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z696,Z3866,Z696,Z696⟩,⟨(R u75 Z1389 75),Z4789,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2133,Z5593,Z2133,Z2133⟩,⟨(R u120 Z2875 120),Z7245,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z989,(R Z4088 u76 76),Z989,Z989⟩,⟨(R u93 Z1528 93),(R Z4939 u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 Z2254 60),(R Z6099 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7545 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3531,Z7675,(R Z190 u67 67)⟩,⟨Z1135,Z4362,Z1135,Z1135⟩,⟨Z1834,Z5088,Z1834,Z1834⟩,⟨(R u113 Z2509 113),Z6848,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3708,Z7779,(R Z405 u80 80)⟩,⟨(R u29 Z1255 29),(R Z4623 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,Z5363,Z1972,Z1972⟩,⟨Z2670,Z6995,Z2670,Z2670⟩⟩,⟨⟨(R u16 Z794 16),Z3980,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u60 Z1420 60),Z4820,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2165,(R Z5655 u103 103),Z2165,Z2165⟩,⟨(R u120 Z2891 120),Z7285,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z1005,Z4127,Z1005,Z1005⟩,⟨Z1643,(R Z4960 u76 76),Z1643,Z1643⟩,⟨(R (R Z2292 u76 76) u124 124),Z6717,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3205 u125 125),Z7572,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z3310 120),Z7612,(R u65 Z31 65)⟩,⟨Z1031,(R Z4159 u103 103),Z1031,Z1031⟩,⟨Z1735,(R Z4989 u76 76),Z1735,Z1735⟩,⟨(R u45 Z2332 45),Z6759,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z277,Z3574,Z7705,Z277⟩,⟨(R u71 Z1177 71),Z4495,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨Z1859,Z5127,Z1859,Z1859⟩,⟨(R u49 Z2529 49),(R Z6880 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z504,Z3758,Z7820,Z504⟩,⟨Z1336,(R Z4736 u76 76),Z1336,Z1336⟩,⟨Z2035,Z5457,Z2035,Z2035⟩,⟨(R u120 Z2764 120),Z7027,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z904,Z4030,Z904,Z904⟩,⟨(R (R Z1462 u76 76) u124 124),Z4859,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2191,Z5719,Z2191,Z2191⟩,⟨Z2991,Z7510,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3368,Z7640,(R u65 Z65 65)⟩,⟨(R u93 Z1082 93),Z4258,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,(R (R Z5013 u76 76) u103 103),Z1765,Z1765⟩,⟨(R u109 Z2364 109),Z6812,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z297,Z3632,Z7735,Z297⟩,⟨Z1212,Z4534,Z1212,Z1212⟩,⟨(R u109 Z1905 109),Z5152,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2576 49),Z6954,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z580,Z3813,Z580,Z580⟩,⟨Z1356,Z4756,Z1356,Z1356⟩,⟨(R u120 Z2073 120),Z5516,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2820 120),Z7228,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z936,(R Z4071 u76 76),Z936,Z936⟩,⟨Z1500,(R Z4907 u76 76),Z1500,Z1500⟩,⟨(R u75 Z2235 75),Z5781,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u127 Z3044 127),(R Z7530 u64 64),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨Z162,Z3488,Z7660,Z162⟩,⟨Z1118,Z4326,Z1118,Z1118⟩,⟨Z1822,(R Z5042 u76 76),Z1822,Z1822⟩,⟨(R (R Z2484 u80 80) u111 111),Z6832,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R u16 Z371 16),Z3677,(R Z7758 u64 64),(R u16 Z371 16)⟩,⟨Z1238,Z4584,Z1238,Z1238⟩,⟨Z1954,Z5317,Z1954,Z1954⟩,⟨(R u113 Z2615 113),Z6980,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z717,Z3875,Z717,Z717⟩,⟨(R u75 Z1400 75),Z4800,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2150,Z5603,Z2150,Z2150⟩,⟨(R u120 Z2879 120),Z7251,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z993,(R Z4095 u76 76),Z993,Z993⟩,⟨(R u93 Z1532 93),(R Z4943 u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u60 Z2258 60),Z6191,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7551 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3539,Z7680,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1142,Z4422,Z1142,Z1142⟩,⟨Z1838,Z5092,Z1838,Z1838⟩,⟨(R u113 Z2513 113),Z6853,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3716,Z7789,(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),(R Z4643 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,Z5376,Z1976,Z1976⟩,⟨(R u49 Z2682 49),Z7002,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 (R Z798 u15 15) 16),Z3991,(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨Z1424,Z4829,Z1424,Z1424⟩,⟨Z2173,Z5665,Z2173,Z2173⟩,⟨(R u113 Z2927 113),Z7490,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z1009,Z4134,Z1009,Z1009⟩,⟨(R (R Z1653 u80 80) u95 95),(R Z4967 u76 76),(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,⟨(R u45 Z2298 45),Z6721,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3209 u125 125),Z7578,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3320,(R Z7622 u64 64),(R u1 Z36 1)⟩,⟨Z1035,Z4164,Z1035,Z1035⟩,⟨Z1750,(R (R Z4994 u76 76) u103 103),Z1750,Z1750⟩,⟨(R u45 Z2336 45),Z6795,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z285,Z3579,Z7710,Z285⟩,⟨(R u71 Z1186 71),Z4516,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨Z1863,Z5133,Z1863,Z1863⟩,⟨(R u113 Z2549 113),Z6907,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3762,(R Z7831 u64 64),(R Z508 u76 76)⟩,⟨Z1343,(R Z4740 u76 76),Z1343,Z1343⟩,⟨Z2043,Z5464,Z2043,Z2043⟩,⟨(R u120 Z2774 120),(R Z7035 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z920,Z4043,Z920,Z920⟩,⟨(R u29 Z1469 29),Z4869,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2212 u11 11),(R Z5726 u103 103),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z2995 u124 124),Z7515,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3413,Z7644,(R u65 Z69 65)⟩,⟨Z1095,Z4270,Z1095,Z1095⟩,⟨Z1788,(R (R Z5021 u76 76) u103 103),Z1788,Z1788⟩,⟨(R u45 Z2384 45),Z6818,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u71 Z329 71),Z3639,Z7741,(R u71 Z329 71)⟩,⟨(R Z1223 u56 56),Z4547,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1924,Z5159,Z1924,Z1924⟩,⟨(R u49 Z2587 49),Z6961,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u16 Z584 16),Z3830,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1360,(R Z4760 u103 103),Z1360,Z1360⟩,⟨(R Z2078 u103 103),Z5537,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 Z2867 120),Z7233,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z962,(R Z4078 u76 76),Z962,Z962⟩,⟨(R u29 Z1504 29),(R Z4911 u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2244,Z5805,Z2244,Z2244⟩,⟨(R u60 Z3056 60),Z7534,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨Z166,Z3496,Z7665,Z166⟩,⟨Z1122,Z4335,Z1122,Z1122⟩,⟨Z1826,Z5074,Z1826,Z1826⟩,⟨(R u49 Z2491 49),(R Z6838 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u71 Z380 71),Z3683,Z7769,(R u71 Z380 71)⟩,⟨(R u120 Z1242 120),Z4595,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1962,Z5335,Z1962,Z1962⟩,⟨Z2628,Z6984,Z2628,Z2628⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z3879,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R Z1408 u95 95),Z4804,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨Z2156,Z5618,Z2156,Z2156⟩,⟨(R u120 Z2883 120),Z7260,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z997,(R Z4100 u76 76),Z997,Z997⟩,⟨(R u93 Z1536 93),(R Z4952 u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2264,(R Z6491 u64 64),Z2264,Z2264⟩,⟨Z3158,Z7559,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3545,(R Z7687 u64 64),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1146,(R Z4439 u103 103),Z1146,Z1146⟩,⟨Z1847,Z5096,Z1847,Z1847⟩,⟨(R u113 Z2517 113),Z6858,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z466,Z3722,Z7798,Z466⟩,⟨Z1307,Z4656,Z1307,Z1307⟩,⟨Z1989,Z5410,Z1989,Z1989⟩,⟨(R u113 Z2708 113),Z7009,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z830,Z4006,Z830,Z830⟩,⟨(R u60 Z1428 60),Z4836,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2177,Z5674,Z2177,Z2177⟩,⟨(R Z2942 u125 125),Z7496,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z1018,Z4140,Z1018,Z1018⟩,⟨(R (R Z1657 u80 80) u95 95),(R Z4972 u76 76),(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨(R u45 Z2302 45),Z6725,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),Z7583,(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3294 127),Z7590,(R u65 Z20 65)⟩,⟨Z1023,Z4148,Z1023,Z1023⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4980 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2314 109),Z6752,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z263,Z3555,Z7692,Z263⟩,⟨Z1153,Z4450,Z1153,Z1153⟩,⟨Z1852,Z5105,Z1852,Z1852⟩,⟨Z2522,(R Z6868 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z480,Z3733,Z7803,Z480⟩,⟨Z1323,Z4676,Z1323,Z1323⟩,⟨(R Z2001 u7 7),(R Z5435 u103 103),(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨(R Z2731 u125 125),Z7014,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4015,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u60 Z1433 60),Z4849,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2183,(R Z5709 u103 103),Z2183,Z2183⟩,⟨(R u60 Z2962 60),Z7503,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3339,Z7633,(R u1 Z42 1)⟩,⟨Z1040,Z4172,Z1040,Z1040⟩,⟨Z1756,(R Z5003 u76 76),Z1756,Z1756⟩,⟨(R u109 Z2357 109),Z6803,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z290,Z3596,Z7718,Z290⟩,⟨Z1201,(R Z4523 u103 103),Z1201,Z1201⟩,⟨Z1868,Z5142,Z1868,Z1868⟩,⟨(R u113 Z2554 113),Z6946,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u79 (R u75 Z551 75) 79),Z3794,(R Z7842 u64 64),(R u79 (R u75 Z551 75) 79)⟩,⟨Z1348,(R Z4745 u76 76),Z1348,Z1348⟩,⟨(R Z2056 u56 56),Z5476,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2787,Z7210,Z2787,Z2787⟩⟩,⟨⟨Z926,(R Z4057 u76 76),Z926,Z926⟩,⟨(R u29 Z1477 29),Z4884,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u75 Z2219 75),Z5736,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u60 Z3002 60),(R Z7521 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3454,(R Z7651 u64 64),(R u1 Z92 1)⟩,⟨Z1106,Z4294,Z1106,Z1106⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z5029 u76 76) u103 103),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R Z2456 u64 64),Z6823,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u16 Z364 16),Z3647,(R Z7747 u64 64),(R u16 Z364 16)⟩,⟨Z1230,Z4563,Z1230,Z1230⟩,⟨Z1940,Z5173,Z1940,Z1940⟩,⟨(R u113 Z2602 113),Z6971,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z671,Z3861,Z671,Z671⟩,⟨(R Z1384 u11 11),Z4784,(R Z1384 u11 11),(R Z1384 u11 11)⟩,⟨(R u109 Z2116 109),Z5572,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2872 120),Z7240,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z985 u67 67),(R Z4084 u76 76),(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u29 Z1509 29),(R Z4916 u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 Z2250 60),Z5855,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3067 60),Z7542,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨Z186,Z3515,Z7671,Z186⟩,⟨Z1131,Z4350,Z1131,Z1131⟩,⟨Z1831,Z5081,Z1831,Z1831⟩,⟨(R u113 Z2506 113),Z6843,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u71 Z389 71),Z3691,Z7776,(R u71 Z389 71)⟩,⟨(R u120 Z1247 120),Z4604,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z1969,Z5350,Z1969,Z1969⟩,⟨Z2664,Z6992,Z2664,Z2664⟩⟩,⟨⟨(R u16 Z791 16),(R Z3976 u76 76),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u60 Z1417 60),Z4811,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2161,Z5645,Z2161,Z2161⟩,⟨(R u120 Z2888 120),(R Z7277 u64 64),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z1002,(R Z4115 u76 76),Z1002,Z1002⟩,⟨Z1606,(R Z4957 u76 76),Z1606,Z1606⟩,⟨(R Z2289 u124 124),Z6681,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3183,Z7568,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u120 Z3304 120),Z7606,(R u65 Z28 65)⟩,⟨Z1027,Z4154,Z1027,Z1027⟩,⟨Z1712,(R Z4984 u76 76),Z1712,Z1712⟩,⟨Z2329,Z6756,Z2329,Z2329⟩⟩,⟨⟨Z273,Z3569,Z7699,Z273⟩,⟨(R Z1169 u7 7),Z4470,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z1856,Z5117,Z1856,Z1856⟩,⟨(R u49 Z2526 49),Z6875,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z495,Z3739,(R Z7811 u64 64),Z495⟩,⟨Z1330,Z4704,Z1330,Z1330⟩,⟨Z2031,Z5449,Z2031,Z2031⟩,⟨(R Z2758 u56 56),Z7019,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z895,Z4023,Z895,Z895⟩,⟨Z1450,Z4853,Z1450,Z1450⟩,⟨Z2187,Z5715,Z2187,Z2187⟩,⟨Z2982,Z7507,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3357,Z7637,(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),Z4254,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1761,(R Z5007 u76 76),Z1761,Z1761⟩,⟨(R u109 Z2361 109),Z6808,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z294,Z3616,(R Z7731 u64 64),Z294⟩,⟨Z1206,Z4528,Z1206,Z1206⟩,⟨(R u45 Z1873 45),(R Z5149 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2558 113),Z6950,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3809,(R Z7848 u64 64),(R u16 Z577 16)⟩,⟨Z1353,Z4753,Z1353,Z1353⟩,⟨(R u120 Z2070 120),Z5510,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u127 (R u120 Z2815 120) 127),Z7217,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z932,(R Z4063 u76 76),Z932,Z932⟩,⟨(R u93 Z1486 93),Z4896,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2229,Z5756,Z2229,Z2229⟩,⟨(R u127 Z3038 127),Z7525,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨Z159,Z3469,Z7655,Z159⟩,⟨Z1114,Z4314,Z1114,Z1114⟩,⟨Z1819,(R Z5036 u76 76),Z1819,Z1819⟩,⟨Z2478,Z6829,Z2478,Z2478⟩⟩,⟨⟨(R u16 Z368 16),Z3656,Z7751,(R u16 Z368 16)⟩,⟨Z1235,Z4571,Z1235,Z1235⟩,⟨Z1948,Z5185,Z1948,Z1948⟩,⟨(R u113 Z2612 113),Z6976,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z714,Z3868,Z714,Z714⟩,⟨(R u75 Z1394 75),Z4794,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2136,Z5599,Z2136,Z2136⟩,⟨(R u120 Z2876 120),(R Z7247 u64 64),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z990,(R (R Z4091 u76 76) u103 103),Z990,Z990⟩,⟨(R u93 Z1529 93),(R Z4940 u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2255,Z6179,Z2255,Z2255⟩,⟨(R (R u60 Z3074 60) u64 64),Z7546,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),Z3533,Z7676,(R (R Z191 u67 67) u76 76)⟩,⟨Z1138,Z4378,Z1138,Z1138⟩,⟨Z1835,Z5089,Z1835,Z1835⟩,⟨(R u113 Z2510 113),Z6849,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z406,Z3710,(R Z7781 u64 64),Z406⟩,⟨Z1278,(R Z4627 u103 103),Z1278,Z1278⟩,⟨Z1973,Z5364,Z1973,Z1973⟩,⟨(R u120 Z2673 120),Z6996,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u16 Z795 16),Z3986,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1421,Z4821,Z1421,Z1421⟩,⟨Z2166,Z5658,Z2166,Z2166⟩,⟨(R u120 Z2892 120),(R Z7286 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z1006,Z4128,Z1006,Z1006⟩,⟨Z1645,(R Z4961 u76 76),Z1645,Z1645⟩,⟨(R (R Z2293 u76 76) u124 124),Z6718,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3206 u125 125),Z7573,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3317,Z7615,(R u65 Z32 65)⟩,⟨Z1032,(R Z4160 u103 103),Z1032,Z1032⟩,⟨Z1736,(R Z4991 u76 76),Z1736,Z1736⟩,⟨(R u45 Z2333 45),Z6761,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z281,Z3575,Z7706,Z281⟩,⟨(R u71 Z1180 71),Z4496,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z1860,Z5128,Z1860,Z1860⟩,⟨(R u49 Z2530 49),(R Z6882 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z505,Z3759,(R Z7822 u64 64),Z505⟩,⟨Z1337,(R Z4737 u76 76),Z1337,Z1337⟩,⟨Z2037,Z5458,Z2037,Z2037⟩,⟨(R u120 Z2771 120),Z7028,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z905,Z4031,Z905,Z905⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z4860 u103 103),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2197,Z5720,Z2197,Z2197⟩,⟨Z2992,(R Z7511 u64 64),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3370,Z7641,(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),Z4261,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1770,(R Z5014 u76 76),Z1770,Z1770⟩,⟨(R u109 Z2365 109),Z6813,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z298,Z3633,Z7736,Z298⟩,⟨Z1213,Z4535,Z1213,Z1213⟩,⟨(R u109 Z1906 109),Z5155,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2577 49),Z6956,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z581,Z3816,Z581,Z581⟩,⟨Z1357,Z4757,Z1357,Z1357⟩,⟨Z2074,Z5519,Z2074,Z2074⟩,⟨(R u127 (R u120 Z2822 120) 127),Z7229,(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨Z941,(R Z4072 u76 76),Z941,Z941⟩,⟨(R u29 Z1501 29),(R Z4908 u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2236 u111 111),Z5796,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3049 u124 124),Z7531,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨Z163,Z3489,Z7661,Z163⟩,⟨Z1119,Z4327,Z1119,Z1119⟩,⟨Z1823,(R Z5045 u76 76),Z1823,Z1823⟩,⟨(R (R Z2485 u80 80) u111 111),Z6833,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z372,Z3679,Z7761,Z372⟩,⟨Z1239,(R Z4590 u103 103),Z1239,Z1239⟩,⟨Z1957,Z5318,Z1957,Z1957⟩,⟨(R u113 Z2616 113),(R Z6981 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z3876,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1401,Z4801,Z1401,Z1401⟩,⟨Z2151,Z5606,Z2151,Z2151⟩,⟨(R u120 Z2880 120),Z7254,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z994,(R Z4096 u76 76),Z994,Z994⟩,⟨(R u93 Z1533 93),(R (R Z4944 u76 76) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u60 Z2259 60),(R Z6231 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7552,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3540,(R Z7681 u64 64),(R u65 Z226 65)⟩,⟨Z1143,Z4426,Z1143,Z1143⟩,⟨Z1840,Z5093,Z1840,Z1840⟩,⟨(R u113 Z2514 113),(R Z6855 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3718,(R Z7790 u64 64),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u93 Z1292 93),(R Z4644 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1978,Z5385,Z1978,Z1978⟩,⟨(R u49 Z2687 49),Z7003,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u16 (R Z799 u15 15) 16),Z3992,(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨Z1425,Z4831,Z1425,Z1425⟩,⟨Z2174,Z5666,Z2174,Z2174⟩,⟨(R u113 Z2928 113),Z7493,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1015,Z4135,Z1015,Z1015⟩,⟨(R Z1654 u95 95),(R Z4968 u76 76),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u45 Z2299 45),Z6722,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u127 Z3242 127),Z7580,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3328,Z7625,(R u1 Z37 1)⟩,⟨Z1036,Z4166,Z1036,Z1036⟩,⟨Z1751,(R Z4995 u76 76),Z1751,Z1751⟩,⟨(R u45 Z2337 45),Z6798,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z286,Z3589,(R Z7711 u64 64),Z286⟩,⟨Z1187,Z4518,Z1187,Z1187⟩,⟨Z1864,Z5138,Z1864,Z1864⟩,⟨(R u113 Z2550 113),Z6909,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3763,(R Z7832 u64 64),(R Z509 u76 76)⟩,⟨Z1344,(R Z4741 u76 76),Z1344,Z1344⟩,⟨Z2045,(R Z5465 u103 103),Z2045,Z2045⟩,⟨(R u120 Z2775 120),Z7202,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z921,Z4044,Z921,Z921⟩,⟨(R u29 Z1470 29),Z4870,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2213 u11 11),(R Z5727 u103 103),(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R Z2996 u124 124),Z7516,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,Z7645,(R u65 Z70 65)⟩,⟨Z1096,Z4278,Z1096,Z1096⟩,⟨Z1789,(R Z5022 u76 76),Z1789,Z1789⟩,⟨(R u45 Z2393 45),Z6819,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z3641,Z7742,(R u79 (R u71 Z334 71) 79)⟩,⟨(R Z1224 u56 56),Z4548,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1930,Z5160,Z1930,Z1930⟩,⟨(R u49 Z2588 49),Z6962,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z585,Z3854,Z585,Z585⟩,⟨Z1369,Z4761,Z1369,Z1369⟩,⟨Z2083,Z5546,Z2083,Z2083⟩,⟨(R u120 Z2868 120),Z7235,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z967,(R Z4079 u76 76),Z967,Z967⟩,⟨(R u29 Z1505 29),(R Z4912 u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2245 60),Z5809,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3060 60),(R Z7538 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨Z167,Z3498,(R Z7666 u64 64),Z167⟩,⟨Z1124,Z4336,Z1124,Z1124⟩,⟨Z1827,Z5075,Z1827,Z1827⟩,⟨(R u49 Z2492 49),Z6839,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u71 Z382 71),Z3684,Z7770,(R u71 Z382 71)⟩,⟨(R u120 Z1243 120),Z4596,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1963,Z5341,Z1963,Z1963⟩,⟨(R u60 Z2648 60),Z6985,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z722 u77 77),Z3881,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1413,(R Z4805 u103 103),Z1413,Z1413⟩,⟨Z2157,Z5619,Z2157,Z2157⟩,⟨(R u120 Z2884 120),Z7265,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z998,(R Z4102 u76 76),Z998,Z998⟩,⟨Z1552,(R Z4953 u76 76),Z1552,Z1552⟩,⟨Z2269,(R Z6531 u64 64),Z2269,Z2269⟩,⟨(R Z3179 u64 64),(R Z7560 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3546,Z7688,(R u65 Z239 65)⟩,⟨Z1147,Z4442,Z1147,Z1147⟩,⟨Z1848,Z5097,Z1848,Z1848⟩,⟨(R u113 Z2518 113),Z6860,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z471,Z3724,Z7799,Z471⟩,⟨Z1309,Z4666,Z1309,Z1309⟩,⟨Z1994,Z5420,Z1994,Z1994⟩,⟨(R u113 Z2713 113),Z7010,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4007,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u60 Z1429 60),Z4838,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2178,Z5675,Z2178,Z2178⟩,⟨Z2946,Z7498,Z2946,Z2946⟩⟩,⟨⟨Z1019,Z4142,Z1019,Z1019⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4973 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2305 45),Z6726,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),Z7585,(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36841 ok36841)
