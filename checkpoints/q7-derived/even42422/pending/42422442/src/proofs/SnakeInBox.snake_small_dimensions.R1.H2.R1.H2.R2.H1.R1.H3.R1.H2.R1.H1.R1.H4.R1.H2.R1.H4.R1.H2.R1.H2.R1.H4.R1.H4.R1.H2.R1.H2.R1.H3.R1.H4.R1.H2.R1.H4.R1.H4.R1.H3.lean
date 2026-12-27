import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1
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
private def s27943 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138548666662947) (lf 90119) (lf 90119)) (node (lf 1062952877763674252) (lf 9298239963929923944478) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1089988771729391762) (lf 738675561106538518) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389566565) (lf 828752495148138532) (lf 8389566565) (lf 8389566565))) (node (node (lf 5033271307) (lf 878307492533633076) (lf 5033271307) (lf 5033271307)) (node (lf 3825623079) (lf 1008901980485697582) (lf 3825623079) (lf 3825623079)) (node (lf 1826911) (lf 138002668585008) (lf 1826911) (lf 1826911)) (node (lf 8523849825) (lf 1098986069003108400) (lf 8523849825) (lf 8523849825))) (node (node (lf 118207768879239) (lf 1135024766928781398) (lf 118207768879239) (lf 118207768879239)) (node (lf 516127) (lf 9298122895628379537484) (lf 516127) (lf 516127)) (node (lf 15906676933) (lf 1130531064315183192) (lf 15906676933) (lf 15906676933)) (lf 3359031)) (node (node (lf 810742502000967812) (lf 1080969473886650432) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1044953874766020744) (lf 1130484879725854732) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 9298240007368015970476) (lf 7674584203072756809742) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3228009))) (node (node (node (lf 1089541) (lf 86866653634590) (lf 1089541) (lf 1089541)) (node (lf 131403384938639) (lf 9297969755648862617644) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106488855) (lf 137999715532836) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783987) (lf 7674728330355460833316) (lf 17114783987) (lf 17114783987))) (node (node (lf 43433863536651) (lf 105558351306816) (lf 43433863536651) (lf 43433863536651)) (node (lf 12416622745) (lf 8855301945472603127860) (lf 12416622745) (lf 12416622745)) (node (lf 17114587295) (lf 1130512370469748792) (lf 17114587295) (lf 17114587295)) (node (lf 3326211) (lf 9076861042636729712710) (lf 3326211) (lf 3326211))) (node (node (lf 14563877013) (lf 1144046257687216240) (lf 14563877013) (lf 14563877013)) (node (lf 12953559225) (lf 1144046255204073550) (lf 12953559225) (lf 12953559225)) (node (lf 15638257863) (lf 1130537662727225452) (lf 15638257863) (lf 15638257863)) (lf 3547567)) (node (node (lf 7046750245) (lf 1135024764043100246) (lf 7046750245) (lf 7046750245)) (node (lf 12249124496039062568972) (lf 972862741059141644) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140203907735727) (lf 738671705970737172) (lf 140203907735727) (lf 140203907735727)) (lf 3449251))) (node (node (node (lf 11074183301) (lf 918828887084204067) (lf 11074183301) (lf 11074183301)) (node (lf 11216124835161333678124) (lf 1008900880974069804) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9076798002144061472918) (lf 91269867372582) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135256306680024) (lf 8781695104366632828964) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1171593) (lf 1144019869408149568) (lf 1171593) (lf 1171593)) (node (lf 1564843) (lf 8855446060660679245876) (lf 1564843) (lf 1564843)) (node (lf 876611) (lf 936856485035114564) (lf 876611) (lf 876611)) (lf 3244303)) (node (node (lf 1288063580368977934) (lf 1144001176972279838) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1026932878448541828) (lf 698139315229851656) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908965) (lf 7969741112153366380552) (lf 1908965) (lf 1908965)) (lf 3539277)) (node (node (lf 7046897673) (lf 7084333437505344225310) (lf 7046897673) (lf 7046897673)) (node (lf 52232104501263) (lf 828747553117241358) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211025) (lf 8707800032884510294036) (lf 7584211025) (lf 7584211025)) (lf 131954482479139))) (node (node (node (lf 11208302727) (lf 810743594935025710) (lf 11208302727) (lf 11208302727)) (node (lf 93091568025198314593337380) (lf 8264952088618760306734) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2056413) (lf 1062940781927301158) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347516) (lf 8560262118987189125158) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7748434236364146507923) (lf 1144026468625399884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107765) (lf 1144019866924728384) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 1062958374113345606) (lf 1990819) (lf 1990819)) (lf 3244331)) (node (node (lf 352291) (lf 1008901984243941422) (lf 352291) (lf 352291)) (node (lf 14564253833) (lf 1130517864806744072) (lf 14564253833) (lf 14564253833)) (node (lf 132507057873069) (lf 7305649320498383061004) (lf 132507057873069) (lf 132507057873069)) (lf 3277145)) (node (node (lf 26941055082509) (lf 8855301933377975222302) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948557) (lf 85222083657748) (lf 16174948557) (lf 16174948557)) (node (lf 132507057856721) (lf 1062931982679670806) (lf 132507057856721) (lf 132507057856721)) (lf 107215269855296)))) (node (node (node (node (lf 1138821) (lf 139648916717694) (lf 1138821) (lf 1138821)) (node (lf 26941189349391) (lf 7084333445201925619756) (lf 26941189349391) (lf 26941189349391)) (node (lf 7852417093) (lf 1130511268676403222) (lf 7852417093) (lf 7852417093)) (node (lf 16443662517) (lf 972867685371478052) (lf 16443662517) (lf 16443662517))) (node (node (lf 5167489029) (lf 1008905283517022260) (lf 5167489029) (lf 5167489029)) (node (lf 7986372631) (lf 9298122879135705120814) (lf 7986372631) (lf 7986372631)) (node (lf 6510338079) (lf 138004279394352) (lf 6510338079) (lf 6510338079)) (node (lf 8523620417) (lf 1044953867785797680) (lf 8523620417) (lf 8523620417))) (node (node (lf 7895918115861830975622) (lf 1080987063388209219) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341855) (lf 9371954907919625748556) (lf 8523341855) (lf 8523341855)) (node (lf 15369543845) (lf 1130537661385048152) (lf 15369543845) (lf 15369543845)) (lf 3359035)) (node (node (lf 8412526040113556504708) (lf 963882480644571212) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980235) (lf 747682759690207244) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574827) (lf 9002749776382260445198) (lf 69826572574827) (lf 69826572574827)) (lf 3244397))) (node (node (node (lf 4630585349) (lf 1080953531370700830) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260750) (lf 7896071249239915102252) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151174) (lf 891802894427799588) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 7674737337554715590692) (lf 16577781975) (lf 16577781975))) (node (node (lf 9961593097067773902854) (lf 963877535526600768) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 499755) (lf 8265060178308352278580) (lf 499755) (lf 499755)) (node (lf 1585320401457315920) (lf 1044936279022436408) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 9076861052532334362712) (lf 3547567) (lf 3547567))) (node (node (lf 14564139161) (lf 1144052852273938499) (lf 14564139161) (lf 14564139161)) (node (lf 581699) (lf 9371954913417183887446) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 1130538762775740532) (lf 16040911015) (lf 16040911015)) (lf 3293509)) (node (node (lf 3825524745) (lf 1144037460855996512) (lf 3825524745) (lf 3825524745)) (node (lf 8707854109071898132676) (lf 1062934733606715404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080995317913796782) (lf 747678905225494548) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3391869))) (node (node (node (lf 1105927) (lf 107213927071788) (lf 1105927) (lf 1105927)) (node (lf 16308936883) (lf 8855401020266358947884) (lf 16308936883) (lf 16308936883)) (node (lf 189122443157590) (lf 1130504672680280102) (lf 189122443157590) (lf 189122443157590)) (node (lf 135255501242552) (lf 891803990382477350) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 14026907785) (lf 112155421147203) (lf 14026907785) (lf 14026907785)) (node (lf 1466523) (lf 9372026952319524274228) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 1130531062973005892) (lf 1925349) (lf 1925349)) (lf 3391773)) (node (node (lf 14966579351) (lf 918828892184739884) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106338197510) (lf 1130493675550572552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040960235) (lf 936823494652854280) (lf 16040960235) (lf 16040960235)) (lf 3178833)) (node (node (lf 3154468875) (lf 9297942726354516951070) (lf 3154468875) (lf 3154468875)) (node (lf 100949364644900102929465358) (lf 1130512367651176462) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 6125057705276382412822) (lf 62129722695761) (lf 62129722695761)) (lf 94568939978796))) (node (node (node (lf 13355835527) (lf 918841538044854318) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447589) (lf 7527136368864564609070) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056415) (lf 1098969578946330662) (lf 2056415) (lf 2056415)) (node (lf 1139548161054572732) (lf 891813885987192880) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 99516071190675) (lf 131948912164899) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953559221) (lf 9371909865326282195008) (lf 12953559221) (lf 12953559221)) (node (lf 7852597349) (lf 1098987171132375110) (lf 7852597349) (lf 7852597349)) (lf 3522861)) (node (node (lf 1400995) (lf 864790094702706740) (lf 1400995) (lf 1400995)) (node (lf 14027366537) (lf 1130531058946473992) (lf 14027366537) (lf 14027366537)) (node (lf 139104396091621) (lf 936825693676109836) (lf 139104396091621) (lf 139104396091621)) (lf 3440987)) (node (node (lf 90671650296583557193433100) (lf 8265060166213724373022) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16174948557) (lf 1130512368053829652) (lf 16174948557) (lf 16174948557)) (node (lf 132507124957392) (lf 8560117995003019984918) (lf 132507124957392) (lf 132507124957392)) (lf 10201186371)))) (node (node (node (node (lf 1204359) (lf 878296495940796446) (lf 1204359) (lf 1204359)) (node (lf 61026049810471) (lf 8264925065921484406828) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852466197) (lf 1044920335768289302) (lf 7852466197) (lf 7852466197)) (node (lf 16443547829) (lf 1098968476816900132) (lf 16443547829) (lf 16443547829))) (node (node (lf 13758472331) (lf 1080962874132160564) (lf 13758472331) (lf 13758472331)) (node (lf 11437512784544570687510) (lf 9371954891426951331886) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 8523604047) (lf 138004682096688) (lf 8523604047) (lf 8523604047)) (node (lf 7584096321) (lf 1099005860212703280) (lf 7584096321) (lf 7584096321))) (node (node (lf 963857191810515078) (lf 1135030259721961539) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819226783) (lf 1008923970718318670) (lf 12819226783) (lf 12819226783)) (node (lf 7047274567) (lf 1071984265065775208) (lf 7047274567) (lf 7047274567)) (lf 3506491)) (node (node (lf 95668720124038) (lf 1144026465739718732) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388921925) (lf 828747552983023628) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291535) (lf 828740400520232974) (lf 69826438291535) (lf 69826438291535)) (lf 3244399))) (node (node (node (lf 4630683653) (lf 1135014319085289502) (lf 4630683653) (lf 4630683653)) (node (lf 62125695688749) (lf 9371810775139363586092) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415303) (lf 1130531060825522212) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896633) (lf 9076689887159191650340) (lf 16577896633) (lf 16577896633))) (node (node (lf 11745222795) (lf 1008913531800387648) (lf 11745222795) (lf 11745222795)) (node (lf 1007667) (lf 1008905279020580916) (lf 1007667) (lf 1007667)) (node (lf 15101305041) (lf 1071957876786708536) (lf 15101305041) (lf 15101305041)) (lf 3260681)) (node (node (lf 1269907) (lf 810734804546256926) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 9298240000213807661152) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 6789140484234552836104) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227975)) (node (node (lf 3288637449) (lf 6420241643651337650206) (lf 3288637449) (lf 3288637449)) (node (lf 8707854107422429315212) (lf 1098963530625744908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 972858889278455828) (lf 1974385) (lf 1974385)) (lf 3359103))) (node (node (node (lf 4764803079) (lf 1008900880973979692) (lf 4764803079) (lf 4764803079)) (node (lf 31339638579237) (lf 9298167914032467279916) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843417) (lf 891803993939427366) (lf 1843417) (lf 1843417)) (node (lf 1007731) (lf 1062940778772693030) (lf 1007731) (lf 1007731))) (node (node (lf 1204243) (lf 1008918479804039244) (lf 1204243) (lf 1204243)) (node (lf 9224227824150015983770) (lf 8265060184905422045248) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 1130534361507938372) (lf 1925351) (lf 1925351)) (lf 3522845)) (node (node (lf 1581215) (lf 1080958478770372652) (lf 1581215) (lf 1581215)) (node (lf 1035945575395639430) (lf 137997836484616) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 7969822176946659196936) (lf 1941613) (lf 1941613)) (lf 3391829)) (node (node (lf 11611234443) (lf 8264952079822667284510) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434573) (lf 1130531059349127182) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722499121) (lf 7969732112650693017622) (lf 62129722499121) (lf 62129722499121)) (lf 95667712712750))) (node (node (node (lf 7305658333200028598407) (lf 1008901980485607470) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702591025301) (lf 8855301942174068244526) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728667) (lf 101165472088112) (lf 1728667) (lf 1728667)) (node (lf 8523800687) (lf 1062950674377408560) (lf 8523800687) (lf 8523800687))) (node (node (lf 98966248267922) (lf 138551552344142) (lf 98966248267922) (lf 98966248267922)) (node (lf 16980091061) (lf 9298239982621621616704) (lf 16980091061) (lf 16980091061)) (node (lf 7315693637) (lf 1130531063778312272) (lf 7315693637) (lf 7315693637)) (lf 3506479)) (node (node (lf 3020201989) (lf 1008905282778824756) (lf 3020201989) (lf 3020201989)) (node (lf 15638143185) (lf 1130534357481406472) (lf 15638143185) (lf 15638143185)) (node (lf 139104396091565) (lf 9076861010750892507148) (lf 139104396091565) (lf 139104396091565)) (lf 3375457)) (node (node (lf 90673421238057828838834188) (lf 1008893184392675358) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16175079633) (lf 1044920335634071572) (lf 16175079633) (lf 16175079633)) (node (lf 16577896691) (lf 6789149506826970382372) (lf 16577896691) (lf 16577896691)) (lf 117660831645782)))) (node (node (node (node (lf 1597579) (lf 864777994168983582) (lf 1597579) (lf 1597579)) (node (lf 91277957880799342247591950) (lf 7527082324569524437036) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1531287650886631444) (lf 1130537656955863062) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 69826975260759) (lf 7969822192339821985828) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 112711552835717) (lf 1144013269854871604) (lf 112711552835717) (lf 112711552835717)) (node (lf 466997) (lf 7527136372163099492404) (lf 466997) (lf 466997)) (node (lf 17114603743) (lf 138005219033136) (lf 17114603743) (lf 17114603743)) (node (lf 3195139) (lf 8707908139066776682552) (lf 3195139) (lf 3195139))) (node (node (lf 14563877015) (lf 1135039058432458864) (lf 14563877015) (lf 14563877015)) (node (lf 1581121) (lf 1080987063388209230) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 1130538761970434152) (lf 7986798663) (lf 7986798663)) (lf 3408193)) (node (node (lf 1035923583015338118) (lf 138548666662990) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551661581) (lf 891797947766325260) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735787) (lf 8781623034677966864398) (lf 140203907735787) (lf 140203907735787)) (lf 3195253))) (node (node (node (lf 11074084997) (lf 878297596391964716) (lf 11074084997) (lf 11074084997)) (node (lf 4362477613) (lf 8855355984270085161004) (lf 4362477613) (lf 4362477613)) (node (lf 9076798002144061571270) (lf 1130534359360454692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443580633) (lf 9002947946860493013028) (lf 16443580633) (lf 16443580633))) (node (node (lf 96217938911367) (lf 1080971125838446656) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548459) (lf 8265105214304626065460) (lf 1548459) (lf 1548459)) (node (lf 876645) (lf 1130538758749208632) (lf 876645) (lf 876645)) (lf 3244301)) (node (node (lf 19059408908) (lf 963857191877132318) (lf 19059408908) (lf 19059408908)) (node (lf 6778626117) (lf 85221278965768) (lf 6778626117) (lf 6778626117)) (node (lf 16175145191) (lf 9002749773083725561864) (lf 16175145191) (lf 16175145191)) (lf 3375437)) (node (node (lf 7046733833) (lf 8264916051025648255006) (lf 7046733833) (lf 7046733833)) (node (lf 61028331806791) (lf 747682759824424974) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856946225) (lf 7674737328758622568468) (lf 62129856946225) (lf 62129856946225)) (lf 3539327))) (node (node (node (lf 4764917767) (lf 1135001675037114412) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864357) (lf 7084360467899201519662) (lf 64325255864357) (lf 64325255864357)) (node (lf 1558312547588390986) (lf 972868789379727398) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 2056435) (lf 7969930279830390702118) (lf 2056435) (lf 2056435))) (node (node (lf 10134659219) (lf 1135019267223158860) (lf 10134659219) (lf 10134659219)) (node (lf 532541) (lf 963875879145553984) (lf 532541) (lf 532541)) (node (lf 1990891) (lf 1130517868967493702) (lf 1990891) (lf 1990891)) (lf 3473695)) (node (node (lf 1843393) (lf 864786796167823406) (lf 1843393) (lf 1843393)) (node (lf 14564335815) (lf 1130511267736879112) (lf 14564335815) (lf 14564335815)) (node (lf 68726792233005) (lf 6051171644292049518604) (lf 68726792233005) (lf 68726792233005)) (lf 3408215)) (node (node (lf 8633859947400709554314) (lf 7527136360068471586846) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513271052884099148) (lf 1130534357884059662) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 7583965233) (lf 828744798566744086) (lf 7583965233) (lf 7583965233)) (lf 107214464548916))) (node (node (node (lf 10268778629) (lf 1135002771931029550) (lf 10268778629) (lf 10268778629)) (node (lf 9002857885867424759956) (lf 7896125293534955274286) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101305037) (lf 138001863180336) (lf 15101305037) (lf 15101305037)) (node (lf 1148555360443547838) (lf 936856480001851440) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2080563207) (lf 1080981569252753494) (lf 2080563207) (lf 2080563207)) (node (lf 4362592303) (lf 1008918473160114252) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 1130534362313244752) (lf 16443580645) (lf 16443580645)) (lf 3375413)) (node (node (lf 55528894341157) (lf 918839887301017664) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044953874766020804) (lf 1130538755527983112) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 139104127393965) (lf 6125057700878335901710) (lf 139104127393965) (lf 139104127393965)) (lf 3195235)) (node (node (lf 130303739076749) (lf 9371909846634584522782) (lf 130303739076749) (lf 130303739076749)) (node (lf 679955) (lf 1130533258775068692) (lf 679955) (lf 679955)) (node (lf 9224480056519836713138) (lf 7969741127546529169444) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 123158389784672))))) (node (node (node (node (node (lf 286727) (lf 138549405089916) (lf 286727) (lf 286727)) (node (lf 1062952877763625100) (lf 9372026940224896368670) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5973368901) (lf 747682760361295894) (lf 5973368901) (lf 5973368901)) (node (lf 8389566517) (lf 882795691481890852) (lf 8389566517) (lf 8389566517))) (node (node (lf 7453250302387237781643) (lf 918833285130903604) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825524759) (lf 1080959575597367342) (lf 3825524759) (lf 3825524759)) (node (lf 6510338135) (lf 118757658394672) (lf 6510338135) (lf 6510338135)) (node (lf 8523849793) (lf 936857579513495600) (lf 8523849793) (lf 8523849793))) (node (node (lf 118208171532435) (lf 1144031961552699459) (lf 118208171532435) (lf 118208171532435)) (node (lf 1040447) (lf 9371909871923351961676) (lf 1040447) (lf 1040447)) (node (lf 15906676901) (lf 1062968269717995608) (lf 15906676901) (lf 15906676901)) (lf 3408183)) (node (node (lf 1026919682631049378) (lf 1135012669415194688) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1044953874766004360) (lf 698140415009931276) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 9298226494919463764140) (lf 7969732108252646506510) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3309929))) (node (node (node (lf 872488965) (lf 963857187447791646) (lf 872488965) (lf 872488965)) (node (lf 855780147877691534) (lf 9371756731943835041836) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426915254295) (lf 828752501791981604) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880279) (lf 7969876235535350530084) (lf 16577880279) (lf 16577880279))) (node (node (lf 43432789794823) (lf 107215269249088) (lf 43432789794823) (lf 43432789794823)) (node (lf 12953526425) (lf 9298023803242437673012) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 936849887965347896) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 8707836094666878156880) (lf 3449251) (lf 3449251))) (node (node (lf 101715094446217) (lf 1144046255204073539) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115624304824) (lf 1144052852273938510) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257831) (lf 1099009161364930670) (lf 15638257831) (lf 15638257831)) (lf 3178821)) (node (node (lf 3825606695) (lf 1144031963297857622) (lf 3825606695) (lf 3825606695)) (node (lf 130306155323589) (lf 1130522263121756172) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485231) (lf 6789140490831622602772) (lf 140203773485231) (lf 140203773485231)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 918828892922937388) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 1080958476085739564) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 91267719888934) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135256306679992) (lf 9076843009546522525732) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 14026924169) (lf 1144019866924638272) (lf 14026924169) (lf 14026924169)) (node (lf 1564827) (lf 9298167918430513791028) (lf 1564827) (lf 1564827)) (node (lf 942147) (lf 1130517868833275972) (lf 942147) (lf 942147)) (lf 3424531)) (node (node (lf 1288081174635470870) (lf 783720903363379244) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1630279) (lf 1130484879457419272) (lf 1630279) (lf 1630279)) (node (lf 1974505) (lf 8560036922513145774088) (lf 1974505) (lf 1974505)) (lf 3359055)) (node (node (lf 1400875) (lf 7895990176750040891422) (lf 1400875) (lf 1400875)) (node (lf 61028197523471) (lf 882790748645785614) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584210993) (lf 8560262109091584475156) (lf 7584210993) (lf 7584210993)) (lf 89620802109470))) (node (node (node (lf 13355786375) (lf 864786796906020910) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593337364) (lf 8855247898978539700270) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810587) (lf 1130533259983028262) (lf 1810587) (lf 1810587)) (node (lf 139104664527069) (lf 8781623047872106397734) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1220629) (lf 117653516173379) (lf 1220629) (lf 1220629)) (node (lf 499757) (lf 8265105220901695832128) (lf 499757) (lf 499757)) (node (lf 8929278100447367282850) (lf 1130533262130511942) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375405)) (node (node (lf 417827) (lf 1080959578282000430) (lf 417827) (lf 417827)) (node (lf 15637995657) (lf 972862740790706184) (lf 15637995657) (lf 15637995657)) (node (lf 139104127639757) (lf 8560027917512914272268) (lf 139104127639757) (lf 139104127639757)) (lf 3342681)) (node (node (lf 59926672416805) (lf 9298023791147809767454) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712333) (lf 137998641790996) (lf 1712333) (lf 1712333)) (node (lf 1085498367919587536) (lf 1098960780235505686) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 112160387203139)))) (node (node (node (node (lf 1204357) (lf 139648178307139) (lf 1204357) (lf 1204357)) (node (lf 26941189316623) (lf 7527055302971760164908) (lf 26941189316623) (lf 26941189316623)) (node (lf 5570600981) (lf 891797948437413910) (lf 5570600981) (lf 5570600981)) (node (lf 139104664576181) (lf 1044925280483147812) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5167751181) (lf 1008905279020490804) (lf 5167751181) (lf 5167751181)) (node (lf 7986274327) (lf 9371909855430677545006) (lf 7986274327) (lf 7986274327)) (node (lf 6376054863) (lf 129752774836272) (lf 6376054863) (lf 6376054863)) (node (lf 8389533793) (lf 1071975465952673840) (lf 8389533793) (lf 8389533793))) (node (node (lf 963857191877664914) (lf 1080987068958376032) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12953575599) (lf 9298239989218691383372) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 1130538760896692312) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 1368103) (lf 1008918476918358092) (lf 1368103) (lf 1368103)) (node (lf 15772246155) (lf 1130494775330652172) (lf 15772246155) (lf 15772246155)) (node (lf 69826572574799) (lf 9076536752677232869390) (lf 69826572574799) (lf 69826572574799)) (lf 3309933))) (node (node (node (lf 1409392645) (lf 1080950779504255006) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664227982) (lf 8265006130714777223212) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103366625961301253300994070) (lf 1130512369127571492) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144050111280365782) (lf 7969885242734605287460) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 9961593105863866925062) (lf 1008911876090232867) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 516139) (lf 8855355988668131672116) (lf 516139) (lf 516139)) (node (lf 15101321433) (lf 1130531062167699512) (lf 15101321433) (lf 15101321433)) (node (lf 3178761) (lf 9076861061328427384936) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007049) (lf 1144052856904466556) (lf 119309428007049) (lf 119309428007049)) (node (lf 614467) (lf 9298239994716249522262) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 7969669054559328321544) (lf 16577781959) (lf 16577781959)) (lf 3342661)) (node (node (lf 7046897703) (lf 1135039057694261360) (lf 7046897703) (lf 7046897703)) (node (lf 8117504253868195217548) (lf 1130533258238197772) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788374702) (lf 6789149498030877360148) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3416479))) (node (node (node (lf 1006706695) (lf 963864884029186092) (lf 1006706695) (lf 1006706695)) (node (lf 16308920467) (lf 9298122878036193493036) (lf 16308920467) (lf 16308920467)) (node (lf 15101272279) (lf 882796796832153638) (lf 15101272279) (lf 15101272279)) (node (lf 134155989614776) (lf 936839987327270950) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1712269) (lf 112163272900684) (lf 1712269) (lf 1712269)) (node (lf 1400987) (lf 9372080995515052818484) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 1062957274601717828) (lf 1990885) (lf 1990885)) (lf 3440925)) (node (node (lf 8191210140077751713934) (lf 94568201175084) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027736550504384708614) (lf 747682759421771784) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 972852292208689160) (lf 15906726059) (lf 15906726059)) (lf 3211601)) (node (node (lf 7181033515) (lf 9371729702649489375262) (lf 7181033515) (lf 7181033515)) (node (lf 100949364644899552838074382) (lf 936833944174329870) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695729) (lf 738672805482364950) (lf 62129722695729) (lf 62129722695729)) (lf 94568201084972))) (node (node (node (lf 11208417415) (lf 107214061289518) (lf 11208417415) (lf 11208417415)) (node (lf 103916265447573) (lf 864786791201767470) (lf 103916265447573) (lf 103916265447573)) (node (lf 1826971) (lf 1130537658029604902) (lf 1826971) (lf 1826971)) (node (lf 1139548160517701820) (lf 936849882931986480) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 99516071190661) (lf 131948912164931) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953559213) (lf 8855446067257749012544) (lf 12953559213) (lf 12953559213)) (node (lf 7047258181) (lf 1130537660177088582) (lf 7047258181) (lf 7047258181)) (lf 3359023)) (node (node (lf 1466531) (lf 918833290231250996) (lf 1466531) (lf 1466531)) (node (lf 15638143173) (lf 1062934733338279944) (lf 15638143173) (lf 15638143173)) (node (lf 132507057823949) (lf 1044912086343614476) (lf 132507057823949) (lf 132507057823949)) (lf 3473755)) (node (node (lf 90673421238059478307651620) (lf 8855355976573503766558) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16175079633) (lf 936833944576983060) (lf 16175079633) (lf 16175079633)) (node (lf 132506990739664) (lf 8781478923887937257494) (lf 132506990739664) (lf 132506990739664)) (lf 13087473742)))) (node (node (node (node (lf 1335431) (lf 783713199668355102) (lf 1335431) (lf 1335431)) (node (lf 61026049777679) (lf 8855220876281263800364) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852302357) (lf 1062934734277804054) (lf 7852302357) (lf 7852302357)) (node (lf 139104664461493) (lf 1107975676205858852) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11610988677) (lf 1135006073083625524) (lf 11610988677) (lf 11610988677)) (node (lf 11437512784544167936022) (lf 9298239972726016966702) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 6375989279) (lf 134150821412912) (lf 6375989279) (lf 6375989279)) (node (lf 1729451534465237056) (lf 1108015258624950320) (lf 1729451534465237056) (lf 1729451534465237056))) (node (node (lf 10268893333) (lf 1135030264486920288) (lf 10268893333) (lf 10268893333)) (node (lf 17114325167) (lf 1080981565829988430) (lf 17114325167) (lf 17114325167)) (node (lf 7047274535) (lf 1130534363923857512) (lf 7047274535) (lf 7047274535)) (lf 3522875)) (node (node (lf 126455515504802) (lf 117657945423950) (lf 126455515504802) (lf 126455515504802)) (node (lf 59928820162629) (lf 1130504670935449612) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438094895) (lf 936826793187737614) (lf 69826438094895) (lf 69826438094895)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 1144001175226966046) (lf 4630814725) (lf 4630814725)) (node (lf 4362477615) (lf 918828887218683948) (lf 4362477615) (lf 4362477615)) (node (lf 119311441649815) (lf 1062939682415673380) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577798361) (lf 7969930278730879074340) (lf 16577798361) (lf 16577798361))) (node (node (lf 11745222791) (lf 1080969471201902627) (lf 11745222791) (lf 11745222791)) (node (lf 11585104751533025017898) (lf 1080962874132250676) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101272273) (lf 1130534360702631992) (lf 15101272273) (lf 15101272273)) (lf 3326217)) (node (node (lf 1269899) (lf 864778000074801182) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 9372026976508780085344) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 7674584199774221926408) (lf 1908841) (lf 1908841)) (lf 3260743)) (node (node (lf 7046832165) (lf 7084324430306089467934) (lf 7046832165) (lf 7046832165)) (node (lf 8707854109071898083468) (lf 1130537656284774412) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856946281) (lf 1098959680723877908) (lf 62129856946281) (lf 62129856946281)) (lf 3383707))) (node (node (node (lf 1543626759) (lf 1080958479508570156) (lf 1543626759) (lf 1543626759)) (node (lf 31339638579221) (lf 9371954890327439704108) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101272217) (lf 1130512369261789222) (lf 15101272217) (lf 15101272217)) (node (lf 1007723) (lf 1098969576328527910) (lf 1007723) (lf 1007723))) (node (node (lf 1543675923) (lf 1080976071694614604) (lf 1543675923) (lf 1543675923)) (node (lf 1548349) (lf 8855355995265201438784) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1130537660042870852) (lf 1990887) (lf 1990887)) (lf 3359007)) (node (node (lf 1843359) (lf 1135001674298916908) (lf 1843359) (lf 1843359)) (node (lf 14564253893) (lf 828747552714588168) (lf 14564253893) (lf 14564253893)) (node (lf 68727060930637) (lf 8560117987306438590472) (lf 68727060930637) (lf 68727060930637)) (lf 3424597)) (node (node (lf 15772000427) (lf 8855247890182446678046) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192783) (lf 1062934733740933134) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584161873) (lf 8560027923010472411158) (lf 7584161873) (lf 7584161873)) (lf 107214061895726))) (node (node (node (lf 1122313) (lf 1080959579020197934) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 9298023799943902789678) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056395) (lf 101163324604464) (lf 2056395) (lf 2056395)) (node (lf 115457101795695841518534718) (lf 1071957873766367280) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 98966248267908) (lf 139651063988302) (lf 98966248267908) (lf 98966248267908)) (node (lf 16980091053) (lf 9372026958916594040896) (lf 16980091053) (lf 16980091053)) (node (lf 7852564517) (lf 1062963871671484496) (lf 7852564517) (lf 7852564517)) (lf 3211569)) (node (node (lf 3557072901) (lf 1080962876816883764) (lf 3557072901) (lf 3557072901)) (node (lf 14564335753) (lf 1098963530357309448) (lf 14564335753) (lf 14564335753)) (node (lf 132507057627309) (lf 6051198666989325418510) (lf 132507057627309) (lf 132507057627309)) (lf 3408225)) (node (node (lf 90673421238059478307602444) (lf 1080950779504345118) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728595) (lf 1044916485665652756) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 7231871364596804927524) (lf 16443662547) (lf 16443662547)) (lf 123155503644707)))) (node (node (node (node (lf 1335443) (lf 864780749256523806) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169870) (lf 7896017206044386557996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1531287650483863572) (lf 747687708499165220) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 8523800679) (lf 8560118002699601379364) (lf 8523800679) (lf 8523800679))) (node (node (lf 918828891447050372) (lf 918839888039215168) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 532537) (lf 864790089736650804) (lf 532537) (lf 532537)) (node (lf 15101321375) (lf 882806692436803640) (lf 15101321375) (lf 15101321375)) (node (lf 3219847) (lf 9076861034940148318264) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462601) (lf 1135039055815114819) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543153) (lf 1135030259721961550) (lf 4362543153) (lf 4362543153)) (node (lf 6912794663) (lf 1071986464089030764) (lf 6912794663) (lf 6912794663)) (lf 3440961)) (node (node (lf 3288653861) (lf 139648178307150) (lf 3288653861) (lf 3288653861)) (node (lf 12249124497688531386436) (lf 1130512367516958732) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507192090799) (lf 9076861011850404134926) (lf 132507192090799) (lf 132507192090799)) (lf 3211639))) (node (node (node (lf 13221568645) (lf 810742495423397932) (lf 13221568645) (lf 13221568645)) (node (lf 7583703085) (lf 9298077842039919706156) (lf 7583703085) (lf 7583703085)) (node (lf 8191327264458147414166) (lf 1098968479434702884) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443580601) (lf 9076734923155465437220) (lf 16443580601) (lf 16443580601))) (node (node (lf 783713206178758790) (lf 1135012670153392192) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548443) (lf 8855401024664405458996) (lf 1548443) (lf 1548443)) (node (lf 942181) (lf 891820488761327684) (lf 942181) (lf 942181)) (lf 3293453)) (node (node (lf 156134677839884) (lf 1008893188150919198) (lf 156134677839884) (lf 156134677839884)) (node (lf 5167947781) (lf 698134917183275016) (lf 5167947781) (lf 5167947781)) (node (lf 1908967) (lf 747672308155727880) (lf 1908967) (lf 1908967)) (lf 3391821)) (node (node (lf 3825606665) (lf 8855211861385427648542) (lf 3825606665) (lf 3825606665)) (node (lf 44535523106831) (lf 1130494775464869902) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211049) (lf 7969885233938512265236) (lf 7584211049) (lf 7584211049)) (lf 3178881))) (node (node (node (lf 4765048839) (lf 1144008874291871788) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864341) (lf 7527082325669036064814) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827037) (lf 1130522264866586662) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 8560226090190170095654) (lf 2056427) (lf 2056427))) (node (node (lf 14161191059) (lf 1135019269370642508) (lf 14161191059) (lf 14161191059)) (node (lf 8389140541) (lf 1008911876090347584) (lf 8389140541) (lf 8389140541)) (node (lf 1925315) (lf 1044943975603830854) (lf 1925315) (lf 1925315)) (lf 3490079)) (node (node (lf 123158188507288) (lf 918829991696367662) (lf 123158188507288) (lf 123158188507288)) (node (lf 15638077639) (lf 891797947497889800) (lf 15638077639) (lf 15638077639)) (node (lf 110016382146554406048989228) (lf 6051207673089068548108) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3424599)) (node (node (lf 1417261) (lf 864777995108745246) (lf 1417261) (lf 1417261)) (node (lf 1513271053890756686) (lf 1130537656418992142) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507192107241) (lf 936831191234248726) (lf 132507192107241) (lf 132507192107241)) (lf 105563317338147))) (node (node (node (lf 1122437) (lf 1144009973803499566) (lf 1122437) (lf 1122437)) (node (lf 9002839869819446395028) (lf 8265060175009817395246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980386013) (lf 108862053597232) (lf 16980386013) (lf 16980386013)) (node (lf 1148555359906676926) (lf 972885277557686320) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 5838725143) (lf 1080981565829988419) (lf 5838725143) (lf 5838725143)) (node (lf 4362592287) (lf 1080976068271784012) (lf 4362592287) (lf 4362592287)) (node (lf 15638241477) (lf 1098992668690514000) (lf 15638241477) (lf 15638241477)) (lf 3391797)) (node (node (lf 88255274414894044026257412) (lf 105563317452864) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 972891882010476680) (lf 698136016963354636) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 9298240007368016167116) (lf 738668407435853838) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309923)) (node (node (lf 846771849111306380) (lf 8855446048566051340318) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309215443) (lf 1071941933398343700) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 8560036937906308562980) (lf 2007157) (lf 2007157)) (lf 131952335323248))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138548666662979) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 9372080983420424912926) (lf 1433647) (lf 1433647)) (node (lf 7852466259) (lf 85222217875478) (lf 7852466259) (lf 7852466259)) (node (lf 13724936101522781798452) (lf 891802890870849572) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1155085) (lf 98961281540148) (lf 1155085) (lf 1155085)) (node (lf 7986421799) (lf 8265105211006091182126) (lf 7986421799) (lf 7986421799)) (node (lf 6510338127) (lf 138003205521456) (lf 6510338127) (lf 6510338127)) (node (lf 8523751521) (lf 1044949469739221040) (lf 8523751521) (lf 8523751521))) (node (node (lf 118208171532423) (lf 1144031966183538774) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228243487) (lf 8855446073854818779212) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 1130533263338471512) (lf 16443547845) (lf 16443547845)) (lf 3424567)) (node (node (lf 1026915284114751620) (lf 1144019868669952064) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302231115) (lf 738675560435449868) (lf 5302231115) (lf 5302231115)) (node (lf 9298240007367613317292) (lf 8560027918612425900046) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3178861))) (node (node (node (lf 1409359877) (lf 1008895937332641822) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664260774) (lf 7527136367765052981292) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426781003847) (lf 882795697320525860) (lf 65426781003847) (lf 65426781003847)) (node (lf 17114783975) (lf 8560172045895129923620) (lf 17114783975) (lf 17114783975))) (node (node (lf 43433863667727) (lf 963875884313002048) (lf 43433863667727) (lf 43433863667727)) (node (lf 105565532881048) (lf 9371810779537410097204) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510338137) (lf 1130517868027969592) (lf 6510338137) (lf 6510338137)) (node (lf 3482023) (lf 9003056057440805912656) (lf 3482023) (lf 3482023))) (node (node (lf 119309428007061) (lf 1144046259834699888) (lf 119309428007061) (lf 119309428007061)) (node (lf 1597507) (lf 8855446079352376918102) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 1130537662861443182) (lf 16577847527) (lf 16577847527)) (lf 3195205)) (node (node (lf 3288653833) (lf 1080987066072694880) (lf 3288653833) (lf 3288653833)) (node (lf 114912724033677) (lf 1044920335097200652) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452463) (lf 7305649324896429572116) (lf 140203773452463) (lf 140203773452463)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 918841537910636588) (lf 13221798021) (lf 13221798021)) (node (lf 434227) (lf 1144008871808450604) (lf 434227) (lf 434227)) (node (lf 1777753) (lf 137999849750566) (lf 1777753) (lf 1777753)) (node (lf 135256306548920) (lf 9076861023945032040484) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1712271) (lf 1144021520621748288) (lf 1712271) (lf 1712271)) (node (lf 2056383) (lf 9371954894725486215220) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 1130522266879852612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162391)) (node (node (lf 1288081174635470862) (lf 810742501127651372) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12027736550504854511682) (lf 698140414741495816) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925227) (lf 9002758780282980319240) (lf 1925227) (lf 1925227)) (lf 3408207)) (node (node (lf 3154485291) (lf 8264925058224903012382) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465414) (lf 1130511268139532302) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856716849) (lf 8707836061681529323540) (lf 62129856716849) (lf 62129856716849)) (lf 86871619690526))) (node (node (node (lf 10134610055) (lf 864786790463569966) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025196665124454420) (lf 9297969756748374245422) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1827027) (lf 1071947981182058534) (lf 1827027) (lf 1827027)) (node (lf 1139548161054703836) (lf 9076861025044543668262) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3556941829) (lf 117660831105102) (lf 3556941829) (lf 3556941829)) (node (lf 8389107757) (lf 8855401031261475225664) (lf 8389107757) (lf 8389107757)) (node (lf 1876069) (lf 1071965573368102982) (lf 1876069) (lf 1876069)) (lf 3457325)) (node (node (lf 1351843) (lf 1135002773810544686) (lf 1351843) (lf 1351843)) (node (lf 14564335813) (lf 1130522262853320712) (lf 14564335813) (lf 14564335813)) (node (lf 139104127639725) (lf 747674507178983436) (lf 139104127639725) (lf 139104127639725)) (lf 3359067)) (node (node (lf 59926672416781) (lf 9371810767442782191646) (lf 59926672416781) (lf 59926672416781)) (node (lf 132506252353741) (lf 891797948303196180) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587536) (lf 1107967979624464406) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 112163273506892)))) (node (node (node (node (lf 1335429) (lf 139651064201342) (lf 1335429) (lf 1335429)) (node (lf 61026184060967) (lf 783720898397323308) (lf 61026184060967) (lf 61026184060967)) (node (lf 7852466245) (lf 1130517865746268182) (lf 7852466245) (lf 7852466245)) (node (lf 16980549861) (lf 1062939679261065252) (lf 16980549861) (lf 16980549861))) (node (node (lf 9887797121270128132100) (lf 1008913530995081268) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11437260579666500304918) (lf 8855446057362144362542) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 8523604055) (lf 138004547862576) (lf 8523604055) (lf 8523604055)) (node (lf 8389533761) (lf 1098997064119550000) (lf 8389533761) (lf 8389533761))) (node (node (lf 963853893275631750) (lf 1135030259721961507) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953575583) (lf 9372026965513663807564) (lf 12953575583) (lf 12953575583)) (node (lf 7449944167) (lf 1062977065811017832) (lf 7449944167) (lf 7449944167)) (lf 3440955)) (node (node (lf 385063) (lf 1080976070956417100) (lf 385063) (lf 385063)) (node (lf 1053954476615417994) (lf 85221546786828) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129856700463) (lf 7674593210272011567118) (lf 62129856700463) (lf 62129856700463)) (lf 3342701))) (node (node (node (lf 2483134469) (lf 1080971123556745246) (lf 2483134469) (lf 2483134469)) (node (lf 3288719405) (lf 8855301941074556616748) (lf 3288719405) (lf 3288719405)) (node (lf 103367511432038939215151126) (lf 972867689868099620) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896681) (lf 8560181053094384680996) (lf 16577896681) (lf 16577896681))) (node (node (lf 9961593105864873598982) (lf 1008911880586788928) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1007679) (lf 9298077846437966217268) (lf 1007679) (lf 1007679)) (node (lf 15101321425) (lf 1062950677531951160) (lf 15101321425) (lf 15101321425)) (node (lf 3211529) (lf 9076870070726705397868) (lf 3211529) (lf 3211529))) (node (node (lf 7969822186296669536392) (lf 774706007527227422) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 680003) (lf 9372026971011221946454) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 6125057697579801018376) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 7046750217) (lf 1144046256949018736) (lf 7046750217) (lf 7046750217)) (node (lf 8707800064226900869260) (lf 1071941932861472780) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144046262788341934) (lf 828743699055116308) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3441021))) (node (node (node (lf 1543577607) (lf 963877534184423468) (lf 1543577607) (lf 1543577607)) (node (lf 1089970077883973778) (lf 9371909854331165917228) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777879) (lf 1130511269750145062) (lf 1777879) (lf 1777879)) (node (lf 1024123) (lf 972868784883105830) (lf 1024123) (lf 1024123))) (node (node (lf 1712265) (lf 963882476215304259) (lf 1712265) (lf 1712265)) (node (lf 2056363) (lf 918839882334961728) (lf 2056363) (lf 2056363)) (node (lf 1876163) (lf 1130533261996294212) (lf 1876163) (lf 1876163)) (lf 3473693)) (node (node (lf 1302681) (lf 963864888458526764) (lf 1302681) (lf 1302681)) (node (lf 98531217821735768159698950) (lf 1130494775062216712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 1044909887320358920) (lf 16040943819) (lf 16040943819)) (lf 3244369)) (node (node (lf 90068884478223274941366282) (lf 7084360459103108497438) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 1130517865209397262) (lf 1712209) (lf 1712209)) (node (lf 7584194641) (lf 7305649325995941199894) (lf 7584194641) (lf 7584194641)) (lf 107213927677996))) (node (node (node (lf 13355901063) (lf 1008901980485435427) (lf 13355901063) (lf 13355901063)) (node (lf 101716973625493) (lf 7896071250339426730030) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728715) (lf 1107976778201088038) (lf 1728715) (lf 1728715)) (node (lf 9335178535360133824700) (lf 972878680487821360) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 810731505810817156) (lf 131954482479182) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16980123837) (lf 9298167925027583557696) (lf 16980123837) (lf 16980123837)) (node (lf 7047258149) (lf 1130522267685158992) (lf 7047258149) (lf 7047258149)) (lf 3408175)) (node (node (lf 1351717) (lf 98966247686196) (lf 1351717) (lf 1351717)) (node (lf 14564237449) (lf 1130533257969762312) (lf 14564237449) (lf 14564237449)) (node (lf 132507057823917) (lf 1062926485121531916) (lf 132507057823917) (lf 132507057823917)) (lf 3539291)) (node (node (lf 90673421184014633310388236) (lf 9371864810638310735902) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1843409) (lf 1130517865612050452) (lf 1843409) (lf 1843409)) (node (lf 1990771) (lf 9076861016248450646038) (lf 1990771) (lf 1990771)) (lf 117658684162134)))) (node (node (node (node (lf 1597575) (lf 783713201077731358) (lf 1597575) (lf 1597575)) (node (lf 91276186993368266130636814) (lf 9371729710346070769708) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1531287650886631492) (lf 1071941933532561430) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 1135041812513980596) (lf 7231952429390097743908) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13758472325) (lf 1135006070465912884) (lf 13758472325) (lf 13758472325)) (node (lf 1515577) (lf 9372026949020989390894) (lf 1515577) (lf 1515577)) (node (lf 8523603999) (lf 138005084799024) (lf 8523603999) (lf 8523603999)) (node (lf 3162371) (lf 8560226100085774745656) (lf 3162371) (lf 3162371))) (node (node (lf 10268893321) (lf 1144037461594194016) (lf 10268893321) (lf 10268893321)) (node (lf 17114325151) (lf 1135024762163740750) (lf 17114325151) (lf 17114325151)) (node (lf 7986864231) (lf 1130537662458789992) (lf 7986864231) (lf 7986864231)) (lf 3350935)) (node (node (lf 1035923583015338118) (lf 123155503644750) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 882790748511567884) (lf 44535388872717) (lf 44535388872717)) (node (lf 110621361578709332567834670) (lf 972855590743572494) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3309935))) (node (node (node (lf 9463472261) (lf 783720896249823267) (lf 9463472261) (lf 9463472261)) (node (lf 7583703087) (lf 7896125292435443646508) (lf 7583703087) (lf 7583703087)) (node (lf 135804250415255) (lf 1130533259848810532) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577798329) (lf 8560226089090658467876) (lf 16577798329) (lf 16577798329))) (node (node (lf 11745353871) (lf 1080969474624847936) (lf 11745353871) (lf 11745353871)) (node (lf 1564861) (lf 1135006070466002996) (lf 1564861) (lf 1564861)) (node (lf 1013431976714764496) (lf 1130537659237564472) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178765)) (node (node (lf 4093812749) (lf 918821195603345438) (lf 4093812749) (lf 4093812749)) (node (lf 1728707) (lf 9372081019704308629600) (lf 1728707) (lf 1728707)) (node (lf 1621357445551800420) (lf 7969732104954111623176) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3293511)) (node (node (lf 3825508361) (lf 7527046288075924013086) (lf 3825508361) (lf 3825508361)) (node (lf 44535523139655) (lf 698140415144149006) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211053) (lf 8560117993903508357140) (lf 7584211053) (lf 7584211053)) (lf 3441023))) (node (node (node (lf 2617368583) (lf 1080958476085649452) (lf 2617368583) (lf 2617368583)) (node (lf 64324987412517) (lf 9372026947921477763116) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777817) (lf 936839992360697894) (lf 1777817) (lf 1777817)) (node (lf 2072827) (lf 1107976775717486630) (lf 2072827) (lf 2072827))) (node (node (lf 5570207763) (lf 1080976068271767619) (lf 5570207763) (lf 5570207763)) (node (lf 4362575925) (lf 9298077853035035983936) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 1130538759554515012) (lf 1892547) (lf 1892547)) (lf 3408159)) (node (node (lf 1581209) (lf 1144008873553674284) (lf 1581209) (lf 1581209)) (node (lf 15637995717) (lf 1130504670667014152) (lf 15637995717) (lf 15637995717)) (node (lf 68727060930605) (lf 8560262102494514708488) (lf 68727060930605) (lf 68727060930605)) (lf 3539285)) (node (node (lf 11745452171) (lf 9297969747952281223198) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192781) (lf 1130533258372415502) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584161841) (lf 747680004737122326) (lf 7584161841) (lf 7584161841)) (lf 98966986489908))) (node (node (node (lf 145136138895364) (lf 1080959575597277230) (lf 145136138895364) (lf 145136138895364)) (node (lf 6936804533563976614036) (lf 9371810776238875213870) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1663131) (lf 138001057775664) (lf 1663131) (lf 1663131)) (node (lf 1148555360443678942) (lf 1098979471933243440) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1237015) (lf 1008923975214694486) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 9372081002112122585152) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 1130533262801600592) (lf 6778560549) (lf 6778560549)) (lf 3244337)) (node (node (lf 6778429477) (lf 1135006072345428020) (lf 6778429477) (lf 6778429477)) (node (lf 15638077577) (lf 1130537656016338952) (lf 15638077577) (lf 15638077577)) (node (lf 139104127590605) (lf 6051207674188580175886) (lf 139104127590605) (lf 139104127590605)) (lf 3514795)) (node (node (lf 130303739125925) (lf 8855401012569777553438) (lf 130303739125925) (lf 130303739125925)) (node (lf 712787) (lf 1130531059751780372) (lf 712787) (lf 712787)) (node (lf 16577880243) (lf 7305658340891777351716) (lf 16577880243) (lf 16577880243)) (lf 123156242301024)))) (node (node (node (node (lf 1597587) (lf 864777994370547742) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122137102) (lf 8264952087519248678956) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 1130494776941264932) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 8707691955289546227748) (lf 8523800663) (lf 8523800663))) (node (node (lf 1171471) (lf 918841539252813888) (lf 1171471) (lf 1171471)) (node (lf 4362543157) (lf 7896071253637961613364) (lf 4362543157) (lf 4362543157)) (node (lf 17114587351) (lf 1130511270958104632) (lf 17114587351) (lf 17114587351)) (node (lf 3227907) (lf 8707800059272789360708) (lf 3227907) (lf 3227907))) (node (node (lf 119307280507017) (lf 1135039060579942512) (lf 119307280507017) (lf 119307280507017)) (node (lf 11806208975238779568176) (lf 1144037459110920270) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040927463) (lf 1130534364192292972) (lf 16040927463) (lf 16040927463)) (lf 3506497)) (node (node (lf 3825524773) (lf 1008923974476496982) (lf 3825524773) (lf 3825524773)) (node (lf 12248998395249496195084) (lf 936833944040112140) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203907735783) (lf 6789077440436839301140) (lf 140203907735783) (lf 140203907735783)) (lf 3252619))) (node (node (node (lf 11074117765) (lf 864785690750451747) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446957) (lf 9371864818334892130348) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061571222) (lf 1107975678689460260) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443449529) (lf 8560262117887677497380) (lf 16443449529) (lf 16443449529))) (node (node (lf 9597722761) (lf 1135012667535679552) (lf 9597722761) (lf 9597722761)) (node (lf 2056381) (lf 9298122882434240004148) (lf 2056381) (lf 2056381)) (node (lf 827459) (lf 891820486613844036) (lf 827459) (lf 827459)) (lf 3162383)) (node (node (lf 1302559) (lf 1080950782188978206) (lf 1302559) (lf 1302559)) (node (lf 11953940561512599404548) (lf 1130480481410842632) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175145189) (lf 6789149491433807593480) (lf 16175145189) (lf 16175145189)) (lf 3440973)) (node (node (lf 7046897713) (lf 9371720695450234617886) (lf 7046897713) (lf 7046897713)) (node (lf 61028331806735) (lf 85221681004558) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856913489) (lf 7969930269934786052116) (lf 62129856913489) (lf 62129856913489)) (lf 3211649))) (node (node (node (lf 9597689991) (lf 1144008871808360492) (lf 9597689991) (lf 9597689991)) (node (lf 64324987297813) (lf 810743595673223214) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810643) (lf 1044926383417786406) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 8781587019075087368230) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 1144026466477916236) (lf 12013723795) (lf 12013723795)) (node (lf 4094074925) (lf 1080969471202017344) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 1044943973456347206) (lf 1925283) (lf 1925283)) (lf 3522847)) (node (node (lf 303139) (lf 95667712802862) (lf 303139) (lf 303139)) (node (lf 14027382921) (lf 1130512367248523272) (lf 14027382921) (lf 14027382921)) (node (lf 139104396091627) (lf 6125057699778824273932) (lf 139104396091627) (lf 139104396091627)) (lf 3539287)) (node (node (lf 26941055131685) (lf 7896071241543333707806) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513271053890756684) (lf 747682760227078164) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507192107217) (lf 972859988790083606) (lf 132507192107217) (lf 132507192107217)) (lf 105564056256576))) (node (node (node (lf 1253513) (lf 864790095440904244) (lf 1253513) (lf 1253513)) (node (lf 9002857884217955877012) (lf 8855355985369596788782) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16980353229) (lf 138001997414448) (lf 16980353229) (lf 16980353229)) (node (lf 9408965512754617893054) (lf 1044942872669356080) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10256777031044682629126) (lf 1080981571400237142) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8523358271) (lf 8265105227498765598796) (lf 8523358271) (lf 8523358271)) (node (lf 15638241445) (lf 1130537660848177232) (lf 15638241445) (lf 15638241445)) (lf 3424565)) (node (node (lf 99517413499013) (lf 963875883574804544) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044949476048404616) (lf 1130481581190922252) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9298240007368016167084) (lf 7231862345302922264590) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178857)) (node (node (lf 1062952877763674276) (lf 9298167906335885885470) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430134419) (lf 1130534358286712852) (lf 14430134419) (lf 14430134419)) (node (lf 8389566579) (lf 8781397866791225835556) (lf 8389566579) (lf 8389566579)) (lf 131951596798019))))) (node (node (node (node (node (lf 1106053) (lf 138551552573564) (lf 1106053) (lf 1106053)) (node (lf 26941189349415) (lf 6641611587432091074604) (lf 26941189349415) (lf 26941189349415)) (node (lf 5973368853) (lf 828747553654112278) (lf 5973368853) (lf 5973368853)) (node (lf 16980549875) (lf 936838887815643172) (lf 16980549875) (lf 16980549875))) (node (node (lf 5167489035) (lf 963869282075697204) (lf 5167489035) (lf 5167489035)) (node (lf 7986421783) (lf 8855401021365870575662) (lf 7986421783) (lf 7986421783)) (node (lf 8523620447) (lf 127553751547952) (lf 8523620447) (lf 8523620447)) (node (lf 8523751489) (lf 1071971067906097200) (lf 8523751489) (lf 8523751489))) (node (node (lf 711652314142883974) (lf 1080987066810892384) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8523341871) (lf 9298167931624653324364) (lf 8523341871) (lf 8523341871)) (node (lf 16443547813) (lf 1130534362850115672) (lf 16443547813) (lf 16443547813)) (lf 3506487)) (node (node (lf 1026919682161262724) (lf 112160387219532) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15772262603) (lf 1130493675819008012) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 8781388847497343172622) (lf 1957999) (lf 1957999)) (lf 3195245))) (node (node (node (lf 2483101701) (lf 1008893184392585246) (lf 2483101701) (lf 2483101701)) (node (lf 1071952929991475342) (lf 864785691690139692) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426780905495) (lf 891802896575283236) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783959) (lf 8781532974780047196196) (lf 17114783959) (lf 17114783959))) (node (node (lf 9961448981879698046982) (lf 963875879145463872) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 499763) (lf 7896125296833490157620) (lf 499763) (lf 499763)) (node (lf 6510288977) (lf 1130522266074546232) (lf 6510288977) (lf 6510288977)) (node (lf 3514795) (lf 9076861048134287851600) (lf 3514795) (lf 3514795))) (node (node (lf 12416393353) (lf 1144052854756982908) (lf 12416393353) (lf 12416393353)) (node (lf 565315) (lf 9298167937122211463254) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 1130538762373087342) (lf 16040911047) (lf 16040911047)) (lf 3227973)) (node (node (lf 7046832167) (lf 1135030261601239136) (lf 7046832167) (lf 7046832167)) (node (lf 130305886822541) (lf 1130531059214909452) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144046262788374758) (lf 7674584206371291693076) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3375485))) (node (node (node (lf 7231862348606289805445) (lf 94568939372588) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148170899) (lf 8265105209906579554348) (lf 12148170899) (lf 12148170899)) (node (lf 6510288983) (lf 828753601303609382) (lf 6510288983) (lf 6510288983)) (node (lf 1108019664322756792) (lf 828753594659766310) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1155209) (lf 112161125417036) (lf 1155209) (lf 1155209)) (node (lf 1466539) (lf 9298239976024551850036) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 1044942876092203076) (lf 1892581) (lf 1892581)) (lf 3375389)) (node (node (lf 10551960982613777367054) (lf 864785696656195628) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12027664488512300269574) (lf 738675560167014408) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449976939) (lf 828737101985349640) (lf 7449976939) (lf 7449976939)) (lf 3457359)) (node (node (lf 3020251147) (lf 8855220868584682405918) (lf 3020251147) (lf 3020251147)) (node (lf 100948774286038799349235726) (lf 891797947900542990) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194665) (lf 9076861015148939018260) (lf 7584194665) (lf 7584194665)) (lf 107212988153886))) (node (node (node (lf 11208351879) (lf 918829992434565166) (lf 11208351879) (lf 11208351879)) (node (lf 101716973740197) (lf 9371756733043346669614) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827019) (lf 1130534359494672422) (lf 1827019) (lf 1827019)) (node (lf 1139548161054703804) (lf 882806686598234160) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 434197) (lf 123151745400899) (lf 434197) (lf 434197)) (node (lf 1024061) (lf 9298122889031309770816) (lf 1024061) (lf 1024061)) (node (lf 7315726437) (lf 1130534361642156102) (lf 7315726437) (lf 7315726437)) (lf 3506477)) (node (node (lf 1368227) (lf 1144009973065302062) (lf 1368227) (lf 1368227)) (node (lf 15638077637) (lf 1044920334828765192) (lf 15638077637) (lf 15638077637)) (node (lf 130307900154029) (lf 828739301008605196) (lf 130307900154029) (lf 130307900154029)) (lf 3391835)) (node (node (lf 59926403915789) (lf 7896125284738862252062) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206733) (lf 891794098334777364) (lf 15101206733) (lf 15101206733)) (node (lf 132507124990160) (lf 7674674279463350894614) (lf 132507124990160) (lf 132507124990160)) (lf 10939990094)))) (node (node (node (node (lf 1597573) (lf 774708756708950046) (lf 1597573) (lf 1597573)) (node (lf 61026184060943) (lf 7895990184446622285868) (lf 61026184060943) (lf 61026184060943)) (node (lf 5973254165) (lf 1130522263792844822) (lf 5973254165) (lf 5973254165)) (node (lf 16980549813) (lf 1071946878650023972) (lf 16980549813) (lf 16980549813))) (node (node (lf 11610988683) (lf 1080962877555081268) (lf 11610988683) (lf 11610988683)) (node (lf 11437512784544570687526) (lf 9298167915131978907694) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 6376054815) (lf 130852286480432) (lf 6376054815) (lf 6376054815)) (node (lf 8389402689) (lf 1062977062656868400) (lf 8389402689) (lf 8389402689))) (node (node (lf 963857191877664902) (lf 1135030262339436640) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 17114341567) (lf 9372081008709192351820) (lf 17114341567) (lf 17114341567)) (node (lf 7986815079) (lf 1130533264412213352) (lf 7986815079) (lf 7986815079)) (lf 3473723)) (node (node (lf 127005338427527) (lf 1135019266484961356) (lf 127005338427527) (lf 127005338427527)) (node (lf 1679437) (lf 137998104920076) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 7969741115451901263886) (lf 69826438324303) (lf 69826438324303)) (lf 3162479))) (node (node (node (lf 4630618117) (lf 1134993975838007326) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622125) (lf 9298023798844391161900) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038389123694614) (lf 1044925283906158628) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577896665) (lf 8781541981979301953572) (lf 16577896665) (lf 16577896665))) (node (node (lf 10671480971) (lf 1008911876090257472) (lf 10671480971) (lf 10671480971)) (node (lf 417835) (lf 963869282075787316) (lf 417835) (lf 417835)) (node (lf 15101305049) (lf 1130533261190987832) (lf 15101305049) (lf 15101305049)) (node (lf 3227913) (lf 9076897092324469669996) (lf 3227913) (lf 3227913))) (node (node (lf 1302683) (lf 783713206781984798) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 9372081014206750490710) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 738665108900970504) (lf 15503777959) (lf 15503777959)) (lf 3211591)) (node (node (lf 3825606693) (lf 1144052854018785404) (lf 3825606693) (lf 3825606693)) (node (lf 8707854109071898132620) (lf 1130534357749841932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 936830091722620948) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3539325))) (node (node (node (lf 2617319431) (lf 1008900885470511148) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 8855446056262632734764) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 891803996086911014) (lf 14564384921) (lf 14564384921)) (node (lf 1040507) (lf 1044926379994775590) (lf 1040507) (lf 1040507))) (node (node (lf 114358739894408) (lf 1008918473160097859) (lf 114358739894408) (lf 114358739894408)) (node (lf 2056347) (lf 7896125303430559924288) (lf 2056347) (lf 2056347)) (node (lf 1876131) (lf 1071964473856475204) (lf 1876131) (lf 1876131)) (lf 3490077)) (node (node (lf 12953313433) (lf 1008900884732313644) (lf 12953313433) (lf 12953313433)) (node (lf 15503909063) (lf 85221278351368) (lf 15503909063) (lf 15503909063)) (node (lf 9224444023324234301610) (lf 1098953083654111240) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375445)) (node (node (lf 11745468587) (lf 7896017198347805163550) (lf 11745468587) (lf 11745468587)) (node (lf 53331750412365) (lf 1044920335231418382) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194609) (lf 7674584207470803320854) (lf 7584194609) (lf 7584194609)) (lf 95668451606574))) (node (node (node (lf 13356032135) (lf 1008901984982138926) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025317) (lf 8265006131814288850990) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056403) (lf 1130538757541249062) (lf 2056403) (lf 2056403)) (node (lf 2089087) (lf 1044936275599491120) (lf 2089087) (lf 2089087))) (node (node (lf 83572884127876) (lf 138546787237955) (lf 83572884127876) (lf 83572884127876)) (node (lf 12685058221) (lf 9371954901322555981888) (lf 12685058221) (lf 12685058221)) (node (lf 7852630117) (lf 1044949473161969744) (lf 7852630117) (lf 7852630117)) (lf 3457327)) (node (node (lf 3557138469) (lf 963869286505037876) (lf 3557138469) (lf 3557138469)) (node (lf 15637979273) (lf 1071941932593037320) (lf 15637979273) (lf 15637979273)) (node (lf 139104396091597) (lf 1071933684510490636) (lf 139104396091597) (lf 139104396091597)) (lf 3318163)) (node (node (lf 90673421238059478307651596) (lf 963857187447881758) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1974481) (lf 1130522263658627092) (lf 1974481) (lf 1974481)) (node (lf 7986913395) (lf 747687701318516772) (lf 7986913395) (lf 7986913395)) (lf 117657945423939)))) (node (node (node (node (lf 1335435) (lf 810734798842003486) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122169894) (lf 7084360466799689891884) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1531272257321074708) (lf 1130534358420930582) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 2023543) (lf 7674674287159932289060) (lf 2023543) (lf 2023543))) (node (node (lf 13758734477) (lf 1144013272338382900) (lf 13758734477) (lf 13758734477)) (node (lf 4362543157) (lf 9372080992216517935150) (lf 4362543157) (lf 4362543157)) (node (lf 15101321431) (lf 135250333057072) (lf 15101321431) (lf 15101321431)) (node (lf 3187075) (lf 8560262128882793775160) (lf 3187075) (lf 3187075))) (node (node (lf 12416393367) (lf 1144037459110920259) (lf 12416393367) (lf 12416393367)) (node (lf 1144019871287591070) (lf 1144031961552699470) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7449927751) (lf 1108013062084804712) (lf 7449927751) (lf 7449927751)) (lf 3375425)) (node (node (lf 126455045701766) (lf 131951596798030) (lf 126455045701766) (lf 126455045701766)) (node (lf 59928820162573) (lf 1130511268005314572) (lf 59928820162573) (lf 59928820162573)) (node (lf 110620845065368920025317422) (lf 8781587005880947834894) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 783720904101576748) (lf 10000343173) (lf 10000343173)) (node (lf 62126769446959) (lf 8265060173910305767468) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804116066455) (lf 1071946881670430756) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577667257) (lf 8781587017975575740452) (lf 16577667257) (lf 16577667257))) (node (node (lf 96217938911371) (lf 1080969471201927232) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548467) (lf 1144013269854961716) (lf 1548467) (lf 1548467)) (node (lf 843877) (lf 1107986673805738040) (lf 843877) (lf 843877)) (lf 3195149)) (node (node (lf 19059408916) (lf 86871619780638) (lf 19059408916) (lf 19059408916)) (node (lf 1613893) (lf 9372081028500401651824) (lf 1613893) (lf 1613893)) (node (lf 16175145191) (lf 8560027915313891016712) (lf 16175145191) (lf 16175145191)) (lf 3342663)) (node (node (lf 7046897701) (lf 7895981169550786134046) (lf 7046897701) (lf 7046897701)) (node (lf 44535523139599) (lf 738675560569667598) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129856946257) (lf 9076626827968315326484) (lf 62129856946257) (lf 62129856946257)) (lf 3506559))) (node (node (node (lf 4764852231) (lf 1080971124496269356) (lf 4764852231) (lf 4764852231)) (node (lf 31339638464533) (lf 9372080991117006307372) (lf 31339638464533) (lf 31339638464533)) (node (lf 680011) (lf 1130517866820010022) (lf 680011) (lf 680011)) (node (lf 2089211) (lf 8560118003799113007142) (lf 2089211) (lf 2089211))) (node (node (lf 10109185075051545919507) (lf 1080976073842098252) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 4362575917) (lf 9371864829330008408128) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 936857584546742342) (lf 1892515) (lf 1892515)) (lf 3440927)) (node (node (lf 1843353) (lf 810743600639279150) (lf 1843353) (lf 1843353)) (node (lf 13356277897) (lf 882790748243132424) (lf 13356277897) (lf 13356277897)) (node (lf 62129722466349) (lf 9076861008551869251592) (lf 62129722466349) (lf 62129722466349)) (lf 3359063)) (node (node (lf 15772016811) (lf 9371756724247253647390) (lf 15772016811) (lf 15772016811)) (node (lf 1513262256791076940) (lf 1071941932995690510) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 62129454063665) (lf 7969741119849947774998) (lf 62129454063665) (lf 62129454063665)) (lf 98966247596084))) (node (node (node (lf 1122439) (lf 1135002774548742190) (lf 1122439) (lf 1122439)) (node (lf 9002857885867424759972) (lf 918829986730311726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956932425629850) (lf 107762541953072) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1148555360443678910) (lf 1107986671322202160) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2080563219) (lf 1008923970718318659) (lf 2080563219) (lf 2080563219)) (node (lf 532543) (lf 963882476215320652) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 1071971070926241872) (lf 15906709733) (lf 15906709733)) (lf 3326257)) (node (node (lf 29140078338053) (lf 1144013271600185396) (lf 29140078338053) (lf 29140078338053)) (node (lf 15638143113) (lf 1107970729612066824) (lf 15638143113) (lf 15638143113)) (node (lf 139104127590573) (lf 675618012652552206) (lf 139104127590573) (lf 139104127590573)) (lf 3162467)) (node (node (lf 130304812884133) (lf 9298122870339612098590) (lf 130304812884133) (lf 130304812884133)) (node (lf 942163) (lf 1062934734143586324) (lf 942163) (lf 942163)) (node (lf 16309182643) (lf 7674593222366639472676) (lf 16309182643) (lf 16309182643)) (lf 123155503644739)))) (node (node (node (node (lf 7158066364012550996100) (lf 878307491057238046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971431) (lf 8855247897879028072492) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254343) (lf 90170355744804) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798732086116386390102) (lf 7305793448880598712356) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 43432789794827) (lf 105564055650368) (lf 43432789794827) (lf 43432789794827)) (node (lf 12953526453) (lf 8265006135112823734324) (lf 12953526453) (lf 12953526453)) (node (lf 14967038111) (lf 891813891691561016) (lf 14967038111) (lf 14967038111)) (node (lf 3293443) (lf 9076861041537218084932) (lf 3293443) (lf 3293443))) (node (node (lf 12416393365) (lf 1144046255204073507) (lf 12416393365) (lf 12416393365)) (node (lf 12953575609) (lf 1135039055815114830) (lf 12953575609) (lf 12953575609)) (node (lf 16577798375) (lf 1099008061853302892) (lf 16577798375) (lf 16577798375)) (lf 3522881)) (node (node (lf 2617548809) (lf 1080981568514555990) (lf 2617548809) (lf 2617548809)) (node (lf 12249124497688531386380) (lf 1130517865075179532) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507192058031) (lf 6125057704176870785044) (lf 132507192058031) (lf 132507192058031)) (lf 3309943))) (node (node (node (lf 13221601413) (lf 864785697394393132) (lf 13221601413) (lf 13221601413)) (node (lf 7583834161) (lf 963864884029276204) (lf 7583834161) (lf 7583834161)) (node (lf 9076770979996205891734) (lf 1130538757407031332) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 15638143161) (lf 8707908128071660404772) (lf 15638143161) (lf 15638143161))) (node (node (lf 1171597) (lf 1135014321366990912) (lf 1171597) (lf 1171597)) (node (lf 1564851) (lf 9371909858729212428340) (lf 1564851) (lf 1564851)) (node (lf 843811) (lf 1130512371275055172) (lf 843811) (lf 843811)) (lf 3211535)) (node (node (lf 34636696838159) (lf 1134993977717522462) (lf 34636696838159) (lf 34636696838159)) (node (lf 13758931077) (lf 698136016694919176) (lf 13758931077) (lf 13758931077)) (node (lf 16175145189) (lf 7674593206973476683784) (lf 16175145189) (lf 16175145189)) (lf 3457357)) (node (node (lf 7046832137) (lf 6641611579735509680158) (lf 7046832137) (lf 7046832137)) (node (lf 43435743043599) (lf 137998239137806) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856913457) (lf 8560226080294565445652) (lf 62129856913457) (lf 62129856913457)) (lf 13086867491))) (node (node (node (lf 10134560903) (lf 1144021519279570988) (lf 10134560903) (lf 10134560903)) (node (lf 93089501971846011145191444) (lf 7896017207143898185774) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810635) (lf 1130531060959739942) (lf 1810635) (lf 1810635)) (node (lf 8389566573) (lf 9002947947960004640806) (lf 8389566573) (lf 8389566573))) (node (node (lf 14161207443) (lf 1144026463994478659) (lf 14161207443) (lf 14161207443)) (node (lf 499765) (lf 1135012667535769664) (lf 499765) (lf 499765)) (node (lf 1990851) (lf 1130531063107223622) (lf 1990851) (lf 1990851)) (lf 3178789)) (node (node (lf 319523) (lf 963865987970154542) (lf 319523) (lf 319523)) (node (lf 15638143175) (lf 936833943771676680) (lf 15638143175) (lf 15638143175)) (node (lf 132507057873101) (lf 738667307924226060) (lf 132507057873101) (lf 132507057873101)) (lf 3178841)) (node (node (lf 59926403964965) (lf 8265006123018195828766) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101206733) (lf 1130494775867523092) (lf 15101206733) (lf 15101206733)) (node (lf 132507192074449) (lf 1044917583901753366) (lf 132507192074449) (lf 132507192074449)) (lf 105563317362752))) (node (node (node (lf 1006739467) (lf 864790088998453300) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424645268) (lf 963865983540903982) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 138553499295948) (lf 114359611818032) (lf 138553499295948) (lf 138553499295948)) (node (lf 8523849841) (lf 1071964470836232240) (lf 8523849841) (lf 8523849841))) (node (node (lf 118207768879251) (lf 1135024762163740739) (lf 118207768879251) (lf 118207768879251)) (node (lf 516143) (lf 8855401037858544992332) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 1130538760359821392) (lf 16443613413) (lf 16443613413)) (lf 3506485)) (node (node (lf 125906229502117) (lf 1008911879848591424) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044953874094915720) (lf 698139315498287116) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 8855504637150434525356) (lf 7305649321597894688782) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3211625)) (node (node (lf 1062944631225090188) (lf 9371954882630858309662) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309182611) (lf 1130538756333289492) (lf 16309182611) (lf 16309182611)) (node (lf 7852679221) (lf 9002758795676143108132) (lf 7852679221) (lf 7852679221)) (lf 131954482806896))))))
set_option maxRecDepth 524288 in
private def p27943 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6220c3c165030d060e0b28182830b05940c2419182ce06421a0c32f0681153e32d854e8cd3195433446678caa199a332c6550cc909360b5824c830305940c0414b825e052a336c6550cd938a603587689c2f01ac797467b8cae19ea6c0c06f1dc112ee02b805b1af103f607e8e290976015c6c04e0782ce042c05a819081fb1e6c07e4df78b62169a6c0cf3d1b01080e25c8596815f02bc00f41ff83fe0ae41014dcf8b6614d2699c5490af51dd679583488d9f1b3c15987750e211e7e030819782ce065a30fc0610ed1065e2948196897712ec07ecdf71c0e069c07e44bb81fa38a42888d3300c21da471d8dcf1c66107c79687350ede1e0c3cf8d3300c21da471d816701fa065c2948e370b7619c429a84bb0c3d373e70b8e291a6601843b48e3b02ce03f428883291e9a373c6b787350ede1e0c0cb85291c7238da7a6cd33025601840b380fd0a220ca40c881970a5238dc7a6841d06961cd43b787831c7318f471c84e90b7614d27a6c205021604f405a8d81097e0f0c39886c101593c0e24e8f029e8714942a484e29c2f385c70381bd01f93cfe34d872e9e7b03046994eef821604f405647a382ce14b40c9472d8e5a1e8c35580748ed3059c77747518f561d422f9cebd06391006194876881bf17cc23b80df080134ce6998e06833301ac0b381989a6734cc0df80fc8ed310841a5475b88b21d6c3d0876888670cc429784329c6b01bc77147878f4a1e1a35ec7a30d791e463ce87909c43079427883991e991c263d98709056503f671a8e2101fa01bc0368df71b9e3cfc031806f1e8634ca07ece211c6a3cf407e805f00c2373c6fb8f3f8c6a0a2c71d4a3b8cbe28ea07ece351c4234cc07e8f3e9b4f0bbc13e40fd9a663cf4714804900d6019c6e780fd1b4e38cc21086350c7638ec21f8e391e8a14642f787350e5a150c3b787a3133e1e7c3af861f0d0a11227a7c3c31ea212fa6d3c63f1e7903f67148dcf1a6636040948e33084203f408f8da681fb009406980fd00e93cf670b8f3d00c23d3a362c4f70d3315242ed857e897f145c1e1834881fb1aac3d186c50d661c5439b86ad0f4a1a64194834b01fa0d1c25f809f00093d0e6fb81a91c2d3cf679e8d328f37059c3cd4e219e8634cc71a8f550c7e18ec7198e3906de10347104f559c2e3cbc7a7cf4f1bed3d4e17581fa9ea302ac360873088db11b423384389e9f068c7034f4d8a8e156a7a5c4d509ae007a7a4c5a71e8f18842714f4580a23cb27a1ce351e5e3cfa3bcc7a50ef2131279ecf3d1c2d3d0639a85970ede1e5279fcdf7034a381a79ec1bb1c0d3cee2a4857e9e7308342cb4f378a9216a279ac5db0a3a16a2799c6c90da93cc60eb82d09e5f148c7804f2d8652146420f834a9e571c9439744418e6a110429a4ed988ce0ea2315c5250c56136626c85ae88831dbc3c1443f887e11942204d6f8a32109c1a54d6b8cf216ba360c79d0d8109fe0058007020d09ee13f82b704f51e6e0378ed8821f131430f87790f4a1e6a085c10f0022042a2c2c165007a06022c0cd6b1ad216f46b744c98b0a13242c046e58f2e1b92374c7210dd13ca60e2821a9e4f24cc14b89309e4b036408441998a5a0662791c30b1dd11ee6197847906811c4e3dc82b30e421c4a790c7b50e0b1e8438247998f4a1e6278fc51b06930ca41a44f1d82ce14a427141958a5201840ca46f58f3a1bd23a9cf1b0e911b7e0e7822289db1e843a9417b82ba00b4276817a8d2b001436f87a30d290cf6193833c868b0ca41a24f1b8f461cb278cc46308ea0eaa2f9c6590be53c5e19384eb067917ce2f984769e2b03640774f13870a0e7233dc4a1062a19ea788c305014a0512787c54307c217aa786c657061e19ea216c42d1e171a8c36b4f099e122bbc575867f15d93c267848b330d062cc2784c6870d1a2cd2783c9a5134e1a344bf466b88fa19aa079c6550cd219ac2f884ff09c503c6078800b01e53c160b280390a0e09bc0c3469b800a1a6c34c435180da0d4221bc6570c4219e423285f886a30cc421b852b06a13c0e189867c9e03059c0cb4eff889e192277ec6710b2910ce21983509df70364086467d8cae19f25ebc32f02ca011400f478f8f461e3a3c9cbd917ae11da394c76f0e51020e09980828ec31e4c3b04eeb86160c8a369ceeb0da50f1e1e38ef98d4a1b6277bc6570cf53bd62a485a69de71a2c4f14ef18cae0664294852d0cf93bbe29681969ddb059c0cc4eeb8f661dc2774c1cf04513b9e4d6868b135d3b9619883509dc70cc429783509dc3059c29781989dbf11e41ef83aa9dbb1c9c35cc79d0d711d0e3d987428f131e743c44edb8caa19aa392c7a50e493b6629781969daf1e243ce87269dab1dc43abc7b30ead1d1e36487728d4b1a943a346a38d461d6a769c2eb1d7d3b4637e87a10d9519de32b86769d9f1c943d2877e9d9b15242be4ecb8dfa1e843d64ec9839e0892763c4d309b2169a762c4c70992169a761c5511d7d3b060b4816b05a13afe0e782008b5b0bdc2d64ebd8e321b263d586c88df71c643d586fa8eef0ccc19a84768e3f073c17782d08b5b091414845ab8b5613442d646a98d521c7a34bc6970eee1312377c7970ddd1bae3d986ea8f531eac3d44ebb8e2e3ae63d986d29d6f1edc36dc7750db51ec63d987b08d4f1a9c3674eb585b204da759c38707513ac62a782cb08ed) (q (ReplayFast.packedGroup 6 0x3f46ae8d7f097235d402c80a91b06187c6c587210e621c443cf8d870f2e35ec2e280d0815303f402a81951aba35fc25c8d7500b20ddc1b68d851afa187c6c584271e5602a225cc1951aba35fc02a80fd0e66360c3b6836f1afa103c25c8d728edb065402a8e291b1635746bf80fd0e66360c20f80611b0a35ec2eb81970f2e17a4589473380c20ddc1b68d851afa1ccc0cb87968e67031c6ac83951c761e9225cc0370225065602a819500c23cba0cac05501fa1ccc1dd80570c3e031c25c8e431ac6146403f83490e621b040558205032a39041078e0a897303f439983bb00ae14441a48f1b0efa1cc43c886c100aa031c6f9836d0eda1dd429a8511077612e42758d790f3e389a3b6c0c70ed937ce07e83bb00ae14441a487310e221b04063834306f21db41ec838f0076015c28883491e361df429a84e506811db62eb876d1abe065403f8205015537361c7857a9b9300bc1ca8d609b131b943614d6187b21d2c3a487251e363ac26adc057097e083c7a8476d8bae16f4707473380aa03f46ad844506c2388c39984eb0c3e031c7188d610a1e1e94392877f0eda14d26adc05500c203f46ae8e2d1c561db46ad879f1b11356e02a8e0501fa1e7c717820f1ab603426d2cd5b07b1367e27f864a9b133b8c7894d79841e165a6b7c4d10af5357602a80611dc5356e28687490e221e3c3c08597097214d2399c7331c5a0ddc715473386c20d8c71e44bb87221c32056cecf0a69015602a8d791af612ec6c18377015912ee02a8d7901fa1ccc6bf84bb1af617640d38d85094e0dbc6be80c71ab20e541ee87491e3610347968d890c5a362a399cd7b06c602b60d38d848153031c6ac405581fa01541dd8057015a37bc0548df906ee0db46fd851106921cbc39886b70d821c446ad40a981fa02b46f7805500ae0eec03e80a91b9210841a3872f0e621adc36087110e660dbc6adc0c71be635746b7807f005e0f64046823101551cce02a80fd015a01f46f780a91b9210846f783bb00ae0d1c39887111bf6175c06840a980be031c054836f0e6637ea054cd5d1be600bc054813d1e4a103c6cf473380ae0eec28885d706921cc438880d1894e0f6a056c05500ae03f471c80d104160eec39886c1015a01f439980fb13251cce02a805701fa38e4068820b07761cc436080ab00fe01f47778d5a8213031c6af40d180aa03f403e80d11b9604241bb8e09084238e439987611ebd1e86206863b1c21042602a80fd1c721cc436080570776042410580ab034e01fc0638d628213015407e805707760424704836d018e1dd2084c05501fa382c1a1844506f200ec71c8f1b0efa146c1dd8f611c1a14042538f67071e0d02068ce390e5e057c02b83bb0652017c0638e211abe04f403f8f250212368406887a080ab03f402a8def1bea0d8c03183571bfa37ec0638df30bae35bc6ae83d91e3e1e9235ec4f100fe00bc0f280a7811a3b7419e405581fa01f403b8e251c0e0dbc70f832706ee38ac702820b00aa057c0638d6100fe00bc1ca8da51b9a176425383dd0e961d2434d86bd01ee029a6d2cefb081e3692712c36306ae031c0318f6b034e082c02a8f571c4a358c03f802f072a02ac35f86bd0d6e1d24046823b07b13dae0318e0b1c06357c2898e0b0f4a1c943bf84eb0a6a16f47ad8e0e9ed304f47acc4a302b5388e71183611eb1388e71583571c453d9e71b875307ad3d963b087329ebb3cb420f8f5c9ec7129c07e4f6189ce172429a4f5f894e11227aec7330ec211227adc5271dc93d661b68e1e9bfb0ef477285271bf93d5e1de8ee50a4e39023bace0b1c061dd46af47a5805e1e927aac6351c25356e0638d5a9e9b38242118e129ba737246e981a71b95386e23284b48ef71dec70d8df1034e380279ec4b706793cae01785110f4a3cac1a54775805e1e9428887749e3f1c443934f178efa14d2789c3bd077638ba788c4a102953bc624c84b49dc30e240414c2b984e30ac23b40a980ae0eec6ae8df31ade01fc05486bf0d821c943988eb1867a12dc1a44e3b8e4e1c441ec85d71af5388602b8e390e621b0405480ad00fe082c6af4e079c5a37d40d38e049adf35741ca8df28f6714441a447ab8ea60f6a3d2c3951e2d17c632585f10c911e86015869a8f3b18cc31c85f909c51e5e1dd83b91b0d1dee3bd8e0b034637ea3bdc1ab037a37ba3b7c5291dd91db670285d71c59037e3bb80de8ed701ac703476782ce3bc23b2c65b1d61044e0898f148e9b16e47104721865235ba38ac3cf1e25198632686608b5b0a5c2d6434b86520d2a339c64f0ce50d1e1948346869b0ca41a646dd8e421b72368c7210da11a8638a86a08def1c5437b46b38e2a1aca34fc76f0d3d1cd63b787348d771dbc35d473f8f2e1cfa06bc7a101ad1bf63d086fc8e171eac385469d8f561a7239dc7ab0e751c363d9870c8e031ecc38041cd8f3a0732388c79d0e991ade3d286b6898b1dec26244598eda1162387c76b08b11c363b284588e171d9c22c42b38e220aca370c70d05651b0e38782b28d3b1c2c15941cd8dc2073206bc6c301ad001634e80048d3f1a7c00246a18d42001271cc51b00b60eec1a444bf80ae12fa0cac167032938de02d8f1e8cd719543354e3389263c42070c13101c117e632c85f883b305a40ec46758cae19d233cc6570cf1064e0b38192871b0ccc1c6418982ca) (ReplayFast.packedGroup 6 0x4bc0f288390732282c42280bb1f352116505846b05863bb4296867d147a164c519483996ae06946258eed0a4606fc66348118732203e27887298e9a1e2c394833c81870aec16582011092203c15d82cb040204c41618133173a215c7c78843102208a41128167003e0cbc422832f175230cc665839519e6030c0d88b6a90233e3c09881331072204468d820d18c2059c00f84d51dd9204641c8133025e02ec09881331f36059c00f832f10213e3e7ce8f8f1751215e5ce880f05760b2c100847502620b0c231813307620cbc00f8167044a3e647cd88391f3a215c5d44f9d83c207946194f9b9f36083c1058c649f3711d4235846308e22ee410687929f3304cc09780ba973b203c15d82cb040211d409882c308c604cc0978c8b171a323c60f8f9b03ce0ec4197801f02ce08946208839042602ec5de480f85760b2c10084750262118c099880f19162e345ce8c1f1f360ebc7cc83b09f37307c0f381310266210c1cb839918fe31dc7ccc32f003e059c62083691f23067c5a74b9d85760b2c100884890af2e245bd8b850416078c41c4849826204cc424480f9f220aec1658201026204cc40781e303ca2e14424c18502ca133400f480f85760b2c10088571f223e6423184750762203c4218845818a211a421c1310266210c422801e908f211c1cb83931729211e5ce83991981203e1658131058604cc09782231072204400f8847101e3e6c4214811825e212442288111f3702945e1839916f53e6615d82cb0402215c098813317ae3e5e7c9836f1f2b3e540cd81b116953e5660d81a5168d3e4e7c981b3034e306a7c9cc2f033631727c8c2bb0596080442b8131026631847c8801f02ca3e4a7c8c2bb0596080442b8c611f223e4e0cd8c329f2313340c2485788ea04c4231813302ce007c19784cd0762215c5d48f91030a30ca7c8c32f19960784422839519e606cc68681b106ea2daa42bc46308ea0cbc1d88f9103c621147c9885703662e9242bc46308ea0cbc1d881e3108a3e4c5ca839310ae2e727c9c1e3065e0e641cb8cc10366331c42bc5df0b9e215a7c8c4cd065e3e440f28845073206146124f91830a2e1241cc131026620e441b801e9f1f078c5c24f8d84de060a7c5c08b0271157e2af856b09c53e261e7808b0272387c1cf4f8782d2059c1114f858206041400f4f8383aa08a27c0c32f06660ea27bfc5690aba138a7bec60b0c26138a154c483090e2ba20f9c38306f6148477241ed83e60aa40f64f7b890e12244f24f3b8bba3cea7bac2d7045e3dd21c8c4570722105a7bcc3130457189c24e8678844f08ac16082269eef08b47bac1c503dd3dce2b783a89ee316847b54f6f88061c327b6c4991ed70c4c77b4f678c06098a7afc2ed1db53d5e0b7825e9d6f1254184861d1d6d3d4603381909e5b1bf41304f258a060612790c2e31c42180c36887af1d5507760ee825e9e273c843394eb781f619cc75b81469df71c2437181ea9ddf183c13b421b9d96086a771c06b03213b7628181829d971b6c3784eb1831a0852757cecb04c13ab60e2823103dd3aae2ac8660873f0e141cf4ea98c1e19a2753c56d0ac2138a722c2f31c893a86049808f003d3a7e23383ae9d370bcc749c47b0cd1399638286d69c8b11ec7134e438a52064a720c5a10626089471dc067045138e63bc872e9c63067c72747558da21d52717c493014a051a716c1fb0a06061a715c18d051d0f261c283c89c4f15c476d4e258ae6025c1004e239df20f22361c245031a1b0c37782168e27193c30e82450e251bfe12282e10c06039c13186ff0dfa1a9c3d6813b0cc202142a882008e271c4c339425584aa07c2710c2dd0116039c09d4e1f8e7e1b32703c507030537f639f839e9beb01040c04df389fa060a6f6ca4301162bea6e3c1830302131c0038eec9b3713f46c5c0390309358618a84a10cf1355e24c8678832b019c0ca476f8e121b8c0f740339ac23aac3b78e9b0c763abc0198dc70c7e104475440339ac23aac3b78e9b1d2600cc6ab8d8b1ae701046b94d8b836239126c3c06b1e0109ce020850704e6061a6c2c997079e26926c1c759085135fe2848045068135f608f80f09af30e7c39f870e9ae713f46b8c26d030d358e1c3854e9ac300cc6ab81bf1d2513d601184f49abb145c028802307723566396834889eb012c27a476f8066355c0dd8e9289eb1cb425f4033818e1dbc019836d1ae235646f68e9f005e0e540198e9306c20ddc7508eab00b2175c0d38d611cca0ee41dd806109e935666b880331d26017c1b68e9f06c20dcc1bb8ea11d4e3aac1ca87a50bae1c9c38881a707b239941dc83bb09eb3ab40ca8d9a869b10741a643b38a0e061a019c03307661e6c73243b389ea0ecc755479788b610f23bac2ef1d7d13d61b18032814f13f40c240338ede3a8405380770066391401c8e93079a0de479784fd1cca061c27a81a31d3513d60538e9f00663914754826d081e371a053ce9306de0da47558ea70182366c1dd80c71ae2069c03f8e651ab61e7c75640339d2600cc1b781b31d5500ce74f803309ea3a4c06080cd018e366c7538d7103c20e5403f80a68edf0334753476d8a12061a399c2c1040112e62848184880300e40c043b3834e3a4a1d6c3ad08be0eca06cc5730bc902be06c80af1e490656110876e81a3016420040a98c0e138a02ac19500aa))) (q (q (ReplayFast.packedGroup 6 0x7045a7433f80f2321c0988133067e007c1d8c16502ce307c0d08c40867f31fc03c8c87171a0cbc1988c7718f60df42e987a50e4e1c441ca80c107b20eec5de4079971a011c23a813108c604cc03c83b1003e0cbc1988c7718f61a6463f83ab072a1e146418377169e01443c585db067e323a3c5cc8309b613dc15d84630f1615ea3c2c44518fe11ac23184b5094e234234ccb8d026604c403c83b1003e0dc41988c7b06ea2d3c028832f18ee320c017869900e910ce641832f08650ec602384f705960aec231816509ba07ec1d88c830f0a17842be878b8c7219a23c2c3b119060aec165816503f613740b3804709ee2e3423a846b0586118c63f836b18ee0eac1ca857f0bb6323c1128ef710ce23742c988c687630ec45a78165183e059c620819d18e20dbc219cc77081a18ec64943b182ca307c0b3819f1881030e09881331e9501e60238b8d001e0034010807900f62d3c1d88c83018610cc29185210a3e310463d8c97009e1cb47a245ed8d6601d2219cb4f18ee320c1f185e109ee0d6c2f68c7b0a92031421946998d563c6c2068f45192618b464b443380a22ef403f8bbd05960b0c64782291e9e3bb41098c40818701e463b83b119060034007804709ee2e3463f8f19072a030c21985db0a9217b6271857b0c0e10346494433991e150c63f8c8308d6118c25a84a70b822c12061c07b0186033a1d8c07b169e01e463b800d001e2e3402382cb05860dc463f8f19072a0d7c63d80510762147429180c3191e31041128bbd0772084c53b43b189ee0b24238833f191e15243ce433f877217046e440c385960b0c099812f0a3a148c11280ba80f3011c5c682cb057601140fd803b169e13dc19f836706aa31fc63d8d5d0d32323a023c0c300f2011c63b803b169e011460f81b9033e321c7978c40808f01e45c68c8b018613c41cc804703ce307c0208be10f0a00e45a78021067a1cac359807500a2013c0268c7b188210cc602404788c611d419b83b100f22e34645839909e2030c01082bb05960804023803900822d3c2f68c710382321c19e872b0d661e2c1af8c7b00a201d23c5cbe10f0b103c64145ed8bda2f8413780e7143117b65f084131925011e2318475066e0ec403c8b8d19160e6406182bb059608042f680470f0a35f4138866d1476324a3c2cb4f183e06d463845ed983e00dc5f0878504ae17b4638478585760b2450c82750bdb049c4a44079818601e42f6807b16d517b603c85ed0deb06fc68645ed834a3cbc6304079818601ec03c408180fe023203cc0c300f217b4040878b08ea118c37a833707320ec43c246f590722d5c1b386f48f0b030c03c82bb059608042f680810f1607940628b3f09f61e123c5cb6303ca0aec165820108ea11ac23183af16be0e5c25a84a7146d1e1615d82c910722d5c0b680431682039c4a48a190ecb0a8413a408185760b2c10080c300f217b4010847508c601ec3b283af16be033c040883916ae0dac37ac1b316cd02060f28397025e26d42e88b39026613c419e87270d721bd404080ba8ecb01e4061807b0bda1d9406284fb167d1d96061807900f60d945ab45ed967600ec01c8037170a06cc5d285ed0c722dfc5ca840f174117b65bf8b9508262ec203cc5ed00f206fc5d2851d034a3c045c446f7826604bc05d8221034a2e222f6c079018617b437b81bf179e3e64110874d834a317237bc1bf09f6331c02286bd836230ba35dcbd706f917b62f680731f2a030c15d82cb040204c40998bd7008213f40dd86bb1f1a06946258bdd082631a235dc1a5188d17b603c851d1e0113ee1cc86bc88170b2423887690ded01e6061800d001e0aec165820108ea11ac1618463059211c43b28079044a102c0d881bf03761aec27d8c371a2217b465846bb859211c45c28ba5172217b627e85230ed21e2a27dc46308ea030c23584710eca0b2c1618079044a102c0d881bf037613ec1d885b904520084006800f057608040f285ed0d761d341cc884706b632ea3a6c80f0f3632ea35dccc7073228e406285e48bdb17b44088cc68bdb145c19481e50a8e148c35d8c23193613f4278874d0732138c3c288410bda1a5a35dc523059211c470b87690d7613f43c5c4e30def3e342fc46bb88d60d0c2388443184a300461e8399084e28d227dc00d001e0b242388045185e13ec611440b85960b0c03c822508c611ac23a84710eca030c006800f0592282c2058337107206cc0d78b6716a613ee29184fb0ed2138c31d85f88817282c59d81e516720aec165820101860b0c03c8229108a16e4010847508c604bc1d88b570e9a0e643c5878d136a1aec37b8081813a081404682411466020417d82d90926051436a86c90e16102c09b4a0b85960b0c03c8857818208a2422c0c116dd20e641c804500762d1a41ccb570072309203cc83900f221145a38f95037e3bb42918c2e908b01e441c8f95036206cc776852316cd01e641c8079170a06cc0cd8ba510ae2e2203cc46308ea030c01d83b105760b2c1008839147a3e3c01d8079184a0e64505820d108a306a03cc03b0366066c03c8399198e215c625407980f2252251ecc370366066c51e4b9d87320cf241cc0c3007220e45b781a5037e28f66328d1110af148c776483988c611d4099813117ae0ec4061803905760b2c1008839167606945c48eed0a4606fc5d248398266) (ReplayFast.packedGroup 6 0x2f5c0fd86c50a8637b42e28749836230da25bc203071e00dc13f812b08161aec02382cb02620aec23582c3026604bc59d8b5b072a2d5c5eb81fb168e1b140f08b6f0772033c77b80bb148a0894338876916ed080e023803704fe04ac20586bb08ea04c42318133096e2cec4268b4717ae0eac5ab87490405000601783d91b921d2c00086b701191d2628e85db0a9205945ad85a90e920eec59f82211696176446b8a3308611d262ed85d915f5080e5ad802f026604bc5b785c50772145c41c8849167e1d2c3a480bb0e4a1e3c10282030679213601b84b71676102c5ad827f02561aec02382cb057611ac238816d03c207ec0d78f9516a6059c2918e170ed22d142218b77084e21345198a3f07722dba25bc037025609fc20586bb026204cc25b81b103762e1451e8b908e5b0ee45d646ab87761bdc5bd44b7806e06c40118037025609fc20586bb08ea11ac2318471096e30ac028872d172912de01b812b04fe102c35d84b7026604c45eb81bb1432327a25bc02300a21cb409586ab006e09fc20586bb03762dfc25b4bb19aba333a5bfc133026228f65eb8a198c7e0dea25bc051026604c45eb80231936069462384b70d5a01d2424c5c507720f6225bc7250d6e0cf404084b717820d240ca83b919611aae01b812b008e09fc20586bb09ee11d409884630266076c0f08a3d0d561abc78d871116fe2e545eb83ab0d8a04cc0988bd71092010450c85c507b20ee464f8cbb17ca3e342098ce89433333c50c8cb108263e346914b9588ea11ac2318471185601447ca8e170ed230043908c3c96ff06ec01b4a3d806e04ac13f840b0d7628d4028804f009a313c70b8c0a947706ec64f4a35804601d250ccc37196235cc5fd46bb96ce04c409981b10d7630ba505c6070bf1102e3cd8a191696102c01b81310266068c7ca8b5317ae35cc31f8a0a946713dc16484710a92138c31d86350bf128662058037026204cc0d281bb1f2a311c5eb8d730c7e26d66258bdd081e31623a6c6070cd1102e13f80370e9a2d9a095c40b04fe04ac5b38037034a1e6c62e440b84fe04ac2058cda8a1f06ec654440b84fe04ac2058d11174a00dc41c80c5179d04ae16582bb0a1e07ec4da813302622f5c5ab837102562d8a505cb4116ae103c5b149b5806e03142058a0b0a4614844da4a0b806e0314165840b058608a41ad8eed136b0694468cb8918ca313c41c8bb8908f008c0148b948a1f0f8c02385e10576118c2648669018a143a422c1b10376308a287c0470bc213dc2bf84d106ce143c205803705960b0c11481a503763bb431d8c468a1f00dc20580470bc2143c1f184c88a1f2d5c5b784f705960b0c2878f2f044a21147c68d7316e6104c5a048458bc23cbc5a5820d16a60aec16183230b860c6c538450f8576118c5a381af16a618ec334440b808e15242ee850f108a102a013c02700462e12422c4f70afa147415d846b0586118c2d386690c5a19e2205c0470a1e09fc01b840b16cd17567be8668881715240d281b1037631746178ca902ce14a428188490816003c271450f84fe00dc2ea850f108a14a43a64845834a3c0462e480f8bba3cda287c80f0a1e011a420c51d0b4d143e235851d0bba1524161850e901f011c2a485dd05760b2c0fd850308c618b4334878b87c615ea2eac03704fe011c15d82cb03f604cc0988bd702ca2d5c5b3837116c6175400f8041081e2d022eac35b0a3a17547808b4a8bab003c1b88b6316b6140c2ee846b08e2061c2ea8b770872107c47e823f034622a414f8b528bab18d4218c1a316a509fe01b81bf04fd0d66280878a84ff175401b880f16ae09fc5b18b3b06b210c45af45d5806e17545b7880f167614cc5ad8839167e03141be483980fe0f0c6ad45d5808e152459d880f16ae09fc5b1803708622d7c2ee846b0586069c5a585290ed2143e33c85a68863175427587a50e4a1dfc29a850b0a1e14445bb8b5b08623b92407c037026204cc41c427f806e04c4099827f101e2d5c41ccbd7102306cc5a3480f837e00da3c5c3a31e7509fe13f80368d3301441a5427f837e09fa19fc131008203ba13fc1b3168e04ae207840d168209cc5b940798a923c7201bc079190e00dc638869900f2321c01b8c710256059413f412b80f2321c095803718e20cfc22281310266007c1978331076303341bc433f807209fe0db8c1e806f01e401b812b04fe11140988133024e0ec400f832f06620dfa13fc037025601e4643827f024e2d3a13fc131026606e460f8bd700820cfa01bc131025e041c0958131026600dc13f832f0f16007c0b38c4084ff31dc13f813101dd1e2e03c8c87026204cc5eb81a1183d00de0958079190e00dc62081a1035a307c01c8b4e806f00dc63d852f088a11ac2388769087a3b92068c1b9183d00de0108c05190e144406880590e6e1acc01b8075169d00de01d8037067f31dc13fc40f17c104ae03c8c87171a04bc641833f0f1631ec288880f169e00ec01c8c77183e06dc0d080cd18e2310463f812b0c3e1e9413f8c970e46301478d8059084e0d2a407c1c1035a31c46208769192e04a40288021025e09fc602872d0e411e2e03c8c87101e1e2c5a7480f86c2320a3c5c1ad0f151e760be81fa8f1b01440278c7b0f171e6c620433f867e01e464380cd169e030c0d68f0118811e16098812101dd0ec61d88c868d33)) (q (ReplayFast.packedGroup 6 0xf346708bd307762f5c0638769006611d470b837c88eb0cc4670846b08e2110c609842711c90f0602380bf1751011e042804717a611d41e08b6b0bab0694645447598c2019c01343c1808e2f4c04283c0808f02142ea8b6b08ea0eec6708063008d11d62ef8c61013a0f3423a8463010a0ebc16582bb058608046458223041629dc0458a0c8bbf17545b5808500c2011a2eac09d079a021403980ce886b385c291846b08e201bc3b48ee506be10f2218c49502890f0602e8046877f3c7c19e43598a6a3b3c3d2434d834203f2120c5430bd108861618ef68407323c0d28c64831f04fc1de83bb19c9058e22884b4827f11d4235846308e22f2c3c983b9178d046608c8c41037e317208cc1a5035a321a06ac1bb188d00ae08c802700562cfc033806516962d3c0d18b530c6a035209ac013002a14745194119804e00ac59f806716960d645a740d5968a2d2c1458b7680572d3c013802b16b601bc5a58359169e009c0158b5b00de0b2c09f80070576046427b80d503f604d40c3413f88622d2a09ac63f1ae609bc5b186ab168104665a7802700562d6c03782cb000e0aec10080d5814e3e52061c3a3040100ae04e80cf02322d3c015820f16de14a4102822116c62cec1b28b570186080a015c0d504422d8c1b28027169e2cec1108b63023200ac165809d058608a406a818f0026001c00a83e301862d5c1b884fb16ce2dac2a481b3168e140c3c2857b030e2d047be841316e5030e5ab85dd0185035604e80ce8057027406783cd004e04640358b4504422d8c1948b3b00fe2ce402484b301aa04845a080d3005604d434d86bf01560f0c7218b6e826b04bc0b0816310da204c09a8489095204fc384877081ab25741108b63096604bc0ad8319004e04641948b3b00fe2d3c02482cb05760f041df83c316de14a41a68b41086a1774120820116d61bcc0f2883501a910d659d8b4f05960aec79b820116d607944a1434d800e1e12120c5b10bba09040f28b6a823308845b18343167601fc04e8b4f004e012416582c3025e2d2c11180710232033c1a683c316de17542d58435021503561e68b3900561a6c06a870d12c21dc4254443588d60b0c21a86788bab177c1acc1a716cd0d36105851b01561b0408587310699088604e80cf004e1aec5a5806b168a1084222846b08e20d0c21d8b3b169e0b2c15d812f044208141078b6f06b208045b581e5136e029451f43598a52203a110c0270d762d2c0358b45088a11ac2388343087608841ac842116762d3c16582bb04022dac0f2894d02aa28a411f83ef14910d66165809d058608a4013806b16762d3c02480070baa0d640f08f25168d0d661ac8b45084211141a186b50d8a0dfa2eac2cb013a0b0c11485dd0a92009c0c7806b168a108459d80490026001c00a82bb08c6076c0fd8503030e1ad42ea857a8d6b0e3c1d18b57005e020435a86b91e361c9c79e834a8443009c0358b45084211142358471068610ec1108b6f078629fa110c02700d62d14210844508d611c41a1843b169e14a41108b6707de2a1c79b85cb16d508862948b3b04422d3a35dcb4f004e001c0c58f95034e068c5b38b5309fa35cc0c38b4104de1aae2088b7284ff189c21c422186ce177c5ab82039e6e030e27d8b6a804f00dc0668026806f00dc0cb8027006e0b2c16182210072030c1014221804e00dc13f847508c6059c11083ab008e0b2c15d81fb00f604c4099801f099a136c2f4857e84ff009c01b82cb0586148c101c8571dd900061ca8000806f09fc16586bb006e011c161822304063e6c7c984b78a923cd2101c0370d560b0c1658223096e0aec35d81fb004e080c41b81e10116309c43383571e31080e0138203044304c4099832f0076007a101c203096e009c23a813108c604cc1d5822100f6007a355c6bb0d5600da25bc6bb006e12dc355cb8903362e1225bc2c3059609fc1118475096e0aec35d81fb0406009c01b84631f2e0eac355839500f604c4099801f1086231c0f083bb176d1aae6128bc3189607841dd820b141912de13f82bb05961aec0fd804708ea118c19783ab040600dc1618223096e1aac7cd86c51f251aee1018027006e011c23a82cb02620b0c231813302ca2f5c01c83ab0186007c110827f044612dc3558f9b1e6e16c42ed86bb1772312c37bc3bb00ae372235dc20b034e2f3a355c86910d60e541dd8bc2896f2e245bd840b8776082c435427f8182009a110c331004e00dc5cc8cbb072a03041988c4f05960b0c1118bc7041621a2101cc55004e00dc0988133034e066c0d18cef01fa328c5eb8d731e0a33045f5841319f504ae05d80ce804f04ac0138b5f006e09fc20586bb026204cc0d881bb01fa28f46514027896e009c101803704fe04ac20586bb008e1bdc3a48221072a2e64355872c844332ec1dc83bb199e2f0c2a485db0a3a16a411081a518951d2610184b7004e1bdc01b812b071e09fc20586bb008e11d41658131057611ac231847102662f5c0fd86c50e9206c4615474987721d22396c72d1731009e0988133004e2f5c42346f7896e102c4248b99006e04ac4268517175a1bdc067484d80a23562424c03704fe04ac20586bb04060e54424884d096e32ec0238a190bb62ec250cc12b08160dec22a8996909b176401b4849896e00dc0958203071e09fc20586bb008e0b2c09882bb0266) (ReplayFast.packedGroup 6 0x391a4dacf75120f1b9436648d1813a0352463c3e101b121b676b855a8ecf0fd419f41998a9207f2033c1990ece019c06a486b8e2e3ae47198b1890d306543b3806b0295219e0c6829b1c8d215e4ce80fb1275213616382b904ed02de05b801e909309242fc484784ee09e402081849073241c48584e2901f203c41c84e2908b155451b48438492182421b48398d1a241a41ac6271e05204e123801e90230bbc38f8ec10492138a407c68d1215086e719830504351e4e2d085e88f1b0894114878580ce3c023a4c24905a11cb6197833106f1050607d81408d7b0bbc35e472182fe07fa37acebb06390d3672f834d1d491bce01f834080c70e0c1bc80631dc91b06030819080e33584038867a8d7b07f4133c26705a119f625083150cf91aee2d284e28d6f0bec0a246b581f6123c0a146af8972061401c83828bfb17f43bc46ad85de05fc0e781fc8b37166c2cf84e28d570b8c7c4407f8a1a01fa0c7c3cd031d17ce0288348839b0f3c1cf416182c207322efc2e31f150b2617882c88bab0b9c09c45978a0e3e322cac2e51d55143e27e818680b3016439044f3878616e428b820f0a8e165a021c505008512e602284b888eb0c3c7868f430cf111c62f98f8a886b0b9c09b443388f20f9425a442d8b4219ea1d1cba3174211da1b4c42d02850cfe1c284588593183c333428185820ad42b982008407189c32241f98af219aa09ac3130b4219da08cc6251e8d043e18a84a10cf619e42ce8f4681ab0c5478840d185ee08bc0e2831d05660a0410a408d8a8e1652021c043068101fe2738dce80ef0e8c2bd406f807e0e0a024c31b117100ce1e18cd6805702fc01340258066008e06a802b023201dc0da802700de035401580770a0606d40138007030a076c087818704de09b408c806700d60124165846b058611c406881bf19b62fc45d28c11179e009403f8023086a08a468884431a2e083c1b4407f80fe336c28182bb08c60f0c1dd8d11011a33ba068c0d50056046403b81b5004e019c2818007030a076c087818704de09b402482bb08c631ec5de813517c22e3403f83c3077600946478c7f011b01d42a485dd0d5a1adc3348dcd011901de03b80d1190d01de0df86bc8057035403b802b169e2d9c0da88108047152406a82c908e204640878135037e06c466d8bcf185e014428181b5004e2e9400a8007004601fc78e818704de17e43d1820501561b043578074826b035463d8c870f1a06e42888c1f069206d439b8b8d0d6628d2087c10f038206fc638410f8a1e321a06ac4f7021e05940da8027002a04d428f80d50a92176c7a440d5821e06d403b802b03f2035464781bb1961035603b810f036a00ac0fc802701aa01bc2198067067e0f0c1014433947631ea19fcbc103762ef2101c51700ee043c0da802b03f2080c011802700923562101cb8d03762e420fcc635026b080c08781b5004e01dc01581f9192e06ec0d28cb718da04d42918432840701dc08781b50056009c035806d00ca035409a8203004e012419f81a5171a2ef4109807f1e9e31ea19fc8d1188107e603b810f036a00ac01381f9180a2e0c0dd81a5180e300c09a806f00ce30546058839176907e629d810f036a009c00380a709ee061c00a8165059211c40fc833f1ae604d413785f909c6159c6bf8433051626d2219c2cb0586019c1148192867f13dc08781b5004e001c0c3801500ee00ac0b282cb05860b2423880d500ce064c114854909c618242fc40d5867e0354620433f834a06a463841f9821e06d4013800709ee061c31f82bb059218e413c8455067d06d601e81f8821f01dc205810f169e2d1c70b8077035e2d4c5a2846b0586118c238863f0c7618d421e8b6316e62ddc33c8423036a17842ed8b5f096a2dbc2538671165106d603b8b63084611ac2318433036a2d7a219c367081a2d5a087c077081611ac238810f183e211470b8c010c7e18ec31a843d185a30ec61e84230a8610cc1b3840d184910ce616846b08c603f40dac4b50bb2129c592410f836a06c46388433021e10d616582c30f4638ec3b4410f858611ac2198ef7191e385c602815d0a46059c27b82c908e2325c21a863b0a2a19c463d8443192617e419484270bde13cc08744338a46059c519863f0865043e08789050a8a138a205cf9518823e4460f41f98a0607e40c2407780ee00da1e0c0ef04f900de06680c7006d0da62138a7e80e314942d44033806633cc1b48c3300e22dac1ba8d0d0366322a038c07106d3102c13983c11a1a00cc67983711a062fdc1b4840f1995102e0198cf3078234341b88d0306d211d466543c186d2332c0198cf307822dac1b98d03081611d62068d1e881700cc67983c116d60dcc6818369199609cc2078bf686d300cc679836916d60d9c68683c1837e322a023c0cb004d00ce0198047018e2ea2019cb6b006601c661981b1191500ce0238ba9006631846458071017a1752038c047175204cc01e813100e2322c0b2801f066233840198c6105960b0c5e98223081501c60388c130bbe322a038c475006603d41e0807117a5177e0198c6100be17560d28b6a80e3027403b807088eb018c5b580330baa3182019c047175200f4019806116d6322c23a84fd030e177c6b9826f0c7e2fdc68f84111a05177e0dd8cac88eb1bd45b54033878204cc0988165008e2ea401e801f0662)))) (q (q (q (ReplayFast.packedGroup 6 0x396a69acd351a85363e6f68d8f1b3208346ca4ded9c0e37b47264f0385c604e26a4cd49033e392a4fcc4870912120c4fc4edd8a0a0d0276bc52f09c53b3e2238ae68a030e9c2804d519aa23a246a581c11cd93b3617181369d7b0afc15a827681b7036c0774d3f833606c469f4e9782ca3a5a756c4550701099e3c4826719122d445afc1ad18892d565aa8b5e9a9b0b1c3c64b5596aa06ec0df8caa96df2dbc6a64eab85b204e274bc16903f9355628185829aa335440dd81bd1aa935466a881bf1d2d3a96223897c9d17111c4d04d5385c608e42384d439c1239340cf8d4a96df2dbc6a181a7037a34f26a1cb6f1a86068c6a94d418ad215bc1a04d359d1635040cd8d349d1706c40d28df89ccb025400f4e63899e13742c14d8b8a06362a3a8c7510829397e35a8ae68de708cc3c445018a021bca134c6d30285099e13482669c7738ec72f81a10372350272fcd35035a37e271dce3d1aaa067c7304e31858e0ae413e4d4d9a9a391c72781c11a7535367188d4d0356351a718c1ad035239ba715c5010b05385e35a8a6c90273b0440982d09c0f083c1058e629bdb084c7454dcf85ee0a3a6e6ce4d050637726e4c2ff1c5510a624184289b671db46c8cf330d692f2e18a8bca971b022c2ab8b8d0bbd362617e82fb13fd35f615a8678920f022c2ab890683bb039c0ee876c9ab706346ea4217845a085a2fac12f0bea052a10bc1c5042d35660b7823b1b41161625c8edd0b0a0eb262cc46318b20092691c0e70df61db268fc2451961346e0b78dca9a2f378476e8dca9a2313dc7664d0d8d1a29422fac5f505a1340e34689fc99f70a5c5614cf3862a08ac0864cef854a33a6093878899cb15dc12cc60d0ccd095e12c82571b652f2e09786571d822f2a2fac0dd0bea0932670c24505230c0414842518b8e197c74841e984a207a409d4cdb8bf6199266bc0e71b41333e19f8ada97c30c0c5f04ccb9c0e3b743334cc7848a30ca131c2d504c532de3118cb6998317ec3204cbb8c4618a47534cb78c52157a103c207051932c60e282dd0d393016170866089b3134c26c4845908a2c1c5288557166121166028553108930166028a4e995b1ad4592474d85e61d32654c2970de9328e17982d0993f1a345474c9b83f6152464bc5030af530ce16f8c330ed92cfe18a8657025e3b0459f8eda99270a5c18e4b3f8aca2cfa647c08503f517de16f876d1da230ea1fec5f707fa0932645c68313f90ffe1ff85f8990f0c0c789829297c312345f04c838aa231fe2fd866084c3091414b826098f71b243b64c77800e0d020fcc2f303f131b675e876c97f72fec4874c698bf6199a619c0e7186531962b7866498c31a1c5844c5d9e5a1b822bac47d0ae931662a88f5e98ab070c0c582228aeb15d4627c60d0cc902a623e866b0cd2158c2ba80a89897148427142538d0e2b120f4c25704a636240f4425185ba0942483cead120e3e2a620ce3314810abe0c5809d0445077636386cb0e121bf40ee42518d8e1b3438486e5055e09440f44c3d8bf6190a287c1fd007a143a10ec5510bd5086610e82ab043130ee0738f668edb0b7c07381368d6b0c0435a4045808a1db237dc6cb0dfa097a148c0fb091e0a44732814284c30c7437d8260986f0a6414d8a9e98673b441314b6385ce2d8c2ea4c2f840207f4616c03d076530ae79985de8d77168c35d4c278a52169a612c60f1751307e00380ee97d73c545f54c1b84f2010413b4c15908e199a609c4950612050a218c3090861304601d83ac981711541c14c07853625fa602c5591609300e17b831c89f313f427c827a8afb13fc2be4b858a6e2e12600c06b044d2fee456868312292fde0b4816704492fc6732828c97d709d45e1818497cb3b140c24b4588aa2d125f0c61d0ce52f7632d8f3097af2f4c03582228e9319643a44bd38452065c1114bcf85e23aa25e5c47d0cd6158c59f4bc78d0626a25e1c2750a0e09e25e0c06d02192ef6528868314a52e960e28ba49773154c33042b38db60aca423c2770a06211a5dbc7b70ce52ed648381ee9763140c7664bad893e052a5d4c4550a86192a5d2c58d04352e8648381e8973306dc7274b638da22d8a5cac30f06452e462ce8676971b1b3437281ec971312843bb4b858a5a190a5c1c3f506d3123c1b447898f12382c7188d4c8f132e0c0d681b91bdd1e063c48780967f19546b0867b0942149459f46bd8caa0bbc35e81fd08c609bc3364b839a5e068469d4b7f868235fc01f81fa96f7135426d85a696ef003c00e80ee96e70bbc30985770ccd2dbe0dd81bf034a395a5b5c3fb0c4618244244b67889e10fa5b1c7af0cc12d565af8b55037a2da25afcb5118ea07046444b5b858e07ea5abc0e3146920462278b4e80bf017c086479f9c861e8c33b46ad84521e7c1114695862620420bdc56d0d5900b60bd802d0d292d4e34b8f16969f1e8c6c0819100d610fa033c4a1062a019a5a5c2f116752d1e2b882c8968b150c1c048118b4a168c4084b418ae607fa087c67b0b32043a59fc77701e521a6042813880cf019c434867c967715bc3354b39831a2a3a53bc16b102529160e783130b4204d43c6852d1d9128f622d8e9e9477048413d4a3582fe184413d4a3381f6123c18e8ebb028508461578211051d091e09882470e3d02e62a086110c8d02de05c80b694330634506cd911ea2) (ReplayFast.packedGroup 6 0x196c32a85230a6e15ec2df811d859a0b14112811c8b7f0e4c2db8afa823b318c64685c5041a2a0a02ec08d0752196c32a805d199213f42df805d19920234661865b0cae04742d885b71082334208ec08d19861a6466883b90d32334428b808d023a017466484fd19860ea432d865902ca180430c83970f2a2e5c39a834900a21a5a34cc11d0aa2017466484fd0cb60b3432c82bd02ca1474271800f030a08040ca8c4d18f2069434bc0bd16b1186602e8cc909fa059463c86190a1614742918cd1189a151c79c46198cb61964271854311d9180657d88cb0a72138a08ec05d199213f40468cc302ca2f141dd86010e62047463c460180ae196c32b8349097e142c66884f38a86169a08ec3bb0cb6196432a86570e221e441ed84f319a2147427188f10d0223ca02ec08d1986144402e8bc50bc21cd43c18c79037a06fc2eb8c9d16b23c14669853480bb1804288808d198631e40de81bf034e175c64e8b59189a0174782876919a6335429a877d1e360d1402c841d083e3024662811d0ed518060468cc307720eec6688bc5032a17f662681a718f1178602b83bb0f6516fe2da8ccc8b7702342f545b58a8615ea2c4c65b0cb219540b281b50a062e9c27185390af51466063820088e700bc5ce4461818e2eaa1d1c393072a2fe40da8b8084e7150c396408d811a11141398343019a0dfa1b9c26f0c2904965b681bf1919032620f8c6e811b09cc064808d024a17ec325412586e603241398b54815b3b54254408d811a09cc0568d011a2a18bc68c40ad819204940568ca6824b032409280c9011a0e8c3178cb8874707041b9862f16f1049665a81bd1929032604680c90c7a049431b8d28824b032404683a319aa104c5ff812519aa11842098bfe88c309b407843a38c6e032604682730686342c3188d09198a03242098bee819301041368df50a0603241bf408d87de02320afc44100b102b60de8c84811b023413980ad1a02344c64482730cb6195c0af8c2718bd057e139815e8637197c68a415f834a0dcc5b440ad811a02b4683837316e206fc64840ad8cb6195c2d38529015a069c0d68b5106e63212056cc5b06e62d340df8c44811b02342dd834304e602b432b867108aa26b2020c0411ae102b630b837f0c823c14324408d84e602342638d010cb619540568d1502be1e2c687415f8ce216d40af40ad8ce218f465582bd058a195c64483230b860c6c579408d84e602b404683a30c7a11ca1d1c1650cb2196c271800f030e09cc1d1846108e70dcc5aa44618cae09b423085bf17c631e42098c9488c319c449243a3801e061c30b8cc91a2a104c5fa826d0c850236281808d0b6a09cc2dd8d0e811b09cc28184e50a32023468785350efa3c6c25f80c517a9023628384e5015a09cc0468d150ce2057e32a86570cbe2cda046c5470a320ca432b85350efa3c6c3c78059097e057c34b85ef18322f6c03283a30c3202341b9820516ea3bb40d68c6a87471a641b98b7482bf19c448f40ad8a32185c1398343065211a42378d01198a10e427580ad0a06141c6828d090b66151c2f785350efe1df43bc8f1b02be016462d8d87181d02b6275865b08e6196423484610caa195c237816509c6162468281b50af60e8c642838f005e16fc056833c8b1316cc2a387c1124a23f430c8b5284e7196c32c865702ca13f45a1837107de0f8c1f685e10a76138c2d382731a0a341c2c48d0b0ce216d449245898caa18b468485b50cbe2472139c1650cb2196c27e84e30cae169c028865511ca09cc7be89050a2e0ca432a8f750b1616241a488f10f7e1cbc30085fc9efb1034668427384e6349c3168d2484e7059432c865b09fa138c32a865704e618b469085b5120b24744928681107109ce6948cd504e6103c5ff48e5868611a432b846f0c2e107c21c8f7d11fa24142c588e49efb3344683840d081e34941398bfc9eeb195432b88e11256154c6668d05081e10345fc82731a412d0e27e8b431ecf0f8c2f04b4396862d966cd80c9859a0af40644b439ece2dd45ac8b4316f218cc2068b6496872d647ba8b431ae63df27c4c53b09c53df630b83710c893dd62098b749ecf2d6413986391686103c5b245e18cb619542f0857a875311cc23083ab036a0ea27a7c36519e1032606482009e97312c0b285091dae3d2662f81a51911156e2a385b30ab53d1e5a681a716a1312e0b284fd18953b5e32d865906623b5a7a2c5d70b7a324203bc65b0caa16c42eb85cb16c201dc5b64f43993217bc64a4c4b8cb619641988c4a9e7b03045e44f3b8cb619640b2832f0a12138a669c4eb09d2334a1dfc39309e20efc1ee4f35853e3baa5dbc495060e38cc2c986db176d3cc61f485730bcd2e960528ba48d2b195c34a4ea985e211ec7544f2f861e19e2616c26f18591d6e3ad842e8e530e6401787289e5b39b4733ce75081a399a792c23906393c663448ac89e2f31b418e4d5981ce356260fc011183d3c4e04b81fe8e8f1d1c2544ebd85d23af41914efd85da199a28ac5151df93c461518ba89e1b10d479981429cb70bb459d4e07862619da6f6c16f01f9358e2b18d629b3302947114d9585be04da672c1810306001c2638f0087ff0bcc672414186020502165c24b07fd0aee16580250aa20aec10040d18de20342361c2ff0d851c4e1818712815f0194057447185c611c26a1c1b30336)) (q (ReplayFast.packedGroup 6 0x23403f8461011a029c03f865b1a3a149c275803d0cae1e94392877f1bee14d4289879b18c501fe198865b0cb205942818ed709c6149c03f40a78662196c32c8165199a3344281852709c502360b2808d199a140c76b85fc811b143401e85bd09d614d43bf87250f4a059423081b50a063b5c1ac406180ba0cc401e83cd0752196c1668659058a05946878cc916d206d42818ba71dae138c644839518be149c6898225041a01f44ad405d80ba01840468cc901822f440638c8909f62e9a046c08d0f3617f2046c79b0662196c32c816500fe149c2718507011a31ac1b0840d18b502360d3815e80ff319c0d38c9080c32da43cd8f4680bb01745a8803d00ba2d641c985b70b0e15441e683a9059a0b1405385e514fa1e6c112405d807a16dc2c38551079a0ea402e84e7011a179413683930e520d8403080bd00fe2e8c283840d176501862c382cd058a08a46c08a7d041e0182136c5b70b0e0b34162826d017a08a46c081a7189909b62a882cd057a08045cb839703ca28e2046c08d0a0e31e40afcc9506c21034642408d807200f42db85870aa20f341d482c50cae059476b818518f217947648393161a29f42c98afa80ff00e40c281db09ce00f40468b97072e01fc3c0855a811b00e40c281db0a1a139c01e83930ab61e1c3bf8f6080bb00f42db855119920e4c6448cc90b0e00f41e685e506c2340402e8507081a345202ec03d079a0ea42c382c502ca3b5c3578c5f1d92083453e403d800200f4046855100ba057c13680cd16d109b66258b6516b9057e02e800104da32fc66f811d863635cc08e815e863700046508001037631f2136c05d189632240d2879b18bd017601e826d063603345a8879b00b90c6e00080cd16b909b600080af0f3606b60df8b5e823b196432a850706e5029e102820d1b022d32046c001011a32fc671850318fa029c66f811d16ba00e40c381bd19423c14136815f99d6104c5f44125834e314a08ec0a719be02be0df8c7c814f140c7b3408d82ca312c0468d0f0a063b5c6448c5f034a0d745b4408d82ca023476b850306ba0492046c05d188a06b40668b5080bb069c0df80cd1699012664081a718ad00f60008cd9007a1e6c62b403d800233646258cf1034e3202001c65b0caa3552000c08d00ba00040248cf1023a33f401e8003063637d41368ca5037a320201ec503190206f46528041014d000e0ed805d011a00040248cf109d633d40af8cf90a8e16cc0018b9f073221b423940038002023467a804919e2057c67c85b30a8e017408e8cfd09d614441948165007a32042f281bf037a069c5b08ca518ae187c67f85ef00fe1dfc3be87791e36104c00187c10696016425f8bed083a30345e68123015d057e000808d19ea01740248cf109d6144464081bf034e172c5b08c570c3e14a467f8d8702be303208ec11d19010e8e0e08b60823b06fc0de8b611e0a3292024c08d075213f4024865b0caa16d2024c4fd00020174046865b0cb2059402484e30a46315c64081a503462d846528f051ae60c6a053c41317d90126000808d19ea047467c8c810b72003c05382cd057a080416283a30bce32941918048823b150c08e43a3800201740468d73185a0c6e5f6841319f9047632d851d0cae169a000c65b0cae000408e851d09e5047602e811d07260e541d18d0f036a2e9a08ec001011a0ea41a18655023a00c41d18d0f067a32240ca85d118be2c2c0d1837d19563c1418d43a3811a0ea408e803100020d0c16682bd0cae0cf41d1808504020df401c8be4867b196c16682c50cae169c2d5852904450476000805d0b6204742dd81b5174e0cf45be83a3832a0d641d18c45037e02f45a643a3835a069c05e8b5086b32e3c0d38b8a867b13ac28884410bc1047604685eb00ba16c437b80010a060cf4644811d17a2065462f411d80ba06940d18b6919563c140208d1508262fd2030cbd1177e069c5dd400180ba000403085b1023a34740da8baf0a86344c19ec51109d60d6208ec00100ba13c41c9811d16e20144014833d0bda1caa08ec05d072615440308001011a0ea42f285b10cb60b3432c82bd02ca13f46cd8601077604745ec40618002023402e83a90cb619640b280311a3a0e4c0308d1309fa32442e888d71f11018602e8001011a0ea40188d1d07260d0c29985c915f60eec1be8bd9007201842638185059a0af408ec0bd04010186299808d06860ea41be846908de32440d38c671b0e187c2218c171a4e109c57f4001811a01741d483b90c3200042df80311a1e16f457d808d075201741a18619077200042df80311a1e0df41ca8bab0746131c16682c5023a018477680bd04510e8e02e8395011a0ea40188bab191a06f46578041185a0e8c2098d208063196c32a8c96800302341d4805d068618641dc865b0cb219540b285b10d2e06d4281858303b600040188ea711960df41ca8b8f037a0f645c9403180ba0ee40da808d0752196c32a85030b06076c00084d500620e545c781bd037e2e4c59e83d980823c141d18413176500c602e83b9036a02341d4865b0caa140c2c181db000213ac018833d0e4a0f62000c001174d00c628181b5006200bc5c08589171e01040de8b9287b30ee43a583d88d2f02341d4805d0bc618661dc865b0cb2059427e861909c6232c1c985430cb619542bd88ed0b8a323230cc4fd0772) (ReplayFast.packedGroup 6 0xcbc19a805f0caa11ec7548047009211dc2408497011a05640ab81f3018e3b7c40687eb04fe23f434388a884ff193c3ec83f50eda1b4419f87e4811b005402f847b011a011e23580470969023632a808c80bf0c6c32b8015059e054c0ab81590636126425a8479067a0cc400e832f06f601dc02f827f11e2236c45f883112020f4411f80fb1bb509fe5bb84db099a15ec19e827f06921a344514349865e154c1e88ea31d3a103c6e0433d82ae1ffa18dc31b067a24ac346815911890cf633f868702b222fa18dc91d124a1a0c0ac88b8859f011c04642c586620cbc1d8837e84ff227434688d684db11ec77842678c2a192a0d6c1b3033639820d5c4970875057e34088be824b0c2c36f411d901a1a143ff40c9819222e4344892481931a4406440d985d63baa064c6851189030e45c88a90d0a231403bc49d00ed02361998335011902be198832f0a86115403e837e814f11e47c0408d896212b423b408185d23cd203bc331066a09fa037c07d06f501863f283cf0fd5017625780498cae12643bb4041893210ca01ac03500dd00c626384d10afd00be0d98003036e39aa001ce95035e3a12000c003006200046528c81009206f46784001805e000c0188ced00020114284826f008233f42088bec8093000429d8f3a8063000425c82cd057a35fc1d280c2805f00041b28031000600bc678403186d60002017c02f00063294000836d074500be0018001006200bc1b68b61037e3202018c365000100be0008f3b005e148c0018f4e805f000c0008365005e18fc678402f800600041b2804880070004284800306da00c4017865b065e196478e805d1922341c0de8cb31e0a0104692841117f90176000800306ae01741dc83bd1e79017623480010a12000c1ab836d08de3cec018852d087212e401785331afe196c19786591e3a231c7a28b1300ba339c693841f1a0d017601780010a12000c6bf80310cb60cbc32c8f1d1e8a0e3c36082051b4900c6000850900060db40178031188a32140d58c751e0a010464a841117c500c6000802f0a12000c1b681a70062316c782804118d610445ef4031834e06f4624402f80060004284836f06da34040178f05008234542088bf4805f000c000836f19120db4680802f19be0f3479d850909720cbc32d865908d211bc65581a318be3c742968d131a3210e42e283b9083e2c4c06c8d7e805f0d5c00040038002000c01780311e96000479d8cdf0a4631f40d28c52806300bc00180af02ca00042848ed70a660184017c001000614240b28b5d18960232001c02f079a196c000832f0cb214240018f1d1e7614b429186570bd200c40df8d131a3217140644031879a17a432b8c89192232647a280c8805f0f3432d8001065e196428480031e3a3cec296852316d22dc45bc8f45077217a432b80a68007000479d8509000600bc5a880770b8a2da428e8b70805f000c01885d70b8a0204000802f1e7500c600180011e760114018805d191100c628e85c11921000e00180011e7600c408e8125191a32240da851d171e3574648412580023cec018811d024a00be28e802e824b000c0d28c6318ce06d46ae8b8a823b0b341628b51169a2da428e822516e20ee410685391505018602e8044806314cc000804500ba3d1a001c0010a120594001803100c2023408e8b5c811b2d445b48ed701190476001803100c22da45a8808d0062000c0308b690b9200042a883cd1e761424197865b0cb2195c78e852d0bca2dc45bc80c98772029e3388b2080c3000425c8551059a0af428c40318002000c79d850b0a66312c28e852300c20dbc018403d87760ee45ec403196ba2d445b88b4d0a8e0ee41068f411c6d000e2a8800300023cec29c80308007000c03983cd00023cec01e8f4b00c20e04234846f0a3a147c29184390102029c0d28c8518fa32641dc841f1625029e234846f0872314c62d83b901922c4a040cc91034a319a030c5d10b6e322428e8c90807b14cc0018073079a0004022850902ca0e0476b805c80070004001803d0972154416682bd040202fc19e405d80e60b3416782c516aa06fc133403d80020dac2a88031879a17aa001c00106a60f341b580730aa23cec28584b9059a0af410085e5000617440df81a518be14b45aa8c2d19be34546898d190652014427783b90a8e17bc1a488e91c71000e000836b079a15442f284b9059a0af4100835300e63cec2858045059e0b1463e8c9119120ca402883b90a8e16dc273834911d22d54133872f185a14b47a18778800300043cd80030002312c0d68f48805f069462f4001800601cc01e83cd06fa000c000811d197d000e01e83cd0752000432d82cd0cb20af40b2800309fa312c65f8b5d1b3600bc0188ce304020e4c02e8ce70c0202f403f405d8cb6196428e84e30a86235a018c03d079a0ea42a18030805f00040018c4b18fa00f41e683a90b6217440188ce28007000402e8b5d0002337c63e8125000200f465f8cdf0006338c63e802f17360f341d4806119ce179405e85bf00ff0ef45e44061800200f466f8003079a06542f5833c805f13ac39484fb024a339c0ca8bc88007000465f84eb007a0f341d481b50062000c5cd8c7d0b62076c01783950f4a1c9c39286b90efe02045e48125032a339c286853480bb059402e806100fe2db42818ed71e8d02360d38b4c80ff))) (q (q (ReplayFast.packedGroup 6 0xe6600186ba816f000c05b435980061a52087c003021d0466001811880f3000c03c434d80063a9a199c0030b350cc60018474865f000c7c2432580063dfa162c0030abd0b0e0018ea08443000c78e40f3800603ca0f6c00309c5007e001801e83cf1274313867483cb1eac2f040a78002029c6108b8f03ce32320f0c0511eb9063e00081b3034e30720afccb10e3104760d9819b18bd03260008b4903c62db2053c0010192029c61a40c983c607845d540a783ca2e1a030c19b03622d32024c001188a30840cf8b50808f05bc0f6403d80060244732401d9d4a25fa00cc0030a0601e2001c00306b2007400c40338236192200cc0a700060d6408e80c88007000c2298046802b13b439e400f816a0c447744003801e0d64030800302be1a24406400f80c2003c26d84cd06660cbc02384af096612ac02480150eee1954019803d017e179c00c83ab0b0500f6007803c8067029c451818f11e5005602384b3002a00ac01987ea831f1a0c4784049801e0122030c00f031e018402384af09560126110804880c301840c7c15f101a1a1c3ff415f814e1f8209fc4990ce9029e053811d801e02be1f78240814f05641ac801d02b20d640aa811c80ff1dec03f81af0366066c72b407f82be06745cc40778a861922037c30f0ced017e1668324807b017c01e8cf907862f3202fc00f0662339c03f8cd88067003c198818f027e00cc67b405d81fa34fc6a4400f80de0d640ab805d00ee003c037835907ca029c02f84790aa200940248807101a1a0c3f0400f801e0176037834c801f003c0378359008e114c3f0400f80ba02bc007880d0d06201a00cc047095e02fc00a80270eee0af4166800103f5003e0378359008e12ac2578077002a003c00c86551c8a1ddc04d802680bb01dc037835909320fc4023805d0586009433c85510c6617aa139cdf11c020694698415f9c8e0684737406f80ee02bc00183a500ee11cc0af848700de02bc34487e105da2ddc13982c5053e0e62139c44504e50b1625487730d921db43ec40af815e01da037c15f08d61a24162815500de05443e3406f827a0554239807704e611342a185eb0006133400783a50ae201bc0c2829f0c1e3af20afc47300ee0d2403b800308d623842a884d502be15c442f80030d5623ca26ac07700060554406447387de01da235c07707d201dc001805f04e611541d2c8070d0220320afc15f12561a3c462415f8d12057a03bcb7b00c2114403b434d82b20d6219ac09d010a033a192c00103f90b3e17181e5027109fe171890683b7155c3554077808e0d6400e8b7a80c30d6400ec077062a08ac0018077062a128403084db09aa007400a810d029619ec05a85a880ef01847ac830f09620c3c030822b00df1f1c3f88db30fb101860a6800300ee018447e8455088e120c198832f105a076c25483cd00dd076e001806100ee13c447e406182aa0182061c7470ed9018603b81db08aa09fc34880c300c22f3c40f8db3110109fe22a82cf0d22055445f41db8d2222a20ecc0fb1705000e0578331003a0054197854307de0df400184a1062a33cc060814a800702bc25180030632056a0c4c3b50e1501de227807682bb0c4c1d24061825e11ca001c3ef000500be2c383c4805b0c541154003866a000c1768b9504fe18f431b802f0cd1000e19a830f04560554030865709b613542668331003a0054007833309be0cbc00c8003053e043412686151e02061c07e827f0c6e18fc7978d61026a0df422d846b01760d3419080c705a20eac0ec81db1a8605745bb8331064a364c6ed8e831b5e35a4742805701a61f9412e80870059000e19a8061099a003c5ca82eb05d2062407e8543000500be22d8f2e800700bc00144fb8c5a17aa19ac335103e04bc23980c31ac218cc18a84a106620cbc27d814b01820df227dc01d002a0534679433584e604f419a88a9088a228c242806109e712a4278c77109df3ae435a44eb89d638ca19ac44f066913ae36984a880c3018427784eb079a055412784cd003a003c0768f0f0482061c2b985a10f9a1f4c0b7822d19ad13be2758155061e12c43ec44eb815e1f82273c2e9097f0c3c25644b185d212b614f832280c30b140aa8060858b0b1444e44779c660e1405283cf1c4511ce32b8b8886b30d643fc446985e615c4333446185e6389a220c16f0472380202fc47d00bd10663b6875508310d660578358883f0a6c18e43358662007400a8335093a189c0838442874708bc10dc1c5014a086a1cfc3d1073d0d661d188b112160a6c17b82d906b204dc364871907b308fc18e43b182860ea6799876c874b1684114411f823e03b21d1c1550ff10e661b282bf06450e4e187822a86b30d643fc437388fa2f3a1acc45506b10d9630782f104f10d767088dff034a34e21acc359059e244a1acc0e309b61354266800f09be039c446860f054209ec0c28b471072055419788b1053608fc79643498a8617aa167c047059e055445880af0d1622e219ec617087d0c6e2ac86aa859f011c26d84d5099a137c347868d015e20e2061c047116209fc45c82cf117e11f444e83d50636030c24184a90ee23ae435a881f029a1f8218dc047116209fc22380c2859f09fc45c80470d1622c2162c3cf114509fe198832f0a860fbc1bc4047858a150c023408d8da20cfa02fc333065e3dca023c0150666) (ReplayFast.packedGroup 6 0x1ad2392c6170a591c462fd851884c70a5c12282628deb15c474b45bd82ce05a42de46df852e11c22fbc5f711821a1445a42ab855611c2369c299053621f235cc16702ca357c6b2819d1acd1a56674807e8cef0bfc43146018bba089a2e5cea9084516f618986008b6705ac0b282ef04e912b625688888083010422584230b66055c2af82b50082200c341822b101116ce2d9815700821a5434188090b77125c009801b005a041c21e845d0b7216fa2d9c29502ae010421186270c6216cc49382f70b96055c0208497001a006c219867701de13ea2d9c295092e003400d86830b7a10cc17b88dd01de354c27d885a83cb0eec0f244fb82d605946d340418d2a01040ab85ba808316cc24c8423001a006c0b281570da60ad41778679008203bc35c404189ae0fc40ab8499099e003400d8165008212d473187b901de13ec13d863500c51b4e1f881570846126426b84cf001a006c0b581650abe1b4c25a87b901de09f431d80628da7157c006801b02d6059431e83c08d7709f431e82748d7318dc317827a8d5f0fd40fb4699991e04e234bc29b0de91a560ab88028b67055c2d9467790b2354c46c41638932058a336c22f06390a1609782848cb71b1c2ef465988fa319230cc22f08e118062d082248427084c1078e4a8baf059c0b483110bad17f634088ba8bef1a443448920895b1a3c449440b8d1e1a2449342858cae0c5476040a78d1622d2013c155014e0a7c01382b50b110a0e2058283050a3762141c28b0506391a205ce7705063792190c5db1c1d068e33f8838814f009c185830f014e225c42d887b02ce05940c7c22d031a05bc6f740a7804e029c0aa830b0f9d029e01382f502aa1f5405387c8823b164c0528eb681db1b3c71040c9848a071436740a7848a0b743278061838a1c24024c6c70ed9009e0c780270caa195c211804910b2216c340884e8093009c0b3816501da154405380c70092018406481a5183903b6013818f0846068c0768635023a195432b81650816249c48788930d0a19c40b783211231102e013818f0846068c0768635023a0a8c32b880909ba135c26784e102ca1a0433f8671111220e40b78321986a176c61c41a3804e0af4191418f804e0af4256411d82ce059464c8c3f033631ba076c16702ca00dc6448c210342311201bc16702ca063c08e8c30804f00340b4801302d6005c01b82ed05a2009401385510cd6026a01bc0ed034605a4009816b064200da076c1a3081603b41ba885310b20ba4211868b109d0dd62a1816702ca01fa076c1a301da059c0b2807f0aa2031c1b783750a860eb42fb89190aae23622fbc5590aaa234a205c169002605ac01bc03705a1068e0d1816702d205ac0b2840b05a103b601280ed1d810d761ae85f71ca6067c6a745d7816a088a2bfcdf9034e38f2076c2e902ce0594190807f0bfa068c0aa837706de0a6400d800d01da175c0b28da31c2a103c70c41a385d217f41908155034615fa0ddcd47033e391a0d1c16702ca175c13981a3037634b22fec1550fa9008e0b4816b05d63a5c01182d08af315e41798e968bef06c40cd8d448bdf16f42e589268b7f137426b86790b7e19d22f6c8bb116a19fc46045e182ce05947008e47033e01f46a3457f82ca15fc14c82eb1c02175e0b787c88ba31874148424187d609022e5c6871231171612285f68b7f0c4c2d445bd8d061a3449045bb8d1a1fea211c15702b2108a2d3c62708e5108e21187d510061f74240c6030a31108e22885a7001a006c0ab80ed0b7616f423d801301ce135c0ac876d0fba1b1c17d8eb90f620fb425a826d0902125c4048143028a1fb477287e70842108c6dc83bd0ce516f6073847b09ae004c0ac876d0fba1b1c17d8eb907da12d46de8481092e05143f38ee5077636ea2ddc15702a61f0a2dcc3eb096916de23d843307ca15bc74f459b852a1624176859a8b6b0e146bc45a782ae1f522c4c55f0faa15fe2bf85a70fba162476086570caa16ce4048683100516262c4801b001a157c07680130b66202418a81070f86059c0738db31b5636743f6828b0c4e36da2d9c5a70fba09142c485b30f9e0c443418803186617ec749815a8b6719bc2d38205062e169c3ee868902a61fd22d3c589003600342af80ed02ce0c8c18587cf01ce06346d5459b8faa0a5c3ee45898532157c3ea457f8abe1f540b381650532311c611819b18e1157e006801b02d6059407782748ab712647b84547891212542498b1c8a5b0a5c67045278aba149c77b845b08ce3b6c15c854e8a4f0ad41608edb08be153a28cc297198d0f261e883c882670b5411f8c92805704c4099801f00563e1a289c4a30a2636144c6451387a60f544c34079845201e4111450d83da11d428e83788a0b08a45fb80b689fb193438544d589aa1b1a271c1d71ac5137e31285a51c0d136e30b83688033073c1118ebf003207ea26aceb91c6503ce24c847b0cf203cc77b44199b3238ca0fbc0e7083107d60fa81f705a10a0e14382831ca90a166f282851ba91336334845b08c619e4760811889670bc43078c14895f12e46c583ac89570bcc3a683ff1db615940f640f38a4a3b6c2a480f288eb152429381ec88e711442a1864088d70fd4241842a84d3122413484a8807f00fc28083410a0a19b2001c00314ed114e00188128787000c65b43a5800632ea054c0030151)) (q (ReplayFast.packedGroup 6 0x3400d805d00461e5400b85cb006e0c64369802b029a178400987288057008c00d879506321b4c006805d006e05342f08727002718d424e85be801b008c00d8795002e00340b4801302d608e4119823f10e6214c189802b0e59017600d801700461e5401b816702d205ac0b28695047208cc11f8f9310e6214c189872c806f008c00d8795002e172c18c84dd02b6175c0384023806e1f7400b86550f66008c18f80c703761c4c2cd403782aa005c00d88b502ce05940ab807d006e045c3dc805d107e08ec0b787890516372a02ec0170036059c0b4816505e615e40fd87870196017201bc1bb0e261b4a013c5930435006e0b38165033a00dc09380170dea009c00d82a480831134704401b802e003400d816b02ca183c17883c0806f010400b86f5004e1f7400b86f50b9600dc0b381650472026a01bc16702ca00dc04d404182ca059c020809b8a861e22020c0170dea055c01b8239002e1bd4013816b02ca12cc43e816f008206940d385431a6d01060b381651a5a06fc2a18dfa806f009c41f884f04661a2441b85bd10b5005e00b8155002e009c1758e970aa2009439780a70346026c2c48543006e0102053c159002d026e04d80170f66004c0aa80c70376009c1758323061a006c083816702ca01fc14182990c5a3af43ea409b802e1ecc0b381650826005c01382eb1d2e1544012872f0a86102c0d14041863e008a00bc09b002e029c02080bb02ce059403f8115107e08ec2a188b4822b108c177855e8177055c053c16702ca0a1400bc017082209cc2de80a6802f026c00b823310ee1a3c39a4017813622ec3ee81570f7209cc0a68245115a19dc173816910c60594116883f0c9a004c00d80171036122408a86c70f4e36542ea808503f607fc15a8551045619844528111113e02ec12e80fb014a35d208aceb90e1208240a2409b833e047c04d816702ca0454313825b014e150c3c48123089a0a94138864084b7189c211844b054216ea08ac25b033e0a8408a425b8136003400d80ee833f059c0b2807f033e150c270419f823e127431383750b7d06762a1807e823f047c0ce842305421e8c3ee419d823e026c0b3816504d61e24091825b04e5047e26b80131dca047c0b3816500fe067c1ae826b02ce004c00d816508a204446e6829b114a10846e5819d1ba90d760b3816500fe0d742a185ed02ce059403f81bb08a239b41b78543093216fc3168e6686bb059c0b2828584d601fa08fc16702ca047c03f815304d7150c053419f82ce05947028e49033a39a208fc09b023e054c139411f801a006c142826b023d045621182728137059c009801b02ca067c04d8273022a0ad41158111021a35841ae811b0c6a1e221aec16702ca01fc316827b0da638042078dac822b004c00d8285020e0d743698117022a06ea1aec16b02ca1d9204dc19f02ce05a4009801b02ca108c1ae82a1020e043424d8cf3089613842198041013613ec177863b03f6104e063878881371374267800d002e160c04d8783107e1eac6b6435d8846067c0b38013003605ac0b2807f04ea09ec2d982b50c7218b40208d5709c20d74219849b092e04421aec00d002e026c3c186b8833f067c0b2816700fe0d74208c423049e1efa1aec16502ce067c3c4807f19de09cc0b3816500fe0a8412dc0c10efd067e0b3819f0c7e18cc141419f82ce059412d8db11c1239340cf819d1a9639b431d836f1d1a104c73d425b82ce059412d8da11b5206746d6863b0c6a150c208425b82ca0d746e5825b051718d40b281671bde0a2c709425b82ca38043e0827b1c22096c256435d86ba1f04207c16504f6103c12e84ad884612b23e0c1670c5a0a0a207c1671ca6067473a435d82ce059420787c10c760d723e0c25d0f7f1ee43df88030d1e01043fa47bf85421e8c25647b98fba0a8443e441182d6059405385ed084612646be827c881f10441b7863b081e3a02256c4ad10f919de17b86768f6705a40b28f53004d1eae45d855911351e8e2e580408f2b0c64270c4e10b9617b2259c2a109651dfe009801b0efe056a394c691104a23d42fb88888e4f22d447c888f105217de16a872689c3137426b84cf09c217dc39488ac8f230a746a94729922a1a1c41c41a38e52137426b84cf09c224540d1890e814f137426b84cf09c2029c456880f121d1e2e04589b50bbd1e1e45a88ad07aa226a3c1c83f0116226a3c0c497089610ca3bfccf301a9029e3bf868f014d1dfe45d8691123109ce1398bfa8e531ca4493868512311ca63458681124117f622884328abf157c211440b853e108a139c40b0bfa23020ddc16702ca09cc39481ba8ef70bb405445b99c861e8c33a43b38bd215242f540d3892e16e2001c17d000501660698f3f00b109be13783b28eef002c003810c826304c416182ba8ed31a2434089828e5701141d6413b81c604ea235c2a106c9098616a826083eb111c2354001800207d238ec23117491c4e178872a857b176c688405f857a017a0eec2e303b907a617181e881a31c74068426185ee0982246c48d0e251d5615f8d4c84a3173c128474b85ce30ea108c2ff04211cf61798b3e8e6b010443746f585e61bd2398c09716811cbe0b4816b0cae0c3c168472d8caa328a2f7c31305a117b62f785ec8e5705ac0b28eee8e53059c0b28273033606c469e40238046009a393c2fb1952) (ReplayFast.packedGroup 6 0x358430b825d094e0ccc3f4814f1141104e1938329197a33742848c51034230a2162cee506a201a406a428384d622dc1c988fb0506185c158882b029e1ff2158c1a709060cb419484128507069c13588b7072623ec241832906563584037882b0b0e06b435a88eb094e0a0a145c6a5079509ae17b81a70d221a2416c832d06560a2c13584231246202c270889907321db407384a50d8e1b2c38686fd09da0ac421985fb08d20a5c16244e1889e2dac164860f054200ac217c6290c89108e145826b034e1a44313831f0ffa113c21788910c1e108a217c28b034e1a44135831f04560c4c43a802d10560e6425381ed11d50c7e1158313056a00b431384dd16760c7c1cc876d088a1b2c2768543198210ca18fc1a7110a205c4308883079e07b2135c1a70d221a3c135831e8517069c347869105160c7c48d88ff100a111c1cc8483112a0a840d6882f017618445d4428b834e1a44344832d06520a2c47d89230906111c1cc8891179e0b2423e88d5035a20ac6b0867b0c2e152421480a70eb20ffc36485df10a90a2e0d3868906ba0a2c21784d709c2212c3b684690d9617ec276843289c310bc22381a6885f13740d3832509060e6441d83ff01761382192c399110d0a2e26e842f09ae221c26e81a709060a2c1928d6109c306b440b4325834e0c9c19683290c2e1884312842900561d6419286648517069c241832d065211f444185df035a1b1c145881689bb19545e782c905e2183c22e845b0ad2157426680a7057e17e433a859d0055135e0d3840b034e111c443849f85423092217c42f0fde1db436584ed086617ec32c8ba9119a0a546a9442f834e111c1ccc76d01ce1b2c276839886bb069c1968903088e127c42e835d11be11f42b78bcf085e199224fc32d08d22d1c217c5fb03ee22621aec3270656022c2ef86cd0d961cfc27683a10732154407382c911310a2e1458d6084d709ac48d41bb8c52188c00d41a786ba069c21788af0376245c3278327065a0cac34186871222242424f88cf0e1a1b1c39c874f09ae222c1648b470aa2214404583a089af069c710885108d212ae2fd8432893f069c0dd8917085e22bc34389090d0624441ae864f065a0cac23e856f179e199444585fb0e1a127a1aec1a703760d7448b442f834e10ba24fc74f086506ee26b81a70376244424f88f70956209c2478db3035a222c222860f0c8a0a843fb44d7834e127c47b84ab104e123c19683290c2e104a267c22f0dbd12d666d85188957069c25544ad80623cda255c14d0fed127e313849d034e19e415a830f062622bc438849f034e358441381bb122219a423e88cf0cce069c0dd89110aa21e2c42884691212239c1e88272893f069c313849d0cf20c3c45781bb122217ec28c860f111511d62cc85268377069c47381bb062a128433c8ef70c2e189c2c3847511ed06ee0d3882711ce069c24f88af05f61934196832b09261c2c0dd86d51c6621c418981a7045603ec47b449f8c9a069c196832b072623dc24f8827091e1c2c36a86b4893f069c1c988f70cf635842c3861711ce11d6326832d06520cac245870f08ea1a9407a88d1079511d6326832d06520cac3ad4433864e0cb4073841a885f05543fb44238542191201bc49f006e052a209c0fb0d6a3c2c21741158a86192408a8f0e86eb1a241ba4411888e238a207c80b0726102e22387ee878f0c5411588e2878738cc43243c1888e208a1d2c447114d0e66193832d082d0dd634288b686bb1244473434d91fe0e4c45e426b8c4e12740d3891106520cac7b881e71ac223bc43c826b0b0e20bc24280a507963be40a2433386520cac24283c4866316740f3432f86520cac1e983c4864b17ec3a8431f8d1e1a2449442c584be05bc42e42c387a62282145c7570c2e10a200ac327065a0cac00a428581ce105a12ec32d0652097200ac39d002a105a141cef9078909ce18281ec84e3179c303807084d70be417d881484bb06746c141ed814a07b2079c31301e5069e0a981a684b715bc78741a7834e055c3e241ff88f612d20dfc14f1015069e0d38451037e0fb413641ed86520cac24983c7028906fe0df8157101506fe228815702b2069c0df87e30c9e0cb419584950e1a1b1c0f687fd0d0e1f7a0f6cb3b0b6e0b4c43441bf83da12543278329065606fc2c583d1078a06743a241ed834e12543278157065a0cac3fe8e450e1a196c3e541bf82ae1fa20ddc32d0656116436e8142834f055c0df81ed05f60cb419581bb09fa1b540a181a70d06202a0d3c1a701f61fba0f6c15902ae1f7a0dfc157100906ee24987e8834f08ac18987d1034e1fa20d6c32d065203ec215875d0dba1ad20d3c1a709260cb419584fc834f1b5471941a5835a15fa05bc0b70295034e22580d28347073c617419f839e057409a80bf0c4a188404d8200833b0cac196870a82d715cc76941698ae2179a0b3c6350cf1059614f80f0826302d4113400d801a1dea093c00d0261048e0068474823f00342864119801a12aa079c00d01e500f6006803c822b00341e1410f801a0e92054c00d0151041e0068398816f003405b40bb801a043a053c00d0231026e006834c80e30034199405d801a0cc201bc00d065d00ae006832480470034162401f801a0b0a00dc00d03d9005e006801e800300040c240138342377a006c00d006e005c1508712801b))))) (q (q (q (ReplayFast.packedGroup 6 0xb2426247278d221a2436989ac8e27177c4a1470f94e61a0453a46fb8d162b4a37aca750d0a29c210ec6ab07de150c10e40ed81da00b4374c769130903b64bc897b12b200b44c2864f0d0a260436980ed128d1b4e2b8834987de0d22076c08b01d91ae6344868f005a26ba350c2c916d6183c2b4855d005606ec29b844d0c8103b617f81c505c603b44b482c90aa207343a086e91eed03b6171824501d91a7e569868515ad110e5b5861100350ff6185829f07fa361c3cd84430c6e10ea34dc49d0b7116a634d80fc8a630d3c29d8530833306642d445318c5214c234dcd431c960684742419983a6066234ac45b1db1143679b850d0b5119de100846f0af518e60dd86448c67331c4b941a5834a382472681a11d11181666389768bdb188c2f6450f8a1e0802260c667098219122f6c6290c6217b22f8c56509850de61bc83810bdf00ec76e45ed8792199a2f0c1cf05d638b476945d7898e35ba2e5c5e9076616ba133c5f104cd09364b3868112c9004618582eb1e4604940088ec71d8a2f7411040118616073c5e98f23002209322dfc685127916f60dd864888df080428181fa87fb11bc1fe82d08b7724f4345893e8b6f13543b645b39d5e30122cdcad50d022b5a2c5caa50d022a8a2c4c33108ea006a2c1c5830d221a243478b368b07160c340868515e1160e579868b15e915fe01d83808af317a42f38537013515de308853d0c95157e0e9801a8a9f0f24164453f8b0e153a295c76d1399149e3b68aa48a2b1db45654033889e00cc5b3450d83a60802284c657039e17ba282c1170c9113ee3478b0a89a7134c78044d788ba1e5a13ac27d0c6209d2262c29712ed130e29d8541003502de18880b68983188c1e444598202116225ec5711d7d12ae4f2868113c50e6e1c28f6f073512962d0883488b303fc00b443392821a0449f44239dce1a0434289aa8837029c2ce806e882b01c42f340dd81ba088a209c32913b9104613f8a2883470bcc2b881a308d1103e2d085271ee2116c09a86250c4205e40158c4e88170ffc0534179814e381a0bbc17702f20d321efc3ff0cf60f7c6b043eb87fe04643a681070c4a381a1efc621020d0f262bb856500350f1e1e386910d122cb21e3cae50d0a2ba21e1c58d07910936763824c87830b7c09c43a58bf6106a1bace3315b101662448058869b0d341ba4059890a27ba00ac01500b1001600a8004873300543504375802a13121aec0150ef10d3600a869e8667005434d416387d6058a197c2fb05f2270a196ce33132502663018c0480bf0c44097857305de073c0bd87750e92017c04c8071048e1412195c47907be058a194c1ed15b10c9e347897c864b1a2c3478ae4863f1a044d142c58d021a3c57442c395ce1a2459742b18d0a2cba141c5510f1509de312813e840f1b5436b869d0e0a081a0f6c49303d909ce0c6829b0466391a135c5590f15097601185ea83e30a1c61941ed8b1a02947198ef9079106fe2ef80e7048a05bc14c86fa835b0bb4164860f0aa209dc0b681f0834f121c0cec3cf029f0e1471980a50b26388a086c2a11469037606e806b021902b62928f370591019e29582c480bb14fc2f5401580ce069c00a8681100a055402e4015802a01740aa880a80cf017400a82ed00ce1b2c36486d109da1dcc0a7819d015a237c23e8bcf0cd212ac44c40ad834e0f540568155081d067602e801500ce1b440a786cb09da197413581a709860c9c19684bd12461a4c1ae87bd0f32067444c860509c2103c20a419d834e0e64219840f0bf63c420a7c1a7065a0cac327848708b1019e02e8015034e0c9c195876d00ce2264164829f179e183c2a8847d11be177c42e857107fe159449183d507361cec3b980ad088a111c32281bb120502b60d384a9091206fc419406780ba069c342806702aa1ff2033c1a706560cb4243864f0e1a1ce43b6805d064e396c03384a709ae02b41cd8551059205543eb40ad8fc6138444140679cb6069c195832d090e193c386874f064e10542fd846900ce05543f140678bbe05543e5405d802a09ac0d388c30c9e121c3408375117a017445383a50c3a097202ec32b065a1c3436387df0eda138443f401584d6019c00a83930456067417a831304e621940f688a0802b069c033868b04d606b418780ad069a053c1928bcf05920a7c307884308b611f402e8503119a0ffc13d83d51096038c0458014829f09ac03381a7029e06b2056c26b00ce069c34581ad015a053e0aa840a815b069c05683d507a623bc464847d07322f3c44240ad835a0a0c0a781a7015a12a430b877100de1d0c2c3832f078506b6141814f114e20740d683a5034d0a0e0a781a71ac2185c0a888a704e60e9405642738586069a056c1a7065a0ca40568428829f053c0d3419d872600b440e406784d6069c033814f8906122424283c7103a0e4c4114067850609ac033819d029e0ab4326826b083a0c7c1a6414f84d619bc1418067033a193434987bb0f1e069c1e1814f04e620bc26e83c10732205a139c1a7098206b435a82b1094e1b6413986a50a2a0cca1e1c1a711c6208420881ac833b0cb419584590dba06741c9822b103a228418983c2833b0cac19684590dba053c35a881d02aa1f120a7c8a702aa1fba033c02d1ac210b405d862500ce15041628413029e0544453414f834e06743a2867b0b0e) (q (ReplayFast.packedGroup 6 0x4f424c83131ef23db433c89991342042c31083d101f617dc6ed8975018a032c17780188fe325940f689988fdf38cc4cb47ed8d6a25ba19dc33b12b11fae313813e8fd3054c49f47e782a624ca3f2c15312691f8e3ef8985135a1f8634689ae8fbf1f7c33f868713051f7e4c0868313551f7629e801a8bdb2b3c3488afe89f713ec2f646bd83aa005a230c47508c211a41ff840b08b61af23ecc0d5018a17aa3ebcebb0cdb0b5c17c866c8fab1aac58947d39de62782192c32515cd1f461718559038a08b43d947cf9ac2188433d859d01360d223e6c2eb17291f2e2d080ae89d70f3c27547c98d562b623dbc2c515cd1d6e36d87b717c11c9e4e3823d13611bee18a80dd01a91af630386750b3a006a106c0bb0ada14f42f580cb0419133617786570c1e0b241ff85650999057632b8313048e073c177815d1c8202c4093801f0f3a114a0cfc2eb033d1ae616b82d5144518ee3558b16808f08ec0234485834e2b62076c74900e101260768049090a25e43448f79132118161a48539076615a401581bb0c0e1902300c2fd05f627b22f6c6fb15a914a60b7823b0aaa3832242c485009226341c986851321121607684a5009226443278681131e068c176808112923bac4b58ccb052a05bc181824512d603c4156c0e7055903661ea83cf0eb61a24590404980920364242802d097b12f43488685130912f64d686891301121e016877a890b054402441cd839a28c43478a56839b1a243408a2e81b301240768151094a0734076804901b20544344860081b30c4405a8bad020a040c0a884a501b225544c287270d710366344876901b2251a1fec071015d0cf6242848715c1036600f84bc809303b402480d912661a243488941094a24f206cc04901da0e4c185843312821974176864f0d0a0c8c49e8295053e05940d180d912621f24665830301ce09140b782ad83ba368206cc3cf126d01260768f79091203b402480d9084626b4348898506160bb4258832312ee0a54180824505be1db407386050d8e1b2c2fd8eb90dfa1134334814304be117422d80f502de10f42f6895481b303640e6c9850d1e26bc07681a312aa0d24156899a81b303b43e180d912aa022c2ef86cd0e7e02044bb81cd05da332c35e41cd92aa26bc2ac81cd133503660e7857f01b20bac4d78295053e1bfc4bb404981da193c34483090d0a0124211898105da0c2c19184b1052a25cc1228c590c660b7c3b685fb0d8e19a475c870908b610c40e1809d04460ff4294822880931a240768049067a251c300c349055a25ea19ec0ed0d02020419e83cf1332252c1768eeb052a1e5476887cc867b03b404084890d020cf425484450f921f2c1768ccb18561802318c6c90bbd18061768eeb182610c407a809d0c6215a42ae81bb087e135c3cd86690c0218ec2d446319ebe3bf431884d68f9b0b8c4b6824501ce3d5a3e5c68101da02043e4821d13311f264a9894505da332c07883ef0a86039c6d780fd036636fa19ec7730d9202042ef876d1289012602481a30ed1012634084890afe266404083cf12ea1f24254844500920c2475c87b1182610c407a809d1e4604942c3879b067a19ca3e4c30b039e1dc43b98eb90d9210c41e0809d010a2f4c00385e08f8f177c4a847c587f6282a3e1c3cf13351f063e08a310d2229523e0c6890d0a28b229cc59f0a711efe2cf80ae849b0f3c12647bb816202cc00b47878f0e1a243488a028f0f278434289e4895712ac344868f14091af60b783ef01f915fe1768eeb0616073c2348571185e15c435e424d87aa27ca0a7c2ff031a085a076c0ed0726053c12689670d0a258a126c57f049a053e07683930f0e053c4c8478781da0e4c0a780ed0f0e05444a047878f0e053c4d681ed13351e1e07683930afe1e1a3c7ceb90f1d1ee67198ab68f0f1e1c0a780ed072626423c3c0ed07261e1c21147b38bbe022c5da425585ca156432685df01161b1c3668b630e121b9412a478781da0e4c3c3815108651e1e076814f07261cdc4cd474f85ce3c342ea80e3010a09e464182008e6f1d3c0ce4477879e1d1a0cec48908ed053e0a78685131a19bc2bf8681131e053e076819d02a2121c34284a3132e36140a7893c833b0674337857f889a15fa0cec78703391c8639b834a833b121c340866f133206742194307860e193c68f42ad8aa21aaa109c7431d720e141e28343087210fc1f980f50e1a0ab40a1420d8ada1c82105c20b0426364c1068d8c8f57154c2ab89528f4703146c7479985da183c1648b4709620a7c15f88468a7314e42f447978bbe26ea3cac5df129515fe2a183ef069202bc2b484d9023e048c2bf83408f1f266c4b38e331281082e7438e5d0416365a3c3c15101d913ee34884fa8f070bcc2f6477f8c9a0cfa000c5030001106e268841a82cb0a8c0b2477b8b063c2225ec2f30979068e5a381a281a30b5c068411f8a92047a3bcc2f905fa0bec4e5476585f20bec4e3475d848a17ec14a8c328eb70f3c1ea8adc8eaf1d5c56983cf15b91d5e1e983d515991d3e2c380ae8e8b14642a18cc08e832b843408ade8e77177c518433b83da25ea076c0ed1eb10ce619d833906991ca6242848913b503b607687290d711cd6344872f8d1e26ba396c23306391ca6076802d0d12259c0768689005a2644076802d0d121c9c4cd82f912aa1aac117855108e2) (ReplayFast.packedGroup 6 0x7744a687eb0896189c0698587129611741c284931c66029421c86d906860a2a0eec2db05f208cc0b2c6970d6902264a380891265032e00a8153002a0044065898312a625944c7893f05f6058e117829b08e1032e0b180cb12f225244ad8935132208bc0ee40cb9d52032c499892d128224bc4988779038a08bc0b240cb9d52032c4ac894309aa255a065cea9019625dc4b48945045e009c4b640cb819608cc16a8305053a0c7438b87191d721b24719879482c711ec0b141dd804e261a0b2c64f03d1032e4a380898bbe1b1c75c80879c6625ea01fceb91c66266200ac01103ba032c00a857f134e083c1758eeb052a171200ac1dd02a2258449d8305131600fc4d381dd01960bac3f9816512e20a7c27384b113520afc16082e7092a26541c28e330b2602945db86d50db21b243d486a5027204dc3a783cb0112021c07c801482cb258449d864d05c209140b289a9092a180c4ca83851c66164c36a84190d921ea41e08397180905964b0893b060a0bac1878393172a267442b810b0f3e0a5435a82071ab500fe4b081dd0022032c0a8893b007e2d1c4b8403f8eda00fc36340cb83ba032c0b2820f810225c20d6c339073905964c58165129e3c844d3416583ba054406581dd00220bb4775824f129e24ec2078ccb13520c040b782450c9e0a540b282ac81970774065894f12c207140ee898b060a095c4b882e9053e12c45ca82bf1352022c2ef82e30c9e125436386cd1d721ec438486e5182610c40d68289134e19cc2ac820f0f65095e16e81c5045a05bc0458ba10bbd0776008897f067607740d18a45178e269a0eec33b12fe262c008894f04ae10b44d481dd12e217bc32785df0da22654248833f07ea1a844ce41dd848a0a5c21681dd1351095e4a7897f1316004449d85f713521a0c4d3825712e20b245e785690aba117422d85df0d8e3ae460980f510ae06ec226843c84af25fc4a785f71352095c4c541dd8c9e0bdc0ee84708bef0cec3e580108bdf1a0c4d344d585f61e4219dc97f131600444b0833b134e1354135894f0f9e2f1a26ac97f05b624ec4b089951c663ae438b897f05f2301c396415f85f20a5c122815f0cd90cee4bf898b0022135417c822f0bde26a4327833b045e071417c81e88bdf137436f897083d3022c0f4847089ab253c5a384690e2225c219dc97105230a0c164403f9d7238cc4ca402f89aa177a008c02f007e26944c58291067625841858151096224ec4b8876d18b20c046d989950d8e267424983df1d723de44a78145013a004219dc151134a0cec49d43df8aae022c2ef8e1f073d0a4601f897f134a00bc148815b0b020bcc6b0867b015a0f7c31289711e6e31a428c40ad8cf635840978b7306b202b2148c03f131626944a785570521160634389a8807f056401f40f39b6624f201fc02f007e03cc4c6898112a21604754897305ee0a5c3e384710d8e08bc75c896302a63de449e86b5133d16060798951130226344d68ea912e6095e17e879081e7095c079894712f209fc4ac40f384ae03cc4a4895b1d5225ac297c29718da19b2079c2571d5203cc4a18945046e0be41a042ab852e3c5a079c25704fe155c4ae80f30e25095e12b8979128e155c2ef808b0d9a1cfc1cf897a84af095c754896b02a624d434389911ef20c4c6ab87251311095e75481530d0e095c11e892d128a25547bc8313129a1c946ab42578d0e054c7548257125a25144aa8f790bee253212bc1531d52155c16b82570f663c9c15542579d5214bc2c08f6d1ef20c4c2d18d57014e18340788c2b05ae0bec18e87ed04ae2e322c0c5570d0e177c04586cd0e7e0e7c4cd452f8c621c62079c6cd01160e141e88dfc807f00bc079803f1302258c17c82331d5225cc1a0c29d05aa3c5a105c153128100fe0178ea91d3600fc2fd89790a3225aa08fce33130d03ce01782f308f619a42fd80f313023aa44b9829d0c6503ce01782f301e600fc4bc8687132100fe017873d08f60bcc76d866909fe054c3fc811f0bde00fc1a083ed0012001c095411f8ff211ec3a6811905e63b6c2b2866909fe0fb422884c30fea047c1bc80c1018e14bc3f887f70b021f8c1ca820a8ff7039c4b447f988f61d3408c82f31db6159433484ff039e2dfc1f684ff08a2130c3fa811f06f2030429782268fef256434389668feb0e0c290837a8fe308d411f89588fc739e42e085d31cfe147473e473d805e0bcc23d86690bf61cf40798ea902fe1f8c3f781ed0a3224ca3f7c51912f51f8e49881ed12d905fe4ac851912ad032e0a8893a805f05fc4d3898b134a154c065867f135200bc4a782918116177c366873f073e2652017c393133a0c3c4d282eb02a212c4191893b12e20a5424786b5048a265436c86dd05220e141e8877f0d4a185c212802f00dd0cee0f6899482ff0564065c7e31e0e032c0bf87e702fe26044bc833b0c9a3de44bd897d070a124c3d5c6b50daa0fd4385417f8d1a05fc0a9893c82ff26340bf89510ab225443d58f790f16258a3d5c99f0d6a1b5436487c682ff0b6c0bf89630fde1a6617b8eb90e2e14b614d872c82ff126418981cf1ef23db42d18679133e029c30b86b50a5a1b544b986c905de05fc34c40cb9e0e1fa44c187e31356263c06584c912a61eac11e8999027a07b44b28f791342042c07d8de08197260c3f18f07135608fc4c789ab0fe2))) (q (q (ReplayFast.packedGroup 6 0x2941e140e981d203ac00b410d8022053412a810d15da277c5758aef15b619341c281ed092629bc7bc87ab15c5043612a8011029a09dc0868b3313f62cc458c864d070a124c0998a8d1ef21eac592413396320b64069410d829a340c13381ed193e1dec32b83130d1a08ac59386b50daa1b247558eb5010a038c15d813315861dd4086871f06b215ec268875482671ad475c871705f604ca13bc845051209dc1898279149e27ec2ef86c71d7208ac656427984ce0f7c68642678d1a2c6a12ac011029a09544ef8aeb15de2b6c0f683df14de28ac0908f79153e36cc57142558022053412a8b3313fe36242a38b1d07be294c13c8ac50c1e0a841ff82c90aca099c594844f0c7109e617983ff04ce1db428c8b290d8e17ec2278eb90cd2199c0a1845d08b6159407a81bb08790956008814d04aa09e44fd8b1902422b043b686c71d7238cc5468f791b662c9213cc25505b200440a682ad024227443b686c90e320ce409089d1138a0be411b8c9282430bcc16484cd0c1e0a842b282bf04f2102c0908644855b095400882ad06730c4c1f5845b1ed619e42d1840a855b0bec15681e7093a08ac313844f0b0e0afc19c81ed07a2124c10986c71d6a1db4071846b14c10ce616c8a81046e0ce43648719063a0a5414b86450c1e2ac219cceb50eda038c2358ab0855b0ce40f68a850d6a36cc36a82ad14c10ce658886b51b661b5455882ad8d9213341508eb5057e0a2e071836484ab00440a68255149e27ec58c85df0d8e3ae47198a8d1ef232b212ac011029a0ab41458f7904a90ab64dc83df13e1095616c82fb055a0f7c12a8a46855b29040fe8b1085170a2c13f83df15010a2e52081ed14210a2659a868d166509de13b8a4f0f162a3213bc68d14a209fc547426b889e2dac30782a1085e153a133c2d904ab1ad475c871705360f62105c45d0aca0f24331840b0bf1081e4ff8a5303fb36442ef41e9811628aa0eec08b129506b62d081350c4a1e3206dc47508163582046ce2107ea0232044c61d1325005630e89a0802300440ac8014807f071412a4011802a0044044803f01b639144c1855b130a0fc40a98933027e06b44b480af0b0e01c45b5817d82fa25f20d6c2990b89036e2ad8e4501b607744c740db81b61a0c06d864d07e204fc0a9855b133625041c28493035a02bc0388b6b0f56268a0d6c29b040d036e1f8813f02a6156c72289af127e0a6c06d80af0b0e01c45b5817f934205f63ad86b481b725d4152820f1342112c2a18266807f00540088089007e25e44c380db0fc904fe29e856d0bd5036e722898f05b6256c069c6991c65026e17c852c807f00540088089007e1f9c04d89851c8a260c1738959092a25ec1c28593176e38cc20c86170daa1b243d485d508e60e5c63f40cb8c0607da04dc7e71c8a260c17383f112b2032c4bd80db0aa215b42b0809b014e07a415f8d56807f005400880891c8a04fc0698e4502fa0a6c01f417d8d06259201fc2fd1c8a1a0c01f413f87e204fc1058e450196036c2b68561013609ac05d80a705b609dc49789370c122dac424823305f20a6c49c83f3063a122c354877e827f0fc409f829b12ce08cc14482db05f604f4145413f8512032c06d856d0ac2026c0d680a712ba04fc24985db02fa18245b5884912be0fcc35a86dd0efd05f61528c3d02fd036e06585e70bd6166429e80a70036355c15f82b5058207f4287817d0c12212406d845d04f218fc77841ad893216e4065828905b604f42a8856d0ac2026c053813f1aae06b415f8b6b03d2042c4c980fb0466356a145c31d0f1e1c5a144c2fb1c8a259416c823313321a5c71942778ada02ec4988f270b8909ae4d780bb127d06b616d81ad098a0b6c0d682078b8a25da0d6c5610ada154432b84990196029c6b5809b057e07a40d6896c83d319341c284931c661b543d4870b0cc20fcc2fd85f8835b180c3f7411f96fe0e0a01fc2d904660c7401f871681a71a0c3f44089802a0044044855b01a625e44c8811f01a625e42ad81530c023aa44b5894905ae1db436487190472324a069c153035a251c49980d3130615642ef808b0d9a1b445b1873f040e25ea069c55b130a054c49984950c9e11ec06985df12fa1b443b3897a835b156c0d6895503d21a0c4a941e9835a11ec75480d3128a25342ad895502a624b424a864f07ea1db4368833f129506b60f4826b0d060bf43278153100224fc2ef808b092a1b1c36686d11d721ec439f8c13086203d4029827708ba116c4cc833f070a027c1fa83f907ee2684225843d0c2e19cc2c8858f077a06b213bc153127e125432780d313421d9c4cc426b83d20bf40a9847b1d52034c1358791126109ae75482fd0c9e12542ef86d10f2225b43b3896e841f09142e841e982a6156c4a085df01161b34368873f0f5e07a44d785590b2a266c103c38509260e84204877e83d3156c2ef86c71d72054c4a082fb07e211ec4cd8493028a02740f4879112ed07a617886691db6184c3058071005617a42918226823f1a0c4c740cb8b3a09da044c0150022032c044811f12f207763418990823f004400a80cb0112077404487d1023d07764ac868312cd047e4a3868312a902260a9864d011225e44a4895b126a047c36d80d1014a261a044c08912861c4c49785590d8e022c75c8b630d6a17ec2d3895e8113022424c826b125a) (ReplayFast.packedGroup 6 0x183c333867b179612b2205c14d0815037e23f80de8817102c217c6910d1e26aa205c20d029a1a3c1f582f912a608cc14d8471131d0fae1f480bb0a7a0e5e2b585ea86330fac0a683190d120e5c25e440985de15cc1f48e251e6217ac0e985370b5d0fae0a6873487b3111c3a343c18d220f021e4c4770bbd0f063448a94874b1a3c54943a18d121a3c565439d8d1e2b1a1cbc4dd168e0dcc164896712aa0a0c4c8438f87d2025c2b9872b0e610d661828e2e86770fbc605428b87de3ab2144c3e90b0909e61038e010a6610046e38b6e841303ec5f88140822309140c686b501f62fc2005c00b000e04420f7c2451df502b65a380ac827704ec11f8233151904ee537823515d504361798655062a12846b0840b0aca074c2fa80bf040102ae05586d3015607e40088155021902ae055813b05e22cec055813b093e00420a3c2a1175104ee055827902aa051c515813b04a6082209dc27902aa051c515813b146d051e055827902aa051c54f81ef04a60ab45308ac504722ac4013828883df09e40aa8a9f02762aa20e3c2dd038a0a2a0a3c279029a0b74055827902aa051c32781c708fa15bc12986650bf60c0c61b81ef14de09140e2816f18b90a7614e8440838f0b7413c815506762b441228c37038d0cee0f78147815609e40aa814708fa15bc33285fb055a146457742ad88fa15bc332860716760ad42ba8475014e2e4400d4147815609e40aa833b081e0ab44ef8ad114de2b6c1828493014a38843638eb90282051c57180f5089e189c115833109ae0afc15a802b1db50ab616e827902aa04ec4f48a7b15f2039c71982ad0da90cee13c815515de04ec58442fd81623e0a13cc0ab04f2396c008427992e225fc055801104e311f42b784b4805715742b4802b03761f12129c47d0ade0fa42ba82710cc90896117834084132874508817185f209e2055c0ab02e22bac0aa89a483d3063454840ab81560534055815102e225fa055c17103d202ac0aa8a2a815708240f4815506e602aa104c1e902aa05c454f82dd02de30dc1228d22840f39bc6f98e0083d3253c0f4815b05da25c40788ccb1ab107a61b98010808f155c2ef808b0d9a1b94023417182e20824582847d179e05c40f48b33149e2b040f7c29d05fa0b5c3b686c90e323c920f4c17104122c1412f8171134a05c41048b05149e2a340f4814d13f507a623e81e9052e2f3c56041e990d619b20b8c1ef040e07bc0b8820904be28da0b8c1ef129e05340f78a1102e2082451b82d913720dcc50e82f9052e0c740f4871683df094c11281ef029a1602129c3190156097c18c80ab08fa2f3c112823d04a60bdc0a6834113a1094e16c823d12c225c417c82aa844b0c64055847d179e0894129823d04930bec1a0422788fa158c7598665066e0e92112c2271ef20bec18c80ab08fa08f416c8bcf044a092478b42ad8d9204da13bc0a50b1a05047658f28844f0c64055847d05b22f3c18c80ab044e097c1244227847a0bec18c80ab063a1c5c113825f862615d412f80a9056e09dc08384e3003509de303843684bf13442d2817884930a5c11242279d721ad4542871d16210896530871d1561082618c838f0155081e3438a5283df1a1c4ff4171846e08bc527413b8156004409d81ef02e2081c14482a10c1e0b242598569057e0b1c124802b00e22e141124207881e04f42ef86c71d72081c218809d041230dc16484b30ad20afc03cc2c7049201e2104c2f71aa5081e562820709c22ca20f7c13b015600441338277052e09142078a5305aa0bdc1a0820f148e113c07385190eda17ec36386cb1d721c0437e8c130862097c07a809d0336373c30b8b6709ae19043cd86650bb6089a09dc0ab002204ec0f7849f14c107be1338a10838f388407386cb0dfa3d5a09dc0110156082409d8171893e287209dc0110156082416c81c7055a193c17c822f038a022c0b882a1059215440f7876f0dce090c353813b06c90ab652982911589082600880ab038e0ab41048a528667091432786c30dc219c43828dc884130a5c122864f05aa0be40a689b90eda1b1c3648eb90e121c64218820906390ab6127817185f208bc0b8428b8b261232144c14d13a109e61198340838f071c508826709ba2982133c2f70f21071e0e3826704ef05344dc426784ce137450e42678eda1b1c0f4ceb91881071e17b822f09ba05c661b847082cb1f5c71940ab815604345688b050d1a2c1a086c0ab002204340a689e8821b02ac5688b0518c202ac008810d067229ec0908aa90b6e2be2086c0ab160a2b4451b823d05ae0bec0868a7b1ef2059457e410d946e1c7457c40ab821a19bc055877a8253115432240ab821a193c008814d02522bac4ef849504ce02ac0b8860f0542095457186b507ea1b74667417185e62a7c61b82451b6630cc57185fb089e19a412a845d08b6045c3c1843c8157081424a8309115628ac0f4855707be3c0c11d82e30d8e1ecc5c68eb9038e05c4609814500a602ac35f80f70665099e0088129029a277c5758a6f03da2b6a094c011029a043417e868713f609e414d81291582183c1508255164a1ad42e886d504861b2413b425585e60952094c2f30a32083c13385fb164a04a408b878309ae19a213cca4f0536354a13bc28b1d69099e1798db30a322c942fd8255889e10bc2604133887e135c0918eda81d7)) (q (ReplayFast.packedGroup 6 0xba425882bf06ca038c35a86d50d9204dc15386d70e0a03ec60f841d02160c141348191031a375414985d90c3a26b2174c43312821e642df42e789ce1302158c42f092909ce25986910fa500c60188155006209cc158879909ce0b8e18f89a085630e94056803104e60b8c0aa82b0859f267c34589a085630b3c17482cf09ce0ac2167c2cf05ce267c0f6899285cf07e44c442e3874a00c413982e302aa267c13f894c85c700c40aa82e285631a2c15842e3815a0e940188273059e0b8c174868b05ce292a174c2e916561a0425f8b2c85cf1c743458b1485c70dcc4c442cf82aa24e2139c27302aa00c2139c03104e601241c9837308450a0e116821a84e7012414f8114842b179c2f48537004500c61d280ad0062085413982cf05ce0b8c14182a106521a3c1198b15014a0a6c50c432985e2183c5a384dd0cce15443c5868914990a0e19482f10c1e2d1c333828312990ca634789a085c70b8c178860f168e199c14189b685cf02b41d28031042a09cc16782e70d1e2c02173c4dd0d122c0a167c9dd159e1cdc56c4273842a00c41d280ad00920a84167881104e50b3e1738049089e12b42708b6b1ef612ac16788110e8206741c281a71c66161c57a86d50af21b2427e87a3080e10d2167c2cf0e810b9e024844f095a1384173868f0d122c3a173c049089e12b4270859a859f069c7198f330e75085601883a5059e08541f4837305ce1a3c58a8e330daa1b2475a80e306522682173c30515b2029471986d90dde0b9a194c2a1025b150c22a807d1d5a19241a8812c85cf11fc18b8a28842b0b3c01883a505ce082c204821485cf2d2c18282e70e8210240528e33039a1b643778317838a08b475842158d121a3c5b58b4b060a082c0e68b23038a08bc0528e3304361b642c386ef042a062c2a183e10a62008c2f142e796d60cc40f380230b32017400d42cf806202b45a582cf13ba0b8e34789f6859f2d2c255820b889a12b209cc5af0a3a17aa018c3a5015a0ca401883c715ca1a3c5958373059217b42a8878b1492082c150899e80630b3c02482e70062160c27d81e70b0e04e4347819d163d04e60ce8adc80630b3c02482e7060a113c1508b6b0caa0bc43078bcf059209ac101864b08c6154401883170f8213dc00d81c50a960b4412181390d121e2c586413995a62bcc045864f05c61b3c09c42e785421e1c26884b2859f0dcc25982cf0d1e0b640698b1e859f11ac1b984b30456189c0f38587056a2bc417389810542113c10186490bf6147456e8e330daa1b243d485d50cc20214167850d14590b3e71986d50d920b3c10d44b38fa61a3c50043298d2212cc19289dd06e60ca42f644b38d161a44259804909aa136c27d81ed15bd136e02482a10d0a1a44307826b040628c413f869e89ab0a843e9878709a3183c10144b38d161a4423583730c4e08ac0f387d3056a260c150844f0c92147456f871d145e025c28644419c662b7221fc43f046e08bc4dd443f93c208c44d9442b93c20f4c4ed43a5887e0e94215815514b110ae05683a5137e122421f82fb0d1e1a243488a6514ce298c1568a5d14b60f3c2158a5f088e0f02215c461140e0ab452d8a5d089e079c313849d0b0e084c32d41d98c3a07621d2c3a502aa10fa1e0c0fb04d10e9621f80ad074a1934347868b0d0227045388a7509b629b407d830107ea111c244814304d21b5436b870b0d4612cc21543a5887e02b422083c1074a27221e0c2a1168e082c1e086f48417183c5e784cd05920ffc22d82bf0aca082c05386430a3a19d2220c43f015a134426a83a594e60e9422084db15121ad407d86d70d4607d41a181628517150c14544db85420cc410181e70b32110a26ac2a10c1e2ea4178860f0cd211f415084d50d220f045098a7d0406177c6c88a8689ab0bc4307866908fa0a845048a7114d21a142ef8a750d8e080c75c8e168407113c10143a5874a29ca268c9c113921a244e584dd0d22271a262c68514e910fe4ab80ad09820ba414f892f087e258c3cc89650d022e544b3443f8d161a144b28967179e0e4c22d843f12be3cbc1fa830101f6136a260c0ad1eb112ce1da8a6a895b189c19881e70a861664221864088ff15cc1a440ad829a02b206dca730d1629c2056c151015a036c4ac40ad829a054405680db12d110c65508685154910065648681158d0e5e03f840116dd0c664bb868112e9085e22685bc822b113408a40ad829a02b2106c0671eb619f2056c31901b6054410b80ad1306083423f421782a2251c21889830d16260405d867b0a7a161c17f818d042e1bb436485df12f20fa41cb44a1819a304202ec3e100b912663e3898c892b260c23fc68b130111ce56e868b15bd0c660a6831888d7160c23e846a87d71d443ac431981b60c640a88bcf059211f42a8804912f212f4154897d130a2d1c1fa864f128e022c4bd83cf0b690c660a886e8829f1bac0a740db829a036c18c895681b7053406d42f98d223c620b1c3ef08e5036e18c847f07d61a44347897512d625cc17c80db02c625121f5c47f06320fac34882ad12e50fae23f83190d221a3c1f58ac688ff0c64344897686330c640a6868912ce11fc348896288ff1374347896488eb0d0c239c07d16890e9634883a488d72f3c2c144418d121a3c54b443f888e257a205c22f1e510c6618c840b015a102c218c4dd05e2) (ReplayFast.packedGroup 6 0x10741f7854300fa05a4605833703b61b2c276844707ea0a1417443a182de3d8c13f4169834605a21aec3a10b15032e03382e706ba032c34480670d1e2b2c28a844707ea039c36584ed082e0cdc18f40cb881e0a8406583e907ea111c2a1807d08aa2ea47568649181617ec1a18617066e0fac214440f80ce162c0a68db30955032e033859b01960d7615084470a8601f422a8d508197019c2c58483088e0fd43b680e703ee1b1c36586c90c0613b43b98af5082e12a432784ba811b0fa41448dec80cf13047b484c100ce023426e840f08c20ab421f80cb1e4e24b449a892f05ee1862065cd610176185c2b4853d0fb203d42d68c7b0e050236260842d002a12fc033868f09061074745808d085a00541c784bf0d1e25942978952811b263c3b684771331019e26080cb0cba19bc2d88483083a13742078461055a1a4c4bc80f112f61ef43ed8933087e251c03380bb01ce0234272853d0ca2194c5f98be70a220d72065c4c1019610b621680908197130406544bf815a12fa065c41d094600744c1843f07ea032a033c0671ac1136e1dc81f48983130403484c689ab111c25444d38ee21dcc75c86c91c660aea034c21507d201a2260c7cb0981134624184f2899b0fbc2a1807d08aa0a2c0578383027e31dc7ad44c7888e09fa260c3ef0a8601f422a828b070636046bf84471c7512fe4e6868f13a912e64ec89e31e4226ca259c44709d50c1e2598af5060e29ca259c64d0d02347c53a41b19bba37440cd81b11bae1b0469544ad92ca26641d18952894318945c8449595461a2c550447f88d610c2232c0191b6625ca231ce21128d110e4ad83cf12b910fe00a80ad126110be2238ae48807039c564406980fa025c2b985430516033c2f280691eb61074018838e82d30bcc5a3857102d211a41ff85eb09b230bc29b855e85e3100c38a40ef888e2b62021cba900fa0bc402180ee86070c0c17f8a74883705343bc4419829a279220aceb90f7104e61f4857302723cc2104c18d048a0a6410444098ae61cc414480970ee900ce29d8032880f01244c44209860208221f0c2df1a450ed6249841887630ac4783431785fe0c5a144c38f05110e2628980108323024c0c843758c461f121b2c4c708350d461d28a60802b093c00a4031849e00c219dc2ed001a15d433585630a76085a193c48907610c7e03e82f18a860cea13fc07d07de09fa174c07d07de2a74223827e806718a4227834f00660dfa165c79b0f110aee3b683a484ff150c22a831e842b0fa42d081350c4208520d2ca9914d20c147198245034a1b5213dc44114e109d63c88b0c843f0dd45364179936627844ec827f138104c62d08793026213dc0bc420d887e1c9a0edc1db0eda285a0edc5df1d9a039c54c41a5944a32c4534417b888e28a20a5c44713e904de1e98ae0820f041c36285031476192a098c5a10bcd04b61508b6b089e189c41a85a50b46041c22184f90c8d03be1f7812c81db111c567406580ca300201ec313099900ee32b8313048e0bbc04b803b0576142201dc2ef039e025c01e8191040211bc01d8016812b0c9c4d04091927e1a3c499407993461a244be4077931e177c4a9405f888e24e200cc24f002a00640408f5880bb1a444bc894703b625ea02cc9350bbe24b201ec1d501620e240488082807702cc03c40378906016200cc24f002a00dc0408019085a068c1734019806e093c00a8019049e00ec00a4037849e005418880b502a200dc024803b085a0b9c178860f0cd20b2422d8569029601e40bd403b82a202d40248311056212f417882c901aa19ec6b08843020e083428187771e2a09d201bc24f002a01dc05a8311006e1ab401e4037816a01dc1f48037026e0c4413d814b007602d41888077006e0fa409b80ed04f6052c232805d1c6203bc60f805f0262134c10a405f826e167c10f80950a7a18d402f40958bd616a401184a7109218dc0d2403b88ce116c04a803a84f71ddc78a805d1c6103b609b831101da2f4c0038c1f00ba09ea09bc6110c1201c410a403787d202d45b58037042a02542cf80cf0046128203bc37302a20c44251846b090e19ec42182cb020e150405a80d50eee3c5409b831117ae01dc71842e78ed21cbc4c241858e821a3c3448b2280bb0614281805c85971844083867a816f38d45b7405f859601c201ec3e9016a033c04a803700be0c442a1832905d202dc1c1838109720e9c3cd85e504463d6c16382b9007902de2a1863705ce3c3c1658849074e119405b837c85d302d4194854307d2033c04a803700be0c4407682231c6a0df41d3834881db0b1c15c884d05d2211c25c80ec8653182417340b7978202da18fc38107061e6c25c8d3480ef0f8c25c837d018e12ba01ecc1f04f900de05a8311175a04140818037007a01da174cc1b17d505ee3bb8113030a09f2076c6950295003e188812f039e05ec17780ed001d07760ee898685cf0f8429c802300ba1052153c6bd17a508a60eb8228841b0b1c37d40dd858e037200cc0b5062204bc0e782ef001e025c3a480188323073c177879c8077033c01d83aa826f01b4106407783aa3b8200ac031074a02b426082e7026e1e641748305053e107400a8445015e18ac03b40158d6a3ae43b8848309521b5c35186d501f6005434083f509fa07d41da899a802b10744d78015170504de2238423053e)))) (q (q (q (ReplayFast.packedGroup 6 0x67456f803f144d00764ee83a9043d0056170805e8013007400a80590616055425880090d0a25dc004805902a2055400e868503d9002600a8059061612c40aa800912e6002402c815102aa03ca02cc01d0012120c02c86910d0a01dc23f84bd0d3e0f5422384a90ee23ae435a841880ef007402c86910d0a093c09b816680b3002400e84bd001200742c1814d0f0e016420e8af3085e0c240ec405d8d562c8202cc2fb0251007602e8015062612c40aa8059003a0024078825f067225ac4a283df12d9017602c80150012017402c8691002a0024241841d029a01dc12f83390eae030c27884a902f603bc1ef80ec80ef1a443458483083a09cc2398ecf07a612a43b88eb91cbd016600a801d0626002402c8155096225ca02cc01d0012016400c897280b3007400a83130012120c20e814d00b2097c19c813903622f3c164860f10860a8422d81071ed5016622383f500b1019e1ce8aa080b300540a6800904e6137c00e83130d6a0c0407d86d50dae09a41b486a30c2e019c7038ac70b46210c15084550172006a00ec015003a01dc0a8814704be0ce46d98058828f01dc0a88009003a36cc2dd4077803a0054004807700bb0ac412f833900b901de00e80150012120c03b825f06720e241ec849880ef007400482b0803b055400a814d0012120c03b8691003a097c19c8757018613c426a40c393b2276c1ef89b280ef00540a6824f0012120c20e801d04be36cc061401d829a00246d98272802b01dc0a38015001200740eec9730d0a25da00ec01d028e01dc0ee868502a207b66d9894083bb00240a3801d02a203ca0e9c4010d161a14565407780ee051c00483a505fe00544b9843f01f6111c13483d312d903c64b9868b12e901de0a381d300ee36cc497407783a60074187814700121e7c00a80f100ee24f411a818d01ce36a20e9c1510039017e116805e828f055400e412b82de091414c83e082430a64199405f82de071432682ff048a0a6477d865f18b90076090812b0d221a144c2805f024204ac348800903a61074251801d028e24ca0e9c05f024204ac00a8009083a04340a5cd610c4a19ec34880150946017479b847d003a03c43fd86650c5e18b46e285c71b8504ae090805f001212f40958465127904ae24180ad1ac219ec31284470eda052c36485fb0ee612a479b866508fa0e22094c3f5088e36cc07d82f906d2183c150861702510486090800902561a243488b21152a120c223814d0f0e38cc27586d5161a1b24235876d05f106c655581fd143d06261d18a1e8297111c357412182561a4402f8009090610740a681b1031204840fc80c31b662aac2598ab28187052c4f589d3049a030a0d8c9c71b660e920c4c76503120dcc0cf81b11b662aca0d8ce330daa1b5c36486a30eda287c07d822f0436111c26d8268833f0b643b2820d0556274a0c4c7650906107409c8db303122acc521829115f506262418e330dae1a8c22384eb078228e407d822f09b6086a09cc14b13d609343a38796825704ac34281390012017c53a814d0f0e061e57081ed0e3a1a7c0fc87c082cf120c1ec8526827304ac02f8009029a04e422381478906051c1b9816707a6134c25441679b662a6a0a3c75709a104e6241842b088e12a43b986c90a560dcc090817882570024538805f090610740a689e108823ae43b886d50d9204ac3ab842f095104ae1b9876d1541017e00482b10012053413986b51d721c5c09c805f027204ac20e8ece827304ac004841d0d161a3c217412b8012053413986b51d721c5c07d830104d204ac09c805f8d220b6402f413980122bc41e98472825700240a6827301f60c0413486b50dae1a8c03386d480ef0a64088406780121a3c345864d09062b741fa818903e9017e04d8a9280730bac1f48e25012e15cc14081d3147a17ac19181670271002603381550032002436980670012396c0a8815500b236cc0a384470071016620e893500be24dc1e7803989060164254400980ce05540048151063236cc219401392aa1a044a9400980260fbc0338151033e04fc03b81870012001c0498039025501de1c7806706ca067c0c987cd02a2055403b84a704b501de14a848300ee1ad475c87710952110c088814792da0f3c4b54077926a24dc49783cf0b52063431f8e5880271f2c1f7806706ca05540a880770512107408583650326097425381470d6a1b5c382836503260c3c00980cb8a860e5a011c0230195004e14a8193060203ec0d881f70c7e090c6e9828d0336004a0a3c92d125e07740a3425d8326096e2a185a883bb10fc0b7892c80ef1074085819300b2096c12e84430d6a03ec36a86c900ee17540c681dd1baa0f3c116894882230c14088425d8906107425484450a860d2403183b31c55096e4968935126e0c6c49f40598ee21dcc75c86c90d6a01620fbc63d0c7e10dc12e4147845a06346f740cb8bce17ac2cc87dc80cf032c033860f028e0062033c1f70d12032c033828507de05a412d8447090626444bb89551c421b243b987c309510a161f78067019605a426341f783ee032c033841d094600741f78169050a11f42b786650bf61abc4b44285883a128c00e848312f226144b487fb08c6193c1fa839083ef032c142847d0ade19942fd81f9083a111c1fa81f705d10e4636386cb0d921c342768773072212a2142c0cb00ce) (ReplayFast.packedGroup 6 0x93c0158f79005a007c3fd8d950d8e3ae4499808712b1007e015822b056a189c01381e7089e00bc00f80a90a3a141200fc02b004e113c017810101fe03d411582f5005a3de4127801d001200dc00f875700820164010832713b1016619389c08043113c01780f504560bd4160802d064e1ca407a844f03ce161c313849d049e20644ed852b070a1b1c365824501ce1d0c1e183c5013a015c050834308da10e404183f308ba116406b811900420e64285872080830c9c4f04037889e00bc07a822b05ea00b47bc872902f201640a1402f84560afc1ba82b50c4e079c09984d70c1a19a2015c027003a00241e3802b005e1a4455d803105920dcc01e85510bda1f54524402f8056002400e83c7004e2a7401882c906e600f42a885ed0f9228a2015c009003a0f1c013824f00561a4401785ed03f2292412f852f150d00be4cf802f150e0ce45898a4905ee1aac122829708e2078c1f0402f849e00bc524810d13ea16dc589402f829a27d40178b128057002400e83c7004e2b94015825f03f229b456c8a290b1a08c401b814b0436277201bc25f14da2b941188ad90b1a086c0a689dc805700740048ae5078e009c2f6802b14da0ce456c83df145100ae208810d0825009e00e800909461dec0138f79005600c40338691092900ae251801d0ef600240138f7900561a443478171152500ae00e84a30ef600240138f7901b6121c139876d0d8e3ae47198472804f0c94348868f16550076013802b04a60184020801d004e00ac12981a3006e1a240048abf1606293416485510c750106013802b04a60104030c0950091010600e80270056094c0d180370d1200245818267149900ae00e800900560184024803700320e3c0e6835d011a0a2411c816f094e0102030c009003a00ac01b868f0d12009c227806115962dac048406180c200dc00e8009005606143478689161e0a5c122844f00d208740e64037804e002403b80ad04a600dc04a849f153902b603b801d06ba006400e80090f6e01dc1ae8b6b004e113c048c2a10aee0ff203bc027001201dc1298037004e01dc0488095889e0fbc2a186048123009c03b801d00122ba41548253159e068c514808b0c9e388436686d10e7e2b641e4807985e20cfa03bc01d05ce01dc030c01d049e0e3c0e68061011901de00e859b00121edc122844f05be0a640df81cd00d330cc2fd85430692043c3204037809225f2013c01d001200c401380690d1225dc0348037004e012400e827105cd01a60138959001200c40138969004e00741818009006200dc024838f05ce2cec16989850c9e09143fd8d950d8e1c240e28946804f007401386890d1e01dc03483a5152e1c442344069801200c403b814d004e0074369835d05be12ac04d87171d7201a203bc0270d12007400480310d72053403b83a513ae026c20a871680ef0074013868900f201dc50a4079803a009c0a6868900f226f4119824880f314bc013c0790da600740048031029a02441d28aa5139a285c54d822d004d024603c80910cb217ec12282991865024600e80090062053404883a5154a273454c81a715350246048812b141102460a6801d0606024451889b3107a1db416f864f048a1b1c193818d05321c0438480f901ee0f84619828f0392072c0ba81730bfe186c1a64091803a0c0c0e282dd04ae2b5c116812080f3007403c814d095606140048031071e00742cd87370e1d01e600e870f001200c41ae8303039a053425583070daa01a67198184806f002400e8079001200c401b83e9003a0a241c780690d12106c5458abf044a2932034c009153a0e845144061894e09fa01bc009003a00c403c80370d12106c55f8b030f2213345264037803a00245748a6d159e00dc24289dc806f002400e814d00f100ae16282c2803b1f2c0048031003a00dc23082ad005625f417b8407129a257c30c829712dd00de00e8009006200dc024802d03ce0e3c2c380610d1e12b40484061926625ec4a3828312b100de00e8009012900760048031003a0e94056803708c20ab40158a1b154e2abc01789ce806f0024018801d074a12fc01b830503ce161c030868f156a0294719819d0db22ab4377806908162882030c1e70b0e189c24e844f074a122454d80a5018638cc54c86d900d21bbc18b8a16806f2a743478abc803b00240a6801d08c20ab40158061065e00dc05c876d0d8e1b3475c873f019229e45078a7f0792022c28c840d0e2903267198af7099e28fa05cc32f13ce270c26789b680c300c44ee821f00b33ccc0ed402b866208ac15f82b506ea00ac12c8588803b007402c862700c101de122829702de0f82030c44f0e89016600e868f029a00244fb8a8900b22c040348a4b162a38cc75c8717052e19b202cc68f00121cdc58a401d85be0534004801d04560bd402c806900ee018453985b715bd018632680610576282412280e70c061b1c36586d10e121bf43d7826503be0262030c5b7144e0914030407785be27044f189b30eda193406440598012053400e81e704560bd416082b50b0e1ca4313849d089e00c402c80770172030c2db8a68817302e456f40c3879e067410986c7057502e611582f505820ad4313849d089e0c9c37f80f5052a10f4101864907f614f430a407793c61bfc14a804280b312e403b805914e63c84504407795aa2b3432681a480b3)) (q (ReplayFast.packedGroup 6 0x2449d41778012253a0bac009121905ce0048a1082e300244b0416b80122a3a0b4c00907ad059e0048b30829f0024583414b801211220a3c00907b9051600483da82730024571413780122c9209ac009164d04ce0048b28825700244ef4129801227ea090c00912fd04660048aec821f0024568410d80122baa083c00912e104060048a9e81f3002456040f380122b0a078c009158903be004899c81db00244d440eb8012269206dc009134d03660048a5081af002451540d18012293a064c009163503160048b188187002456d40b980122a32056c00914dd02a60048994814300244fe4095801227fa048c009161102360048b34811700245484089839e326c75f408780122bb40ab898280f3055c008c009002101de004832b02ae0042037c18d01f63752034c18d1ca1019e15a873280c3002459a84811589017602c814d001229bc4ef8a9f0b6e2b6a02cc00902ae02ac029814d00b227f400480ab158608fc12440598d1a014a015c0fb1d721c0401540538012055c055805300b22c9c598814d13fa002417d80ab158600bc670824501f61ad430b86d7026a1c1459c828c80b3055c02c800909022b0202cc157029a19340298481001227440048ab11572016450e838f0999016600483f5091e1ad436d86dd067e2aa410a8351014a034202ac009186d014e0048157015601545938b35029a014a02ac14d0012055c3418ac5165236cc4ff405393fa0024561802f041d0126723879b1cd1011e37c874a80830cd42ea402d801200b201fc009177900de2a386b680670024515816f153d00c60048a9f15da0b8412285b2805f002467d402d991627fa015c141055e0a32013c2e10c9a091415981408043002458e401f812e05aa00ec097039e0bac100856703f611bc01d830f014e19e42f0804508b6119c00383ab018a2f4a009c2970025006e324864b0a0e029a00cc6271dfd004e16a8c02801b030402a400980260024006801b003e0074024802100320cec0e940218036007400f8013001a0a7c0ee401f8012006c00f801d00920cec00f801b05da002400e804908fa1d74334401f8026003400e84228027006c00481550092396c00680190632002400d8155009200641c78e5b001a04ac0094009801a002400f801d13461a144cf401f801a006c0048155003e396c0a889f90f3224e44d1898912de0c043b686c707de02bc1a487b102d2161c2a8894d0ce61aac044401f8012003400d815505c5003600d80090726007c00e8021004e0bb40a8825f06e600340fc866b0c4a1544037858700562aec50d83a5139e1c74557402b92be253411681c505be05bc0f5814f0dc5009e004801b0726008400e82ce8043007400d801f061e0e4c004836507d2054410a84b100460e3c310858500de1e7c2c3802114360e944e78283155d00864af818f1299007e00d83930012007400f82cf02a2262449c899f003225bc3b686c71d72011c4a68339065a257a00fc01d00360c3c1c98009096226244b782df003e11840df894c803f006c1c9830f096200244b789931342054449c801f12be291418d894c803f0c04326824505be264c01f8e33033a253436a86d70b0e1f3434e870500de0a5430b8210803b055400dc01d004e00ac00f86910d12008400d82f908d60b2400c826b161a154402e87c08037007401084bd004e00b4010801f005600740a6878705f611f419380f50036158c25a402d803e1a44344801d0042009c25e814d0f0e2c8401585b7152a0bec227824f08061db419386cb01ea1bf413a87c105e60ffc0e78b7f0066098c08c85fb09ae1e0c12a4021803e1a440158027003a00247bc81e7005a00c42c38021074a274c559819d155607e40c44021804e00ac11582b5003e008423e87110cd10086013802b04560ad415f8375003e1a4400e8f79005a1d9400480310c4e0124227802f01ea0c9c0cf85190bf6199c2f88640803f00740108027003e10c4015847f097a09ac3e0869f067a00da010c01f0056009c00e80091ef200c45508a9b005a273424481e70b0e3de41d28627093a25a422780c30e3a2a640fc8a16803f007c00e84bd003a007c013802108fa00ac19e814d0f0e016402080e70eda1a1436386cb15c23ae43a184ed07a6019c03e83e30036138c2b182270b0e199422b83c506862d9c3168eac8083007400f814d0f0e2bcc1848add1166009c0108059067a00ac020876d01ea1b1c3648eb90ee6051404f805309520f8c030801b8aea06ec5b3834f0152006c15b837480c309143b686cb09da1b1c3d880e709c6089c2c3840503e219ca029c0530eda1b1c3d880f50c9e0cf40fc87c10aea0edc1de870d0ce60fdc1fc861716ce0d3c05482b706ea006c2a282450c360a1c0bb83e080b301641d4827a80b31a140c384c48043007c00e802700b20ffc179869f0056113c06c833d00c205340e7878716fe1db436386cd0d921b4475c87430e7e1dcc25480330232117422d845f00421a14570838500ce135c21d81bb0686159429f83c480cf03d4180814280430cf45798add0042193c0428ec30735018600f833d003a1a7c0a687870eda1b1c3a180610d0a13140758ae080c32bcc53881a715b9016600e801f0d3e1f040a68f7b006f177c36487730d9a1cfc368808b01b212a401086850aae0e7c570402195e62b743278078803f) (ReplayFast.packedGroup 6 0x64346802501ae16c411d855501561dec18985a300ca01ac0d78e71003611540c2406b8a66130c421803300aa081a032c0350b6202ac3bd8f7900a6168c01284c9057a15f4325803503c211541f181850216379c2e98de880a700d42d881e100321a3409580ab0ef6079c09c80fb0602009406b823b0aaa010c326805300ca02b413b80c280cb035c18984df0f1a0bf470381c3058e0ae40eb80a700ca040401981ee80cb2f0c30880e9108e01946f04053806a16c40f080190d1a04ac055877b03ce04e407d818500a5009600c868d006a16c401280ad01561dec7bc8139000604040e7831303c204ac02a8301048a011e015804680c70f8c699405383ce042c6ec85c31bd5009601a81e102b608142d880350012006434680350b62030c2c681e10256029410280ab0ef606fc50682190de21b6c1ac8141050e04e431388111ca900662d880ab006a1dec0f08087003200bc029802502d6076404d808e80a7014c0e981e1015601ac0504053806a02ac04381d3047a00d42d880ab03c21dec0388086805f16c40558035076100662d880ab006a0ec42d880ab01e600d43bd808700b23de40f3822b040600640b581d9005e147415a85fb18e6057c13081d302da066201ac0ab00a6018c00ec30f03c2139c1c98155020e004401a818902161e7c00e817719ca08ec68d40358b6205540f08179020e0e4c0c4810b006a05dc11d855502de345a01ac15505320e4c07780ab006a04440b84035824a007405f803480d7032438e816a80c702ac0aa81da806b073c18582eb1da602242eb878c8003000405a8311175a040c082815303c201241f7844d0a86018c01a82a680c70fbc067807b054d000605a800101aa05340a881530156036c090800f8d0603b2000c15303c201242a1814d0eee044c0a88153015602d4188818517ae00040e78079054a06046d68da3036636d2000c311016a053406e800105722f5a000c0b506222f5c166812f06220b440ea814903c20124007814d016a1ddc031806b01be0d24000827c80c70fbc03180cf095e0ca413e40638a860fbc3df8349074e06d435d806281372044433408d8ae60732041c45d1c35001e32e85b1000a090400380aa80f3039c083400780f211442a180830ad215bc003860702460de2003c07908a2001c060854304da11ec3348641056a0ae4292861f0446172a003c0830a8601e422881df07020e0c7ad80071a81020e2a185eb00f30fc4055406b871a1534114403d80d6065c7148e071dc500ee3468048804b000c01d80788007064432b8313048e1eec0e78223007a00ec177815d0106000c03580d51dd20224042818b0b0e012404081d1011a0094346812a811b012408c823f00e33de4047402580920094346810e804b193424980490aa60f441c28025073e35e434685090e723de412187430e0204e418083c501f610941494003824e000a021c2db05ca035a002c0ab0172036c024800500e20534150808d01b21024021408d8542046414d82f70472354c0dd814f022a04d2038c119029a02840b582d9013606c438b4005815602e402480c501b604d40798245023200bc17b80d1000a0f840cd8340802704fc0388578800b03cc017844f029a02842528205000a185c3a240058192023424881e301e6091416a82f702ea373c38187070e0a1b2434e86db0f6a1c6c01b81430ce6004c051809f01ee163c11c8161000a039475a40d1823200bc0b580d101b205340b280a081a305ac079838f0192053c1c280d1011a12442c9814d014238cc05283b50db20f3435284750795034622781190a86189c3888640818b02ac05c811901b6107402c40b98156014e0aa80da8047210c011404981d601240de81e700a5012605c80ab00920a8c150810d0ef63de404940b98b5602e402482a30542189c02e40b98172358409480d1093a031409b80a500920a8410480f881a3358409480b902ce19e4187810d05b6034c062405382aa043402482a100a501260aa810d05ee03440f480f9009206f40b382db029a04a420f87170e323ae436486b5086a04dc071812c80930554086816701a202e416d829b10ce063404d8e430d82283402487191ce6351c36484f50ba903460a68155025207a407c8167021a06f432b81eb062608e40688191048e073c3dd8ee90446168c4218f7904422d5c0d341eb82aa00220f4c155021a12040b341bd82aa02ac3bd41b781e6155407c41af83d206bc70681bd1c7d06be0db81af1d1d07a67388e99036638720f2c1e10141051e1ca87a51e3e051a0f1c64f0c9a023201fc03f01ad07860a681e102a204820f0c68d0156053406d41df892e112c0ff41dd825602ac34680a083a3030c34680c8811f0724346829b0375020e0e8808f01060e2c33b41678156059a0edc0db0cfe03b20ecc119046e05aa0e9c0ab01b107361f285ea816f01f41458543016d072e0b880a502f101a603480ac83770b6417b8a330141024e02c82a480070bbc16884530006024c0dd41c9826e1a3409a41bf831a02b20ddc2b716b506c675c8e33019105960b280c8834f10d43638eb90d6a04da0d2c4cb004504ee04b857307d20eb207cc0f902ae25ca004c0090275068e00481e881570024055419f801207820cec00903c9063e00483be8313002442b4187801236220c2c009180d05ee0048b3882f3))) (q (q (ReplayFast.packedGroup 6 0xfa401180448053002c0a98011062a078402480bb09420fa40d2400b801625040a980ec80170044014895501da11e41f38097001626b42b98f31011a0ebc28e8387081216ba005c00b130a00a44aa801103f21f82014c00b130a08e416b82fb083e0044076800b130a00244d7868d135a1e044d184ef0e2d00361168028801705640764009815600bc004800b002215d401781f90306001c01880390656003201cc0f9053a2542006c0110aea00bc0fc8183047e0034343895502de25da018c981128e25a411d802982de00360068d2f0086380401481c11c1500a60068d2f007a372c02680311c1200e47098f4d033e38140a583550ec6380c359802900e900e628f80311c120034697803d1b96150c3168e11081a000c701807706ce0d5407e80831c0a06ac01c8421133e17042e68e0f1dea3832021c0470086381400682ca808f010c70280311c120d540234043801a34bc01e8dcb009a00c47048421033e052c709875f1e360d2c28886351c1500f60068d2f007a381401c803100860dec1f18010808f1e84701403d806238240068d2f0086380c01e8e0b06b601b4014804b008e01d2025c00d1a5e012c6bd803d1c16148402787851bdd011e3588761029610740f94043807a382c0068d2f06aa38140218def035238047aa800d1a5e00c40cf8e08808700f470583551c0a003469780311c1238a4023403d801a34bc0188e090a661e247148e130f36067c702400d807a0d5c702836f1c16144400680311c12052c3af8f1b001a033407e8345077603046bd403d9c06003406680fd0182031c6bd8d5f072a014401e8e0506c6010a01ec057077600f41a34051819a03f437b81471c0a0d8c705400d883a003201cc0311c12016c01c84211b9638a46f781a9022e380201cc0531c0601440188e0900be0d9c0a5803901f9017e0188e091c1614440a58f65069500e63af8f1b06960d1c01c83bb1af5016e01880471c11014e0188e09008e00c41a18073066e0dfc704862d081a3842023c19f1c2500c601883ed07de000a021c5d31c1500c60218e0506c200c41654043808600c41a1837d001a010c018834306fa107470180fd1c16011c6bd80571e560422023c41d0062382c28880bd1abe1e94795872300b63c6c6f78345032a0ee470740438062382c1b68d2f00860704700404388aa0db469783531c0a01440188e0b0a2203f431b844d0c7a384c0218e1109d2174c29a877d1e360d2c2138dcb0ed61e22021c0fd1af6067406785c90a023832018c03106ee34ba018c03106e203f201ec75302d100c6228800306be38141b580311c0500e628b851b1c1e06546f740318b6200c401c8e0d0a2e0c8201cc5b1006238342ed8e0f077205143a985f2806b02ac0f28004806701f418f835516dd009e1808026803f007c01c40318052063a006c0cd001900be75480aa80570bbc3a74025862606b200cc0771ef2006200dc0030b62001200cc01b004a000c22780190c4e0e3c2a181e70456190415a82c100fa30bc2b685dd023d009600d801900060e3c008401b80320e4c012844f169e0154015801b005e05cc1a8816f04f2113c31380030a8601f432085970f1100be0158025089e2d3c31380030a861924320807d0b2e1bca015c3930156006408c80ad01ae0404021805e804b00641c982a5000600641988193019500661058018803708e41198172803301dc001c0030091002e0ac80aa8013056415240038b6202ac01a8025010e006c06b8555008619343bd800300120c0400c800b005e0c4c26f82a10f1a040401981c3047607ba012c5b1015600d43bd800303ce009400d8019052a078434681d3047a06ea012c0ab039204e200dc00b0b6202ac01a877b00060c4c26f81cf0f19002e2d880ab006a1dec00181e700320ec4150805c801300d40f081dc800700642d880ab006a1dec001800b1ef208ac15a82c100120ec415084b70a1d00262d880ab006a1dec0058f7900121a6c001858700320af400d808702f605ac0e983b1188639440e282d705421b0c0db401b8b6202ac01a877b00163de400182bd00121a6c115868d003601a2005c00b006a0064049800b003216c4055803500061dec0f080870202009415e8df30a52035a012c101048a02ac043812b060204e4152829500ba0c4c0e78046801700d42d880190156002a001c0350b620064055800300170a841d84003800600d42d8801901561dec152800b00561a3409c8f790c4e204422781bf004900ae0058019006a0a942d8800301561dec09a8f790c4e2044227817b004b190472785d30b8e392c0128e508017006401a8003083a024c20e803503c202ac043812b0202193424780fb05c2180c1fa800b021e2ee43d3870d070a030a005c0ab006a021c08086030056091400c81e1006215442e385551bbe035c005826f1e2500c6080829501321eb437e874a805716c40558035010e006415282950ef609447488de30062068408d803d037234ea001c5b1015600d43bd8009047e173c11d80d7039e000c08080350b6202ac3bd8f7902720c4c0f0812b010e006414a80990f4e0c04122802a804b13fc031401b806a1a342aa855301ae043c04b80668033014c01a80190d1a009406b85b1047615540f0812b01561dec0328f79003603ec09c4065837e390c72882bd176201fa00dc053006a) (ReplayFast.packedGroup 4 0xa6c1f7800f004e00b418e8239007e102404883850026073c2a381e3013a02cc05880370daa1b243d4870b1d6a0fcc071802b002e0644030402b8496038407a80ff022e00ac02c402d8e2e1c6475c86c9008200da013c07d0051003e007802f015600b200ac01b005e005400786830129005600183ef005e00a400d80ab0d06008404580a5034608cc14d8a0d0542009c00a803f027e058c057834909b2048a017c01b0052000c01782a102c61e6c019402f820201542e24029801e056a00ec029001f05340a88121003a04f4007803480530c040c3812a804f03c43418100804b00942a58130803b053401440018006009c0bb80a901de00040b8801d023a05e418684b1038e041a000c30b0962041c12280ef003a18740138177005e036c17280a9091600040bc8189015e161c75b848d190e027462a402f8022396c00140298cde002a013c003003e0042011c00b004600243ef402382b20122005c00b003a0cac008401d8052002c00e8177004605c40e28179003203bc05580db005e0c3c2588027020d00be0178120804f02a40e58026805f05c41178179003203bc054810b0312072c6bb8f5100dd008e008821500050076005801103f2036c00e82b505820c3c0908e25007500760088023009207e406d801d0761008e09d87310942)) (q (ReplayFast.packedGroup 3 0x5fc49f401382fa24ca000c5fd0001003e3c08000801b055c000400989360002002c023000205642d880090fbe002a001c1590003000c0078001001a0a8405b40018002001400c8014801f0004014400d8002001402e4001815e055400083490a92176c007800d053e004a007c155002100360aa80050512007c0b88107001a05da002c34907de0094007808102aa01e42d880050aa210d436887af0132041a009c44d1b3e085a007c01b0156007401782db00060fbc00a800f0d060a6c013802d063a08e401f8013002e033c04285d50d8e3ae435a813316d6018200bc01b005e1a0c0108029000602ac00a82db003a) (ReplayFast.packedGroup 0 0x68005001a00440078001001a00240038003015e161c00580130d06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27943 : (runProg 6 (evenMask 217) (s27943,get4 s27943 0) p27943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h20 h27 h42 h64 h72 h80 h88 h100 h103 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u91 := (R u27 Z1360 27)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u106 := (R u42 Z2136 42)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s27943 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4113 u12 12),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1145 u88 88),Z5308,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2133 u106 106),Z6238,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u42 Z2963 42),(R Z7501 u88 88),(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨(R u1 Z201 1),Z4428,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u27 Z1362 27),(R Z5561 u103 103),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2382,(R Z6464 u88 88),Z2382,Z2382⟩,⟨(R u64 Z3267 64),(R Z7649 u88 88),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z547,Z4688,Z547,Z547⟩,⟨(R u29 (R u27 Z1565 27) 29),Z5805,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R u113 Z2554 113),Z6632,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3572⟩,⟨⟨(R Z930 u84 84),(R Z5008 u12 12),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1869 100),Z6036,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2784,Z7087,Z2784,Z2784⟩,Z3795⟩⟩,⟨⟨⟨Z35,(R Z4223 u103 103),Z35,Z35⟩,⟨Z1193,Z5441,Z1193,Z1193⟩,⟨Z2198,(R Z6356 u88 88),Z2198,Z2198⟩,⟨(R u124 Z3026 124),Z7523,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z316,(R Z4523 u103 103),Z316,Z316⟩,⟨(R u124 Z1455 124),Z5604,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2424 109),Z6500,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3327,Z7789,Z3327,Z3327⟩⟩,⟨⟨(R u80 Z604 80),Z4718,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u80 Z1644 80),(R Z5834 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2604 113),Z6680,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3620⟩,⟨⟨(R u20 Z993 20),(R Z5045 u12 12),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1949 u46 46),Z6074,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2822,(R Z7203 u88 88),Z2822,Z2822⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4333,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1225 u8 8),(R Z5483 u103 103),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2240,(R Z6402 u88 88),Z2240,Z2240⟩,⟨(R (R u124 Z3099 124) u128 128),Z7553,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4550,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1490 93),Z5643,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2500 49),Z6538,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3385⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4936 u12 12),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1763 u106 106),Z5962,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u124 (R u100 Z2668 100) 124),Z6811,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩,Z3679⟩,⟨⟨(R u20 Z1009 20),Z5224,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1995,Z6126,Z1995,Z1995⟩,⟨(R u64 Z2848 64),Z7267,(R u64 Z2848 64),(R u64 Z2848 64)⟩,Z3958⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4371,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1329,Z5516,Z1329,Z1329⟩,⟨(R u109 Z2316 109),Z6430,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3183 u46 46),Z7612,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z455,Z4620,Z455,Z455⟩,⟨(R u29 Z1507 29),(R Z5731 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2519 113),Z6582,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4974 u12 12),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u100 Z1853 100),Z6000,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2764,Z6950,Z2764,Z2764⟩,Z3729⟩,⟨⟨Z1107,Z5264,Z1107,Z1107⟩,⟨(R u100 Z2068 100),(R Z6186 u88 88),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2878,(R Z7338 u88 88),Z2878,Z2878⟩,(R Z4080 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4118 u12 12),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1151,Z5420,Z1151,Z1151⟩,⟨(R u42 Z2144 42),Z6256,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u124 Z2976 124),(R Z7505 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u14 Z265 14),Z4450,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u27 Z1376 27),Z5575,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u45 Z2386 45),(R Z6472 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3274 64),(R Z7667 u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z560,Z4695,Z560,Z560⟩,⟨(R u29 Z1569 29),Z5810,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2558 113),Z6644,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3589⟩,⟨⟨Z934,(R Z5023 u12 12),Z934,Z934⟩,⟨(R u109 Z1906 109),Z6050,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2789,Z7092,Z2789,Z2789⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4238,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1198 u88 88),Z5458,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2210,Z6367,Z2210,Z2210⟩,⟨(R u124 Z3033 124),Z7531,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z322 u8 8),Z4532,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u29 Z1470 29),Z5620,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6510,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3339,Z7825,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z610 80),Z4731,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5856,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2614 113),Z6704,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3639⟩,⟨⟨(R u20 Z997 20),(R Z5050 u12 12),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1971,Z6082,Z1971,Z1971⟩,⟨(R Z2836 u103 103),(R Z7215 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3874⟩⟩,⟨⟨⟨Z88,(R Z4340 u103 103),Z88,Z88⟩,⟨(R u93 Z1287 93),Z5495,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u60 60),Z6408,(R (R (R Z2267 u12 12) u36 36) u60 60),(R (R (R Z2267 u12 12) u36 36) u60 60)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7569 u88 88),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4591 u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1494 93),Z5649,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),Z6548,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3452⟩,⟨⟨(R u80 Z757 80),(R Z4957 u12 12),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1788 u36 36),Z5976,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2708 113),(R Z6821 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3689⟩,⟨⟨(R u29 Z1056 29),Z5233,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2001,Z6136,Z2001,Z2001⟩,⟨Z2852,Z7307,Z2852,Z2852⟩,(R Z4062 u12 12)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4388,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1344,Z5533,Z1344,Z1344⟩,⟨(R u109 Z2320 109),Z6438,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3207 u128 128),(R Z7634 u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z488,(R Z4633 u103 103),Z488,Z488⟩,⟨(R u93 Z1527 93),Z5742,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2524 49),Z6590,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3534⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4980 u12 12),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1857 100),Z6008,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2771,(R Z6974 u88 88),Z2771,Z2771⟩,Z3737⟩,⟨⟨Z1116,Z5280,Z1116,Z1116⟩,⟨(R u72 Z2072 72),Z6200,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R (R Z2891 u88 88) u128 128),Z7347,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩,(R (R Z4091 u12 12) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4196,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1161,Z5426,Z1161,Z1161⟩,⟨(R u42 Z2152 42),Z6270,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u124 Z2987 124),(R Z7509 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u72 Z277 72),Z4455,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u27 Z1383 27),Z5580,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2396 45),(R Z6480 u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3284 64),(R Z7675 u88 88),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R Z564 u91 91),Z4703,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1593 93),(R Z5823 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2578 49),Z6658,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3595⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R Z5028 u12 12),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1925,Z6058,Z1925,Z1925⟩,⟨Z2804,(R Z7107 u88 88),Z2804,Z2804⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4248,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1205,Z5463,Z1205,Z1205⟩,⟨Z2223,Z6380,Z2223,Z2223⟩,⟨(R u124 Z3082 124),Z7537,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u72 Z329 72),Z4536,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1479 29),(R Z5627 u103 103),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u80 Z2476 80),Z6518,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3355⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4924 u12 12),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5864,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2626,Z6795,Z2626,Z2626⟩,Z3645⟩,⟨⟨(R u20 Z1001 20),Z5208,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1975,Z6090,Z1975,Z1975⟩,⟨Z2840,(R Z7231 u88 88),Z2840,Z2840⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4351,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1309,Z5501,Z1309,Z1309⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6415,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7573 u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z406,Z4604,Z406,Z406⟩,⟨(R u93 Z1499 93),Z5720,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),Z6556,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3458⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4962 u12 12),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1817 u103 103),(R Z5984 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2734,Z6832,Z2734,Z2734⟩,Z3708⟩,⟨⟨(R u93 Z1076 93),Z5242,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2033,Z6148,Z2033,Z2033⟩,⟨Z2856,Z7313,Z2856,Z2856⟩,(R Z4067 u12 12)⟩⟩,⟨⟨⟨Z139,Z4403,Z139,Z139⟩,⟨Z1349,Z5538,Z1349,Z1349⟩,⟨(R u109 Z2324 109),(R Z6450 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3216 64),(R Z7638 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z4644 u103 103),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u93 Z1533 93),Z5748,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2528 49),Z6608,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3542⟩,⟨⟨(R u20 Z895 20),(R Z4986 u12 12),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u100 Z1861 100),Z6016,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2775,Z7029,Z2775,Z2775⟩,Z3758⟩,⟨⟨Z1120,(R Z5287 u103 103),Z1120,Z1120⟩,⟨(R u72 Z2076 72),Z6210,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u113 Z2921 113),Z7490,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4100 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4209,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1171,Z5434,Z1171,Z1171⟩,⟨(R (R u42 Z2159 42) u46 46),Z6284,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨Z3011,Z7515,Z3011,Z3011⟩⟩,⟨⟨Z292,Z4467,Z292,Z292⟩,⟨(R u27 (R u20 Z1415 20) 27),Z5599,(R u27 (R u20 Z1415 20) 27),(R u27 (R u20 Z1415 20) 27)⟩,⟨(R u109 Z2411 109),(R Z6488 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3319,Z7718,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z598 80),Z4714,(R u80 Z598 80),(R u80 Z598 80)⟩,⟨Z1606,(R Z5828 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2589 49),Z6668,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3615⟩,⟨⟨(R Z988 u91 91),(R (R Z5034 u12 12) u103 103),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1943,Z6066,Z1943,Z1943⟩,⟨Z2815,Z7154,Z2815,Z2815⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4316,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1212 20),Z5477,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2236,Z6388,Z2236,Z2236⟩,⟨(R u124 Z3092 124),Z7543,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z343,Z4540,Z343,Z343⟩,⟨(R u93 Z1486 93),Z5638,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2491 49),Z6528,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3375⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R Z4931 u12 12),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u42 Z1729 42),Z5875,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u100 Z2660 100),Z6803,(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3671⟩,⟨⟨(R u20 Z1005 20),Z5217,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1983,Z6118,Z1983,Z1983⟩,⟨Z2844,Z7257,Z2844,Z2844⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4362,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1322,Z5510,Z1322,Z1322⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6422,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7605,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z434 65),Z4614,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5726 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2515 113),Z6572,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3464⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4968 u12 12),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u100 Z1849 100),Z5992,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2754,Z6887,Z2754,Z2754⟩,Z3718⟩,⟨⟨Z1091,Z5259,Z1091,Z1091⟩,⟨(R (R Z2053 u8 8) u36 36),Z6156,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u64 Z2860 64),(R Z7332 u88 88),(R u64 Z2860 64),(R u64 Z2860 64)⟩,(R Z4072 u12 12)⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4415,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1356,Z5553,Z1356,Z1356⟩,⟨(R u109 Z2357 109),(R Z6456 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3260 u128 128),(R Z7644 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u27 Z529 27),Z4678,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u29 Z1555 29),(R Z5791 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),Z6616,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3563⟩,⟨⟨Z901,(R Z5003 u12 12),Z901,Z901⟩,⟨(R u100 Z1865 100),Z6024,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2780,Z7082,Z2780,Z2780⟩,Z3767⟩,⟨⟨Z1140,Z5302,Z1140,Z1140⟩,⟨(R u45 (R u42 Z2090 42) 45),Z6216,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨Z2942,Z7494,Z2942,Z2942⟩,(R Z4104 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4114 u12 12),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1147 u88 88),Z5309,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u42 Z2138 42),Z6242,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u42 Z2965 42),(R Z7502 u88 88),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z244,Z4435,Z244,Z244⟩,⟨(R u27 Z1368 27),(R Z5562 u103 103),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u45 Z2383 45),(R Z6466 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3268 64),(R Z7652 u88 88),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z551,Z4691,Z551,Z551⟩,⟨(R u29 (R u27 Z1566 27) 29),Z5806,(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,⟨(R u113 Z2555 113),Z6634,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3574⟩,⟨⟨(R Z931 u84 84),(R Z5010 u12 12),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1870 100),Z6038,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2785,Z7088,Z2785,Z2785⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4231,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1195 u88 88),Z5442,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2199,Z6358,Z2199,Z2199⟩,⟨(R u124 Z3028 124),Z7524,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z318,(R Z4524 u103 103),Z318,Z318⟩,⟨(R u124 Z1458 124),Z5606,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2435,Z6502,Z2435,Z2435⟩,⟨Z3333,Z7798,Z3333,Z3333⟩⟩,⟨⟨Z605,Z4719,Z605,Z605⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5837 u103 103),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2605 113),Z6690,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3632⟩,⟨⟨(R u20 Z994 20),(R Z5046 u12 12),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1962,Z6076,Z1962,Z1962⟩,⟨Z2828,Z7204,Z2828,Z2828⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4334,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1254,(R Z5484 u103 103),Z1254,Z1254⟩,⟨Z2241,(R Z6403 u88 88),Z2241,Z2241⟩,⟨(R (R u124 Z3100 124) u128 128),Z7555,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u72 Z386 72),Z4551,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1491 93),Z5645,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2502 49),Z6540,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3405⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4952 u12 12),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1765,Z5964,Z1765,Z1765⟩,⟨(R u124 (R u100 Z2671 100) 124),Z6812,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩,Z3680⟩,⟨⟨Z1042,Z5229,Z1042,Z1042⟩,⟨Z1996,Z6130,Z1996,Z1996⟩,⟨(R u64 Z2849 64),Z7272,(R u64 Z2849 64),(R u64 Z2849 64)⟩,(R Z4054 u12 12)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4378,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1330,Z5517,Z1330,Z1330⟩,⟨(R u109 Z2317 109),Z6432,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3201,Z7614,Z3201,Z3201⟩⟩,⟨⟨Z459,(R Z4627 u103 103),Z459,Z459⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5738,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2521 113),Z6584,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3527⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4975 u12 12),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1854 100),Z6002,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2768,Z6953,Z2768,Z2768⟩,Z3732⟩,⟨⟨Z1108,Z5266,Z1108,Z1108⟩,⟨(R u100 (R u72 Z2069 72) 100),(R Z6188 u88 88),(R u100 (R u72 Z2069 72) 100),(R u100 (R u72 Z2069 72) 100)⟩,⟨(R Z2887 u128 128),(R Z7340 u88 88),(R Z2887 u128 128),(R Z2887 u128 128)⟩,(R Z4087 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4119 u12 12),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1154,Z5422,Z1154,Z1154⟩,⟨(R u42 Z2145 42),Z6258,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2979,(R Z7506 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u14 Z267 14),Z4451,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u27 Z1380 27),Z5576,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u45 Z2393 45),(R Z6474 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3278 64),(R Z7669 u88 88),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z561 u91 91),Z4696,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1581 93),Z5812,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2575,Z6648,Z2575,Z2575⟩,Z3591⟩,⟨⟨Z936,(R Z5024 u12 12),Z936,Z936⟩,⟨(R u109 Z1917 109),Z6052,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2795,Z7093,Z2795,Z2795⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4239,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1199 u88 88),Z5459,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2211,Z6368,Z2211,Z2211⟩,⟨(R Z3051 u91 91),Z7532,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R Z323 u8 8),Z4533,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1474 29),Z5621,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u80 Z2468 80),Z6512,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3351,Z7835,Z3351,Z3351⟩⟩,⟨⟨Z611,Z4732,Z611,Z611⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5858,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2615 113),Z6772,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3641⟩,⟨⟨(R u20 Z998 20),(R Z5052 u12 12),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1972,Z6084,Z1972,Z1972⟩,⟨(R Z2837 u103 103),Z7216,(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4347,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1299 93),Z5497,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u124 Z2274 124),Z6410,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7570 u88 88),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4592 u103 103),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1496 93),Z5652,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),Z6550,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3454⟩,⟨⟨Z776,(R (R Z4958 u12 12) u103 103),Z776,Z776⟩,⟨(R Z1789 u36 36),Z5978,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2714 113),(R Z6822 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3690⟩,⟨⟨(R u29 Z1057 29),Z5234,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2003,Z6138,Z2003,Z2003⟩,⟨Z2853,(R Z7308 u88 88),Z2853,Z2853⟩,(R Z4063 u12 12)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4392 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1345,(R Z5534 u103 103),Z1345,Z1345⟩,⟨(R u109 Z2321 109),Z6440,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3208 u128 128),(R Z7635 u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z499,(R Z4635 u103 103),Z499,Z499⟩,⟨(R u93 Z1528 93),Z5743,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2525 49),Z6592,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3536⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4982 u12 12),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1858 100),Z6010,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2772,(R Z6976 u88 88),Z2772,Z2772⟩,Z3738⟩,⟨⟨Z1117,Z5281,Z1117,Z1117⟩,⟨(R u100 Z2073 100),Z6202,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z2892 u88 88) u128 128),Z7349,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩,(R (R Z4092 u12 12) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4197,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1167,Z5427,Z1167,Z1167⟩,⟨(R u42 Z2156 42),Z6274,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2990,(R Z7510 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u72 Z285 72),Z4462,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u27 Z1386 27),Z5582,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2397 45),(R Z6482 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 (R Z3286 u60 60) 64),(R Z7680 u88 88),(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩,⟨⟨(R u80 Z592 80),Z4704,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u93 Z1594 93),(R Z5824 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2579 49),Z6660,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3596⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R (R Z5030 u12 12) u103 103),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1936,Z6060,Z1936,Z1936⟩,⟨Z2807,(R Z7110 u88 88),Z2807,Z2807⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4251,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1206 20),(R Z5473 u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2224,Z6382,Z2224,Z2224⟩,⟨(R u124 Z3086 124),Z7539,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u72 Z332 72),Z4537,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5628 u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u80 Z2479 80),Z6520,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3359⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4926 u12 12),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5865,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2628,Z6798,Z2628,Z2628⟩,Z3647⟩,⟨⟨(R u20 Z1002 20),Z5211,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1976,Z6092,Z1976,Z1976⟩,⟨Z2841,(R Z7235 u88 88),Z2841,Z2841⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4354,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1310,Z5502,Z1310,Z1310⟩,⟨(R u124 Z2287 124),Z6416,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7575 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u1 Z408 1),Z4606,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1500,Z5721,Z1500,Z1500⟩,⟨(R u113 Z2512 113),Z6560,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3460⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4964 u12 12),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u100 Z1846 100),Z5986,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2748,Z6833,Z2748,Z2748⟩,Z3710⟩,⟨⟨(R u93 Z1077 93),Z5243,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2038,Z6150,Z2038,Z2038⟩,⟨(R u64 Z2857 64),Z7314,(R u64 Z2857 64),(R u64 Z2857 64)⟩,(R Z4068 u12 12)⟩⟩,⟨⟨⟨Z141,Z4406,Z141,Z141⟩,⟨Z1353,Z5540,Z1353,Z1353⟩,⟨(R u109 Z2325 109),(R Z6451 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3237,(R Z7639 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R Z4648 u103 103),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u93 Z1535 93),Z5749,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2531 49),Z6610,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3546⟩,⟨⟨(R u20 Z897 20),(R Z4987 u12 12),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u100 Z1862 100),Z6018,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2776,Z7039,Z2776,Z2776⟩,Z3759⟩,⟨⟨Z1121,(R Z5288 u103 103),Z1121,Z1121⟩,⟨Z2083,Z6211,Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z7491,(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4101 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4210,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1172,Z5437,Z1172,Z1172⟩,⟨(R (R u42 Z2161 42) u46 46),Z6350,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u27 Z3017 27),Z7516,(R u27 Z3017 27),(R u27 Z3017 27)⟩⟩,⟨⟨(R Z298 u78 78),Z4518,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u27 (R u20 Z1418 20) 27),(R Z5600 u103 103),(R u27 (R u20 Z1418 20) 27),(R u27 (R u20 Z1418 20) 27)⟩,⟨(R u109 Z2412 109),Z6494,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3320,Z7725,Z3320,Z3320⟩⟩,⟨⟨Z599,Z4715,Z599,Z599⟩,⟨(R u64 Z1624 64),(R Z5830 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2591 49),Z6674,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3616⟩,⟨⟨(R u20 Z990 20),(R (R Z5035 u12 12) u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1945 u46 46),Z6068,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2817,Z7165,Z2817,Z2817⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4319,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1214 20),Z5479,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2237,Z6390,Z2237,Z2237⟩,⟨(R u124 Z3093 124),Z7544,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z352 u103 103),Z4546,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1487 93),Z5639,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2492 49),Z6534,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3378⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R Z4932 u12 12),(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u42 Z1730 42),Z5954,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u124 (R u100 Z2662 100) 124),(R Z6806 u88 88),(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩,Z3672⟩,⟨⟨(R u20 Z1006 20),Z5218,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1984,Z6120,Z1984,Z1984⟩,⟨(R u64 Z2845 64),Z7258,(R u64 Z2845 64),(R u64 Z2845 64)⟩,Z3887⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4366,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1323,Z5512,Z1323,Z1323⟩,⟨(R u109 Z2313 109),Z6424,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7606,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z441 65),Z4616,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1504 29),(R Z5727 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2516 113),Z6578,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3465⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R Z4970 u12 12),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨(R u100 Z1850 100),Z5994,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2757,Z6918,Z2757,Z2757⟩,Z3719⟩,⟨⟨Z1095,(R Z5260 u103 103),Z1095,Z1095⟩,⟨(R (R Z2055 u8 8) u36 36),Z6160,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2867,(R Z7335 u88 88),Z2867,Z2867⟩,(R Z4077 u12 12)⟩⟩,⟨⟨⟨(R u100 (R u72 Z180 72) 100),Z4418,(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1357,Z5554,Z1357,Z1357⟩,⟨(R u109 Z2358 109),(R Z6458 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3261 u128 128),(R Z7645 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u27 Z531 27),Z4679,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u29 Z1556 29),(R Z5792 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2551 113),Z6618,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3564⟩,⟨⟨Z908,(R (R Z5004 u12 12) u103 103),Z908,Z908⟩,⟨(R u100 Z1866 100),Z6030,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2781,(R Z7083 u88 88),Z2781,Z2781⟩,Z3773⟩,⟨⟨(R Z1142 u88 88),Z5303,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2121 109),Z6218,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,Z7495,Z2946,Z2946⟩,(R Z4106 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4115 u12 12),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1148,Z5312,Z1148,Z1148⟩,⟨(R u42 Z2139 42),(R Z6246 u88 88),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R Z2968 u60 60),(R Z7503 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z247,(R Z4439 u103 103),Z247,Z247⟩,⟨(R u27 Z1369 27),Z5572,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u45 Z2384 45),(R Z6468 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3272 64),(R Z7661 u88 88),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z556,Z4692,Z556,Z556⟩,⟨(R u29 Z1567 29),Z5807,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),Z6636,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3575⟩,⟨⟨(R Z932 u84 84),(R Z5011 u12 12),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u45 Z1873 45),Z6046,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2786,Z7089,Z2786,Z2786⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4234,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1196 u88 88),Z5455,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2203,Z6362,Z2203,Z2203⟩,⟨(R u124 Z3030 124),Z7525,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z320,Z4530,Z320,Z320⟩,⟨(R (R Z1460 u84 84) u91 91),Z5607,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u64 Z2441 64),Z6504,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3335,Z7805,Z3335,Z3335⟩⟩,⟨⟨Z607,Z4720,Z607,Z607⟩,⟨Z1659,Z5853,Z1659,Z1659⟩,⟨(R u113 Z2612 113),Z6692,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3633⟩,⟨⟨(R u20 Z995 20),(R Z5047 u12 12),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1963,Z6078,Z1963,Z1963⟩,⟨Z2831,Z7206,Z2831,Z2831⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4336,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R Z5487 u103 103),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2242,(R Z6404 u88 88),Z2242,Z2242⟩,⟨(R (R u124 Z3101 124) u128 128),Z7559,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4552,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1492 93),Z5646,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),Z6544,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3422⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4953 u12 12),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1786 u36 36),Z5966,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2681,Z6815,Z2681,Z2681⟩,Z3682⟩,⟨⟨(R u29 Z1044 29),Z5230,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1998,Z6132,Z1998,Z1998⟩,⟨Z2850,Z7273,Z2850,Z2850⟩,(R Z4055 u12 12)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4379,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1332,Z5519,Z1332,Z1332⟩,⟨(R u109 Z2318 109),Z6434,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3205 u128 128),Z7625,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4628 u103 103),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1509 29),Z5739,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2522,Z6586,Z2522,Z2522⟩,Z3531⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4977 u12 12),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1855 100),Z6004,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2769,(R Z6959 u88 88),Z2769,Z2769⟩,Z3733⟩,⟨⟨Z1111,Z5267,Z1111,Z1111⟩,⟨Z2070,Z6198,Z2070,Z2070⟩,⟨(R Z2889 u88 88),(R Z7341 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩,(R Z4088 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4120 u12 12),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1155,(R Z5423 u103 103),Z1155,Z1155⟩,⟨(R u42 Z2150 42),Z6264,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u124 Z2983 124),(R Z7507 u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z270 u8 8),Z4452,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u27 Z1381 27),Z5577,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u45 Z2394 45),(R Z6476 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3279 64),(R Z7670 u88 88),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R Z562 u91 91),Z4701,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1582 93),Z5813,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2576 49),Z6654,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3593⟩,⟨⟨(R u27 (R u20 Z941 20) 27),(R Z5025 u12 12),(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨(R Z1920 u103 103),(R Z6054 u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2797,Z7099,Z2797,Z2797⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4240,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1202 20),Z5460,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2212,Z6374,Z2212,Z2212⟩,⟨(R u124 Z3080 124),Z7533,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z325 u8 8),Z4534,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u29 Z1476 29),Z5623,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2470 80),Z6514,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3352,Z7844,Z3352,Z3352⟩⟩,⟨⟨Z615,(R Z4922 u12 12),Z615,Z615⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5859,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2616 113),Z6793,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3642⟩,⟨⟨(R u20 Z999 20),(R Z5053 u12 12),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1973,Z6086,Z1973,Z1973⟩,⟨(R Z2838 u103 103),(R Z7227 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4348,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1304 u91 91),Z5498,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6412,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7571 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4599,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1497 93),(R Z5717 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2509 113),Z6552,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3455⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4960 u12 12),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1791,Z5980,Z1791,Z1791⟩,⟨(R u113 Z2719 113),(R Z6823 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3691⟩,⟨⟨Z1065,Z5236,Z1065,Z1065⟩,⟨Z2030,Z6140,Z2030,Z2030⟩,⟨(R u64 Z2854 64),Z7311,(R u64 Z2854 64),(R u64 Z2854 64)⟩,(R Z4064 u12 12)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4401,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1347,Z5536,Z1347,Z1347⟩,⟨(R u109 Z2322 109),Z6442,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3209,(R Z7636 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z506 u78 78),(R Z4636 u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1530 93),Z5745,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2526 49),Z6604,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3538⟩,⟨⟨Z883,(R (R Z4983 u12 12) u103 103),Z883,Z883⟩,⟨(R u100 Z1859 100),Z6012,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2773,(R Z6977 u88 88),Z2773,Z2773⟩,Z3741⟩,⟨⟨Z1118,Z5284,Z1118,Z1118⟩,⟨(R u100 (R u72 Z2074 72) 100),Z6204,(R u100 (R u72 Z2074 72) 100),(R u100 (R u72 Z2074 72) 100)⟩,⟨Z2893,Z7390,Z2893,Z2893⟩,(R Z4098 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4199,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1169,Z5430,Z1169,Z1169⟩,⟨(R (R u42 Z2157 42) u46 46),Z6278,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R Z2997 u106 106),Z7512,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u72 Z286 72),Z4463,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1413,Z5583,Z1413,Z1413⟩,⟨(R u45 Z2398 45),(R Z6484 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3317,Z7706,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z596 80),Z4706,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u93 Z1595 93),(R Z5826 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2586 49),Z6664,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3613⟩,⟨⟨(R Z985 u84 84),(R (R Z5031 u12 12) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1937,Z6062,Z1937,Z1937⟩,⟨Z2809,(R Z7111 u88 88),Z2809,Z2809⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4313,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1208 20),Z5475,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2225,Z6384,Z2225,Z2225⟩,⟨(R u124 Z3087 124),Z7540,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u72 Z334 72),Z4538,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1484 93),(R Z5630 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2482 u128 128),Z6524,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3372⟩,⟨⟨(R u14 Z688 14),(R Z4928 u12 12),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5868,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2649 u36 36) u60 60),Z6799,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,Z3649⟩,⟨⟨(R u20 Z1003 20),Z5213,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1978,Z6106,Z1978,Z1978⟩,⟨(R u64 Z2842 64),Z7242,(R u64 Z2842 64),(R u64 Z2842 64)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4355,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1316,Z5505,Z1316,Z1316⟩,⟨(R u124 (R u100 Z2288 100) 124),Z6418,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7576 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u1 Z415 1),Z4607,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1501 29),Z5723,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2513 113),Z6564,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3462⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z4965 u12 12),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u100 Z1847 100),Z5988,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2749,Z6863,Z2749,Z2749⟩,Z3715⟩,⟨⟨(R u93 Z1082 93),Z5245,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2044,Z6152,Z2044,Z2044⟩,⟨(R u64 Z2858 64),(R Z7320 u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩,(R Z4070 u12 12)⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z4407,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1354,Z5541,Z1354,Z1354⟩,⟨(R u109 Z2326 109),(R Z6452 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3258 u128 128),(R Z7640 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z512,Z4674,Z512,Z512⟩,⟨Z1553,Z5752,Z1553,Z1553⟩,⟨(R u49 Z2532 49),Z6612,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3547⟩,⟨⟨(R u20 Z898 20),(R Z4989 u12 12),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u100 Z1863 100),Z6020,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2777,Z7054,Z2777,Z2777⟩,Z3763⟩,⟨⟨Z1128,Z5299,Z1128,Z1128⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6212,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u113 Z2934 113),Z7492,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4102 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4211,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1173,Z5438,Z1173,Z1173⟩,⟨Z2189,Z6352,Z2189,Z2189⟩,⟨(R u27 Z3018 27),Z7517,(R u27 Z3018 27),(R u27 Z3018 27)⟩⟩,⟨⟨Z300,Z4520,Z300,Z300⟩,⟨(R u20 Z1424 20),Z5602,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2420 109),Z6496,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3321,Z7743,Z3321,Z3321⟩⟩,⟨⟨Z600,Z4716,Z600,Z600⟩,⟨(R Z1627 u16 16),(R Z5831 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2602 113),Z6676,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3618⟩,⟨⟨(R u20 Z991 20),(R Z5042 u12 12),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1946 u46 46),Z6070,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2818,Z7177,Z2818,Z2818⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4325,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1216,Z5480,Z1216,Z1216⟩,⟨Z2238,Z6394,Z2238,Z2238⟩,⟨(R u124 Z3094 124),Z7546,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u72 Z380 72),Z4547,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1488 93),Z5641,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2493 49),Z6535,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3382⟩,⟨⟨Z724,(R Z4933 u12 12),Z724,Z724⟩,⟨(R Z1735 u36 36),Z5956,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u124 Z2665 124),Z6807,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3674⟩,⟨⟨(R u20 Z1007 20),Z5221,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1987,(R Z6122 u88 88),Z1987,Z1987⟩,⟨Z2846,Z7265,Z2846,Z2846⟩,Z3888⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4367,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1327,(R Z5513 u103 103),Z1327,Z1327⟩,⟨(R u109 Z2314 109),Z6426,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,Z7608,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z446 65),Z4618,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1505 29),(R Z5728 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),Z6579,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4971 u12 12) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1851 100),Z5996,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2762,Z6946,Z2762,Z2762⟩,Z3724⟩,⟨⟨Z1096,Z5262,Z1096,Z1096⟩,⟨(R (R Z2056 u8 8) u36 36),Z6182,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2869,(R Z7336 u88 88),Z2869,Z2869⟩,(R Z4078 u12 12)⟩⟩,⟨⟨⟨(R u100 (R u72 Z185 72) 100),Z4426,(R u100 (R u72 Z185 72) 100),(R u100 (R u72 Z185 72) 100)⟩,⟨Z1358,Z5555,Z1358,Z1358⟩,⟨(R u109 Z2363 109),(R Z6460 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3263,(R Z7646 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R Z534 u12 12),Z4680,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1557 29),Z5802,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2552 113),Z6620,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3566⟩,⟨⟨Z926,(R Z5006 u12 12),Z926,Z926⟩,⟨(R u100 Z1867 100),Z6032,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2782,Z7085,Z2782,Z2782⟩,Z3793⟩,⟨⟨(R Z1143 u88 88),Z5305,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2122 109),Z6220,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u42 Z2952 42),Z7497,(R u42 Z2952 42),(R u42 Z2952 42)⟩,(R Z4107 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4116 u12 12),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1149,Z5418,Z1149,Z1149⟩,⟨(R u42 Z2140 42),Z6250,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u124 Z2973 124),(R Z7504 u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u14 Z256 14),Z4447,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u27 Z1370 27),Z5573,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R u45 Z2385 45),(R Z6470 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3273 64),(R Z7663 u88 88),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R Z559 u91 91),Z4694,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1568 29),Z5809,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2557 113),Z6640,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3578⟩,⟨⟨(R Z933 u84 84),(R (R Z5021 u12 12) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z1905 109),Z6048,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,Z7091,Z2787,Z2787⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4235,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1197 u88 88),(R Z5456 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2209,Z6366,Z2209,Z2209⟩,⟨(R u124 Z3031 124),Z7527,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4531,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1469 29),Z5619,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u64 Z2452 64),Z6508,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3337,Z7810,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z608 80),Z4730,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5855,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2613 113),Z6696,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3635⟩,⟨⟨(R u20 Z996 20),(R Z5049 u12 12),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1969,Z6080,Z1969,Z1969⟩,⟨(R Z2834 u103 103),Z7207,(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3873⟩⟩,⟨⟨⟨Z87,(R Z4338 u103 103),Z87,Z87⟩,⟨(R u93 Z1286 93),Z5494,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u42 Z2243 42),Z6406,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u124 Z3102 124),(R Z7567 u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4590 u103 103),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1493 93),Z5648,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),Z6546,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3451⟩,⟨⟨(R Z750 u13 13),(R Z4955 u12 12),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R Z1787 u36 36),Z5974,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2682 49),(R Z6818 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3684⟩,⟨⟨(R u29 Z1050 29),Z5231,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1999,Z6134,Z1999,Z1999⟩,⟨(R u64 Z2851 64),Z7285,(R u64 Z2851 64),(R u64 Z2851 64)⟩,(R Z4056 u12 12)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4386,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1335,Z5520,Z1335,Z1335⟩,⟨(R u109 Z2319 109),Z6436,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3206 u128 128),(R Z7633 u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u42 (R u14 Z478 14) 42),(R Z4631 u103 103),(R u42 (R u14 Z478 14) 42),(R u42 (R u14 Z478 14) 42)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5741,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2523 49),Z6588,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3533⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4978 u12 12),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1856 100),Z6006,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2770,(R Z6971 u88 88),Z2770,Z2770⟩,Z3735⟩,⟨⟨Z1114,Z5279,Z1114,Z1114⟩,⟨(R u72 Z2071 72),Z6199,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R Z2890 u88 88) u128 128),Z7345,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩,(R (R Z4090 u12 12) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4194,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1158,Z5425,Z1158,Z1158⟩,⟨(R u42 Z2151 42),Z6268,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u124 Z2985 124),(R Z7508 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u72 Z276 72),Z4454,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u27 Z1382 27),Z5579,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u45 Z2395 45),(R Z6478 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3280 64),(R Z7673 u88 88),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z563 u91 91),Z4702,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1583 93),Z5816,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2577 49),Z6656,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3594⟩,⟨⟨Z981,(R Z5027 u12 12),Z981,Z981⟩,⟨Z1924,(R Z6056 u88 88),Z1924,Z1924⟩,⟨Z2801,Z7100,Z2801,Z2801⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4247,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1203,Z5462,Z1203,Z1203⟩,⟨Z2215,Z6378,Z2215,Z2215⟩,⟨(R u124 Z3081 124),Z7535,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u72 Z328 72),Z4535,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1477 29),(R Z5626 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2474 80),Z6516,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3353,Z7846,Z3353,Z3353⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4923 u12 12),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5862,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2617 113),(R Z6794 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3644⟩,⟨⟨(R u20 Z1000 20),(R Z5056 u12 12),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1974,Z6088,Z1974,Z1974⟩,⟨(R Z2839 u103 103),(R Z7230 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4350,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,Z5499,Z1307,Z1307⟩,⟨(R u124 Z2278 124),Z6414,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7572 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4603,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1498 93),Z5719,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2510 113),Z6554,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3456⟩,⟨⟨(R u80 Z809 80),(R Z4961 u12 12),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u100 Z1799 100),(R Z5982 u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2731,(R Z6826 u88 88),Z2731,Z2731⟩,Z3707⟩,⟨⟨(R u93 Z1070 93),Z5241,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2032,Z6146,Z2032,Z2032⟩,⟨(R u64 Z2855 64),Z7312,(R u64 Z2855 64),(R u64 Z2855 64)⟩,(R Z4066 u12 12)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4402,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1348,Z5537,Z1348,Z1348⟩,⟨(R u109 Z2323 109),Z6444,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3211,(R Z7637 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4643 u103 103),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u93 Z1531 93),Z5746,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2527 49),Z6606,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3540⟩,⟨⟨(R u20 Z894 20),(R Z4985 u12 12),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u100 Z1860 100),Z6014,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2774,(R Z6978 u88 88),Z2774,Z2774⟩,Z3756⟩,⟨⟨Z1119,(R Z5286 u103 103),Z1119,Z1119⟩,⟨(R u100 (R u72 Z2075 72) 100),Z6208,(R u100 (R u72 Z2075 72) 100),(R u100 (R u72 Z2075 72) 100)⟩,⟨(R u49 Z2895 49),(R Z7489 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4099 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4203,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1170,Z5432,Z1170,Z1170⟩,⟨(R (R u42 Z2158 42) u46 46),Z6280,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨Z2999,Z7514,Z2999,Z2999⟩⟩,⟨⟨(R u72 Z289 72),Z4466,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u27 Z1414 27),Z5586,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2409 109),(R Z6486 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3318,Z7712,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z597 80),Z4707,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R Z1604 u91 91),(R Z5827 u103 103),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u49 Z2587 49),Z6666,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3614⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (R Z5032 u12 12) u103 103),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1940,Z6064,Z1940,Z1940⟩,⟨Z2810,Z7148,Z2810,Z2810⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4314,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1210,Z5476,Z1210,Z1210⟩,⟨Z2235,Z6386,Z2235,Z2235⟩,⟨(R u124 Z3088 124),Z7542,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z340,Z4539,Z340,Z340⟩,⟨(R u93 Z1485 93),(R Z5631 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2490 49),Z6526,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3373⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R Z4929 u12 12) u103 103),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1712,Z5871,Z1712,Z1712⟩,⟨(R u124 Z2659 124),Z6800,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3651⟩,⟨⟨(R u20 Z1004 20),Z5216,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1981,Z6114,Z1981,Z1981⟩,⟨Z2843,Z7246,Z2843,Z2843⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4356,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1321,Z5508,Z1321,Z1321⟩,⟨(R u45 Z2306 45),Z6420,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7582,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z429 u13 13),Z4608,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u29 Z1502 29),Z5724,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),Z6570,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3463⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z4966 u12 12),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u100 Z1848 100),Z5990,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2750,Z6876,Z2750,Z2750⟩,Z3716⟩,⟨⟨(R u93 Z1083 93),Z5246,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2052 u8 8) u36 36),Z6154,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2859,Z7325,Z2859,Z2859⟩,(R Z4071 u12 12)⟩⟩,⟨⟨⟨(R u100 (R u72 Z174 72) 100),Z4414,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨Z1355,(R Z5551 u103 103),Z1355,Z1355⟩,⟨(R u109 Z2328 109),(R Z6454 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3259 u128 128),(R Z7641 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u27 Z524 27),Z4675,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u29 (R u27 Z1554 27) 29),(R Z5790 u103 103),(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u113 Z2549 113),Z6614,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3551⟩,⟨⟨Z900,(R Z4990 u12 12),Z900,Z900⟩,⟨(R u100 Z1864 100),Z6022,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2778,(R Z7056 u88 88),Z2778,Z2778⟩,Z3765⟩,⟨⟨Z1139,Z5301,Z1139,Z1139⟩,⟨(R u45 (R u42 Z2089 42) 45),Z6214,(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,⟨(R u113 Z2939 113),Z7493,(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4103 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4212,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1187,Z5439,Z1187,Z1187⟩,⟨Z2197,(R Z6354 u88 88),Z2197,Z2197⟩,⟨(R Z3020 u60 60),Z7522,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z315,(R Z4522 u103 103),Z315,Z315⟩,⟨(R u124 Z1452 124),Z5603,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2421 109),Z6498,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3325,Z7761,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z603 80),Z4717,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u80 Z1638 80),(R Z5833 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2603 113),Z6678,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3619⟩,⟨⟨(R u20 Z992 20),(R Z5043 u12 12),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1948 u46 46),Z6072,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2820,Z7202,Z2820,Z2820⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4326,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1219 20),(R Z5482 u103 103),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2239,Z6396,Z2239,Z2239⟩,⟨(R u124 Z3098 124),Z7552,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4548,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1489 93),Z5642,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2498 49),Z6536,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3384⟩,⟨⟨Z741,(R Z4935 u12 12),Z741,Z741⟩,⟨(R u100 Z1751 100),Z5958,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u100 Z2666 100),Z6810,(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3675⟩,⟨⟨(R u20 Z1008 20),Z5222,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1990,(R Z6124 u88 88),Z1990,Z1990⟩,⟨Z2847,Z7266,Z2847,Z2847⟩,(R Z3942 u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4368,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1328,Z5515,Z1328,Z1328⟩,⟨(R u109 Z2315 109),Z6428,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3169 64),Z7609,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4619,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5730 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2518 113),Z6580,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4973 u12 12),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1852 100),Z5998,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2763,(R Z6947 u88 88),Z2763,Z2763⟩,Z3725⟩,⟨⟨Z1102,Z5263,Z1102,Z1102⟩,⟨(R u100 Z2067 100),Z6184,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2872,(R Z7337 u88 88),Z2872,Z2872⟩,(R Z4079 u12 12)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4427,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1359,(R Z5560 u103 103),Z1359,Z1359⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z6462 u88 88),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R u64 Z3266 64),(R Z7648 u88 88),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z542,Z4687,Z542,Z542⟩,⟨(R u29 (R u27 Z1564 27) 29),Z5803,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R u113 Z2553 113),Z6624,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3569⟩,⟨⟨Z927,(R Z5007 u12 12),Z927,Z927⟩,⟨(R u100 Z1868 100),Z6034,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2783,Z7086,Z2783,Z2783⟩,Z3794⟩,⟨⟨(R Z1144 u88 88),Z5306,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2128 109),Z6228,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u42 Z2956 42),Z7498,(R u42 Z2956 42),(R u42 Z2956 42)⟩,(R Z4108 u12 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27943 ok27943)
