import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s39901 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114783927) (lf 6051171644292049518604) (lf 57349)) (node (lf 319523) (lf 1143997876692082712) (lf 891803991590617126) (lf 319523)) (node (lf 2056371) (lf 6715389547731715719196) (lf 2056371) (lf 2056371)) (node (lf 53332287348761) (lf 1130493675953225742) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 73735) (lf 3277077) (lf 8781713105571002810380) (lf 73735)) (node (lf 59926403964965) (lf 1008901984982138926) (lf 7305793459875714990136) (lf 59926403964965)) (node (lf 97926681115941660810297348) (lf 8264925065921484406828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 1130511270421233712) (lf 876647) (lf 876647))) (node (node (lf 663565) (lf 3162439) (lf 8560172037099036901396) (lf 663565)) (node (lf 62126769446959) (lf 954873085252239432) (lf 9076861042636729712710) (lf 62126769446959)) (node (lf 936859236700815496) (lf 7822284277342989189172) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282160193960349040712) (lf 1130534363923857512) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 118209782145171) (lf 3408241) (lf 9002839860469435924516) (lf 118209782145171)) (node (lf 93694038668630720082395158) (lf 7084324427007554584600) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101206729) (lf 8855392028460266979400) (lf 15101206729) (lf 15101206729)) (node (lf 62129856913457) (lf 747672310840082440) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1335431) (lf 2056435) (lf 6493992581253686394892) (lf 1335431)) (node (lf 1026919682631049378) (lf 900805692213452828) (lf 9076861025044543668262) (lf 1026919682631049378)) (node (lf 12685058221) (lf 8264925057125391384604) (lf 12685058221) (lf 12685058221)) (node (lf 778267) (lf 1130512368053829652) (lf 778267) (lf 778267))) (node (node (lf 2885804043) (lf 3162407) (lf 738668412804562958) (lf 2885804043)) (node (lf 130304007577765) (lf 1008905283517022260) (lf 1044936275599753272) (lf 130304007577765)) (node (lf 47833655336967) (lf 7527172396562072010796) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925283) (lf 1130531062167699512) (lf 1925283) (lf 1925283))) (node (node (lf 29139004465171) (lf 3391829) (lf 7305703369191469744150) (lf 29139004465171)) (node (lf 1080969475564880044) (lf 1008918473160097859) (lf 127551939608664) (lf 1080969475564880044)) (node (lf 59928551661581) (lf 9372026952319524274228) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194661) (lf 5534653800828964536328) (lf 7584194661) (lf 7584194661))) (node (node (lf 5972893717) (lf 3375485) (lf 936838888352776228) (lf 5972893717)) (node (lf 105015642742935) (lf 8855220865286147522584) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 8265105231896812109908) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 792708309798223880) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 9463472261) (lf 14093884494345342271550) (lf 8560081960708442816524) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1080971123422527516) (lf 7674728336952530599984) (lf 8486322024707295297670)) (node (lf 1564855) (lf 8264961085922410414108) (lf 1564855) (lf 1564855)) (node (lf 6510321693) (lf 1130533258909286422) (lf 6510321693) (lf 6510321693))) (node (node (lf 112710479093893) (lf 3408175) (lf 882783600880680974) (lf 112710479093893)) (node (lf 61026049810447) (lf 1008906383028650038) (lf 9076689904751377694788) (lf 61026049810447)) (node (lf 57729259987013) (lf 7084360467899201519662) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1130538759554515012) (lf 15638241477) (lf 15638241477))) (node (node (lf 86321931657349) (lf 3359067) (lf 82471962738710) (lf 86321931657349)) (node (lf 31339638464533) (lf 1144030866671910996) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132676) (lf 8265096208204882935862) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 6051198663690790535176) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101165338624136) (lf 878287699444989976) (lf 1062939680603734052) (lf 101165338624136)) (node (lf 4362543157) (lf 8855256894083166552088) (lf 4362543157) (lf 4362543157)) (node (lf 121510330671253) (lf 747672307484549128) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896691) (lf 9002893888271801679880) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2617368583) (lf 3195139) (lf 882782501369053196) (lf 2617368583)) (node (lf 7046733833) (lf 1008900880973979692) (lf 9076734929752535203888) (lf 7046733833)) (node (lf 106115624272048) (lf 7822338307344378200092) (lf 106115624272048) (lf 106115624272048)) (node (lf 8523604055) (lf 137999716188196) (lf 8523604055) (lf 8523604055))) (node (node (lf 1171591) (lf 3359035) (lf 9002749779680795328532) (lf 1171591)) (node (lf 131403384938639) (lf 963875884313002048) (lf 9003083072441500418116) (lf 131403384938639)) (node (lf 57729796874249) (lf 8265060175009817395246) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 1130531063778312272) (lf 7449927719) (lf 7449927719))) (node (node (lf 1237015) (lf 3178857) (lf 7231916400593078714404) (lf 1237015)) (node (lf 134702322458773) (lf 1144046255204073539) (lf 134702322458773) (lf 134702322458773)) (node (lf 114362766901390) (lf 9371864829330008408128) (lf 114362766901390) (lf 114362766901390)) (node (lf 17114734831) (lf 9076473698983914684424) (lf 17114734831) (lf 17114734831))) (node (node (lf 12751913102) (lf 900827138058944536) (lf 7674674288259443916838) (lf 12751913102)) (node (lf 499755) (lf 7896125281440327368728) (lf 499755) (lf 499755)) (node (lf 103366625961301253300994070) (lf 1130484879725854732) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1103514964915290292) (lf 1044909887320686600) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 548871) (lf 9372058511608756486326) (lf 5534689831825006821388) (lf 548871)) (node (lf 1368227) (lf 878296495806578716) (lf 891803994274971686) (lf 1368227)) (node (lf 4362575925) (lf 7822194192156302082076) (lf 4362575925) (lf 4362575925)) (node (lf 48933972287513) (lf 1130511268139532302) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 598025) (lf 3326231) (lf 6051207674188580175886) (lf 598025)) (node (lf 90671650296583557193433100) (lf 1080971124630487086) (lf 9002893914660080746552) (lf 90671650296583557193433100)) (node (lf 112713432342661) (lf 8264952087519248678956) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 138000521166896) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5436219401) (lf 3342663) (lf 1044916484390453268) (lf 5436219401)) (node (lf 4362477613) (lf 963880284506996808) (lf 1098987169320435782) (lf 4362477613)) (node (lf 1044949476249731208) (lf 9371810779537410097204) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175145189) (lf 1130534364192292972) (lf 16175145189) (lf 16175145189))) (node (node (lf 7896026202252887867526) (lf 3277173) (lf 7674728330355460833316) (lf 7896026202252887867526)) (node (lf 93696104730989123407757334) (lf 7895981166252251250712) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178579145) (lf 9371909869724328706120) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695761) (lf 9076545756577952743432) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1597579) (lf 1711438234930479196) (lf 738667313292935180) (lf 1597579)) (node (lf 1368103) (lf 918841536836894748) (lf 1107976776389148710) (lf 1368103)) (node (lf 1564735) (lf 7379508363183486566428) (lf 1564735) (lf 1564735)) (node (lf 12765570287955020955674) (lf 1130533258775068692) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 11476787339) (lf 3309863) (lf 8560081961807954444302) (lf 11476787339)) (node (lf 130303739076749) (lf 1080971125033140276) (lf 8707908139066776682552) (lf 130303739076749)) (node (lf 98531217821732469624815622) (lf 9371846803936382615596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 1130538758749208632) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 29139004465157) (lf 3539285) (lf 9076590800270807924758) (lf 29139004465157)) (node (lf 3691421747) (lf 1144026466477916236) (lf 130850474541144) (lf 3691421747)) (node (lf 100344827939109294114947084) (lf 7896071254737473241142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693613) (lf 7674476113383164837896) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972893705) (lf 3473789) (lf 9002947946860493013028) (lf 5972893705)) (node (lf 9076653869361651925158) (lf 7379508360984463310872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972254741) (lf 9371954912317672259668) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057856721) (lf 828737104132898824) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 10000375941) (lf 140204511707326) (lf 792710508821479436) (lf 10000375941)) (node (lf 7046750245) (lf 810742501865848876) (lf 9002893910262034235440) (lf 7046750245)) (node (lf 2089151) (lf 7527136358968959959068) (lf 2089151) (lf 2089151)) (node (lf 761933) (lf 137998776664086) (lf 761933) (lf 761933))) (node (node (lf 918820095354028164) (lf 3375413) (lf 936826796409225230) (lf 918820095354028164)) (node (lf 91277957880799342247591950) (lf 1080971125167358006) (lf 8707800059272789360708) (lf 91277957880799342247591950)) (node (lf 44535120453641) (lf 8264961095818015064110) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 1130517868967493702) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108257235077) (lf 3490139) (lf 1098960781041369110) (lf 117108257235077)) (node (lf 93089501971846011145191444) (lf 1080981569252753494) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854107422429315212) (lf 8855446061760190873654) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574767) (lf 7674512142180183867400) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 4093878293) (lf 878297595049787416) (lf 6789194543922755797030) (lf 4093878293)) (node (lf 11511056563710617616408) (lf 7822284261949826400280) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1098999269653364884) (lf 1130511267736879112) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880243) (lf 891787498916200456) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 891789700623810572) (lf 4765048839)) (node (lf 7046897673) (lf 1144008874291871788) (lf 1098975073886994480) (lf 7046897673)) (node (lf 614467) (lf 9371864809538799108124) (lf 614467) (lf 614467)) (node (lf 6510288977) (lf 1130504672680280102) (lf 6510288977) (lf 6510288977))) (node (node (lf 3288457229) (lf 3506491) (lf 8560036929110215540756) (lf 3288457229)) (node (lf 8781505959783715651726) (lf 1008911876090257472) (lf 936857580050448454) (lf 8781505959783715651726)) (node (lf 99135754527527676485861384) (lf 9371900848231422787630) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 1130538760359821392) (lf 16040927463) (lf 16040927463))) (node (node (lf 84023517546404981246148614) (lf 3309929) (lf 8560081973902582349860) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 6641530511643681980440) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1712209) (lf 9371900858127027437632) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 6789140484234552836104) (lf 16040943791) (lf 16040943791))) (node (node (lf 12751913102) (lf 954852741401444376) (lf 8781478932684030279718) (lf 12751913102)) (node (lf 516123) (lf 7896161310237346398232) (lf 516123) (lf 516123)) (node (lf 135804116164807) (lf 1130504670935449612) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975162423) (lf 1107960283043397640) (lf 69826975162423) (lf 69826975162423))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16443580601) (lf 7231790286609372577804) (lf 77978150488493595035746308)) (node (lf 3557138469) (lf 810733699330375708) (lf 1044926379995103270) (lf 3557138469)) (node (lf 4094074909) (lf 9371720694350722990108) (lf 4094074909) (lf 4094074909)) (node (lf 12691760790363645214744) (lf 1130531059349127182) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 83572078723204) (lf 3473693) (lf 7231862345302922264590) (lf 83572078723204)) (node (lf 90673421238059478307602444) (lf 864790095440904244) (lf 8560181064089500958776) (lf 90673421238059478307602444)) (node (lf 125907840311429) (lf 8264961094718503436332) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876163) (lf 1130537658700693552) (lf 1876163) (lf 1876163))) (node (node (lf 1543675923) (lf 3391821) (lf 1044916486001197076) (lf 1543675923)) (node (lf 925745) (lf 1080973874818842696) (lf 114357799944272) (lf 925745)) (node (lf 1925323) (lf 8265060178308352278580) (lf 1925323) (lf 1925323)) (node (lf 7449976939) (lf 1130537662861443182) (lf 7449976939) (lf 7449976939))) (node (node (lf 31337759301653) (lf 3211639) (lf 9002893903664964468772) (lf 31337759301653)) (node (lf 105015777091751) (lf 6641611576436974796824) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 8265096220299510841420) (lf 1728595) (lf 1728595)) (node (lf 62129722499121) (lf 7305703361494888349704) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1089541) (lf 1711431637323710524) (lf 747674509863337996) (lf 1089541)) (node (lf 6912663591) (lf 963859940924637212) (lf 828759094365454384) (lf 6912663591)) (node (lf 4228309039) (lf 8264952078723155656732) (lf 4228309039) (lf 4228309039)) (node (lf 1728715) (lf 1130494776001740822) (lf 1728715) (lf 1728715))) (node (node (lf 3020136461) (lf 3457321) (lf 7674674275065304383502) (lf 3020136461)) (node (lf 8707709976289488486540) (lf 864791188510081078) (lf 1062950675720011832) (lf 8707709976289488486540)) (node (lf 118210990497927) (lf 9371864818334892130348) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 936856480001851419) (lf 7047258181) (lf 7047258181))) (node (node (lf 83418980840614172431630340) (lf 3473751) (lf 8560172038198548529174) (lf 83418980840614172431630340)) (node (lf 16308936883) (lf 963886874261880899) (lf 1099005861018108008) (lf 16308936883)) (node (lf 130305886871749) (lf 7527172402059630149686) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873069) (lf 630578723212591112) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 101715094462613) (lf 3383707) (lf 1062939679261392932) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 8264952076524132401176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 9372026971011221946454) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919587536) (lf 9076626821371245559816) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 13221666949) (lf 70927023743073) (lf 828739303156154380) (lf 13221666949)) (node (lf 3825524745) (lf 878307491996762156) (lf 8560181059691454447664) (lf 3825524745)) (node (lf 8657575993) (lf 8855301932278463594524) (lf 8657575993) (lf 8657575993)) (node (lf 15101305037) (lf 1130500274499485732) (lf 15101305037) (lf 15101305037))) (node (node (lf 918828892453707908) (lf 3522869) (lf 9076861011850404134926) (lf 918828892453707908)) (node (lf 105015240155303) (lf 900827140743299136) (lf 1098986069003272260) (lf 105015240155303)) (node (lf 48933703852101) (lf 7896071250339426730030) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003074085041038983332) (lf 1130533262130511942) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117110136348821) (lf 3440993) (lf 7305658340891777351716) (lf 117110136348821)) (node (lf 101716973740181) (lf 1144031966183538774) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040730823) (lf 7896107289032050409536) (lf 16040730823) (lf 16040730823)) (node (lf 13503584177088541540398) (lf 9002677715489687502856) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 121506572181645) (lf 819744752580083736) (lf 792724799788285990) (lf 121506572181645)) (node (lf 12953526455) (lf 9371810764144247308312) (lf 12953526455) (lf 12953526455)) (node (lf 1761367) (lf 137997836812296) (lf 1761367) (lf 1761367)) (node (lf 7852679221) (lf 9002902895471056437256) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 8781587004781436207116) (lf 13355786375)) (node (lf 1400875) (lf 864786796906020910) (lf 8781695110963702595632) (lf 1400875)) (node (lf 1663171) (lf 9371900838335818137628) (lf 1663171) (lf 1663171)) (node (lf 15101296848) (lf 137999850078246) (lf 15101296848) (lf 15101296848))) (node (node (lf 5435940873) (lf 3522881) (lf 7674638249566820237332) (lf 5435940873)) (node (lf 3288719405) (lf 1080971125838446656) (lf 1044943972181147718) (lf 3288719405)) (node (lf 128107132035271) (lf 7084369478396991160372) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 138004547862616) (lf 16577847527) (lf 16577847527))) (node (node (lf 118207768879251) (lf 3309933) (lf 9076590807967389319204) (lf 118207768879251)) (node (lf 31339772796967) (lf 7526974227183351070744) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965261) (lf 8855446067257749012544) (lf 7583965261) (lf 7583965261)) (node (lf 9372026984762366017710) (lf 8707601867903835865096) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 532509) (lf 963877532842246168) (lf 7305793449980110340134) (lf 532509)) (node (lf 1564861) (lf 8265105198911463276568) (lf 1564861) (lf 1564861)) (node (lf 118211594469526) (lf 137998105247756) (lf 118211594469526) (lf 118211594469526)) (node (lf 13798732086116386258998) (lf 1044909888931430408) (lf 13798732086116386258998) (lf 13798732086116386258998))))) (node (node (node (node (lf 1335429) (lf 135256306679992) (lf 666609719254876172) (lf 1335429)) (node (lf 99517413499013) (lf 864780749122306076) (lf 8707908129171172032550) (lf 99517413499013)) (node (lf 499741) (lf 7379481341585722294300) (lf 499741) (lf 499741)) (node (lf 761939) (lf 1130494775867523092) (lf 761939) (lf 761939))) (node (node (lf 109961364447366) (lf 3195173) (lf 8560027918612425900046) (lf 109961364447366)) (node (lf 130303739125925) (lf 954862087988478004) (lf 8560226100085774745656) (lf 130303739125925)) (node (lf 8412670170696942895236) (lf 7896071249239915102252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 1130511270958104632) (lf 1892547) (lf 1892547))) (node (node (lf 12013723795) (lf 3539277) (lf 7674584207470803320854) (lf 12013723795)) (node (lf 132504104607919) (lf 954875284275494988) (lf 1062963869859545168) (lf 132504104607919)) (node (lf 59928820162629) (lf 8265105214304626065460) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 138005084897396) (lf 1941613) (lf 1941613))) (node (node (lf 48929945346057) (lf 3342711) (lf 8560181053094384680996) (lf 48929945346057)) (node (lf 135802102669463) (lf 7527055291976643887128) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916691) (lf 8855401037858544992332) (lf 14295916691) (lf 14295916691)) (node (lf 111225898279995991730552880) (lf 8707655911099364409352) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 4630618117) (lf 69826975227967) (lf 7231916387398939181068) (lf 4630618117)) (node (lf 819750800901554310) (lf 1008892084880957468) (lf 9002839867066505691184) (lf 819750800901554310)) (node (lf 12953575599) (lf 7379517370382741323804) (lf 12953575599) (lf 12953575599)) (node (lf 1810525) (lf 1130512368188047382) (lf 1810525) (lf 1810525))) (node (node (lf 95118293049483) (lf 3457325) (lf 7305793436785970806798) (lf 95118293049483)) (node (lf 26941189316623) (lf 918841538581725238) (lf 7674737355146901635140) (lf 26941189316623)) (node (lf 8486466154191170060422) (lf 8265105209906579554348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 1130531062973005892) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108257235091) (lf 3211609) (lf 891795198181949462) (lf 117108257235091)) (node (lf 1482805) (lf 1008922877850550356) (lf 9076897092324469669996) (lf 1482805)) (node (lf 121510062301325) (lf 8855337975369133785142) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080994218402152652) (lf 639585919782993928) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 84122707067016) (lf 3506559) (lf 8781695104366632828964) (lf 84122707067016)) (node (lf 31339772813337) (lf 7379517368183718068248) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726248130400518164) (lf 1130481580922486792) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1085498367650955440) (lf 882780299661443080) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1543577607) (lf 8657969217) (lf 7674728317161321299980) (lf 1543577607)) (node (lf 3288637449) (lf 963864889196724268) (lf 891809491833110576) (lf 3288637449)) (node (lf 869299194305118384) (lf 7896107269240841109532) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832738461) (lf 1130531060825522212) (lf 14832738461) (lf 14832738461))) (node (node (lf 11745222795) (lf 3473719) (lf 6125057704176870785044) (lf 11745222795)) (node (lf 131403519221903) (lf 954868685058244672) (lf 9076843027138708570180) (lf 131403519221903)) (node (lf 48933166948361) (lf 7822320302841473335342) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 108860241657883) (lf 7047274567) (lf 7047274567))) (node (node (lf 7822230220957885309074) (lf 3162467) (lf 8707610890496253411364) (lf 7822230220957885309074)) (node (lf 103916265447573) (lf 1144037461594194016) (lf 103916265447573) (lf 103916265447573)) (node (lf 13624729743) (lf 7822338327135587500096) (lf 13624729743) (lf 13624729743)) (node (lf 132507192090799) (lf 6789077433839769534472) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 120958896808084) (lf 864774695835664408) (lf 9076590809066900946982) (lf 120958896808084)) (node (lf 12416622745) (lf 8265042148516679974936) (lf 12416622745) (lf 12416622745)) (node (lf 48934106488855) (lf 1130537656016338952) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662517) (lf 8560226073697495678984) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11208417415) (lf 3375377) (lf 76974404599820) (lf 11208417415)) (node (lf 15772000427) (lf 918829992434565166) (lf 1062946277673500720) (lf 15772000427)) (node (lf 55531042086981) (lf 8855446047466539712540) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843408) (lf 1130537658029604902) (lf 1843408) (lf 1843408))) (node (node (lf 106505) (lf 3227973) (lf 792714906867990548) (lf 106505)) (node (lf 4362477615) (lf 918844280247222339) (lf 8707908146763358076998) (lf 4362477615)) (node (lf 114912455598217) (lf 8855256909476329340980) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 135247849783323) (lf 16577781927) (lf 16577781927))) (node (node (lf 118207768879239) (lf 3260783) (lf 7674674287159932289060) (lf 118207768879239)) (node (lf 30239992635415) (lf 8855139800492854706200) (lf 30239992635415) (lf 30239992635415)) (node (lf 12396716473473078755400) (lf 8855355999663247949896) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946257) (lf 6789149491433807593480) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 794649) (lf 1080953530968047640) (lf 8707745999584586399782) (lf 794649)) (node (lf 1564851) (lf 9371954879332323426328) (lf 1564851) (lf 1564851)) (node (lf 53332287348821) (lf 1130537656284774412) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880279) (lf 9003083039456151584776) (lf 16577880279) (lf 16577880279)))))) (node (node (node (node (node (lf 155653) (lf 16577781975) (lf 6493893502061884063756) (lf 155653)) (node (lf 352291) (lf 1144021517937393688) (lf 8560181054193896308774) (lf 352291)) (node (lf 2056363) (lf 7084324429206577840156) (lf 2056363) (lf 2056363)) (node (lf 48934106505241) (lf 1130494775464869902) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 73733) (lf 3326229) (lf 9076861010750892507148) (lf 73733)) (node (lf 59926672416805) (lf 1008901980485607470) (lf 882806687940509752) (lf 59926672416805)) (node (lf 97926681115943859833552900) (lf 8855220876281263800364) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 1130512369932877872) (lf 942183) (lf 942183))) (node (node (lf 5436219405) (lf 3211591) (lf 8560181044298291658772) (lf 5436219405)) (node (lf 7583703087) (lf 963880277192015907) (lf 1062958372301406278) (lf 7583703087)) (node (lf 8560226109437932765320) (lf 7896071253637961613364) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145191) (lf 1130537662458789992) (lf 16175145191) (lf 16175145191))) (node (node (lf 12282159239) (lf 3457393) (lf 9076626836764408348708) (lf 12282159239)) (node (lf 93696104730989123407855654) (lf 7379472332187444281368) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16174948553) (lf 9371900862525073948744) (lf 16174948553) (lf 16174948553)) (node (lf 70926084202545) (lf 8560036922513145774088) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 1597575) (lf 2056427) (lf 6789140486433576091660) (lf 1597575)) (node (lf 1026915284114751620) (lf 900827138327379996) (lf 1062940780115361830) (lf 1026915284114751620)) (node (lf 12685058205) (lf 9371729701549977747484) (lf 12685058205) (lf 12685058205)) (node (lf 680011) (lf 1130517865612050452) (lf 680011) (lf 680011))) (node (node (lf 5033287691) (lf 3211559) (lf 6789149494732342476814) (lf 5033287691)) (node (lf 103915728511117) (lf 1008905279020490804) (lf 1062950674377670712) (lf 103915728511117)) (node (lf 12027736550504451858498) (lf 7822320301741961707564) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990851) (lf 1130533261190987832) (lf 1990851) (lf 1990851))) (node (node (lf 29139004497941) (lf 3424597) (lf 7674638250666331865110) (lf 29139004497941)) (node (lf 131954281685166) (lf 1008918479804039244) (lf 1099008059235991640) (lf 131954281685166)) (node (lf 100344827939109294114947140) (lf 7379562420672666271798) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194637) (lf 6124949611188743929864) (lf 7584194637) (lf 7584194637))) (node (node (lf 48929945329673) (lf 3391869) (lf 8560226089090658467876) (lf 48929945329673)) (node (lf 135802505322663) (lf 9371729699350954491928) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972369477) (lf 8855401042256591503444) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192074449) (lf 7231952413996934955016) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 10000343173) (lf 140204511772910) (lf 8707655913298387664908) (lf 10000343173)) (node (lf 3288653861) (lf 1144003926019784732) (lf 882802289893998640) (lf 3288653861)) (node (lf 17114325175) (lf 8855256896282189807644) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 1130534358420930582) (lf 6241820749) (lf 6241820749))) (node (node (lf 112711552835717) (lf 3440943) (lf 891790797451083790) (lf 112711552835717)) (node (lf 61026049777679) (lf 1008906378532118582) (lf 891820486949388356) (lf 61026049777679)) (node (lf 40136939708425) (lf 8264952088618760306734) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 107760730013723) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339658901) (lf 3391835) (lf 1044917585512824854) (lf 99516339658901)) (node (lf 64325255864357) (lf 1008923975214694486) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117504253868195217548) (lf 8855392018564662329398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080994217999302828) (lf 6124985639985762959368) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 237595) (lf 774708756306296856) (lf 1071946879858491428) (lf 237595)) (node (lf 35737953542169) (lf 9371765728147973521432) (lf 35737953542169) (lf 35737953542169)) (node (lf 134704470204565) (lf 1130494775062216712) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662547) (lf 9076680864566774104072) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 7674737324360576057356) (lf 4764852231)) (node (lf 3825606665) (lf 1008913530458210348) (lf 936845488106897456) (lf 3825606665)) (node (lf 106115490054320) (lf 7896125283639350624284) (lf 106115490054320) (lf 106115490054320)) (node (lf 1843297) (lf 792724797103849499) (lf 1843297) (lf 1843297))) (node (node (lf 1433743) (lf 3391803) (lf 738671711339446292) (lf 1433743)) (node (lf 7010555477762724118670) (lf 963875879145463872) (lf 1071964472044535876) (lf 7010555477762724118670)) (node (lf 57730333745161) (lf 8855355985369596788782) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 1130533262801600592) (lf 7986798663) (lf 7986798663))) (node (node (lf 47832447000599) (lf 3211625) (lf 7305703376888051138596) (lf 47832447000599)) (node (lf 6936804533563976614036) (lf 1144046259834699888) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 130855844003982) (lf 7896161332227578953792) (lf 130855844003982) (lf 130855844003982)) (node (lf 140203907735727) (lf 675614719486377992) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1228942) (lf 918823944382414872) (lf 828753596807315494) (lf 1228942)) (node (lf 499739) (lf 8265060162915189489688) (lf 499739) (lf 499739)) (node (lf 103367511432038939215151126) (lf 747674506507804684) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 1062924286098604040) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 155659) (lf 16577896681) (lf 6051198665889813790732) (lf 155659)) (node (lf 1400995) (lf 783715955829489692) (lf 936839987864404006) (lf 1400995)) (node (lf 4362575917) (lf 7895981168451274506268) (lf 4362575917) (lf 4362575917)) (node (lf 53332287234073) (lf 1130512367651176462) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 4899151881) (lf 3375389) (lf 6125057700878335901710) (lf 4899151881)) (node (lf 90673421238059478307651620) (lf 1144021519413788718) (lf 882806690624864312) (lf 90673421238059478307651620)) (node (lf 117111478853765) (lf 8855247897879028072492) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 1130531061630828592) (lf 1892581) (lf 1892581))) (node (node (lf 663601) (lf 3408201) (lf 1098959680724205588) (lf 663601)) (node (lf 7583703085) (lf 1008916274136809539) (lf 1107994368575193158) (lf 7583703085)) (node (lf 1679563) (lf 7822320306140008218676) (lf 1679563) (lf 1679563)) (node (lf 15638241481) (lf 1130537662727225452) (lf 15638241481) (lf 15638241481))) (node (node (lf 1253401) (lf 3309941) (lf 882795692824231972) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 8264916047727113371672) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 132506252353741) (lf 8855446071655795523656) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695729) (lf 747672313524437000) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1335443) (lf 1711438234930479164) (lf 6494001588452941152268) (lf 1335443)) (node (lf 3691372583) (lf 954852741669879836) (lf 7231952435987167510576) (lf 3691372583)) (node (lf 4362592311) (lf 7527082315773431414812) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 1130534358286712852) (lf 1810643) (lf 1810643))) (node (node (lf 13624270987) (lf 3375401) (lf 8707655914397899292686) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 1144013269854871604) (lf 1044936277210497080) (lf 6936768500368374268044)) (node (lf 12027736550504384708614) (lf 7822338316140471222316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876069) (lf 138001058365496) (lf 1876069) (lf 1876069))) (node (node (lf 46732801187861) (lf 3359063) (lf 792716006379618326) (lf 46732801187861)) (node (lf 7717953587) (lf 1144026463994478659) (lf 134149009473624) (lf 7717953587)) (node (lf 100344827939107644646129676) (lf 8265006136212335362102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315497005) (lf 630578720528236552) (lf 7315497005) (lf 7315497005))) (node (node (lf 5973155865) (lf 3506557) (lf 9076734923155465437220) (lf 5973155865)) (node (lf 9076653869361651925142) (lf 7527082313574408159256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327403610133) (lf 9372026969911710318676) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057856689) (lf 8560117987306438590472) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 11074117765) (lf 8658083953) (lf 7231952416195958210572) (lf 11074117765)) (node (lf 3825606695) (lf 810742495423397932) (lf 882802292578353200) (lf 3825606695)) (node (lf 1581121) (lf 7822284264148849655836) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 747687700647411739) (lf 6241755165) (lf 6241755165))) (node (node (lf 918828891447050372) (lf 3391797) (lf 1044913185855569934) (lf 918828891447050372)) (node (lf 91277957943850287122169870) (lf 1144021519950659638) (lf 936856483223175236) (lf 91277957943850287122169870)) (node (lf 57730333745223) (lf 7379562416274619760686) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 108857557303323) (lf 16443547845) (lf 16443547845))) (node (node (lf 117110136316053) (lf 3318163) (lf 6494001601647080685604) (lf 117110136316053)) (node (lf 93091568025198314593337380) (lf 1080981565829988419) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898083468) (lf 9371954895824997842998) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438324271) (lf 666607517547266056) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 6241361941) (lf 810737553325326360) (lf 7231916401692590342182) (lf 6241361941)) (node (lf 101717107974297) (lf 7896071238244798824472) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098995421161226388) (lf 1130512367248523272) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9224480056519836713138) (lf 8560181037701221892104) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 9597689991) (lf 3326211) (lf 936825694213242892) (lf 9597689991)) (node (lf 10920724719606016802824) (lf 1144008871808360492) (lf 1107982273275953200) (lf 10920724719606016802824)) (node (lf 680003) (lf 7896161312436369653788) (lf 680003) (lf 680003)) (node (lf 8657838169) (lf 1130511269750145062) (lf 8657838169) (lf 8657838169))) (node (node (lf 5435940877) (lf 3350935) (lf 9002758786880050085908) (lf 5435940877)) (node (lf 8781505959783715618958) (lf 1008913531800387648) (lf 8560226107782356140102) (lf 8781505959783715618958)) (node (lf 114912455614661) (lf 8265105211006091182126) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 114357799878683) (lf 16577798375) (lf 16577798375))) (node (node (lf 10256777044238889312262) (lf 3195245) (lf 8707655926492527198244) (lf 10256777044238889312262)) (node (lf 9002857884217955877012) (lf 6715317487938654404632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5436448841) (lf 8265105220901695832128) (lf 5436448841) (lf 5436448841)) (node (lf 17114718439) (lf 7674584199774221926408) (lf 17114718439) (lf 17114718439))) (node (node (lf 237593) (lf 954846689523949592) (lf 9002839861568947552294) (lf 237593)) (node (lf 417835) (lf 8265096191712208519192) (lf 417835) (lf 417835)) (node (lf 118211661586583) (lf 1130511268005314572) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975031351) (lf 74775381344264) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 1106053) (lf 16510779624) (lf 666609716570521612) (lf 1106053)) (node (lf 3557072901) (lf 819744752848519196) (lf 1062940778773020710) (lf 3557072901)) (node (lf 499765) (lf 6641611578635998052380) (lf 499765) (lf 499765)) (node (lf 12691792317210438467608) (lf 1130533258372415502) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 900803497552822404) (lf 3490077) (lf 7305649321597894688782) (lf 900803497552822404)) (node (lf 97318390292645) (lf 864790088998453300) (lf 8707755016679445807160) (lf 97318390292645)) (node (lf 8412670172896167502018) (lf 7379562415175108132908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 1130538758212337712) (lf 1876131) (lf 1876131))) (node (node (lf 10134659219) (lf 3440973) (lf 9076861015148939018260) (lf 10134659219)) (node (lf 7583834161) (lf 1144024264971190339) (lf 8707908152260916215888) (lf 7583834161)) (node (lf 1663115) (lf 8855355988668131672116) (lf 1663115) (lf 1663115)) (node (lf 16040960235) (lf 1130538762373087342) (lf 16040960235) (lf 16040960235))) (node (node (lf 48929945346069) (lf 3252619) (lf 882795695508586532) (lf 48929945346069)) (node (lf 105015777091735) (lf 6715398552731947221016) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839167571) (lf 8855392030659290234956) (lf 5839167571) (lf 5839167571)) (node (lf 70926084153393) (lf 7674638242969750470664) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 4630585349) (lf 2089087) (lf 8707610877302113878028) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 963856087936163868) (lf 8560118009296671146032) (lf 88859811120685952352403462)) (node (lf 8523341879) (lf 8855247889082935050268) (lf 8523341879) (lf 8523341879)) (node (lf 2056403) (lf 1130500273559961622) (lf 2056403) (lf 2056403))) (node (node (lf 5167620109) (lf 3375405) (lf 828740402667782158) (lf 5167620109)) (node (lf 8707709974640019669132) (lf 878307492667850806) (lf 9003083065844430651448) (lf 8707709974640019669132)) (node (lf 15503909063) (lf 8265096202707324796972) (lf 15503909063) (lf 15503909063)) (node (lf 7852630117) (lf 1130517868833275972) (lf 7852630117) (lf 7852630117))) (node (node (lf 83418980840616371656237060) (lf 3490135) (lf 8707745990788493377558) (lf 83418980840616371656237060)) (node (lf 12282388627) (lf 963886881576763476) (lf 1108013060272865384) (lf 12282388627)) (node (lf 130306155323589) (lf 7822320307239519846454) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823949) (lf 6124958618387998687240) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 101715094462601) (lf 3408255) (lf 1098968476817227812) (lf 101715094462601)) (node (lf 1515577) (lf 8855247886883911794712) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 9372026976508780085344) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919587504) (lf 828737106817253384) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 13221798021) (lf 70927023743041) (lf 9002839847275296391180) (lf 13221798021)) (node (lf 7046897703) (lf 900827139401121836) (lf 8707755012281399296048) (lf 7046897703)) (node (lf 96718788228421268288241712) (lf 9371810766343270563868) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15101304989) (lf 1130504672546062372) (lf 15101304989) (lf 15101304989))) (node (node (lf 1171471) (lf 3359031) (lf 7674521155976508391444) (lf 1171471)) (node (lf 97318524477583) (lf 918839888039215168) (lf 1107993268392230980) (lf 97318524477583)) (node (lf 57729796874309) (lf 8265006131814288850990) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 1130534361642156102) (lf 1892455) (lf 1892455))) (node (node (lf 117110136283269) (lf 3473761) (lf 7674593222366639472676) (lf 117110136283269)) (node (lf 134702591025331) (lf 1080987066810892384) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027382927) (lf 8265042170506912530496) (lf 14027382927) (lf 14027382927)) (node (lf 13503584176538450182190) (lf 9076464691784659927048) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 121508719730829) (lf 819738699561877528) (lf 8560081975002093977638) (lf 121508719730829)) (node (lf 12416639129) (lf 7527172385566955733016) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587159) (lf 1130531058946473992) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852433461) (lf 9076689871766028861448) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 936825696897597452) (lf 10134610055)) (node (lf 3154485291) (lf 864786790463569966) (lf 9076843016143592292400) (lf 3154485291)) (node (lf 1728707) (lf 8265105201110486532124) (lf 1728707) (lf 1728707)) (node (lf 15101296848) (lf 1130531060959739942) (lf 15101296848) (lf 15101296848))) (node (node (lf 401423) (lf 3547567) (lf 792714904183635988) (lf 401423)) (node (lf 35737416622125) (lf 1144019869408149568) (lf 1062958370959065158) (lf 35737416622125)) (node (lf 114912455614601) (lf 7379517383576880857140) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 138004682096728) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268893319) (lf 3162479) (lf 792723702961012772) (lf 10268893319)) (node (lf 31339772698647) (lf 7822122132363240767512) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223433) (lf 9371954901322555981888) (lf 6510223433) (lf 6510223433)) (node (lf 1974385) (lf 9002749773083725561864) (lf 1974385) (lf 1974385))) (node (node (lf 794653) (lf 1008895936929988632) (lf 7674728331454972461094) (lf 794653)) (node (lf 1548467) (lf 8855401009271242670104) (lf 1548467) (lf 1548467)) (node (lf 135254360342678) (lf 1130531059214909452) (lf 135254360342678) (lf 135254360342678)) (node (lf 13798700558169410289718) (lf 9003074032256896827400) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1597573) (lf 16510681272) (lf 6493929530858903093260) (lf 1597573)) (node (lf 125906229502117) (lf 864776894858919964) (lf 9003056034351061729318) (lf 125906229502117)) (node (lf 12953559221) (lf 7527055294175667142684) (lf 12953559221) (lf 12953559221)) (node (lf 761931) (lf 1130500273425743892) (lf 761931) (lf 761931))) (node (node (lf 109961364447364) (lf 3260709) (lf 8707601871202370748430) (lf 109961364447364)) (node (lf 130303739125901) (lf 963869287243235380) (lf 8707800052675719594040) (lf 130303739125901)) (node (lf 8412670172895966150788) (lf 8265006130714777223212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 1130512370469748792) (lf 1892515) (lf 1892515))) (node (node (lf 14161207443) (lf 3178833) (lf 738672810851074070) (lf 14161207443)) (node (lf 132504104607917) (lf 963882476215304259) (lf 1098992666878574672) (lf 132504104607917)) (node (lf 44535388872717) (lf 8855401024664405458996) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194667) (lf 138005219115126) (lf 7584194667) (lf 7584194667))) (node (node (lf 48932092846103) (lf 3449251) (lf 8707755005684329529380) (lf 48932092846103)) (node (lf 100617327796375) (lf 7822203197156533583896) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309215443) (lf 8855446073854818779212) (lf 16309215443) (lf 16309215443)) (node (lf 111225898279994892218925104) (lf 8781442887394336833544) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 2483200005) (lf 14093889002893308969022) (lf 7305703363693911605260) (lf 2483200005)) (node (lf 1035927981531652258) (lf 1008913529384468508) (lf 9076626843361478115376) (lf 1035927981531652258)) (node (lf 1581247) (lf 7527091322972686172188) (lf 1581247) (lf 1581247)) (node (lf 6510321749) (lf 1130517865746268182) (lf 6510321749) (lf 6510321749))) (node (node (lf 112710479093899) (lf 3506477) (lf 882783598196326414) (lf 112710479093899)) (node (lf 61026184060967) (lf 954870335600754742) (lf 891820484265033796) (lf 61026184060967)) (node (lf 1646665) (lf 8855446056262632734764) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1130533261996294212) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516339626131) (lf 3277145) (lf 936831191771381782) (lf 99516339626131)) (node (lf 31339638579237) (lf 1080980469741125716) (lf 1099008060041363564) (lf 31339638579237)) (node (lf 130306960629957) (lf 9371846809433940754486) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218402152620) (lf 8707502788712033533960) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 101165338640532) (lf 3539327) (lf 1044925282094219300) (lf 101165338640532)) (node (lf 4362543159) (lf 7527091320773662916632) (lf 4362543159) (lf 4362543159)) (node (lf 134704470319301) (lf 1130484879457419272) (lf 134704470319301) (lf 134704470319301)) (node (lf 1085497268139327664) (lf 8560172030501967134728) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 2617319431) (lf 8657838145) (lf 882782498684698636) (lf 2617319431)) (node (lf 7046832165) (lf 963864884029186092) (lf 936845485422542896) (lf 7046832165)) (node (lf 869299194305118384) (lf 8265042150715703230492) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1008927826794610844) (lf 1130533259848810532) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 1171595) (lf 3506487) (lf 6493992585651732906004) (lf 1171595)) (node (lf 96218744414351) (lf 954868679756505152) (lf 1044942874280263748) (lf 96218744414351)) (node (lf 57729259970569) (lf 8265042160611307880494) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 138001997889606) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822230218758660702340) (lf 3195235) (lf 9002758795676143108132) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 1144037459110920259) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040681615) (lf 7896125303430559924288) (lf 16040681615) (lf 16040681615)) (node (lf 140203907735783) (lf 7674521149379438624776) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 120958896808076) (lf 878307490654584856) (lf 792724802472640550) (lf 120958896808076)) (node (lf 12953526425) (lf 8855337958876459368472) (lf 12953526425) (lf 12953526425)) (node (lf 65426915254295) (lf 1130538755527983112) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443547861) (lf 8707800026287440527368) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13355901063) (lf 3457297) (lf 8707908114877520871436) (lf 13355901063)) (node (lf 15772016811) (lf 918841538044854318) (lf 1071953476928258096) (lf 15772016811)) (node (lf 97926681115943860034904130) (lf 9371954881531346681884) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843877) (lf 1130538757541249062) (lf 843877) (lf 843877))) (node (node (lf 3288440841) (lf 3260741) (lf 828743701202665492) (lf 3288440841)) (node (lf 401455) (lf 918844288233209928) (lf 9076843028238220197958) (lf 401455)) (node (lf 128106595131529) (lf 9371765743541136310324) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 138005219033176) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782161559) (lf 3285391) (lf 828752497295687716) (lf 118209782161559)) (node (lf 65424633258023) (lf 9371648634557661675544) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027432137) (lf 9371864833728054919240) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946225) (lf 7231871349203642138632) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6510092313) (lf 1080947480969371672) (lf 9002893904764476096550) (lf 6510092313)) (node (lf 1564843) (lf 9372026936926361485336) (lf 1564843) (lf 1564843)) (node (lf 48934106603593) (lf 1130538755796418572) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577880247) (lf 1071931486695702536) (lf 16577880247) (lf 16577880247)))))) (node (node (node (node (node (lf 286725) (lf 16577781943) (lf 7674485122781442850828) (lf 286725)) (node (lf 417827) (lf 774708756574732316) (lf 8707755006783841157158) (lf 417827)) (node (lf 1126004373065187498) (lf 7379472334386467536924) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 53332287332425) (lf 1130500273023090702) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 204809) (lf 3162391) (lf 1062926486464200716) (lf 204809)) (node (lf 59926672416781) (lf 1008913530592428078) (lf 8560172056890246201400) (lf 59926672416781)) (node (lf 117111747322053) (lf 7084360466799689891884) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 936845484885409819) (lf 942187) (lf 942187))) (node (node (lf 401417) (lf 3260743) (lf 9076689878363098628116) (lf 401417)) (node (lf 4362477613) (lf 963880282359513160) (lf 9003083073541012045894) (lf 4362477613)) (node (lf 1044945627757707400) (lf 8265006135112823734324) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404873) (lf 1130538761970434152) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14429642887) (lf 3482023) (lf 828752499980042276) (lf 14429642887)) (node (lf 93696104730989123407855638) (lf 7527046284777389129752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16175079633) (lf 8265105225299742343240) (lf 16175079633) (lf 16175079633)) (node (lf 62129856716849) (lf 8707610875103090622472) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1204363) (lf 8658002029) (lf 7674584201973245181964) (lf 1204363)) (node (lf 1026919682161262724) (lf 918823944650850332) (lf 1071947979370119206) (lf 1026919682161262724)) (node (lf 12684992669) (lf 6715425576528734748700) (lf 12684992669) (lf 12684992669)) (node (lf 679963) (lf 137998642118676) (lf 679963) (lf 679963))) (node (node (lf 9597722763) (lf 3227943) (lf 7674638246268285353998) (lf 9597722763)) (node (lf 130304007577741) (lf 1008913530995081268) (lf 1098979471933505592) (lf 130304007577741)) (node (lf 12027664485213765386246) (lf 8265042159511796252716) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990819) (lf 1130534360702631992) (lf 1990819) (lf 1990819))) (node (node (lf 46731190542357) (lf 3473749) (lf 792716003695263766) (lf 46731190542357)) (node (lf 131954281685164) (lf 1080976068271767619) (lf 1108015258624950360) (lf 131954281685164)) (node (lf 100344237589254090412032012) (lf 7527136373262611120182) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584194605) (lf 6493884492663606050824) (lf 7584194605) (lf 7584194605))) (node (node (lf 48932092846101) (lf 3416479) (lf 8707800041680603316260) (lf 48932092846101)) (node (lf 135801968320663) (lf 6715425574329711493144) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133264076869) (lf 9371909876321398472788) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507192074417) (lf 7305739390291907379208) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 11074084997) (lf 1148555360443678910) (lf 9002803818478277361676) (lf 11074084997)) (node (lf 3825524773) (lf 1144000075715338268) (lf 8560172052492199690288) (lf 3825524773)) (node (lf 1564847) (lf 9371765730346996776988) (lf 1564847) (lf 1564847)) (node (lf 761941) (lf 1130537656955863062) (lf 761941) (lf 761941))) (node (node (lf 112711552966797) (lf 3457327) (lf 8560181040999756775438) (lf 112711552966797)) (node (lf 91276186993368266130636814) (lf 1008913531129298998) (lf 936856480538820676) (lf 91276186993368266130636814)) (node (lf 48933703852103) (lf 7084369475098456277038) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 138001863671876) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525703317) (lf 3440987) (lf 9076861016248450646038) (lf 117108525703317)) (node (lf 64325255864341) (lf 1008923970718318659) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707800064226900869260) (lf 8265105215404137693238) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 6493920521460625080328) (lf 1957999) (lf 1957999))) (node (node (lf 1286173) (lf 774702703288090648) (lf 1098968477622763556) (lf 1286173)) (node (lf 3825639449) (lf 7379562404179991855128) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269653364932) (lf 1130500272620437512) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662515) (lf 882780302345797640) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2617434119) (lf 3260675) (lf 891789697939456012) (lf 2617434119)) (node (lf 7046897713) (lf 1080958479508570156) (lf 1044931877553242160) (lf 7046897713)) (node (lf 565315) (lf 8265060165114212745244) (lf 565315) (lf 565315)) (node (lf 6510338137) (lf 1130500274633703462) (lf 6510338137) (lf 6510338137))) (node (node (lf 1006739465) (lf 3440955) (lf 6494001592850987663380) (lf 1006739465)) (node (lf 8781505959783715651750) (lf 963877535526600768) (lf 1098986069808808004) (lf 8781505959783715651750)) (node (lf 99135754527527676485877828) (lf 8265096203806836424750) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7986798631) (lf 1130534362313244752) (lf 7986798631) (lf 7986798631))) (node (node (lf 10256632912558071889926) (lf 3228009) (lf 7674638258362913259556) (lf 10256632912558071889926)) (node (lf 9002857885867424759972) (lf 6346382606463792283672) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 130855843971214) (lf 8265096213702441074752) (lf 130855843971214) (lf 130855843971214)) (node (lf 16175194287) (lf 6125057697579801018376) (lf 16175194287) (lf 16175194287))) (node (node (lf 1556630) (lf 918817891968114712) (lf 8560118003799113007142) (lf 1556630)) (node (lf 516147) (lf 8855355973274968883224) (lf 516147) (lf 516147)) (node (lf 103367511405016791359471638) (lf 1130494775330652172) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826975260759) (lf 1071931485487562760) (lf 69826975260759) (lf 69826975260759))))) (node (node (node (node (lf 286739) (lf 16577896633) (lf 6124985642184786214924) (lf 286739)) (node (lf 1466531) (lf 878297595318222876) (lf 8560226090190170095654) (lf 1466531)) (node (lf 532541) (lf 8264916049926136627228) (lf 532541) (lf 532541)) (node (lf 12691792317210438565960) (lf 1130517865209397262) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 110511187370119) (lf 3391773) (lf 6493992582353198022670) (lf 110511187370119)) (node (lf 90673421184014633310388236) (lf 819754099167117364) (lf 7674737348549831868472) (lf 90673421184014633310388236)) (node (lf 125908377247941) (lf 7379517379178834346028) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 1130533260654116912) (lf 1925349) (lf 1925349))) (node (node (lf 10035389090457404407816) (lf 3457353) (lf 1107966880113164308) (lf 10035389090457404407816)) (node (lf 532529) (lf 1008916280780783688) (lf 1044949469739286608) (lf 532529)) (node (lf 15772262603) (lf 8265042163909842763828) (lf 15772262603) (lf 15772262603)) (node (lf 16175145161) (lf 1130538762238869612) (lf 16175145161) (lf 16175145161))) (node (node (lf 1677910037) (lf 3342709) (lf 8560172045895129923620) (lf 1677910037)) (node (lf 101717107957927) (lf 8855211858086892765208) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353737) (lf 9371954905720602493000) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084186193) (lf 6789194527430081380360) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 1597587) (lf 1711438234930348092) (lf 6789149493632830849036) (lf 1597587)) (node (lf 3154436103) (lf 954848888547205148) (lf 7305739412282139934768) (lf 3154436103)) (node (lf 4362592303) (lf 7822230220953321111580) (lf 4362592303) (lf 4362592303)) (node (lf 1810635) (lf 1130537656821645332) (lf 1810635) (lf 1810635))) (node (node (lf 909820592747806859) (lf 3408169) (lf 792711608333107214) (lf 909820592747806859)) (node (lf 8707709976289488486564) (lf 1144021519816441908) (lf 9003074058645175894072) (lf 8707709976289488486564)) (node (lf 14430052551) (lf 8265060173910305767468) (lf 14430052551) (lf 14430052551)) (node (lf 7315726437) (lf 891820483057057819) (lf 7315726437) (lf 7315726437))) (node (node (lf 83418980732527781374738436) (lf 3408215) (lf 828744803398647830) (lf 83418980732527781374738436)) (node (lf 12282405043) (lf 1144026468625399884) (lf 135248521117784) (lf 12282405043)) (node (lf 100344827939109294114897932) (lf 8855301946572114755638) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016382146554406048989228) (lf 8707493781512778776584) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 48932092846089) (lf 3539325) (lf 936838891037130788) (lf 48932092846089)) (node (lf 9076626847213796245654) (lf 7822230218754297856024) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 8855446079352376918102) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057660081) (lf 8707691939896383438856) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 13221601413) (lf 8658083937) (lf 7305739392490930634764) (lf 13221601413)) (node (lf 3288653833) (lf 864785697394393132) (lf 7674737344151785357360) (lf 3288653833)) (node (lf 4362543153) (lf 7896071240443822080028) (lf 4362543153) (lf 4362543153)) (node (lf 761885) (lf 1130494776941264932) (lf 761885) (lf 761885))) (node (node (lf 918828892453707914) (lf 3424565) (lf 1062927584633487374) (lf 918828892453707914)) (node (lf 91277957943850287122137102) (lf 900825483422728227) (lf 1044942872669519940) (lf 91277957943850287122137102)) (node (lf 48933166964745) (lf 7527136368864564609070) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 138001997561926) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516339626117) (lf 3375457) (lf 6789149506826970382372) (lf 99516339626117)) (node (lf 93091568025198314593337364) (lf 1080981571400237142) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027415751) (lf 7527172407557188288576) (lf 14027415751) (lf 14027415751)) (node (lf 13503584177088541573222) (lf 8559955857719852957704) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 85837127663780156267462668) (lf 810731500307120152) (lf 7305703377987562766374) (lf 85837127663780156267462668)) (node (lf 12416639157) (lf 8265006119719660945432) (lf 12416639157) (lf 12416639157)) (node (lf 9003002017000365523092) (lf 1130517864806744072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 8707754990291166740488) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 8560226075896518934540) (lf 10134560903)) (node (lf 10920940896786848202788) (lf 1144021519279570988) (lf 96765613899824) (lf 10920940896786848202788)) (node (lf 1614019) (lf 8265096193911231774748) (lf 1614019) (lf 1614019)) (node (lf 8657838161) (lf 1130512369261789222) (lf 8657838161) (lf 8657838161))) (node (node (lf 122889) (lf 3375425) (lf 6789194534027151147028) (lf 122889)) (node (lf 8781505959233624260750) (lf 1080969474624847936) (lf 8707800060372300988486) (lf 8781505959233624260750)) (node (lf 128106595147973) (lf 8855446057362144362542) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 138002668978256) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268893331) (lf 3244397) (lf 8781442902787499622436) (lf 10268893331)) (node (lf 9002857885867424645268) (lf 7084252369413516525592) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62128917192781) (lf 8855401031261475225664) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 738665111585325064) (lf 16040911023) (lf 16040911023))) (node (node (lf 4362313753) (lf 954870333587488792) (lf 9076626837863919976486) (lf 4362313753)) (node (lf 417819) (lf 8855392002071987912728) (lf 417819) (lf 417819)) (node (lf 135804116066455) (lf 1130512367516958732) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798732086116386390102) (lf 8707908112678497615880) (lf 13798732086116386390102) (lf 13798732086116386390102))))) (node (node (node (node (lf 1138821) (lf 135256306679992) (lf 8707529812508821061644) (lf 1138821)) (node (lf 6778429477) (lf 819740898585133084) (lf 1098969576328855590) (lf 6778429477)) (node (lf 4094009373) (lf 6715398554930970476572) (lf 4094009373) (lf 4094009373)) (node (lf 12691792317210304249880) (lf 1130534357884059662) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 109960357789828) (lf 3522845) (lf 7674584203072756809742) (lf 109960357789828)) (node (lf 97318390292621) (lf 878307492533633076) (lf 9002902921859335503928) (lf 97318390292621)) (node (lf 7822338331541218279556) (lf 7527136367765052981292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 96765613572123) (lf 1925351) (lf 1925351))) (node (node (lf 12013707411) (lf 3457357) (lf 1071938083765469204) (lf 12013707411)) (node (lf 106114751783085) (lf 1144024269602144328) (lf 1044949471350030416) (lf 106114751783085)) (node (lf 1679437) (lf 8265096207105371308084) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 138004682244206) (lf 16040943787) (lf 16040943787))) (node (node (lf 1677910025) (lf 3277175) (lf 7674737337554715590692) (lf 1677910025)) (node (lf 101717107859607) (lf 7084333434206809341976) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150867) (lf 9371900864724097204300) (lf 14430150867) (lf 14430150867)) (node (lf 62129454063665) (lf 792708307113869320) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1409392645) (lf 70927023792239) (lf 9076545758776975998988) (lf 1409392645)) (node (lf 100617059360903) (lf 963877533110681628) (lf 8707691961886615994416) (lf 100617059360903)) (node (lf 8523341871) (lf 9371756723147742019612) (lf 8523341871) (lf 8523341871)) (node (lf 2056395) (lf 1130504671606538262) (lf 2056395) (lf 2056395))) (node (node (lf 5167751181) (lf 3391789) (lf 8560117990604973473806) (lf 5167751181)) (node (lf 8707709976289488437388) (lf 900819985864613942) (lf 1071957874974769208) (lf 8707709976289488437388)) (node (lf 14430036103) (lf 8855392013067104190508) (lf 14430036103) (lf 14430036103)) (node (lf 7315693637) (lf 107758045659163) (lf 7315693637) (lf 7315693637))) (node (node (lf 86321931657363) (lf 3539287) (lf 882787998927192086) (lf 86321931657363)) (node (lf 16308953267) (lf 1008922875703066708) (lf 9076870070726705397868) (lf 16308953267)) (node (lf 114912724033677) (lf 7896107283534492270646) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823917) (lf 6493893499862860808200) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 101715094446217) (lf 3441023) (lf 90168544133156) (lf 101715094446217)) (node (lf 35737953558581) (lf 9371756720948718764056) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974708232082422267924) (lf 138002668584987) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8892402629997261095088) (lf 7305793433487435923464) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 7231862348606289805445) (lf 70927023611969) (lf 828739305840508940) (lf 7231862348606289805445)) (node (lf 7046750217) (lf 918841537910636588) (lf 9002902917461288992816) (lf 7046750217)) (node (lf 106115691389105) (lf 7527172387765978988572) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832804045) (lf 936838887815544859) (lf 14832804045) (lf 14832804045))) (node (node (lf 3154239499) (lf 3408183) (lf 675621313871790100) (lf 3154239499)) (node (lf 131403519221927) (lf 918839882200670272) (lf 107760730177604) (lf 131403519221927)) (node (lf 44535120437257) (lf 8855301942174068244526) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 1130537660177088582) (lf 7449944167) (lf 7449944167))) (node (node (lf 6641530511650192507012) (lf 3490145) (lf 747687704002871332) (lf 6641530511650192507012)) (node (lf 134702322573461) (lf 1080987063388209219) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040730767) (lf 8855337980866691924032) (lf 16040730767) (lf 16040730767)) (node (lf 140203907735787) (lf 666607520231620616) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 103364630315148) (lf 878301993096364056) (lf 8707655927592038826022) (lf 103364630315148)) (node (lf 106115288703129) (lf 7822320290746845429784) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232775720983) (lf 1130533257969762312) (lf 52232775720983) (lf 52232775720983)) (node (lf 13724904574675183108148) (lf 891787501600555016) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 1044912086343942156) (lf 11208351879)) (node (lf 11745468587) (lf 878307492130979886) (lf 1044931879163985968) (lf 11745468587)) (node (lf 1613893) (lf 8855401011470265925660) (lf 1613893) (lf 1613893)) (node (lf 1843420) (lf 1130533259983028262) (lf 1843420) (lf 1843420))) (node (node (lf 663567) (lf 3178821) (lf 8560081965106489327636) (lf 663567)) (node (lf 3288719405) (lf 1144019866924638272) (lf 1107994367903858758) (lf 3288719405)) (node (lf 128106595147913) (lf 7822239241346715402292) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 134148203937819) (lf 16040911015) (lf 16040911015))) (node (node (lf 12282175639) (lf 3211631) (lf 7231952429390097743908) (lf 12282175639)) (node (lf 65424767508519) (lf 7895909108658213191704) (lf 65424767508519) (lf 65424767508519)) (node (lf 7583965257) (lf 9372026958916594040896) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 738665114269679624) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6510092317) (lf 1008889885857701912) (lf 882796792335859750) (lf 6510092317)) (node (lf 1548459) (lf 9371909843336049639448) (lf 1548459) (lf 1548459)) (node (lf 135254360244374) (lf 1130533258238197772) (lf 135254360244374) (lf 135254360244374)) (node (lf 13798732086115580952630) (lf 9076861008551869251592) (lf 13798732086115580952630) (lf 13798732086115580952630))))) (node (node (node (node (lf 1138823) (lf 16376463544) (lf 675616915825278988) (lf 1138823)) (node (lf 125905692565637) (lf 878307490923020316) (lf 1044926381605847078) (lf 125905692565637)) (node (lf 12953559213) (lf 7822203199355556839452) (lf 12953559213) (lf 12953559213)) (node (lf 761883) (lf 1130504671472320532) (lf 761883) (lf 761883))) (node (node (lf 1138699) (lf 3309861) (lf 8781388847497343172622) (lf 1138699)) (node (lf 103915728511141) (lf 963869282075697204) (lf 9002947957855609290808) (lf 103915728511141)) (node (lf 1630279) (lf 8855301941074556616748) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1130517868027969592) (lf 1990891) (lf 1990891))) (node (node (lf 945853788350218387) (lf 3244369) (lf 6494001593950499291158) (lf 945853788350218387)) (node (lf 105564995961004) (lf 963882483530252364) (lf 1062977062656868440) (lf 105564995961004)) (node (lf 59928820162573) (lf 8855446060660679245876) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742797) (lf 5239505895649074839560) (lf 7315742797) (lf 7315742797))) (node (node (lf 1677893641) (lf 3187075) (lf 9002902910864219226148) (lf 1677893641)) (node (lf 135801968418983) (lf 7895990173451506008088) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430134419) (lf 9371954907919625748556) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 9002803816279254106120) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 4630683653) (lf 14093889002893308837950) (lf 7674638245168773726220) (lf 4630683653)) (node (lf 1035923583015338118) (lf 1080953531236483100) (lf 828759097049808944) (lf 1035923583015338118)) (node (lf 17114341567) (lf 7822239228152575868956) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 137998776336406) (lf 6510321741) (lf 6510321741))) (node (node (lf 112711552835723) (lf 3522861) (lf 8560172033800502018062) (lf 112711552835723)) (node (lf 61026184060943) (lf 963877534855512118) (lf 8560181070686570725444) (lf 61026184060943)) (node (lf 44535120453701) (lf 9371954890327439704108) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 1130534361507938372) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108525670547) (lf 3293529) (lf 936831194455736342) (lf 117108525670547)) (node (lf 31339638579221) (lf 1080980466318344259) (lf 31339638579221) (lf 31339638579221)) (node (lf 130305886822541) (lf 8265060179407863906358) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 639585922467348488) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 828746454143238280) (lf 734172511369134104) (lf 9003074047650059616292) (lf 828746454143238280)) (node (lf 35737953558553) (lf 7896026202248525037592) (lf 35737953558553) (lf 35737953558553)) (node (lf 117112149942421) (lf 1130485978969063432) (lf 117112149942421) (lf 117112149942421)) (node (lf 1990771) (lf 8707745983091911983112) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4764803079) (lf 3162371) (lf 8560172032700990390284) (lf 4764803079)) (node (lf 3825508361) (lf 963877534184423468) (lf 8560226095687728234544) (lf 3825508361)) (node (lf 106115624304824) (lf 8855337961075482624028) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510338135) (lf 1130534359360454692) (lf 6510338135) (lf 6510338135))) (node (node (lf 11745222795) (lf 3522871) (lf 7674584206371291693076) (lf 11745222795)) (node (lf 131403384971407) (lf 954870336271843392) (lf 9076861041537218084932) (lf 131403384971407)) (node (lf 57730333810761) (lf 8855337970971087274030) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986864231) (lf 114355115524123) (lf 7986864231) (lf 7986864231))) (node (node (lf 7822230220957683957892) (lf 3228003) (lf 747687706687225892) (lf 7822230220957683957892)) (node (lf 134702591025317) (lf 1144037463741677664) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040648847) (lf 8265060184905422045248) (lf 16040648847) (lf 16040648847)) (node (lf 16175194343) (lf 675614716802023432) (lf 16175194343) (lf 16175194343))) (node (node (lf 990895282651824268) (lf 900809545872900120) (lf 7231952430489609371686) (lf 990895282651824268)) (node (lf 864792845495992472) (lf 9371846792941266337816) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 65426780905495) (lf 137997837139976) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 9076734907762302648328) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13356032135) (lf 3522833) (lf 9076842996352382992396) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 954870335063883822) (lf 1098975074692530224) (lf 8633859947400709554314)) (node (lf 97926090784102505085681668) (lf 9372026939125384740892) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876645) (lf 137999850405926) (lf 876645) (lf 876645))) (node (node (lf 5435924489) (lf 3293509) (lf 828743703887020052) (lf 5435924489)) (node (lf 7583703087) (lf 954873083104755784) (lf 1044943973791891526) (lf 7583703087)) (node (lf 128107132035209) (lf 7379562419573154644020) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 16845373528) (lf 1908841) (lf 1908841))) (node (node (lf 12282159251) (lf 3309935) (lf 8560118002699601379364) (lf 12282159251)) (node (lf 34638307581975) (lf 6420241640352802766872) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101206733) (lf 7896161336625625464904) (lf 15101206733) (lf 15101206733)) (node (lf 70926084202601) (lf 7305658325498614562824) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 794689) (lf 1080971123154092056) (lf 882796795020214310) (lf 794689)) (node (lf 2056383) (lf 6420241642551826022428) (lf 2056383) (lf 2056383)) (node (lf 48934106603545) (lf 137998105575436) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783975) (lf 1098953084459974664) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 155655) (lf 16577650871) (lf 8707502790911056789516) (lf 155655)) (node (lf 1351843) (lf 774704902311346204) (lf 9002902911963730853926) (lf 1351843)) (node (lf 1548349) (lf 7527046286976412385308) (lf 1548349) (lf 1548349)) (node (lf 53332287332377) (lf 1130504671069667342) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 4899151881) (lf 3277079) (lf 6051198666989325418510) (lf 4899151881)) (node (lf 59926403915789) (lf 1080959579020197934) (lf 8707746009480191049784) (lf 59926403915789)) (node (lf 125907840344261) (lf 7527082324569524437036) (lf 125907840344261) (lf 125907840344261)) (node (lf 942147) (lf 1130517867491098672) (lf 942147) (lf 942147))) (node (node (lf 663561) (lf 3293511) (lf 936830092259754004) (lf 663561)) (node (lf 401453) (lf 963880277192015939) (lf 1071965571556163654) (lf 401453)) (node (lf 1044949476249747592) (lf 8855301945472603127860) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638257865) (lf 138004279591016) (lf 15638257865) (lf 15638257865))) (node (node (lf 14429905047) (lf 3195253) (lf 7305793448880598712356) (lf 14429905047)) (node (lf 93696104703966975552176150) (lf 7822194189957278826520) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085556937) (lf 8855401035659521736776) (lf 123709085556937) (lf 123709085556937)) (node (lf 70926084186217) (lf 9002758780282980319240) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 1335435) (lf 7852630077) (lf 738667310608580620) (lf 1335435)) (node (lf 8412526040113556504708) (lf 918820090991370268) (lf 1098969577134391334) (lf 8412526040113556504708)) (node (lf 864795044384964764) (lf 7084360458003596869660) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 614427) (lf 1130531059751780372) (lf 614427) (lf 614427))) (node (node (lf 13624254603) (lf 3260711) (lf 792711605648752654) (lf 13624254603)) (node (lf 103915460010125) (lf 1080962877555081268) (lf 101163660410936) (lf 103915460010125)) (node (lf 12027736542807803314182) (lf 8855337969871575646252) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1597603) (lf 1130537659237564472) (lf 1597603) (lf 1597603))) (node (node (lf 46732801155093) (lf 3490133) (lf 9002803823975835500566) (lf 46732801155093)) (node (lf 1466419) (lf 1080976073842098252) (lf 129750962896984) (lf 1466419)) (node (lf 100344827885064449117683724) (lf 7822284278442500816950) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722466349) (lf 7231754255613330292744) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3825410057) (lf 3441021) (lf 8781587017975575740452) (lf 3825410057)) (node (lf 7010591510958326464662) (lf 7084360455804573614104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327403610181) (lf 8855446078252865290324) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507191877809) (lf 7674674271766769500168) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 13221568645) (lf 140204511772862) (lf 9076590794773249785868) (lf 13221568645)) (node (lf 2617548809) (lf 1144021518205829148) (lf 8707746005082144538672) (lf 2617548809)) (node (lf 17114325167) (lf 7379562406379015110684) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 1130538756467507222) (lf 6241820701) (lf 6241820701))) (node (node (lf 774704907278172292) (lf 3506479) (lf 891790800135438350) (lf 774704907278172292)) (node (lf 91277957943850287122169894) (lf 1080963977066709046) (lf 8560226106682844512324) (lf 91277957943850287122169894)) (node (lf 57729796874311) (lf 7379517380278345973806) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 936857579513495579) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516071190661) (lf 3473755) (lf 1062931984022339606) (lf 99516071190661)) (node (lf 64324987297813) (lf 1008923977362178134) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132620) (lf 8855401025763917086774) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574823) (lf 6789068426640514777096) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1946329101) (lf 783715955561054232) (lf 1107975676877520932) (lf 1946329101)) (node (lf 4362543129) (lf 7527136356769936703512) (lf 4362543129) (lf 4362543129)) (node (lf 990909030104334484) (lf 1130504670667014152) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880275) (lf 7674737322161552801800) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 8560181039900245147660) (lf 4764917767)) (node (lf 7046832137) (lf 1080971124496269356) (lf 1062946276331159600) (lf 7046832137)) (node (lf 581699) (lf 8855355975473992138780) (lf 581699) (lf 581699)) (node (lf 8657838173) (lf 828753594659684379) (lf 8657838173) (lf 8657838173))) (node (node (lf 122893) (lf 3473723) (lf 7674593213570546450452) (lf 122893)) (node (lf 8781442908838841073806) (lf 1008911880586788928) (lf 1107993269063565380) (lf 8781442908838841073806)) (node (lf 99135164195684672269221896) (lf 8855392014166615818286) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6912794663) (lf 1130537660848177232) (lf 6912794663) (lf 6912794663))) (node (node (lf 10256777027746147745798) (lf 3260777) (lf 792723700276658212) (lf 10256777027746147745798)) (node (lf 9002857885867424759956) (lf 6420169582758764707864) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 130855441318030) (lf 8855392024062220468288) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114718443) (lf 6493992579054663139336) (lf 17114718443) (lf 17114718443))) (node (node (lf 1556622) (lf 918841536568459288) (lf 8707691956389057855526) (lf 1556622)) (node (lf 516139) (lf 9371864807339775852568) (lf 516139) (lf 516139)) (node (lf 103367511432038389123694614) (lf 1130500272888872972) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975260727) (lf 1098953083654438920) (lf 69826975260727) (lf 69826975260727))))) (node (node (node (node (lf 548883) (lf 16577798329) (lf 6493920523659648335884) (lf 548883)) (node (lf 1351717) (lf 810737553593761820) (lf 936839990548758566) (lf 1351717)) (node (lf 4094074925) (lf 8855211860285916020764) (lf 4094074925) (lf 4094074925)) (node (lf 12691792317210438565912) (lf 137998239465486) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 110511187370117) (lf 3440925) (lf 6789140487533087719438) (lf 110511187370117)) (node (lf 90673421238059478307651596) (lf 878301994975412276) (lf 891813887195267128) (lf 90673421238059478307651596)) (node (lf 117111747289221) (lf 7822239236948668891180) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 1130534360165761072) (lf 1990885) (lf 1990885))) (node (node (lf 1204243) (lf 3375437) (lf 81372451110932) (lf 1204243)) (node (lf 7583834161) (lf 1080973869248479267) (lf 1062963868517204048) (lf 7583834161)) (node (lf 13758980235) (lf 8855337974269622157364) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110461640) (lf 138004548026476) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13745439023113) (lf 3162487) (lf 8707745998485074772004) (lf 13745439023113)) (node (lf 101717107957911) (lf 9371720692151699734552) (lf 101717107957911) (lf 101717107957911)) (node (lf 1080987069898653896) (lf 9372026963314640552008) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084186161) (lf 7231916385199915925512) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 7158066364012550996100) (lf 1711438234393477180) (lf 7674593209172499939340) (lf 7158066364012550996100)) (node (lf 6912598055) (lf 954870333855924252) (lf 7674674293757002055728) (lf 6912598055)) (node (lf 8523358271) (lf 7896017197248293535772) (lf 8523358271) (lf 8523358271)) (node (lf 2056413) (lf 137998642446356) (lf 2056413) (lf 2056413))) (node (node (lf 1155085) (lf 3424553) (lf 7305739393590442262542) (lf 1155085)) (node (lf 8707655931444491223180) (lf 864791194952532022) (lf 9076861034940148318264) (lf 8707655931444491223180)) (node (lf 15503794375) (lf 8855355984270085161004) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 1130512371275055172) (lf 7852597349) (lf 7852597349))) (node (node (lf 83418980840616371656237074) (lf 3424599) (lf 7305793441184017317910) (lf 83418980840616371656237074)) (node (lf 12148170899) (lf 963886874261880867) (lf 9076861061328427384936) (lf 12148170899)) (node (lf 114912724082885) (lf 9371810780636921724982) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057873101) (lf 9076428662987640897544) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 84122774184073) (lf 3359103) (lf 1044925280483475492) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 7896017195049270280216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632900) (lf 9371954913417183887446) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132506789224625) (lf 9002839845076273135624) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 11074183301) (lf 8658083905) (lf 7674674273965792755724) (lf 11074183301)) (node (lf 7046832167) (lf 864785690951942188) (lf 891809489148756016) (lf 7046832167)) (node (lf 70922862534705) (lf 8265006121918684200988) (lf 70922862534705) (lf 70922862534705)) (node (lf 15101305045) (lf 792723697592205339) (lf 15101305045) (lf 15101305045))) (node (node (lf 7527046286980775231620) (lf 3506485) (lf 78073916227598) (lf 7527046286980775231620)) (node (lf 97318524510375) (lf 900825483422752832) (lf 1062957271447437380) (lf 97318524510375)) (node (lf 57729259986953) (lf 7822284274044454305838) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 1130531063107223622) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108525670533) (lf 3408225) (lf 7231871364596804927524) (lf 117108525670533)) (node (lf 101716973740197) (lf 1144031961552699459) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027415695) (lf 7822320312737077985344) (lf 14027415695) (lf 14027415695)) (node (lf 13503521126143666995246) (lf 8707529810309797806088) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 103914386137229) (lf 878300893584719896) (lf 7674638259462424887334) (lf 103914386137229)) (node (lf 106115288719513) (lf 8855301930079440338968) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098999269653250196) (lf 74772696489992) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7852679253) (lf 8781541966586139164680) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 8707800028486463782924) (lf 11208302727)) (node (lf 10920940896786848202760) (lf 878301994572759086) (lf 8707908134668730171440) (lf 10920940896786848202760)) (node (lf 1630403) (lf 8855392004271011168284) (lf 1630403) (lf 1630403)) (node (lf 106390194929471084095537232) (lf 1130517866820010022) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 3288457225) (lf 3408193) (lf 7231916391796985692180) (lf 3288457225)) (node (lf 1450033) (lf 1080969471201927232) (lf 936857582734803014) (lf 1450033)) (node (lf 110514274869385) (lf 9371954891426951331886) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 138004279394392) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615582834835) (lf 3260781) (lf 9002803831672416895012) (lf 100615582834835)) (node (lf 1499191) (lf 7379400274593406222360) (lf 1499191) (lf 1499191)) (node (lf 6510223437) (lf 9371909865326282195008) (lf 6510223437) (lf 6510223437)) (node (lf 17114718383) (lf 8560027915313891016712) (lf 17114718383) (lf 17114718383))) (node (node (lf 6509797401) (lf 963853888912908312) (lf 828753599491670054) (lf 6509797401)) (node (lf 11584834534455200006170) (lf 9371900836136794882072) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 135254360342726) (lf 1130517865075179532) (lf 135254360342726) (lf 135254360342726)) (node (lf 13798732086116386390070) (lf 9003056017858387312648) (lf 13798732086116386390070) (lf 13798732086116386390070))))) (node (node (node (node (lf 1204357) (lf 16510779576) (lf 9002677717688710758412) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 878301993364799516) (lf 91268055760934) (lf 88255274414894044026257412)) (node (lf 499757) (lf 7084333436405832597532) (lf 499757) (lf 499757)) (node (lf 778333) (lf 1130485979774369812) (lf 778333) (lf 778333))) (node (node (lf 900803497552822404) (lf 3178789) (lf 738668410120208398) (lf 900803497552822404)) (node (lf 95119232770189) (lf 918833285130903604) (lf 891813889879621688) (lf 95119232770189)) (node (lf 8412634141899923931268) (lf 7822284272944942678060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 138000521494576) (lf 1990887) (lf 1990887))) (node (node (lf 14161191059) (lf 3490125) (lf 6493992586751244533782) (lf 14161191059)) (node (lf 132503030849709) (lf 954875276826345539) (lf 9076861048134287851600) (lf 132503030849709)) (node (lf 59928551710789) (lf 8855392017465150701620) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 134149009473563) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5972893719) (lf 3309943) (lf 891802892078989348) (lf 5972893719)) (node (lf 135802102669479) (lf 7379481339386699038744) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309199059) (lf 8265105227498765598796) (lf 16309199059) (lf 16309199059)) (node (lf 111225898279995991998988336) (lf 8560081958509419560968) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 2483134469) (lf 69826975227999) (lf 6789194529629104635916) (lf 2483134469)) (node (lf 127005875364007) (lf 1008895937198424092) (lf 8781478938181588418608) (lf 127005875364007)) (node (lf 12953575607) (lf 7084369465202851627036) (lf 12953575607) (lf 12953575607)) (node (lf 137453719142602) (lf 1130511268676403222) (lf 137453719142602) (lf 137453719142602))) (node (node (lf 42334217805837) (lf 3440941) (lf 828740405352136718) (lf 42334217805837)) (node (lf 1433647) (lf 900827140072210486) (lf 1098979472739041336) (lf 1433647)) (node (lf 15503777927) (lf 9371900847131911159852) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 138001863344196) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516071190675) (lf 3178841) (lf 8560181045397803286550) (lf 99516071190675)) (node (lf 8929043885775664726162) (lf 1008922871206674499) (lf 1071986462277091436) (lf 8929043885775664726162)) (node (lf 130306960662733) (lf 8265042165009354391606) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057627309) (lf 7674485120582419595272) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 828746454143238280) (lf 3473791) (lf 8707908128071660404772) (lf 828746454143238280)) (node (lf 3825655861) (lf 7084369463003828371480) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726246480931749908) (lf 1130480481410842632) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367919390896) (lf 7674728314962298044424) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1105927) (lf 8657969249) (lf 7305793435686459179020) (lf 1105927)) (node (lf 3825606693) (lf 954857684640227372) (lf 9076689893756261417008) (lf 3825606693)) (node (lf 106115557171377) (lf 7822320292945868685340) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832803997) (lf 1130517866685792292) (lf 14832803997) (lf 14832803997))) (node (node (lf 1215997189164187654) (lf 3424567) (lf 675621316556144660) (lf 1215997189164187654)) (node (lf 105015240155279) (lf 918841539252813888) (lf 8707908145663846449220) (lf 105015240155279)) (node (lf 57730333745221) (lf 9371810776238875213870) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 1130538759688732742) (lf 7986815079) (lf 7986815079))) (node (node (lf 7822122132367603810436) (lf 3514795) (lf 8560036937906308562980) (lf 7822122132367603810436)) (node (lf 103916265447589) (lf 1080987068958376032) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040681671) (lf 9371846814931498893376) (lf 16040681671) (lf 16040681671)) (node (lf 16175194347) (lf 6493929528659879837704) (lf 16175194347) (lf 16175194347))) (node (node (lf 120956816359564) (lf 864780748853870616) (lf 9002803832771928522790) (lf 120956816359564)) (node (lf 12953526453) (lf 7896107267041817853976) (lf 12953526453) (lf 12953526453)) (node (lf 65426915254343) (lf 1130534357481406472) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662549) (lf 936823495189987336) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13355835527) (lf 3162383) (lf 1062926485121859596) (lf 13355835527)) (node (lf 11611234443) (lf 900827139535339566) (lf 9076861030542101807152) (lf 11611234443)) (node (lf 46734412161093) (lf 9371909845535072895004) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101296848) (lf 1130534359494672422) (lf 15101296848) (lf 15101296848))) (node (node (lf 5436219407) (lf 3195205) (lf 8707655917696434176020) (lf 5436219407)) (node (lf 62125695688749) (lf 1144021520621748288) (lf 108860241805382) (lf 62125695688749)) (node (lf 128107132035269) (lf 8264961099116549947444) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 138005084799064) (lf 16577781959) (lf 16577781959))) (node (node (lf 14429659287) (lf 3244399) (lf 7305739405685070168100) (lf 14429659287)) (node (lf 65424767508503) (lf 8264843990133075312664) (lf 65424767508503) (lf 65424767508503)) (node (lf 7584096337) (lf 7822338331533634011208) (lf 7584096337) (lf 7584096337)) (node (lf 70926084202605) (lf 6494001586253917896712) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 532505) (lf 1008913529116033048) (lf 8560172046994641551398) (lf 532505)) (node (lf 2056381) (lf 8855446045267516456984) (lf 2056381) (lf 2056381)) (node (lf 1108003719927611542) (lf 1130534357749841932) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783987) (lf 1062924287440945160) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1204359) (lf 2089211) (lf 6125057699778824273932) (lf 1204359)) (node (lf 810742502000967812) (lf 900809546141335580) (lf 9003074048749571244070) (lf 810742502000967812)) (node (lf 12953559197) (lf 7895990175650529263644) (lf 12953559197) (lf 12953559197)) (node (lf 778315) (lf 1130511268542185492) (lf 778315) (lf 778315))) (node (node (lf 1006739467) (lf 3326245) (lf 9076536752677232869390) (lf 1006739467)) (node (lf 97318390243469) (lf 963877534721294388) (lf 936849886153408568) (lf 97318390243469)) (node (lf 56630687899719) (lf 9371810775139363586092) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925315) (lf 138001058037816) (lf 1925315) (lf 1925315))) (node (node (lf 1220629) (lf 3375445) (lf 6789194535126662774806) (lf 1220629)) (node (lf 131953275027628) (lf 1008918477656555596) (lf 1108013059601662040) (lf 131953275027628)) (node (lf 59929625468997) (lf 9371954894725486215220) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742765) (lf 5460866824533992112136) (lf 7315742765) (lf 7315742765))) (node (node (lf 3825410069) (lf 3219847) (lf 891802894763343908) (lf 3825410069)) (node (lf 135801968418967) (lf 8264925054926368129048) (lf 135801968418967) (lf 135801968418967)) (node (lf 8929188018558074372242) (lf 9372026965513663807564) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107217) (lf 9076590792574226530312) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 4630814725) (lf 14093889002892771967038) (lf 792710506137124876) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1080949679992627228) (lf 7305793455477668479024) (lf 1035927981061849222)) (node (lf 12819292335) (lf 7896026204447548293148) (lf 12819292335) (lf 12819292335)) (node (lf 794717) (lf 1130531059885998102) (lf 794717) (lf 794717))) (node (node (lf 95118293049477) (lf 3359023) (lf 8707745986390446866446) (lf 95118293049477)) (node (lf 61026049810471) (lf 1008906378532012067) (lf 8707755023276515573828) (lf 61026049810471)) (node (lf 48933166964805) (lf 9372026947921477763116) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 1130537660042870852) (lf 16443580645) (lf 16443580645))) (node (node (lf 117110136283283) (lf 3342681) (lf 1044917583902081046) (lf 117110136283283)) (node (lf 64324987412501) (lf 1144030862041055299) (lf 64324987412501) (lf 64324987412501)) (node (lf 130306960629901) (lf 8855355989767643299894) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994218401956012) (lf 5534689829625983565832) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 101165338640520) (lf 702645109250031640) (lf 9076861023945032040484) (lf 101165338640520)) (node (lf 3825655833) (lf 8264961083723387158552) (lf 3825655833) (lf 3825655833)) (node (lf 134705007206597) (lf 1130493675550572552) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913395) (lf 8781532959386884407304) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1543626759) (lf 3187075) (lf 8707745985290935238668) (lf 1543626759)) (node (lf 7046897701) (lf 1008900885470511148) (lf 8707800048277673082928) (lf 7046897701)) (node (lf 106115624304816) (lf 9371846795140289593372) (lf 106115624304816) (lf 106115624304816)) (node (lf 8523620447) (lf 90168543707163) (lf 8523620447) (lf 8523620447))) (node (node (lf 11745222791) (lf 3277113) (lf 8560027921910960783380) (lf 11745222791)) (node (lf 105015105872015) (lf 963875879145439267) (lf 1062957272789778500) (lf 105015105872015)) (node (lf 48933703852041) (lf 9371846805035894243374) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 138002668650576) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822230220957885309060) (lf 3342691) (lf 6789194542823244169252) (lf 7822230220957885309060)) (node (lf 134702591025301) (lf 1144046257687216240) (lf 134702591025301) (lf 134702591025301)) (node (lf 130855844004038) (lf 8855355995265201438784) (lf 130855844004038) (lf 130855844004038)) (node (lf 132507192058031) (lf 8707538817509052563464) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12819030159) (lf 900803493190197272) (lf 7305739406784581795878) (lf 12819030159)) (node (lf 516157) (lf 7822338305145354944536) (lf 516157) (lf 516157)) (node (lf 103367511432038939215151174) (lf 1130481581190922252) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443416757) (lf 936823497874341896) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1122313) (lf 3195157) (lf 1044912087954685964) (lf 1122313)) (node (lf 1417261) (lf 963877534318641198) (lf 1107982273947287600) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 7084333445201925619756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 1130504673351368752) (lf 942181) (lf 942181))) (node (node (lf 401421) (lf 3342661) (lf 7305793440084505690132) (lf 401421)) (node (lf 4362477615) (lf 954873077803057219) (lf 9003074066341757288518) (lf 4362477615)) (node (lf 1044949476249747652) (lf 7527136372163099492404) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7584161865) (lf 1130533264412213352) (lf 7584161865) (lf 7584161865))) (node (node (lf 14429642899) (lf 3375473) (lf 8707691955289546227748) (lf 14429642899)) (node (lf 65424633159703) (lf 6641602569237720039448) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948557) (lf 8265096218100487585864) (lf 16174948557) (lf 16174948557)) (node (lf 62129856913489) (lf 7674593206973476683784) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 303139) (lf 1144003925751349272) (lf 7674737338654227218470) (lf 303139)) (node (lf 1466539) (lf 6641602571436743295004) (lf 1466539) (lf 1466539)) (node (lf 53332287348809) (lf 1130485979371716622) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783959) (lf 1107960283714732040) (lf 17114783959) (lf 17114783959)))))))
set_option maxRecDepth 524288 in
private def p39901 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12a4483894b12d252fc38054c381da425403a825522a5530622481e4a97f1e1c8d654bd85460a5420254bba74e240aa59c90729661c0242fc85f11e952e634e877088ff0a9406585150a7a4624019847ea96f004c00e86ad234a1ac415291890a7a032aa5ac0ed212952ce4a58968a963509c4b054af873246aaa56c2a3039e51d2a55c4650d6e52a62d38480a86711bc2779432a94f01f4a52c4ef2941528e2ca85f2a943011c04a549f8b521202a4ed497293605a29aec46d26b9059e23384a902ce526e1b68904a93306642ec8bd6a92f1b8c2ee84a8875f1bdc03884b8875b0eb41fc83aea92b0104a35549380be059a1b6c97b110d0da61b683f306d1524625685eea74b01f49d2548f82ee17caa46c5850ce5522e2c3947ca9131d8442153ad888e4eb2a43c0410122007406547ef8dae1abc3df870112c226744c787eea90b081c025821ea9070f141db83c1176d52062858560a8ff163433c547d8c9e19ca3a1c02501764d8a39fc7430d1a1cfaa3dc649016a14b4395828f28f326a445cc985117122f647988bca8ef1b3c11345bd8b7a18daa3ac0a5018d51ce06d802ea8e302d4837424188821114120546f8e4a4d3aa36c43f074d519e345868d0ee14d669ac82ca916b519c45a51ff8db21b6c8ff54518226056aa25d44b28a2401407f90a4a8d702940655469a6f210143e48336a8cf26944d95371a6e218daa2ac13d28a9519610494638df20902a30c67328bf18b42af545d88da193c328849aa8b707e44eb5459870a515e4da88d79336235aa2ac65703b14ebe22293ae82bf057ca29c1fd03f207cc5b6545181e6039c81e544f814a0322a26c903130f267c4c3544b81ea04040859002a893082c13b802ea88f10e422c485f90be2404253544580421aa2a21c6e7094f119c253544180a21722a1fc46700d212a24c4c97b131150f610486f50d5121a64548869120e12aaa1dc6f500de08f2a1cc06b0ac150de2d79435934e248e4cd8922a867011c24c54318d5220843e38636a85f014424c539983fe4e6410b542d885a114aa15c63f105150a6232847e8947119c2515427933a2402a12c1f103d62f3aa11c0f9020e041481e47c390421f0aa10c4650d62134c23f541f834216a45f5541d8a16150a3e1c7c30c6d03462248848819b033400a80d0a6bf11049af541b8caa12142a1461b8e1a16243dd452d882e1cac41745278a4e186c29654198c921c8c9a75417903e10f4424541583f207cc42b8b78a827504c6b9884b1ae1504e42c884f1b6550465fb88591799057e0af8b7703e22f320afc1eb03ee313a0acc159002e057a231c207008a1b341ae822488c3118c1f884608137026c0098098a81f01b404c540d80a21252431c5530be12186008886310c1502e40f87f7108d4f2e9a5894ca6ff0c549bf4001801200049e55409888e4e32a03c6c109255016361870ea807082411e53fd84124ff2a00c2d327ff082437d823ca7fb0e5411f53fb8b7616fc31b53f98dde08fa9fbc2090dde08f29fac33508094fce3ef8818a7e311bc27886ed09714fbe19683a8a7db01440ad486790ce24ec30853eb8226062246fc97b11bd4fa61048238a7c711b49f153e788da081c029802ea7cb165431b53e3893615ec24c53e18d8e14ec24953df8d8e14ec24d53dd8caa18da468c0070002234243fc99f10fd25ce4ce8972a7b721a44c553d98a9a17ac31b53d78d9e014c24b53d5929623f29e9c7af06454e5e2d4800700024e5a468c13111a2184244cc939133e22629e8c5d10c21227e2d48bd490db21b444f53cf90da220a9e6c2d1059e10129cbc611272e24e44cf80b310fe04b29e5c611272612029e4c97b12754f1e31b83f703b94f16328850b0afa150a9e1c5530aa20ba29e0c6f9047d4efe1048240a77b161c33953bb8ca6224a9dcc0e305d14ede212933ea76b053c09e802ea76704e40a4802ea67f195c99f53b18caa171a9d7c0e303cd4eb640f876f10914eae10486fb04814ea647d939192f622024b6c99312d923469c8887e90eb21d446853a7933e23da9d2c6fb047d4e8e4b6899311f124ae4d8892aa743269445a49339346253a497c957126521be437892ea73f24cc4ab88daa73b19649cdc41f03b54e6647e894b11394e5e004800108fa4e56308939391ee4e464cf8938a68319649a0538f919a266c44753458d124d1447a538d903e21129c5c8f7133e258a9c4c7130e7526be4d78796a70f23344cd89a6a70b09d4172538390e626aa4d7c9af136225fa4c1c153091e173a438c87113054e069a589a0a6ff107422c534987aa4d229bec3ff05d94dee06081daa6f3082c1068404a6ef09d415848a19142267447a536188564d82446c9a511194dd69b48452a6e7037c0f3537182360792465c9a511954dbe23884730c6d4d362c985e28f374d343cd536d865a4dae13a842108094da64d188eea6cf108c0a181d8a6cb07dc0f88b6ea6c7076c0eb842302b54d861948384a6bf05d40f2535d8d9612629adc9bb08a623c643a88f092b3217c4ac8688a6b320fc9abc9b7118b26144625355859625fc45fc9b1117d4d4e089802ea6a316542e4534f8f2e20bc9a6c981134726944d1534b936226ba9a4c41b08b14d1e21082aca68b26744ac5343935e26c44765341818a224e21281da90e721cc449533f828a076299ec5110abd) (ReplayFast.packedGroup 6 0x54847b5806f22a601b488c8373232a1b9c100806b212a015c23380810976468c8d084bf0bb2547c8c491650d821c3c3d291a7058621a2a5ac7bf0fe652d44ca5521a32a020426691a0aa3f5474037824b22a525ae4cf896aaa3b54748ca486990d208caa8ec081234212fc8c484bb099a52847b555198a1618daa8bc72f0a8d543e35b85ad0fa952d64bd8905095552764ce887692ef264c4bb48e1850a1ad429094fc8017002c0b24359936223841f7408181020d640388f6b00ee52d24c7c82523490d660408057234646544c7949d00da01bc88c91530dce203c40891a1235646a42ec94c70f7e0dfc1ac5505887a117aa74c111032652be2d4803d026152768d18081131e46547b5880f234246b48d583a30bae24044ce893729d14fe6210836a931f4654233805722f2263c036806f2232454c1b986e72342066c2ec84a9120a25ec443816a931f45e47b5898f1ed624fe03a94b48cf719ec25344a588ce12922e7c5dd06ee5272040d1a301023dac2e784f5127e204404d80952352062c0d981b5008e010488c91a121ba46248129521272f4ea4a81493f89ea02648bc893f23421bb423784f5097217b48d585d1031605ec0d790dd012a54940239153231250bc3728465127924fe376846f09ea12e42e89119234245e40cd809527f2011c0218041231243748129397127d173e0408f6b2346465423385cf2a1e02448d080172a0a5324a57915300d21b9c2548903133e23dca908811235154160408f6b2346173ca878091008643748d091952232019c0c99504aa1f46540408f6b2346173c0d9911900ce062ca8245cfa32a45e4a8795172232026404884fb008646848c490dd034a54642e79152aa2f019c04c809127f213ec02191a1231243740cd85d9127d543e8bc91950316543c27d91a12312545c0d790dd0b5254648a9951d2356202c8d6867923520da42e5866b068a3452a8cc46704121bbc11f836f074a46ac37185d71279545e8ca950f2342062c88c80670bb21c1ca8b86df234e54643739152aa3346848d6866b0cf2465488c85d922f2082411f950b298a11848b2844f1ad5545e233951709514fe61b7837327f1543e0c5950f223206bc8d080950082409407f80e722ca4254a7a91532a32547aa87c18b00ce025400c80470086462486e950f2342454c2ec86ef047e0dbc49f552584124e92a91c84d0c1954860188047295646229fcd15304124fe22e7d189234245e486e85a92a4246ac40591a906d20d145d685cb8b9618ac2e755218dce119c2eb8375127b16a401e8611127224f44cf894b11ee265c240867f0fe5547e8d5951d80d2546e2eb9517298d546686e91a122f2202c8d6867923520da433583451a19545e480899d126e539ea7391acaa2b24fc86e95138086024249fc1110b5205a4308888911d624faa88c043012d543e8bc83730dce019c23391a10bb212a4482897b110e05a408890dd2a1b010c04a550b900e17d2a84c1a121b952be2e885d7295e0622a81c039022216a40e3812ca9e711b424c54ed8cae075aa54c8f7133e01a4a5454d3807a16a4088848102d223d4a68c99d110902068d194d30dda020435594f3102246a435986b7234a462427694ef204a03eca689164a9a7534ca7654f78c6217baa76d19500ba4684a79880f29b346b4a8191aa931f09448a9484588da0134a764359920e53643f94351856e1d3a16fc35906a21012040d4f7010a020ca7991a1102246a40409505232a203c8d586ed05be459442291530dca46b472b898f0cf203b433590952a1208aca8685d10fd61574421950b07b62fe2a85c6ed08de12e4386950b05ae0c8aa86c66b0f7e539c49c893d133e252c47b899729561fb48c4883509da469c16c8cdaaa171bb423791ad1cae12e43868847282554268d68bbf1a6e0f6c38695079a5621646a4498f901e46ac8d08811235221148a986e50dda11bc72b836f07a2263c2e885db097244643868393071e52f419248458dda08249fe94c5047e44648d3836f0bb61b744c742dfa35646b40428e57061a09340779153212a082411e823f05be0b841e983d1108a469c41a8bd0aa0b203c8d591ad2342540ea6385d71202267449b94e6a9e745e4128826322a653cc8b253d18a16158a4c7c7bf0fe626444c7899f133a23dc49b93d0a9a31eac38753d1a7a252aca685501a12a0394812542f86ea0dcca1791aaa9ff23dc2d4899f12721852a7ec7110e594d163889344a9f74374a7cc11102d153de07c9024a9eb0b4c9fb54f3a7ee53c616994b4a9df11bc35e804d09da53b629e8496a9d71b7c25354e98352539e3358612a9cb06b48d054e38fee1aa2a70c36f047d0e8e02e94c6873b0e741d18404a9bf13b438754dd91d62662a6dc99f12b61a22a6cc94b132d535e104823ea7b74f6c47e54d5933a263aa69c1a9234153463609188a953240ca2153d18dda4f44276918908ca00cca5453d188de12e49e887f58b421fd215cc2bb0572469c2ae9094a99f0e5c11f54cd88ca00cc24053eb83624faaa17c5ed22311fd62d385ab231250bc86e47f18fea1a0c3f854cb806652aaa64c6ef27f9531e23386e30bae12a2a62c2d527ed530e8b282d5047947fe8ff94c31ed601c48ca84cb2341530e07684cf212a01dc8ca51ffa34a015ca618f6b00e201b40379195223247fc23391a10bb2)) (q (ReplayFast.packedGroup 6 0x1abc3808773297e0c948d282a527be4d8aa62c24f001d52de02d82d10086527e0368090a93718ac2f753c1a78219fa441c5d1031119fe8a9805b00de544c168d1a10cfe454c16890dd232a016c44191190366526a441c00f09961b6423385d909522404482899d12f624dc44386110fe216ac1bf8882a937003c8ca91a109960b4486e805b0dfa01b4a4d91ab101a46a42d5949f296b011c048549f89fe172c5ea549b801e132ca8d54998a16151a3a6c37f0e99265e253949b02c919fe16890dd001e465436c805b00de02048d591a10996175ca638907120a252c4bd8969132e221c33f836f072a1fc488c467f80b601bc04091ab0412003c11f86f5234e46b43be88350e0219fc3f654638312005c04842d185a250be8a993c1801e25e6129917885a3465400791792342132c86e86d908ce016c104806f2782446408885d905a212a48d589050df225e29e0c05b00de465400791a1099611fca6c4f6b84a6454a4bcc97b110e53843f8493f80de0242444c06f01291d360b487f329ba22222e7d4bd290d11fe10483a527810b4623385ce80b7003c7b5826922f20b4402e805b23290b467b5800f04d245e412a915305a201f415c874d22ca082437d823d05a64e941c881e085a3003c8ca86d908ce3dac26782d10ba212a4481899f11ee11fc0078f6b04aa454c104826922f21d348b280810bea0e544bc447f801e3dac12a9153002601d423f950085a30b443a69165001e3dac12a915300f208241349179072a53c411c42d1801e3dac12a9153127e0b42a0fc209072e1be411d42d1a232003c7b59195099e09548a9820904d245e43a691650dfa4684283949907a608e416882d303c147fe285855ea347082411f823d071a4f323a1c6590e850206104808092432694490499988ca1ac4a4f498faa3a454a441d1ab101a46a22e0c4671105046e3e186370236167a2dec5c10b791206232848092f34ff411c86f505a615924adc07904120e94a31447f8e9a45947b5800f003a52dc23f91fe914f1b6425342b984120ae206ec0dd005d220e2ec84a88e9b04147b5405b80b61d34104915290d308241cb93a48feb08241d293a48e9b016c02c915322320ae61ca93a48133029c31b40818df2533a007d1a3010212ec434874d102246848d6800f223201ec04c8f6b0ea206cc86e8097008e46242e586790cd6507a04cc869010212ec8d186ed0e9a20448d48099235a468426c91890d821c3c12691650f56263a007c74d234620448d4880f23561efc04c86e5234221a404084bb00ca176c1bf87f3133223ac44487f121ba003c7b580710ea1003e15c91650e9a468c40791ab01320dfc3728065102246a43df91a10bb61fcc4cc88eb111221a43768081097613640cc918902d21b04007870f0f4a1eac8d391a50d6600323f8c111032605a215cc09900ca1d348d1880f23561b94100837f102246a43df91a10bb61fcc4ca897b114e08cc15c88688ea306d4a88449988de01ec2f684b881331d348d188690dda020425d9153041201f411f84991ed60f4c04c44998e9a468c43486ed00fa082411f8397010212ec23784b927fa46842f984d90c5618c42ca859b23121b0424c94070d521c3c02695168e9b468c43486ed08de020425d91790ea2454c100888300e212e42e8942f23421d3435586c10d7e1af48c491a9234a11942d387f123561efc3fa86e50fe626444cf895b11ee1a2438e84828feb00c404a47f18ea2454c8bc91a30e9a1afc8d491a10d8246242d38869010212ec376846f110601c425c942f100e5434a20474da2f21d448a9886923461bb404084bb08de220c03884b9285e17443fa91ab0dca092c38791650ee61eac3d291a5234e46b438888350fe225e43a647f590d2020425d888300e254348d0886908de020425d91a3101646a43fa86ed110601c425c88070bd245e43a89153285e51040239433092e529e32a85c8a88346a48bc90dd06d2172c1a28cf491071d448a9917904a23daa3a8d179234621a4376846f010212ec104807d097217448d09441047a08fc1b7880723561d448d487bf296a43741b481a5068a529c86e91a9234246242d385cb2a1e2eb44c6817b11d6446444194e8a96b01f4a864751856e468c43486ed010212ec35f91ad0e1e1dcc3b291a70dba20d43f8875112f326544bd8978a88321a48d1807d1ed6531443491791ed652d4a93951d2356469c36e91a90f7e468c8d0808109b24624360886900fa539437684bb08de12e42e887f3133223ac44494410b2a17ac24c911900a20164a7d544190d2468c04084bb08de468426c91890d8251048d1886900fa53d41319164aa4f468c040886900fa12ec376846f097254864039524a96b468c434807d296a5316a62855d22ca03bc84a54b5a346202c8d591ad2342020426c91890d8221a48d394b52a3b0dbca9254b5906a1b748d1886900fa1bb404084bb08de12e42e887f1132a25ec4bc93f70e1e0adc3b98750a883158c316850b092e5104a03400d8dba1c443f989911332267c475895b11121a24006816890d3468c8ca84672a3a015ca908f6b00da01bc88c91530dce21a48bc880f102246848d591a90bb20dfca5a551f8f4a1c3a434d1952a3a54847b5806f22a61b9c100806b212a01b488c805708ce468c1b9951f0dd21bac8d391ab05861774434551faa3a) (q (ReplayFast.packedGroup 6 0x24f64bd8994923b264c48e468992be1a2249dc95d0d1118a64a2862891fb251c31448f7928218a2473c9490c5123964a1862887df23941f748e391ce0fba432c8e307dd0046432801090d721ac00848a98d3a1cea442c06329d5220e3298672875f11bc1d743a3899a0e8a440c20728ed21de104943a90bb207ca44484980d2510a423c46d2819210e21c937e8f9711b49f0476f88da501a38bc07927f9174e37794048b9f20843e5427d841609f22dfc81f108516ee40f88468b3f207c424423b841208ea113c207044d089610382248443081c1104223840e088a24ac46d0929126e236849a8973208c38b449988de12e219bc20d066d125e239859e843f081c10f449388da125a23fc46d09250df603c847e856b1bdc24c42af80f2532211fc07529e9034640f80d0847b01f49d5423988da4f5a0b5c06300d2422a02dc535092d003e10481870471002e01786990479002611f816b0016016c004806d001e1bf4a5a84fe848316542f7423fa35a05ae005919502d601a48a9820900c6425402d800900da003c0d9917904ca45941698175047104b60b6802e80174684005818b2a120ad402d400b80b6002400782410df60ae48bc823f0012002c02d806d08de090437d84b923420ae48bc8209001e395c13282af274a45942b1839b02f60e84316850b025a025c2e79189008640940eb84d721ba071c5b7412d8016002437d849900b60ae400786fd1cae04b440c42418482454a1bcc06d0366025a120c00b00b600240078979013b06cca07400b88de016c004806d0016454c10486fb013a010c089802f0482036c0f342af8412016c004806d001e0994a61409d80b6468400591530df6027400784ef231212ec86e85a9120223dc4cf89390c22174415791a1231243742d4800900b6003c36b86d52356469c168895b074a1dbca2087c110110abe007890111fa252c4b486fb04121ac402d800900da1c0411e82b922f209948b282d510ee469a005c05b00160abc15ac04306f10abe25d805b234213bc8c4800f0db6080404e90dd120223f44a588a9056a08cc030909501c60aba15ac4bb001e016c27791890d621b6c8d090dd120223f44a589690e021dcc127916504a645e4256800b001201b415b8379002e0ad40c4437980b6527c00442af8976003c02d84ef23121ac436d91a121ba240447e894b12d21c043b9824f22ca094c8bc82af056b0f44191409d813a263a157c00b001e016c004806d0b52240447b899f12720244308801711050276256836f00b6002403694630017003c004805b036625e2004c00f001245e402d91190016019c8ca809d00be425437d823f839609948b241cb80de0824169823c83930abc1fa82b482cb18b42b1400b80164682096c04708de1b2ca1984970b7e16eca8c400b80b60024005800f09ae4624023809d09762222004d1a12232065c0079119025a017c84a809d00b608240378067232a1bec11e82d322ca0b848d3878105a246ac2ed86d70012026c25d84ef23121ac4380896712f624eca734009813a016c1049119025a019c8ca93a506de01bc00482d12356176c0da90dd26da025400786d700b612ec277893d231104b688c81972232016c04e82d12356176c104816b274a0dbc037812d047e12ec2779515231104b604e805b041205ac9d2836f00de0b448d591190bb6003c0da90dd1ed652948c4409da23246840cb805b2232454c04e942e814352ac9c98614813b028486e8043013a01940b5807101210286032816b00b6468404e807100b64db4048409d801e01940b5805b27be13bc8c48465097646841008e55036a023c86e81110b52240401e88fd11ea23ec4a5899d12f625a442e888511020044a81812d013a40940e281cb0392031c050909502ca4694152824f22c90596032816b001e1b6c007805b09de462435884bb0aba469c051c7750e0102860329493014602840b285d50ba60de41be88e98c520fbc4748948a7bf468402d91ad036a43749b6806502d64e5e0388094a6db016c023804126da46249cb9024a6db016c0078031008e46244ccc4d7133146b604d805a847f05ac11f805b00e2003c3a8809721ba011c8c48f6b88ca1ac426b94d2847f11bc11f805a8017003c8bc800b1ed508fe2e885db075e46aa005c05b02d601c423782090df608fc9d2823d05aa0b4c00584b90ac618c440385f2801708fc0b5805b22f213bc8c4800f0d6208240b586fb00b601c411e82d5234e1b541699095056e4e941b791a12232066c43b870112c226740054877801e1df48d6400b90ee221400580d6847f08fc8bc4901807a26620b5c16b234254249b6911900b6010c0368900a78318b42b0536da342065c0b548458d8e21129b1c32326d60c928d4c43f26d923a64ab88e8920305ac443c18b012119fe3c0870085a301bc040416b85a2003c02d867f036a45e40b58f6a847f24048b2416b80b601bc104800f232a1b6423391a109960b4433f81af22321764254890512f6221c8d486f9047e0dbc0b551a980b64684007919509960b4433f81af2232176436c8467095224144bd8887036a45e48d5837702d52406132800e8cff19fc00791952342132c02d82d100861b6423386fd278252dc88c85d90952241c480894b133a25a449b86110b4253148b2809b012213fc011801f02b6055c1af83d72352) (ReplayFast.packedGroup 6 0x4c9425d839d21a2242496e84bf260201c44c1c0950082039c8414949807a1194088898329d124264a493170f5e12ec1ce90d100c208047009113008e1b04849805b0e1e01c403690830da64c048a2809f006a119c08885d910d62424255494989760e742b4932509ba134499792dd0d824f7c4a493d09c03010c7009145210f01b40d780909c0305841ce81e2934b01c427a809492af0e7407a90d0873b01ac4ab92dd21264cbc1ce90912105255e0358e010976421c95790992442426c04881b50366444c99291452112240c4d288fb2722255c841839d265e13d498086e70b81269684392af00d6426c04881b522264c942d4803d1c0212ec4798481265e1aec4d291bea113421c957806b213602440d99145264a06d48898e0109764e9c43f908912ae420a84dd0992442380425d8031008a010c8df91130d76092499784f5264a4c042d494a90901426684392af00d60b4c9f4839507220792843ce01097601ac7869099237e01144d2932f073a421c12990832442072c169868b0df64fa4111822526020cb414e8293080a0e8421b91450646019c2c184a7280a4c5a4d2c0451c0213f4361931704460a7c4d24e0180d602540188045008601048df911321061aec7009097255e426612f8245265e08fc9105097813a4c948a285a912ae4ea42404e01a64a134425f8e01262d424e02384fb01294246023809509f2040498b5089807a16a423e84810a2a1aeca4a829f237d421e36986db039648821cec0a5008201ac1ce8091237e0a7ca4280cb018e402e0a18423200319640ec439d80d60104048825f04924abc91081b305a60e72700c553260126960809082931f434407a93168a9706d404845458a8a18b42a547f58e6e1ed2170c2e10dea4efa33ec2e1131d0e769f482cf888207920b5c00921ba12ec0b5806f26c23804a6c909309ea13bc37d90972132424435887f521124004a929403056e26944bc866913260b3c84e942f0daa1dfc0dd87010cfa15e44b385150a324f2484d93c1054a176c066839d213d4006037940c8feb13bc84884f52132425c25d87f50cd2533a3fac4f521320ae484784ef21221ac40379097097602443fa80310082010c84f90012016421c36b851b274e16a40d28963287615dc38054d982d6002424e856510ee25e22e0c0670b81534e3df94ab0fe624f447d54cf8316425c0d7940f210d532645c88e2a98b1e543bf916ca9870cb41b154bf8c62158aa5bc11d005d52964b18700a93f52cc253499580de26522e1c5c30935246e34a87388cfb1b5433e439d839e0e7233ec91b123a25cc4b2874f0cfa1c02a4bc8f329274e2c38054898876117aa3dc7df0b89518e9d78b9ea6ff10ec0f3508b8cb2454a33dc519284105ae86e937f09ea4d84845909302d61b9c33d49b18b52064c308467ba1ba13d484990970976002433d90890bb24f04a3b84a88cf7002486e90970cd213ec84884f5212612ec036867b1296400401c851b136206ac0d0908f210e4fac1c981e6936301b4a1d85a91362421aa1dc615272611f233dc18b035e421c01e85a90c2a24e449b93a7284e19ec24053c18cd2065c309537fa6fe4d8484b537fa876437427f93612116426484993c102d6437425d80090cd2518c84481970bb24dfaa3bd3c91209518e023806d012206cc129908ea6f7531c2eb937aa8871abc38054418d5a1e24380543b801250ec07a908aa87743742778071097600249b09099212e4244129908f285e50321c7c38f031150be0da942f210d402e479900aa85f19a40d0940fa9fe23caa06c94b1349402e812900aa80f193c31b5405a976409601c9024a7fb1adc24053e1a2ce176c8b853df808e4f5e3608492a7831b6c3739198a757011c8d2c071012d454e20f81d8a23310ec0f050dda2a64d8484991192112425c2ec90dd23494e9601e94aaa6ff12a49bdc9052792184a9b9c44103c14db6197811ca2a7454c03891898082025286ec00926c24624038895f21b94d8607a8008a37320442e4499d933a45f48a6824f22bd46b632c81d6a357171c318854290bf1b6442f487785aa21da8d3c91d11f14696004866912ba36128d0c9610e0146562e1935ca313424c2629096a2f301c44af51658a1e02b2008c36d0021454e4d28008a23300244cf80411349437684b84dd213142563ca87852371409628d94209ed720743e0881a9caf261c3ea4e558c6215824d8c113031211040f349a581ea0404800499f80da02524cec99b22d2092c8ab499b84a609948a5416582ca19ca4cac56513270b544c7c6f52805261622481e693074e44008497b8df612624bcc0f5021642324afc6ed093125769e0867282374dbc08d400f80f2003a0b3c06702cd255e0d0950292ab105ca3d405b88da016a4a5c04101212526374951e91c31dec470494788ce525a4a2c6551305250e32c937a842f07fc10b41cd8386073223dc46508f511f6232847c890711942414941876a4d82119c201046512a623384a8920311149b944ab88ce12aa479c4d71201237647988dc912b23cc44a487d91e621f2473c95711cd249e4ab8954922f255c49348eb92ae245a435c8eb10d5241e4a58906922b261448a490d930a2432458c985116121ee4c2887a919b266c46648af933622ba472c9a511c921964d288649223269448848f7936223da469c9b111a5)))) (q (q (ReplayFast.packedGroup 6 0x55160a18366aa13107418a9508aa8716542f8554184560e0aa9fc31b2a7b0f6c230553b82960d9aa9cc075005d54de3a489aeaa6b01e40df54df8d1e537aa99c6530ce954c62b89418aa5f0b34462c8c511b154b6329948caa5726ac493866e935f26bc41f5529922214a2471c3290456238ca93c8c5058d547e21b83d108b954769c3834caa370ffc15655178b2a1712a8ac15103b1544649185aeaa1310e422f55038ca6454aa80c7eb107953fe1948358a9f7103c32180b729eb04ac0e654f18c9e19d2a75c1cd29cf245444854e5925e26e2a70c8eb1355537e34e8738a9bb013c10f54d98d860882a67c6532735525e110821f0d16004ca0154438ca6076aa1dc437079e1172a17c5a90c2a4f2401e88fb12ad4e560d285a9007a4e54240540d8d860114111517989ea45e29a9c07326a5501608b802e91d3164c4745401822a0cda170c07505c14c9621882a7859623144714011854e4c942aa8010a7fb16b49fe467d80ea19f29e6c35911660a3a9e0c7a30e1d4ea60258222a74b1b3411053618d82537a910c6cf2441420e0279082a673004c11247c58f8a0cda99ac6cf00a6059a997d4032352535a1b0c04f0d9a0d841125317925a177a980c04d09294b76367805309351c5638a827ca55f044c1ad815aa4ef0d74112522180a653ca8dfd38b2851468e275805aa32b1b0427b805aa28b01448ca405b809a016a889c91511f943462ac8636a1071b0c7fac35b04493c3635d9428932f1ebc27b870e8a1b143425c438d8dda1c3a16bc32d0755004698b8011020e3fd2153d33500223fd478682a700260b5c997838d2106012c8df824704b209749109277255e1bbc11f91a321a2115c15193390f5e0c921c6c01101f23fd216bc01300223fd412a86d504d2099c1309221255e49dc8df8053009e012c96e91132106136c16b9301071a45141ca93e905a64d821c6c0111fea01740c7811101ca434416993e906de265a16bc0111fea0e349b042a7854e0b5c841536181ca43421c8c4ed09250e3603b80111fea09541339221280249da16bc0111fea3c3407e931701ca434416b932f04aa09a4133826124424abc93b91bf00ea0b4c9f49403071a0e44345822504460d5c22ac29308090b5e0088ff51e1a4d8493b823f2442091c12891bf255e1b0c1128223053a0a4c1a7840505ae11549e9536180223fd4786824d04b248848df807507390a9e0088ff5054e46fc123922104b249dc130932f047e4c9699290d0a67303c498b5325802203b47fa42a780223fd499c92af054e488412a824d26494ce60088ff504c609a4992d277265e0a7c16d42a780223fd478682a724ee099c997839d00ea03bc86842a7854e0a7c11194850d161a341a791a3279a007411d827d07221012153c357054d437621181d4a13f1b34112509d88424dda4ccc04500de0e7216dc6c30445004600882da92af16a4240494980da424a484c7df0b950046036801124ee3c344a491bf008a42449578265049624224a4c25b0486095c9979221055e4aba153c2a7043d0b6e16d894921a10b6e4ab908300824514992801124ee01ac04a809109760b6c9108065213a4c042ec86e70952240c48393a712d2092c95781b52226090c4cc91bf265e118c27d9339274a4b7284ec01124ee13d4127932e85b701ac4ab908300820254008927705b64c04279810b262d0b6e035867d266a255c8418041012a12ec0529145264a004478680670bb21b7c2548903120e4e9c4b48999265e13ec1ce86ef25ba46fca0186bb007e50a416d85150196513c21282ac9c03176426284a8933301ac008927704ca093c12d92af244246fc33e8463266a4ce43c0944292af004407f927692930044079927692134cbc910839d8dde1b0c0b3d4d7280608948d48222806b1b3c112403187f60ac2008c39d21a238048898031244201bc00884bb006a265404a809b25ba011402091bf210607fc04f9325097e4c04a92897b02f60f4c8a292af00be0d044a4403592ae4c5a008c39d21a224248418167264a00c4910806f132a4b7470091131212420c01a839d21a221dc99a80112602221448193a70b522664240932f0d561bbc84dc4fd212f1ebc3874995808e13e404a4909873a4344018922110ee4cd40089301110a240c9d3806f1c02444c0208095121213f427c932f264a23cc96e498f8d9e088a484c011073a00c44ca9220802300c49108877266a01bc70091130022420c020809509de13d427992dd264a4cbc98b86d50efe1ac4a4b401180624884a92836f00de3804889839d21a2027c01a890909e625ec04a809b0ba2011c022818b02f64b748df914508ca07fc02f8111002205a2484c39d21a2059e075931680634c944848e012226263c997803100da424c96e803d0b52059c27e84f5262e4c044248903274e120423e86ab0d76146c8df9083008a260e14f822282cf00c4036839d13064342018c98f265e24247009113228a059c980807109ea424c04a92dd0062011402091bf21061aec84b8245255d059e7009113264a064c08889090dce17640b3498fa64a24247009113073a1b6c1298249255e46fc2318045267216ac4c79301212245140c990998b821764433c8671209424603681b30121263e038809509e6263a844c045043d242625d932512124cbc26584d726024b7403894a09213) (q (ReplayFast.packedGroup 6 0x12406556b583b60764024946aad6710ac66456b186621012b57c46d08de13fab46d68d06d55ab613c86a8ad3f1084b4f56ab92c2509c442445588420d3c22a56a9809a126ab53c02503111f1e3e386a8ad4b01bc9f456a3890a1502b50c313061232eab4fc2ad2d3b0d3c20256778cae59dab43c72b2d0d5a6e2bd941aad331d140685697888210124c1c04b130554562119514ad2b18c42a055b58e4656d2b49c14b0b955a464c78223008a1422b47c4850b955a361ff82b2ad171f3ca6d56898e4a49e23fdc7fb100a1aa2b43c0b5051d5a163ab875d0d515a0e21181d8ad03160c3dc567f88420c5c10d827505591d7e25685f48eb31d643af86a8ab6310d4ad84131807604c2b2fc4e32cbd59f627e8888913f136444f540f89ae503a3a1c0150e8555c621a9570acd71974b3540a38daa028ab18c05d2c6157be20995eeabcf1674af35545884655124cbc6c1132d38060338e0092af00f44ab438f82320e3a4cdc25f133554062199500acc71944b31565d80e25972786c03f1e1955de3229576a6c31bb49b0567b89b2532a9fec03d27f9562620b9588aa2b195ca8a54ad809252b24a3c067128d1dee3bd86df057a1c443a74355883e4cfa08ac3550229170e36585c2931f014c4c753df89f64f7a4bdc07d12f522060298880acf310ecafd567783b2076c05293b4aceb053c0ee55018cc25402b39c44501c607a2b38c7df0b915576212955cacdf37c431b566d830e4dca310c6510afa19c21bdd34b107e20ec310837b06b159ae2fc934cacd311242dd555f8fbe557ab33c17508820e9ab32c76101a154e617282e9014a54e2a8dc4212a360d923fec76b0ffa16fab31c50b0afa151aa32c07528c9598602885bd2add538e3b386a891fb1cdc3adc57f293114ee22480d10b761d6ca714531889207a21c4c5310a7618da1c3c38907ca0e1a3e2c3e311f904c62d583470261045608a87c4acbf1ac4a4994caacbb13cc8c445c380a2170a051c6ad0145596e8bc84f50d8250ccb2c93de87231b04276839100fa53cc4af96598caa142c9f2565780da044c0d78188a66b01bc37c9334acab31540588ca0aca71cdc06456518f521ce2b27c6ed2c9951160119444ac2f13dcb0b489f8346227ab26c7a92c49592e3589428ac9313acb0b564789d659162998238ac77012cb1d564389e2158aadbc04f2b6d590602995b6aa1f26243ea53dba7b6543ab1fc17b037558f63d586ef2c4958ee36482a9044558e627f8094ac6f0f4ca6b5635808a56da1c6c7ab0d7a0e32adbc2a12b6d49de3669276ac671b0c84b56318986129ab17c0d30ac158b603c839527d158ae93b822506b617229c5c70127164092b14c64d083220ba9ffc07d27fd589e1158d3aac4b1af438756238ffe17bab0ac6c7008e13e4b0a55ef824e57bab10c6a10e81587e3ce8738ac3b1af448d870eac37006c354469d8d3a1d02b0cc7132879585e36396158a66124ab09c8351af51a5634a8740ac231ea438756098d9a5822b07d3992851322e3918c8aac1b1f641b3560b92e24f54a14497d920e25f2a7cc059031e53e2005c2090015219e2eb8867298d58261ae82208e5f1cbc39986a8ac0f082c10482e28157195c05580a50c6e0fdc0ed490982a62422b02c17f030a00bab01c441030e0792b00c65d0cbe35baaffc44102ea0782afec17703c557ee0bb81e4abf311040c181e0abef03040ee42918c6217ca146c29107c20a32afac57f27a157ce0f98a18abe34b1c7ec84c325d557be32287d3106250d4af6c5930bfa16caaedc801088616ea205c14306d10bce20582f32bb557ae7b891b704aa4562af4c4b50acd0bae3ff85ba85cf0bac1fd82e6abcf05c42f955e5828a53b2adcc4232b71578e3ff885cabc301dc24c452d8c7a54ac29655db84e60a3a3b1c7632bb5577e0a285c6abbb05e40df55db888e167aaecc65326cd575e4da883cabab10f4adf55d391a62322ae8c6f90475573e05781d4ab9b09cc17a8954ab971f4c1a655c98b3a0472ae3d58b0596571645f88b2ab870bbca9e55c1883e551aadfc41b07aa1172adec07527d155feabf89a6ab7723341a555b9828607522b6c7230ada26baadbc6c9044553ee20a94fb0fa622544d69588a9731a5ca5c55b58c9220baad9c7c7092d56c617b9536ab5f1f24a0055ada8ae2102ad5c35911660a2aad4c3d708b9569e03c93e8ab47103cad155a588c2117421c831eab470ca41db82110692560c14855a1a2e649e4acfc6c90441567646b83eeab37107ca8f458b8b1619e2accc3b308c1565e9c3834aab2b193ca465593883e564608f81d4ab1f22ec43981ccab1b10e418c845eab1709cc17b828eab131cac3248830ab0f192429655858a161502ac1c8cd116d560619487d32ab555fe49185b2a8db08d4a3647318e6a1cc4354557d885e20f2abdc5850cf155e60358096aaef104c3e9882caa5353942f14981935e1e5c30f9529130155d63a49418aa0b0c6ca82557387820c3c22955718e9220faab7c6c729e555b69ba882caad70d34ab4c8751251559e2299369105d55969cf8384aac753842915561a8ae20f2aafc14b0b91557632993bb03b2012405c8135005d556e209951d1059556637a823aaaaf4d2c41f55558eca0b92aa9c5990239554612391d2aa9f2254494554d87b61162aa5c43d2a931074aa3c3db08b9) (ReplayFast.packedGroup 6 0x42c2babd80f2eae032ac08c367009e0d92c07c01d0026032ac06c0290036031ac05c041111160164c28445300a117ac04d50117e1601e32a85490c621732c02c2d901a14ea60a193a92b715cd6b9a8d2b077e2f32bced79d05d9600e6ec88251ba920ae3958d9a85030a044155801810a2fdabffc4750a555ff64c78544ad131cfcb448d9aad435a8464d830b1ae15fee24293b0a8db060ca3657f9a82648f2bfbcaeb109e2d72bfacae7109e2d62bf9c20b04120b92bf8c51127c95fbe364873aafdb1fac42057eb830605f401757e981c61db6b39876d00f20b8ab58c8212d615f9e024804b06d15dbe183831119751db63b682e88e2b1bd4a6b40a981521c528d3d1a70af140f60f2806d12953cd6bb78f3501ca03c481e55f78cb2108cafb57e584564392bf1d4e50bbd5f862ce8636afbf4dbcb7f56c3aa2a108c32c900b12861d0cb619682afbb01eca4057db963e2c8c01757d9a6de19645915343a68654029d4d7d727520d8abebc3630d9a0d9abeac423029a0da402581d4af9f1d24be7946724f55f4e03d8188afa3244449085250c4616babe7c7250e9249e49c4927aaf87105c1479479a8f220c2b4bc32d2d2d5af6b5e97c319a55f36324872310615f2e05a872b05195f26aa283f92b7d5f1e13997b4af8b0a3c9e688bb0c4e23ac29457c385fe0bd464d437b886a22fc1bd42bf88624d2c46982bf06b104fe09f8366af8309cc14457bfae9a596465c57bd8e1a2072bddc5191e195ee621a874905955ede32a8540af6b105cac494792d0d5ece21884351a955ec621e9714a69310ec9a457af84be474ab8fc5832e3d5eb67bc8f6504be3e0abd5c6330c5e171a8dfc521237d26062b88303086a1d244c057a9861a0c446b8540b87f6082ca0587fcaf3b54942b3417382e6078aaa8d79d22d255447cb579daf3a0954130914aaf4f55648ed57a592da2592bd1c29f06c51db63b694d705c55e8618682fb19a50aa615481dcaf3f0214bc0434f9f42476c1239172853310841a78298af3b3d9c1248f76af37126c96e804d05555d1e21082192e8d5e6621d845caf2f1bd43b8523784765564b5286ef1f3648dc1349270af2b00749f4579398f21d24610579185f60c446765643ac86159abc7c0b901595e363ef93e2af1751cc0f145cf8b361fe43ec85cead9f1cc4b6786a8af1318bcb41578789823f1abc2c32d074d42b67d0806b21595e0e2b88528af030bec1158f76aeff064c7aa429985321012bbecf9d1f4220947cc5653aca60aaa039c1e500e6079abbdc421029a02fc0ea57798122252c02181d4aeef2684852d34b2a01400ea3981e09e6b3cd480180fd21495dd6bb88dc704ca374abb9c62d0acd5dc66e28e7f04d23a2abb7cf351e4a03ac7c9576d9cfe39941288dc4aed701240e4573f895a157a049c04101255c8eb9f8f8aae433aac783825f1cc1538eb9090548ffb1ff4a71859ea97352e4b915769904a3ebab98c7490e4615c4a0c879707c225fc0f388bf2e615d9e35d942eaec705d4bb19666aecb47bc7c5825d22b95c760f2971d03cd5d8e1d586f9280601d40f05761884208640a68362aebf08ac1df8f78aebb01b40c4575b91ae0e1abacc43d08b954bea979540aeaf005c0c45755846e0b92ba9c06f29ad5d469f495bd00f20782ba7c5a725155d363309570ae970c5cba4c27527714dae222936aacff1cd4b3f53b9888a4ee2ba3c0bf05554d362fe934ca34322fc46982c7106a0e0a3f4c16103c91596aac85648fcf1f9c3f4895923415d1600993e8818b031432c9498ae871c342c184ad0a0e13fc023809100da038472a85f0ae83574411e93e900f217d22b2c23d2b7a1592b9fcf7504923fc2b9ed66517f15cee0b187eb070d5ce646988bf03ce07940698161058a0fac1c0573790b25b52b99d73303115cd61e383bb177d5cce197811306c55cc606982caae5f1034416572d8ec24e329dcc76527715c0e45d856b2e055cae1fc832f2dfd0afe15f883aae5312742f3572782ee06eab92c7df02960da2b91c6f110115c860728fb2ae3f1c34283571d82da51ca3aac4492dfd14ee06887550a755c6e13d96ceae3356f48f7571787f60acab8ac7610b3d5c4e0358073037104ce4d49588825f15ac23b8526800704cc001812eae1f1d94b87571182960cbcb7c570f81c657d2b86c20d2d995c2e1dd8ac0ae1305dcb395707875a4ffca855705904609e4202421b8842086c3ee8364ae0711dc475852686f70dec163412d82e604b2b80c06b01295bfea3981e6adfb086c3ee8368adf70c743db56f982da554aa39c0e128e55bde0e0899f933e06ea15fc3eb057e0e0ab7ac32f26d5037606f80dcade708640a38368abef0534afb56f18b121cdc3d856ef8432513ab76c7bf27b548d691a923d104a48e29d1d3a30e595bae09d814d005d5ba632a96a2adcf12142a256e5ac0a0792b71c2ff062633b2b70c6f500f2500ab6fc27108095b761ff83f506c95b6e09b802eadb307949b881888b9f0cc42e753dba7b64ff2b6bca5f14c61aa2b6acb5316ae1aa2b69c72519595b46324864d18c95b3e28884b8ad9b0cbc01756cb87762b12b64d5151ac95b1e32a84852d2a1712b62c70d0f615b0e09d802ead830b94b5c82e8ad7f013428456b783b25adc0ed56bd85fe0c2464056bb80960b6ab59c42d2d655ae603a94d6ad6f))) (q (ReplayFast.packedGroup 6 0x23bc9a589a32b6a48dc65d8ced26824edc6c8957707b23442676c40d28260ecc217845311de268cada88ed064233b4b448cac99db4e24805821f2f7e45cc6408211198532ee1468cbb268233b291bcb1f02be3084bc9974d107631cc3f18177294631b41ec957718612c8e146941310562c7c669984f30721d24b69923726823574b988441164548de146941310562c7c6698749309e057c9af8b2399a634ac191927b04565e9a58fc3b31ae207c40fb842f081a31e45fb8b1f088a57ec59189bb11e25ea42294b23b0820f4c6a44b1f881a10bc1d996e308a623b4477934b13464d7c6a498412bf60fc499f8da72aee0f6468e482ba75e20ac591828d163e48dc0f88313081a0c8cbfc967526820eecc0c56758776310291bc28d28262c7c669984f16461d246958cd3064608ac91b91da963f4d7c58f53898cb20504c3f482ba75e20aa9add35b2a0120ae14696a1163e2c8ca0996d3064207c420697f926be59d441592790e7e4e24805927b0e9261f2415c725105660cc8058c88aceb3034620979118412c7e1468b232cea2c7c18193af2dfd2c7e146815f19764d046769413275e1c8c32485712dfe60d43a48b1eaceb2c8c146815f19764d04676941308824ebcb7f984f2ce95bfe66981f7173d59d6c1c973099db35740fb8be299774ebc14696a128265b4c19081f717165f3c5cf4b23851a35c40f881f718f22fdc5918d4919764ebc9db8da7084a2d5c5a98d7128265b8c67693691a3a050cadc977b2e560d8c14f83bb2ff14da620683b52aee4da4a164cbba75e32ecb508d7128260c8467697f904e660fc4aa900b1b352c8e1468d7103ee4d7c5fb4b1f930254c43cb80e707c24d52146c28d312e5dbca84841d0876117c17783d131320f6c9a0983508760ecc20e8b1f16460f5c6614b238876212cb9883d71a212c7e9a0884b082660641948b1f173e2a1454098532cea339258fc3292682212cb988be3163e2c8cc298d912ceb59d4a2a96feb13360d41ed843b07660cf41c787490456626419483d7300162660f281e702c2034c1c088c5918a0b22094c7e90251625ebb79895883a5e62c49d3570591623e3ef953ab033212c66498191a7960ae37e881caedf5dbcc12c3db300f6234230576f851a623c21d976f3002106cc46845eaedf52b4425976f06726234c155801976207ac61857918e921c94139837b116625fcac581010f2d52b65c581eb18190e3e61081eb173d0cf662081eb177d0a36146841d31120a34a84841d17ee10ec0f5845f08ba31e419e83d71a390cf61d9843b300233b4bc8841d08260f446a4822b0652601c464833d03b6075432b811f2b96369a19ecb5716a602fc05c903d2dca33b46a4822b03ca079c03995bd071e370ca5e428d867a0a346d6c43b2b810a3619e8cbb2ede31e421d9679016256fc6d68d1d0422551c1f983f52a7a0c7c22b98831a9210cc1db83290fd6609414689b311aa5fb41c183850e8a08a40b082ed295a408c10f94dd008a06daa56d4ad28ea01040db433d97ee07acc478c788677070c19d833d039962469d78ceeab430c9468f8cbd042236cca0995a0b11f61a4c46d3af063d622e1ee9735247959d632b8425017e59d2c44c43b2a8d621e21d81e4b10b09247ec585188665fb2c26c12330a1601e21a973891034e94acf948511025374c03582b8422568639295a0886f10dcc26428d881e4e84465982b0519620eb3382d32bfd6206204834cb0ff03040eb587d99860ed4664587b881a54c2c1fd83f1a395efe22594130e9249ec9a58e97271249e4415872519121c94abb97bf196561e6206882eaa3b5474c3358778ff2166c2f758759f2a3e5c2658f90b0e71fe44018730b0e3195c9f24173a8e605cc017586f8b3a04742008636a8631bdca18586d824e57b2c35c273081e2192c34c41f2911619e2098830b0cb0054012815ab08f02fc0ee5389a7121c4cc2356d3993635c4a098d7319a60c84be7482b90561c8cb69482b905632eac31d3790cb2250c28593712fbd61862aa9498b0bf15542cf585d8aaa2612c2dc6c90e7161663ff94a2b0af0ee41c254ff886253fac1bc411038660da1a5c329069556b621995ad07156156c2a810302123cc2b03c44501c6581ac2ad07301f63f7a40ac7e11029614e3e98645024e556abf6c6612fd91ece3dd85550f6561460938c6cb09f5b8c1818d70b09b0f4422d554d88765532c25c04101916126bf59002b08f1a2c3b858458e9249eac21c7eb128161066d995011b5956eeadd83eeb07f0ed46a4583d81a20b644c2583b8dda1aa219ec341067a5324144433b881e0ceac1cc42d086a35cac1bc8cd07dd60d6bd98cc9086633bac19cc91076a326ac18c2d906415166669885919d90b7640f8449130a034417581e500e6062408c840501530b74054433b911622441ac88b907d60cec144412988661faca2c950082430484094886a87cf012c166c6c304490b2616683e705915c1e403817b2e0d5b9e2c496e6b05f5fec318941ab05b04acae5582b904a0d2ac14c7db1039609e0218154b04b4154a429184b0471bac404403580a600d2c10c6bd1039511e18c9446b03f607c67b83c11a55607e1db83bb1a09607600b801f0121606e3ed86a8b03315c4aba581785620ab4c0ac04b213d604e0138019019142c6239846d0b89413e8278fa701ca) (q (ReplayFast.packedGroup 6 0x10841ad82a8b153613cc3acfb930ea3f82c53cf971f1e13047c858a58d161262c51c6310c5a1722c50d3af0639627e395906eb13b0fe41f88364b1375564afc9402b133009400b80cab12f1f7c2e6587d848609647bf5775840e61f2b12c1fd2c495bbe21082ad2dde0ac2bb8c2551cc95c36bba977082a718d42af413f884204fc1b28369041a054cb95413f8842038406d8207043251ccb86813eb12315bc2b98c54b06b136c9625775aeea098c1338ea0b06760d4c19588bb0260aaac3fd6eb03b1613ec2792cd09864bc2c3ec20b055961eec278fb930eb13047e4584f899e136c95d58418d921d02c1fd83f18060bfc5fe583f86120bd460b5839847211fc42386cb06d160d61268267242160ce7c0824f1fc15586ab0838ab04b314c0598d60b04360845e486011ac5608630385f9179524ce499882cb037190431e863b18c15a36029968cab9718f431d8b18a8473ca47ed85211f6d3c96ae594230202042c792469d8d1e1a72c0cc14307b20702c02c4232e1a0d9c1b282072dd5600632c854092b7256c2f757f98926006435456218d26588234ac68b0d295fb60fe81f3188d5f6618682fb19955f3e2df8449056a0792b6dc0492db55efe974930d099e3f5abd6d4f70abd5ea6363847ead531b1cb5457a780865b6c04b579380860daab4ec07122fb011404a5157808a5c021abc3572d3945360f98c369edf3dbc8ab914d04920984bd651579ede09a412997aca29b3da412a914c9edf3dbc8ab824504ba5eb28abd1e5048e3eaa7b7d17d22ae09447b75155828e04dca394f6daf263db412482611f013db67b6825522a95e4e8d78fe1048e4842b46c421009a0144b465791865e04dc08e576f82ee17c2bb5c59527ca15342f85739861a5ce2ba8c4232d9b4de4b668404ae730bec1838c7eae631cdc2bf80c4aa8310c4aa056ff8c560472b71c6310acd5b4e0449780ad4f19742ef50b3a1663ea40729050ad430074b53568984e65f12b3acb952b9a2f1ab12c1f913b5586e00f801302b9562e3eb981a916b562c45a9570ab8f0fc42dd5583851a07a2a2cc84b2ae150464c7959f290a1512a05d3b303814e061e88460867b0cf4c344b57aae24e04ada48c3a70220ba1b8c32930d50b86a4294dd03a90b26ac18348851b0e7c2024119851a207c17080d10e8a0dc4c3497a916ae11240f2898502320b2421181432b720f649bc80a5025a0b7602081c085930a3422481192bb60b84068837130d25ea44c2867d2cd20b248ed981f247a203ca56927504aa3e82164c2e1051a59a40688449130a1d141b8986903ca576c0b080d30fc64eb4a8397a905ba516416488c311ae607c1c342ddaa0e08aca2c4119851a112417595db103e0b84068874506e261a4bd48b5703ca01cc6d994570232044ca08842305ba10140ea940b052e1f741b55411ae6a0f74c458f8d21da0674a0855a18cae171a1b8c3712b41538e05f814103a92d5ebec8b5715d661ec5ab885915d536ce22495db05d606221cfc39f1b651b16a7190b686e30a34170841f2f320f5c19ed669083e5e6422481e5073201cc4c280d1103e36cc20280a9297a075417593ea85c30a341b8833d02be53d4a9795c72f5259a43fb935f01a2261417086f108925c743fe821d0d8a5544407870b2c4a5dac0e046c5843a52b402081c90d8a6082ae5d4231e5203fc7c955c7867a568693d828caa5f28dc0f88ae6a9eb28ec0f88aea867b0dc4146843d083a1174a84845f05de0cf21c7c7d302563d4219ec3b307a20f6c1eb9801067a0e3c1948431045659a406889850fc61d14069952ea95b06cc0f25469811261d2a2bd81d2eb950b602280908f8f4dbc3e38636a16b428c847824921694c962ae855509fd49ee9d68322a46f49dc366961aa07b30c40f88d049d2b1124b5c81e69b6704643e44371851a36cc81e966901a248dc1ec828d1b6640f49af8e95275a0dc291bc449103e26149af81e5015205b493d4e95993607c46064371a64a1c9420b828d01a2261417080d30e8a5a841909237189e308462096b310b209cc74a923d23b60dc4153523783e202c4695923719a54c966b881f118f149ee21394688f931f2419b523784e610c4ae35115865210440e18273264940f6146903d08c24eb418f503d87b636ce0af828d087a59a4068898500e60794a568db3061619f481e9805307a106c230839905d6203c0c48017043e0244aa8503d9b6652b4146843d03ca05844c280d3071e0c7c81e845f0836600281ec30b082e03443a296690fc609ccaed833d065210c415382cb0386230c5bb88d730ad36ce63c81eb17ed0a361468db3207a35cca0981f103ee0c4c63d8bf9222a624420693411b3a56d44d688f1285a4d7c1dd8d4aa22b0a3481e8d7303ee2fe40f88c7b1b660c4c9d78db3197a1c94a09832124f21cfc80595a0a07b44546d6828d1b66445491b950919de0c0c20f8bf930d25e6404283b3087636cc9a08d9d0e4633bc20f83d107ae352cc1a8d1f0456104c194903d03b6075432b811f2e7236a446495caa07b0a9481e97511f0948de9d79115063e61a288ac28d18f607ac5fc843b2a920a3463d81eb304a2fe2676c4330fd65fb4a2b95409977104432394f496474fa4b528079036d2c7e0959114905718aca48428da75e0a34a09882b163e0ecc59181f1085e1034189845311da) (ReplayFast.packedGroup 6 0x63ac90a49418e121c2c1098d0f300e341c4058383077633e440388011a36442c69043838e121c2c1098d0f300e341c36086bd101e202c82992892366344a109c80b101e1c2c36187090d7a1b04c0386ab0fc6104c6cc8d5507824a8c1098d810fa64a248c092b70b52213c6c78d8710021ffc69c842b06520d3446488d312820e0c2ec8247252a45e4c91421387824a8c20987e30b42172c08f93232512460495b821310b6213c2408d8f1b0e23ec40093c91a7218541948163069a574c4a053238b420f049519939325620948c28213295623ec9e493230c1a07ec30853238b964c8c3008bdb028a07d462e592b87824ac442d9323a9e2362a6ccc80b101e1c2c36187090d7a1b04c038d990b9664acc9b9939264664bc1db83431a5a46c4403993ab25f64bc9515323901e1b0c35e86c110161c2cc9c8825327a4c8c951593d90161c24c0383b7068634b440391c0b27363741a19193104a463ac9bd931076e34b440388011ada35d4c9c932b109a64dac9dcd6d327317fcc9bd4f11ae164c6c8392a320a64a246af84bf09b21954bdb92951f5e59742a4592b9016203c38486bd0d820f04951992b20a64a2495b91b3097e136442792951f5e367c3ff9178b257202c40786bd0e161b041e092a30b964a1c94584bf09b24a5cc958fb2a50f202c40786bd0e161b049518825250e64be25f84d925263eb4c95c0712a194c8e25f84d9325d470636086bd0d8646d48c998cd238213648bc990ea367202c40786bd254612fc26c9930a21717ec427932a9b333664405880f0e161b0c38486bd300e64ac6b387d3326a0edc69688071ada17ec8d99323048a0d04c70921531d6442ac9ad2a30c0a64ce3108d70b257202c40787090d7a1b04c03870b0d8664ac6cc83c1254612fc26c9931325e4ac49498fad109e45e43ff9902b263202c4078709300e4adc94a8faf10b645e43ff8621282564be4128fb3230a4a5c1a380712a1a43f2c95d92b1ace0f04c96d8dd25113666405880f0d861c2435e86c1300e36646b38d930782414c951992d31bb4a2c4129286a5476374951592d9016203c35e86c120a61c2426884bf09b24a9495892931f5a213c8bc87ff32514a9641285211f664a7c94b965d20a9414e95692a52512134425f84d90a424a7494a8faf2cba414a6ccc7d31b3264ac23b8d5f0782213c95299290bf6644ac95c7d325a24a242fd83c1076e35b44038d2cb253367c23b8daab24f350c23b8d3eb24b0fc41f982b512f60e9ac88d91109b254948ba824723b9648e7d185a71f5d648632785c4b23f482425f91fcb23b09147bf591b9f1e12fc7c84fa59f4612fc7d24f7d9efa12fc7bd59198a420a1c64359178986462ac6fd8df048a48526ccd32b238a4adc97285fb048a11dc25f8d99244e548498459158bf221346c358efb1de20947e0919104ba4a22c89c7ff1b3163bec778fc49b0f363c3ff8d86b2231364266928104ba461ac86d90d321e0914bb4d7691f65643e7ba88251ee56436c8688252eca3f144bd84bf1fa964367e08f87097e25ec7e8590b900234e2c84c08501122f6ac83c6310c5a1712c82ccb50e56364ac4ad79908c2107418f5807901e6254c0359039a421f4c6d559018ae615bc6bc58ffb1a24ceab0dd61b2a1963a6c7491bcb00f203c3849806b1fb62cc8c458fbb1f63dc47d682451f0963eec7d825d04a24562c7dd17f048e479ac7ccbed17ee18145ed58f5807e0914c7a9227113a169cc7bd3d5090563d610b82450686489ac79d8cd2412091494b58f1ae02159a9ccc03f0b4e0d0c9cc4ff9904a1ddc7d78f731ff2091416a8f86b1df464c12e928aa6370024965931b31de00fc2d39399a732120ac77c00926360d0c94f58eda75e639ac75c043111163a69568245243d47e6943824523f1639ea9e831f31cb1074c445223a562470412292229ebf3fdc7f98fbd1ee23eb442b803f048a3e141be8f5f0336028425f8fcd31c754844bd40a18b4e0282c70d8dd31be09747f358dfa36620948da58dda54e20949525215a42e209490a58dbaee619d2c6cd1b504ba4a9ac6bd1b104ba4a8ac6ad8d5035a136494558d59f8a3ecc25f819b1faa0ad47b158d390ae0462c68d3270b4e4b7ac67d35f10114b4696892d5104a4b3a7f3cfe31fd620947f358cda33e12fc8c956e588765b92c65c64f26a163261ed97bcb18f0054009808f281562ae2c08672aa770cb41e5953aaf9311144c281e502da0372bc4d41104220022abfd5770fa655fa99cd8ab09b6133c91f423b84764fa434593388553087c11080130d16535a14cc2990c5e0aa2b8dc3d52f91577e32b95deadf3107cbcc413982725be2b68c63f2da11da63b4971a91c710c44715539afe654e21abc35b2f120d5ac62d8c51a9e181c5e258c58c1618145e4547b88663312a02c8070bdd42c63ef90b1121251eca0285cab1871a4434f8740b1833ee42698fe0b17f105c416550b82f6542a584d8bd161217e4580572587b25c92c5ec5ff0c0a2ccac5dcf93048e473ac5cc6cb093562de79a80ef01d203dc79458b58c6a158a78ec10902063c7203dc07b093162ce00e8013018d5aa637d86a88a7b14f4b5458b186fa17bac57c261048e4832c56cfa309823e92c55d24509864942b67d28509864a42b55d6ab014552c605194b12c615a36b46849484f31aa413c96ce8553))))) (q (q (q (ReplayFast.packedGroup 6 0x1af4360980703ea086c42c86930d221aac4008441064e0e0c18783c1246a4a8c95b92b11d5646146cc87230e4a0d1c6c18d7b195243f4c8386550a921714024829505460c8c08b80dd2b050e0e3f1880b101e1aac38586c30d7a1b040f686eb0e12601c0fa821b100e0c9c2068859085e0e0c5818b07078255ccc9692b72562461447687d10e461c6c9a58f0d107623d43a3895887071bac405880f0e161b0c38486bd0d82601c0f681f5043610bc3f186ab064e103442c86612afa26ec4789572864f216410983c726be2ea210dc68f0d5633f410d83271002355c34686930d220e0c1e28bc502ea59cc665877106465f64c22438388824a8c95b92b1230a36643918725068e353c6a68c9321fa641c32a85c50a92045c05e804930910c9e5678cfd159a348c1db92a3325a4adc95891851b321f44391871b1a9e3534786865511ea17144ac85950462202474a91ee8437212c6ab88011a460edc188927b246907d634986910d1e1aac0fa821b064e0c444258d571a460da41c19235077e2f1409b81470ea90e0e425927b1aad0c9e69183692dba0ce410983bf178a5c946a798ff0e461c946a68c932a36108415980bd2db60c8c19381792ce50c9e9d688088437201c400832d1aa2355c10d83651096324cc928725264e4c0c91185d906fa451a0fac3390d561f8c42c81f504260eec1e38bb9100e20041968bd717ba086c1b2842f0cc22e0c211883d0e4a2dbc4d989a32c51084ec9692b1230a1c8c392803f2c1d07d61b4989d0d261a4434781370816051cb9281f506de57ec3aa880883eb2164109832707061c940fa8c0518720cb410d45d58baa201c4008d888bab34d43ff8d3a870763fc0fa8c56864f34dc6bf832d31fe086c3928ca48427216410988071a6663fc39186211a61084e34986910eaa1a3cc6741edb00e1c2438581ed042635541e383bb17b64d7c69c421383da084c405880f0e161b0c38486bd0d82601c2ea92d107060c9c1e383bb194e32d42ff8d2117da53c45fb4d2190161af4360880f0e161b0c38498070baa4b44109838303da0c9c1e383bb194e32d42ff97251a86369c3108801065a36ac10d884f320a4b7a65acda32e4a2fca653c5fb17e64d7c6a34327864e17ec6b643839016203c36187090d82601c38586bd042607b42ea92d112125b741b486930d22201c1c183270c0a18246b88bcf035e19d433c862b0c5a17c403885532cba02b4bd34383b13a0eecafd8382921363bc8c7825d1f7917560f6880f0d86202c10983690e161af436089090baa12fc26c85a7194e3f447f98f73321a091440395251f0d329ea86806f00e2481c122919c8bab084c405880f0d860da4c0386eb0e121af436081ed1212329c2ea8d2d077e2f3c0a3989d0d261a44b8e45d588ee357c400832d1aea17544269932994f16846538801065a175442d884f28261884c9445d586ca0fdcc4e91b504ae1752653c3bb0b42649c653932b31a246d4c7082452ea64852653c85b0c42541a4a0d2f7056a54948a08373242d242648484bf09b2202c407870b0d861c2435e86c1300e084c0f68327077625046a1972507052506405880f0e161b0c38486bd0d82601c10981ed064e0f1c1b4880710020cb41b299251282213c6d5972517f5250636086c331e663ac7ea49099016203c38586c30e121af43609807042607b4193840d06d2047c3f1890908165c94637864d0776350c4038801065a368c6d5821b109e198465a91c1264e55f414389b3111a0732484c80b101e1c2c36187090d7a1b04c03821303da0c9cc4e83bb07062004196821b06ca0fdc1e38bfb171a213c18285d5a6c649b21c1c3c717810c9ec4e8d672e4a24245e7808b077e34b44038d6d0c063f9c04b806d00de5e120f6c2131016203c38586c30e121af43609807254664b40f68941097e13641938d672e4a2424c988383104a3eb48d29292864f64b423b99351abd07b6405880f0d7a1b0438586c30e12601cc9692a304261f8c6aa81ed1b023664c8a884f1b16361c6c7990b254617f45ed840b18ba10ac2c98645081a0da408f85a7255a0c9c3108d78864f070c39585170a42329c0e6821b11160c9c46988f70baa0e124a0c80b101e1af436092a3128234846ccd74f256d3486405880f0d7a1b0c38486c1254625042fd81ed04260da442792872512414c8d9991332512506109880b101e1b0c1b4870b0e121b0435e92a303da25040a38d21250e4a2482991b31b25348694584bf09b24a5c4d28fb2928325045f686031b461ffc6d5884f251663540218382928317ec3048bf3100e1ffcc888bfb3246213c0218383251507b636082131212202c40786c306d20544b9286bd0e161c249518941251207b425f84d9252a46947d749418d82084c484880b101e1b0c1b481512e4a1af43858709254663744a0928703d925061c181ed97b607b462e4383897e136494b91a51f65084e40587090d82601c1098d071282366469083829b33172c1e38bb3028a30cc0fa94f11a39348640586c11282641c2e587090e16084c687880f0d7a4a8cc6e928709a212fc26c92b1253e4a5c9528fb32cba344c67cc6550a9125063848213300e341c405880f0e161b0c35e86c11a2e250467c92a30b4e637267ccd171a1e0eec67c88071002346cc8185fb109e4b448da98d931a216b41228fe7221e) (ReplayFast.packedGroup 6 0x167c2f490788d0b3bf41258257242e26648da45e9ae02433c07480eb24da265c988459f897600dc24994f300fe1bac387880f101613144a488892126026cb8080210bd2426cb0a87a30a5e0b9c2cf814b044a11840e49739215a039c824459f8caa529c9a886330b2e1f1c28683ff07f60e9c2cf88088bd341cc07390c88bab0914444920e8957151c318955e814300dc40786eb254e3aac05084ab097617542f48fb32cb64a5c262929f2136465491e90552e0203a485b45e989be133494f9297234617a22ead2a7009a011c7d984cd0bd24a5a255c80f1d5602842558fb32cb64a5c01b92a710164adc27d85d5008e22248f786e70d0a44b406b90988d0b028440784ab12923eca255c0a1101e1bac255905501fa03ec94f8997247912ae40780a1232a12aa2f4c07f20aa1b1407e8553253d17562d085ab29e6014487e44ab820e4a7a10dc29f131d028640780a11f66086c082923c881706642ec86108437203c0508fb304364a7c07880fd216e415411f91ef048e4614193c29f2d75086e01b86eb0f5e1c3c407928b254e202c95b80a11f6659ec47d93c911ea509c10d8d9909e24a5c19382310c2247bc0cc837d22590c9e7d9967b11ea509c2ec912d06fa21248f740a18436202c40792a71b324a2c95b80370dd6028491e832721364a7a193c6b7064e17448bc92970bb244b41be91ef0816240c9d3847b2956255c28c803f21fa4ac4adb9184881745e44249296864f0c9c334860c864f1adc49c93a708f652ac28c851b007e4ac482a963b230908c6373943e8143203c118929f0142040c82a40a1901e08c494f821b10164a2c9538041064e4ac495b963b230a00fc12191ef06fa44b4334819701410c9e4078231253e086c40592b725161adc9538d990f22146423d88f911f625b44c4840b0e5a1a143ea8339064e0b348c243279016203c9538d99256e4a2c35b821b04624a7c28c847b11f225b43c8840b0e5a1a0447a94270dd6090c8f7837d2ea644b44038e01064d102e13f8283281a4612118c21b101e202c95b928b0d6e00dc37584fd0e1e1ea43d192b1256a0a8c11890548547148401c960b11c108c6020965d2e024a5c85b888512fa1dea10dc80f25164a9c01b86eb0976136426884bf1f664a7c94b8553216e425c91e965d01d241520ffd2cb097e4bba0f6c82524a9035e0c5809a806f07d40f686c10d7a1b0c385880f10161bac06b8037121207fc26c84bf1ebe6434c87880704ae0914bbe821b2eca3f5403e94d6843720947fc97411f0d07fec7098d71fcd00de06b81f503da601c36086bd0e121b0c40586eb006e07fc11897531002086a118d8df23620914909421ba5a221644258857282618846b0847729e235a20ffc80b0d7a1b0401b92d108ca035c0f686c30d561bac8da932b264e07fc12b8245007e0d0c391871b0e4a49b490a821710ee5d4c44b889d2652201c9ea917909064bdc3e786df12b100de06b81ed0d821af4361870b0d56203c40586eb04360a8c392823125ca464cc9c8257048a492c8fe823f301621dc1be9753218241849719135100e017c01b9179042e4b0c44b85d90dbe509c255423183da0a8c39287230436035c0fa86c10d861c2c355880f10161bac26884bf2636102c403975331e663d48ae82b52cba154c2a882312052428488d8065238600e41b982c30dc2120c4508232881712fc355917923824e6498442a3843607d436086bd0d86203c37592df244612fc03794d72606201c8bc421b81ae07b4c0386c10d7a1b0c407880b0dd6212c42c821b0546463c8fc837d00de535c8998807100235bc8bc85d9257d0a8e41287770f1e464492492e1048a21dc8fd421b83da2164425885701ae07d4361880b097e086c39188250eee1e3c151919d24aa4c141228877240d0a8ec03870922f21ffca0986211ac1086e0fa84bf0d7a1b0c407880b04364bfc15198e8843707d425f81ed10b2212c42b80d7300e1b0435e87090d861c2c407880b0b4e086c8cd8257048a0d0c92992051112026c19280432de6172c680421bb00e1b04384880b22f21ffc2f49413324235a206bc1f503da1b0435e86c30e16203c40592a3325a136420580d710b2175206bc1f51016203c35e92a30d8264b425f84d103da1b0c38586ab04364a7c94b91852562154c15a91792cba00fc39190b7225a154440390550906017c04f92b52a4a23d48f7949d0586035a2eac80b101e1c2c36186bd0d8207b495181f5325a136420584bf09a2601c42b884b0baa4ab49498ea32536169c8bc87ff0bd215346b494071ae517564128777253a4acc2a8929488175da47af4383807e085a151d52122f108c68c991c50b4e46d210dcd99254d084e8c091750b4e45ea0fac1ed300e1b0435e87090d861c2c355880f10161bac0fa821b10b20a8c1188213077633ca118c6eb1016203c38586c30e121af4360980703da07d410d840d10b21aac3f183c1046264b495b92b1230a10bc23287d10e461c6c0ff95731e1a23b447a934b12b21d1c41d4231854607b4375880b101e1c2c36187090d7a1b04c0381f504362164355830f078248d4c9692b72562461423287d10e461c6c0ff8f0d11ea509c4ac840b23de08c41c185d10ba9102eb5c95252ba242dc94b82d5110a4ad21c1c2470dce3ecc193d179252d0a8e0f686eb1016203c38586c30e12)) (q (ReplayFast.packedGroup 6 0x3b326c3c93b0d0e238267ac97d047124ee49d806b00da0ff40f4493b808a12ec04a4687897624ecb4e8686996b100c1fb821f044a1b241584bf79b122fda4bec6350c5e590410d8546927724ec6c48d871d72081c3678d7b1ce612ec9108239006a32d44be8f02996b0d744b7497d8c661f34a53835b12df0944750493b9b0e12ec27084e312761bfc13482551d6e11bc24e88230c6a18bc1038053131e1b3c01a88490472488413f8d7b28620ce437985150b4225f47348e7b1cee49dca7e8e7912de1efca874ca78e221dd439649899d7625c64a48e809277361c24e84bb1d6e00d491087df194d1a1e6c38d890976374c6e4803524421a1c35787df1bb11a1e6c48dd319ea24ec3438d871b92081c3678d7b1b8612ec91085a1006a0ce46c48dd312e225bc4c482530faa371c1ae8dd89277081c6c38dc90d9e35ec6e1820110921bcc6eb846f0c5e208c31a94311bb61b4c25d80531b12374c65a8dcd2c8e25c46ea896d0e2224ec3df8dd924ee38061298dc692e321243798dd7047214544c7827f0d9e36246e9840307ee591c02d82b11baa25c4a7e4da79b86093c6e24d879b0e135c26d84bb2d3a37426ccd8031bb9361e6c484bb1b0e5a746e94d89840e1b0c5814d8789b23bba362cf031d723c1471387bf0d893606019867a9af7208c410846f2d51128e2eb84a29a8f00e4b25471d8e3a0014a6d4d43809e4aba690c4c127f933d66e68cb589ba3742654c6b109b65332653c6ad0d5e3c2c77396471da92fde3678e8b17ee37cc8d181091dc12fde07d8e8a97b720947834b0390462084237983a959b012c14f946a92931eb44a4499984a639d24cbc521285125f67378e6b1cda591c73a494990462522450c6f3109222824b8c8230ee61dd46ea894985425fba4a0c5511bad242677784cf1ba123864708dd11d9a130c75b48e191c237242668eae91c312fc26c8dca91431544759489d900617ba44bce6f00d23b22444c1af28a121264118821040e11b436786a890771acc2d3851908f5201e36c86db1cd91f4635886af1d7d1f3ebdd8519234d1f1e037917c8f7b1b2cc65477b82ae56fc0ae476990aa55f23aac3d7288d1d1e20f81d48e37169c35b87d48e17175c37187f28d8b0d149ed468586b652122f4c97b0bab15349f244b9883a0c6c22f41f583ea1bac38744ab887a16ea1c8c50b27b9085e01d86b9042d0e361ae9814868742642ec86830c221f544c3893884f717543aa8fd481df12ec01b880b0dd61c3c1c6801b002600640778051008e0e44c71940329ae0d0c3fd87a90f4609ec28684b931461dba1c8c0a1071a03bc023880f00a607fa1a1c34307224bdc26493108723133426f92ee86873fac7ef84c51fa907febb282510e3503be1c68019003600dc37584bb0e1e0284407880b01de0e440218045095645e4c7187f9100e5a1413c86a903fe1eac04d87692cf20c720ffc3690b9607fc2f4877b09761344995910f236a25041a185ad19e917a69318257001112ae0ff92ef2586134497b40ef871a00dc37584bb0e1e02843d780ef008a12acc7186c504ae1a12255c38d01de010401b86eb09761c3c3d787a9008a072400c801b014212ac2f486c48d0b49b492c84bf249512ae01b86eb0e1e1e8c3d787a90142203c8bc85530ff20b9c2a686a909720fec1fa845b2e72476c122917281df00dc37584bb0e1e1ebc05085d501dd0e3601b86eb09761c3c255838d07221ebc40580a10d0a03be38587550aa61d1cc71877b09b203bc936477ba3fa092c9254755a586136497b4747a19e1364860470b806e1bac38787af01423f547d0824b31c63e2a1c8c3911f8a3fac2688fde87230e4426f84d925950e4696a84d526210e36375880b006e02842558685071a3fac77e92f70722094490b438d897600dc375880b014212ac342838d09be1c2c01b84930dd61c3c050857f04c6498a385c6eb0142265c9778eed07220944907438d806e53cc24986550dd602846ee8fd507223e2c3858997071a526410d871b848a3dd2385c03709263e84385853329de6152385cfa1006e1bac387870b0aba1e8c79e80f71fbd1c2e7d087b72346154c79880e91e791a1625d870f0ee6175423694f30926168428a8685098a13347fe8fdf232a585c4cb87a31e623fdc7d08ffb050a1acc388872d12de262412b8f75040e0b34111833908421f5415887bd2d591a167f584c90afe4c422eac5d51fd6130c96a45d5897e13347e244ab806e1bac05084ab0baa07fc84d8685097e3b1492582570496464c4cc91fc8d0b1a1493641ff83fe4b5425e931083ff127426281fe8d8b63348da45e9848a095cc8f91d08bab12ac01b86eb0baa269425d92c325ee13440ff909b2312496403580f3218d175625580370dd612ec387880b134a4b0c97b930920d21adc26885a7007207fc84d87a90f464964981930711c21484c7b89708b3f5c2c57344ab8976167c2ea8037092653cc375870f01422694444809b241212aca0682450bd112ae05086550dd61cdc122824b0bd2496416689970955175625d859f0baa0282346c24523b517a6730965b233d17564d2888924120914125919f043649622cfc4bb0142167c8ca85e9098a3bb42ea8009266a086c907824b24c517568ca85d48bd302842f491b51112091490b45e99dfa4cd410d9217049649b22cfc4bb0dd6) (q (ReplayFast.packedGroup 6 0x18d41fb862f0802094c1278e991cfe25247518091035e0d9c70e81d9043e0a7c2a48de90a42071c63048879c62094c71a485f808a0f9c34388871bfe38c40348d8b1c2e217c4794dff808a424266fc5a70b5638dc70f8cdf0366350a49ec0831025221e8488e368e17175c73d43ab87ce1f4436c868700de383c1d585c1120a24f444385a70b563b0470f87bf0e160dbc1bb97531d321a2c3904887808a1a1c443909887570f9c3e88e0f00de011434383ab2122391c71b85a7110e22162eb800110cd0eae3e88e0f010620620e5c7d1008a1a1c1fb840101461dd4442871112c625ac1d581af06ce089410f868b04fe0a7c0e5872d1bbe148470443ab87fa10041d58dff05a65a92707c6d907ce1a1c16886f906fa383c2e08e3504ca38cc43b81cb1c8622146ff4e0f87ce0b4436c8687120e25a43808d8f1df625c42d38e0e92e33a6475d826512e13bee36c87750f16383c2d38ebd10ee3a026c7c37d05a238d41328d8f1c661dd443b8e429c1f065c84c4d8f9c66252472045d3833642621f3c6870ba6363c1f38e9f1df609a412982651ba239c474486f9129221dc0e58ef11de65aac7074faf904a3bfa7d6c7a705a93d7e37c8e3d84a239ca6fdc7d10db252ca6c7c5d301063bbc77d86d9101a3bdc75b8eef0d621a1c77e8d8f1c4a4ff49d389630e021e1c3c98ef112923a226c7c7210d9220947784d8b808a351e1ad81b5195360740ad471d8d0e1c02383c6b10f7e1c044b193a71952120423d871d1ba9174e38387730dc6020c3438eef1d6e1ac42e98e3d111352cc4a345d39d6e1c1c3b980831dde351c4448dd100661ac434382670ba63a24a1489490f4e4e9c7788ef31b0f258c05145d38c6a18bc319825504ce39c4744871712921a2c77889830ba5351e3f180831035337e7358b1984a63a6255cc2651d3d22260228eb70d621b8c343862f0c66118c2e28ef70e02258c4b093a7284e34844a38e251c7a0d6c444470781061c1c777496f92de39ca4bfc29f0a911c1e77e87071de61b8c34385551b0e240c48393a712d22c644bf87930e021ab466f497f8aaa361c48193a71632241c4b486e30d0e25fc380878715723a3258cc687104658ec36489490e722c6428a87931bce351c7404d878d0e229c0318e0e99bf384c75d80630d62527a58cc6871046207cb1d86c90e724f142bd8d8f109a362a16ac823103e0b54bcb4ab992923bc24c4cdd5129237124bfc6b10d5a262249dd0911bb91c1e24e80830e0e0f9a484cf191d8a34847174721809e3fd2383c7e30d0e207c77e88350efa363c282881308c6206a253cea304d237521f3c0831ddd0b36a6b8e7c83eb095473c408383ea242404183e7093a18cc3f185ef0d86208c410862f040e1c3438386a9288a00a400d82cd2162129c7408e890bae2ccc2d485a71c360d8474844a7893a18cc3f185ef094e175c2ee8e3d049a098c73882af1d3d129e1888b4c87cf020c0fa89090d861a1c4118821040e1c1c354944500360b341f38e811d82203c1318e9887cf0ce403f83e71016203c253837d2eda098c1268e68894f129c1318e891d2238cc0d686b70b4e0d0a253cea71d3e38d435b85a703320d0a1f3ce9307ce535c1e682631d510f9e749824d1cf50c9eb3d88f5284e58c2041c3270f5e252417781f512121b0c37e8569093a1a1c41188210c5e100431982070e0e1aa4a2280290036088c166829f21620f9c25380830e421c8c042884b13ce1e641ec897f26965dbc58e98512e9a2ae4c418a7a8e433c246fa855501ca384a253c81f165a2d043918ebb1de216a42d38e2906c23c2a1f3c49d0c6a18bc3198b27010a27f41f385ef169a129c2eb8ef11d6e174e290966e894f3b0400885211bf50f9e1ec84011016551452080b31bea37f44128df881071b7c02e84a712064e9c041880b07ce1ddc75d8ef129963c2a1f3cec51dfa532c78c4083893a18cc2f78581005a006c014884b1e1e1c843918b1d2fb62c642fc808328523ada0fac9090d86127434386351e7a361c0fa87af0ace0fdc1fe881f01c60c8caa3990907ce1d240428bdc87cf02145cb41f58d863cf4343840307fa207c1f381f50ba60b9449d8cdf19ba0c4474ac84b1d2d24ee03f881f1276363c18880852eda39945ee83d32c4d24ee17d8e93106a24ea1f3c70307cd24ee73e824d1d2d0f9e3618687104620841fb83fd103e081c354893b162a0f9c04289e107b2116c568830d109e3a5a6c3c9090d863cf475e803300ba1a1c0828e8f12921ebcb198f090da61ad49d784a7063e240c14f93a7132e37da49dc6c31046100c41083f7040e1aa4b08801b0562088a484cd870d8624ec48487a9129215ec6e286c30d0e100c1fe881f1e7a174c6eb8dc305ca0aec66f8cdd1096377249dcd87127637526c3c6c3093a18d427e8f3d22ae159a49dcdc90d6a36646e4868706c236ec6e888111016371c6ed85d72729242641196508d0f24246c388490dd61bbc01a84bb244224ec34383fd080218cc74a908302960ea42f78f5f1f5a376c2668efa9f5b3eb46e88dc71b86175c0d5837517793eb62668e9f04a239c27afcdcb1cda094474d4f3d8dd24f02193cf0d0c6a18bc4a483270a913c3631a862f0a8658ec2a04e958c5e18ccb3849099d2a24ec3438dd31d9e13344844e958d0e24ec74a8dcb0996374274ac4cf09c6) (ReplayFast.packedGroup 6 0x127434386df121313fc6bc46df910e0d5c2e082d5000e3c3442f849d0c6a1e2473a82551baa19fc2b045c1800e221c24e86df020217021abc887000e3c3448483572c761e4c6f989970b82377a4d8c007093a18d42b085c1800e127433e897f009626c473282670b82370a4d8c04b000e127412a824f0b8237124bfcde7049e37921abc909110e001c786849d0c6a1eec228897f132e0d5c5668de504aa19fc6db435788060ff47018ddf04a60a7c703948506ae03324cbc49d0c6a58ba4bfc49d0c6a37cc4b4c04b053e51ac2b049098ee6221c0de8007093a1a1c31a896908a2242477f8e730d6a25c6a548038921306f4343890892d306f43b980071e1a1a1c3c98909127b040c74549098db21ac49c549079c2238141278e0291bf18d422848d18e1a2bea453c29f03ea087c9b380cc90bf208cc2d46c586725bb20dec0071e1a127441186c51d721b0c42f81bd1d75217e3628eb9000e3acc24e88230c6a207c42f87730ef21e4475e8e81113f1ba43b882d90ac1217e42f8887893a001c0a9485f90be1c643628eb90d86001c7598f0d1046100c41083f7040e1ba4354801b0446221c6f582b10a3a1e9459348878d8a3ae436182071042208c37486a900360894111867d1cd651140038f0d080618bc4c18e81049a3724a1693672ddd217e00387d1893a1b7e31a85608d8b001c7598f0d0d0e1b643628e0900c6241c4b486df1d021e4ca208eba8f27208c36482a10e811b7e343826504ce1e5474c8dc908c61f4438046c58dfa001c24e867f1b920954735867d02a519fe02285c180d658e2031c063114d128e0818e8088a319f42b0440b8dd2054a1f3d7ab10421f84405881106723b7c7748e9d0b520d0a1e4d43d02a50eae4118821040e1b0c35486eb0e0a1ce400841f5853e521a0e5c143019900e601c8996837b1ce43ce81528337146428d8e292c763782041c70d2d5d001e1f38083093a1a1c41080070a0a066c75c8dd300ba072c36683612f56389c3f0889f034616a41ae81bd10ce3a84782825106fa39ca0e5c08303363ae40038dd307ce1a1c78185a72cf623d447d942727920e8c2058f051c7e0df4739824d1d1625247d78f0683371b6400383e70d0e066c6e4825504ce39ac7408fad12923af475d80a312c2509c1d185c11d820df471b419b83361b6404183e7093a001c2828821039607d41d3c6cd06c20c9e1ae97ab0fc107d604183e7000e127428286d90336072c3588687104218bc31985c503ea1c6436489490e420c9c6ec89891b76169c12793fd1602370c9d3961912c619fc6eb4327903e099c74885a72cbe3a546c141f5800e07d41938dd904ce3a42193c327104a377441282671d2d0c9e6ea82671d1907d61f386d9000e07d478583271ba907d61f386330c5e17140418007093a141436c83a7075607d46ec43ab8d0e18d431785a7104a0eac3928723194625fc6bb43abacbe37721d3c3e71f5a366436c8687074e52c478843a78db2597c3b987870eea0b5478a41cbae1a371c4a48255094e39a40e58ea72cbe1dcc3ba82d51d49072e34386350c5e1b341b089832f5638742a481cb1bd1066e36c808307ce127400385050d0e18d431783b304d2094c132970d1b92370c4c4894903361b341b089832f5636ec2a48db7039716a42908d76833737241d98dd90b4e174c6de837d1031001e1f380830d0e01140cd86cd06c2118c11181cb074e1ac40038e1d04a6099470c8e1b129221dc14f8e291c5637840518039237d0e9e343808307ce066c1b0846303961b6474c897104a609947358e8110ee3af40518961284e170471b837d09463b02003c68701060f9c0cd836108c6072c36c86b111e623d49d3942712c617043808007074e363c7348eab049e1e1c66f8e7e874f128c75440078d0e020c1f3804503360d84231909f0672072c47988f5284e23ec9c881a5295e001c45341cbaf563ae471385a903950d0e0d285d711a2219a0e5cea107ee0ff43178f0708ba19d433584511ac9066e02283e701061a1c41083f70c5e207c20086330b8a072c75c8f030d6e0e9c750819b1c7e0d0c1b38e270d8a08944ab81a5272a0d1434588fb285e174440488df06de07f41e4434380da06bca16419b9d42169c35b849d07ee0ff431981610bb2174c0cd85f10dce1b7c1a18e731e020f0443b84591ac50e9e35b86871b16389c4ab88fb279237fc71f85d91361072e1f386330c5e171402286870db21f441d38ebf075617047229091074e0f9c34386d90c6618bc2e287d11d7e0eac2e08e45008a3a9c12982651cf23a441be894910ee3c2c49f81cb1e210eae3438903120e4e9c4b489571c5a362c753825304ca39e4748894910ee3c2c0518f10874f1f4436c83e70c6618bc2e2849d0d0e0eac49e885f02c217642e085f1120a241c9e489690e020e9c4438909049e1e4c73e4909903e3a0474b85a72a463692443c6870fa21b641f385c1120e25a438089052792240c9d385d90c6618bc2e289491b1624243c38ebb136238a21d3c3e70d0e1b642e0890712d218cc24e81610be220841fe881f08020e9c40486f1110e094c1278ea51cfe028c66fc9491d45221e7348e6b0b4e174a42fc3ab07ce18cc31785c5008a0fdc2008cdf10be221c0368e0f1cd209947328091035e0d9c0ec8e19043e0d1414f8c2d038e3792707c06d008a)))) (q (q (ReplayFast.packedGroup 6 0x1b166e282032ee11a0e07486ad0e3919fe28f86d501d21dd435680070d0e3abc7418dcb0b82524c34380391bda0a7c1c694851daa0d6c9fe8e208b8309a474d451f81d2001c34382d91d5e3b340518963274e23cc7108361094f3b544128eda87574e9c6c34357808a1d1431a98f0800301d400082d906ae099c6e4435780ea000407487750d5a1c6434382a306ae04146db838d1bb2119436a86871ba2169c3838ddb049e21a46e1435785de1bf4b8641cb856e0aec9ff8dc2801b001c75786870c5e18cc2318ed527fa38842e28d8a8003001c07486870d5a3abc1518ded009611943ba87110c5e207c3198265049e099c74d8e6d1b960b44231909100de3b5c76a8e390bee3b342e2894b0f7e176c2d3818b1b4a000459787e7001903a6003868703963abc76886c912923a0c1ab8ecf0756372c0228225067203a4769878104ca3a6c231835b1daa018c71040e9ac7637b41ab8ecf12923a0c0748e0b0cfa0f9e1278e6c875758ec6f6894901f63a0a1abc9491d0658ec6f686c90f520d5c07d8dca86af3a0c343840307fa011427e967d1e7a39b476982e5057633743c18eda839736240e58eff2c7625246f98e8b01f60c9e16c8dd2839715440e589491d763c2436a894905b2375401986871046208410384a704aa39d437d95250e2e48dc1b783971c823c2c0088ef10bb6534a0e5c40307fa072c1938e6504aa0b644c44327849e099c6e182d989e65a72101c40307fa072e9e193fe80eb001c1038f0d1d92362477080751dc61b243c98d7b1d0e093c737407580ea3acc0038ec91b123b84358868704063a740e58ee50146258c9d380391bde0a7c102c2651d0d072e1018e9d000e3b246c481cb1dc1080e0038ec91b123b8416c8ee700ea09fc75986b11b6a1a1c1938e6f2a4a01f415c836f072e38ec77487bf0dae080c77289931d0e1e2c380896129aa1fcc2ed8ede84071b5c3df86b108ca1c443ba80a30fde258c4b08839106e25ac9d394db29aa329c1018005040a1fcc28b851f104e23a42404327800e3b2416c8ee700ea3acc193821d06ae362477082551b9a01c42a54357864e08746c48ee10db61ac42378687080618d42008633040e388c9fe93a712c61c04051878b1dca09547438dcd0aba0a7c03880ad212252da193cd891dc21b6c10086b108ca11bc34388230c6a2084317820728621c843548ee91c461bcc3df93fd268a3b9216cc0071d9236247708821040e1b341b08d7b064e39bc1298e9c80eb001c7648d891dc23c340de8ee300ea0eac77341cb84ca09a41298e871b9a21dc73741bd9046610203ac8251dd9018e35893fd27b64e9c34194a4800f1a1c24e80071e1a06f403180751dc21b6435882d91dce0f9c77183570b8237bca4281cb06b6388c69093a712c619fc743878b0e0119fe24e863512d1072e0258223290a0fdc2008e9d2fae09a41328dcd1d0e072c0fa45c1800e3c340de806300ea3b8424e82d91dce0f9c1ab8ee30d621b64343863500724e9c4b185c129ba0d6c74e82531cde028c2288ee48b831ac401c93a712c61484773862f0c66388c2e685ad19561c9438043e78d0e58ec36487931d0e099c132824f1b9a3a74737804505a21c8465a8ee90d8a388a1abc27f037a001c03180751dc21ac43438ee306ae3b94388877507ce37bc290844fa74600e21f3c063000e3b8c03a8ee106ae3b943ba8711093a3c340de82d91dce1ac436c84670d0e0a7c74387b504ce09941278dcd1d3a39bc1688ee90f7e028c4b194db09fe2c3a1abc063000e3b8c0de80751dc21ac436c868706ae37bc14f8e8704ce0994127878b1b9a3a7473782d10dea3ba438b88891c750d5e031800700ea3b8424e863508a239bc12a8dcd0cfe039c70642d98d621a1c31a86cd06ae3a1c3c989831dc637bc290803911f225b41d5827f194e3b942288e6f04aa094c16c43ab8d9a088cb0480451d3a09a46e6435784ce099416ccdcd08c63a7203ac063037a001c34386c300ea0d841f38e2280eb001c03186871e1a1b0c16c87931d0e58ec6f780e91c1a208c39c8821040e0d5c377807529ae1aa400d8225079a3bb474383f707fa113a1abc063000e3b9c78686c305b20b547728eed0f263a1c38c81bd0d0e100c1fe862f103e18cc73782e50576092c74e90831c4617342d68ce919b229f441a83aa85b3001c24e815300c6001c77186c3093a1a1c411840310420fdc1fe82070dd21aa400d82db044a0b643d28e8705623bb41ab844f9d3a116c227870d15a10d5e0318007071a209477342d99046208437494450c6a207c3b885610cfa0b647378e87049a092c6e686df1d39018e0de80071e1a127434388230c6a208440f8207110e018c36186e9288a1aa400d82db044a0b541ab87710ac219f416c85c11d1a39d4126824b1baa3a8c36fc3d90121170628c8b270f1a1e4474b435788060fdc3d282b106ae146446843578f4a006c3178e8d0fa219f473a824d1baa252c9b3944e85ab208cb0f4063837a0b5428c851b00c63bfcb1d8df280c7170444381bd05aa146428d83570ee6001c78686870f263bfc6fa8983159a1b347098dfb00c50d5e0038f0d093a18d442f8eff1bea25a44d842d5910e06f40038f0d093a1a1c1ab885f0dbe3bfc16a8e8b0f22242216ac85f1dfe1ad434382d51ce61f4456689711be51b7e1ab80071e1a) (q (ReplayFast.packedGroup 6 0x3c343178795114e3a32075c07504c63c24000855d01d6384a131c46f000215a478688231042081c36487931af61aa43798284839711bc4118821040e3aec75e86c90de61aa203ac0010ad23c3403a8ebb2c761e4c2518dea80eb1a1c36a80010efe1ac43808963274e4094038804508de15a4786820700ea58ec36487931af625fa03ac3f70c5e37d419380f51c25003600280010ad23c3477f963b0f2624f46f9400588de00042b48f0d104620843178633040e001400680751d723c0428c86f30d521b347818eef0b8a169c77785690c5e19cc131407580ea3af41038821104611bc37986a90d9a3afc00087890d5a1a1c31786331d6e17140e58e6b0db61c044b393c9163200043438d8b1c3e19a42d581a10c29072e00088770cfa3a0407b8e0880eb0004038856903964ffc03a82a393260b4cc5a4075840e072c6bd86cd00ea3c4433e83fd03cd01d610381cb1af61b34319862f0b8a000428c87890e3215a478682a30f6a01d477942a3808a0af42d685a71c4a351c15142bda7fe1d946c942a395723a220e5c0010a321e2438c846f0ad23c343438823104218bc319820703960a1437986a90d9a0a8c73c8e710b8a169c3dd8d9285471b6c1278e911d12113c41d42859cee093c74741cb839600042b48f0d01ea040470a8acd1bed072e00085190f121ab423788231042081c37986a90d9a0204074ce79104a39f2040c6db04a6081c410882308de1bcc35486cd00021a1c040949328410206343803d29261a1c23d85a10102169c7168d8b0e2d020674f8d8b1c490036002846f00021a1c4118821040e374c6eb8dc90de61aa43668dd9001a36dc040944112c64e9c9fe8dbb01d2370c1278dc5053e52141ad8e0081d301f44c9867d1b8a03dc6dc40819ba61b6c36b8dc31bb601f44c980812e19003628c87890d5a409447c93a712da258c38086810db61cb46e1828500fa264c6e2400580021a1c0028dd31b921b540068dc501d236dc227902481d300043a285691e1a2b34c5a400d800200146e4851908ca374c36a86ad0ef21d1438c846f0ad23c34343840307fa100431982ef03960a8c3da8ce31b6e0af4172804b2e1a01dc15c80812a720e9c08e8ddb1bb20d6c38387d31a25001600087790e8a1c6423785691e1a1a1c1fb862f040e0114038800d0d5a001417787b501d2146415182bd064e0d446f886cd075637e215ec2ef0e8a100c1fe82e927fe338c15e890681d30bbc03887790e8a11bc20183f707fa18bc074832705d24ffc1278e6a864f0294a278091005e04d40ec40e985de1c6420183f7056237ac28e8285195d001600686d500021de438885691e1a1a1c1ab86cd01d20014051896112e60c9c7048acd020237aa193c74f056e0b0c9ff8e6a800b1a1c00085691e1a0d5c36680e9001a1b541938687000200141d586330c5e171428c86ad008a1de42b48f0d080225ac9d394fd204a23cc13f8df91c5a087c0fa8d8b2a8a03321d5c3ab1075001600085190daa1ab43438ef7000a11ec227d3a7064d001623286d50d5a1c4434380a312c64e9cb4580050cf503a63bc87450e3215a431786331d021ed4748851901d23a221abc00d008a00043bc87450e3211bc2b48f0d0d0e208c41082070d52088c1a8829f1d021ed428c84af1af10d46022822304fe1ab4000868706a237ac28e80a32f4a329a1a8c045044609fc36a86ad00021a1c28c8ca712d60c9e4b19440801b011400087790e221c643438eb90d6a14640068e8b064e088c4c1827f089e37ca193c6cd1e06000475c85190ef21d1438c85691e1a18bc3198eef0b8a169c3d88d9284c719a46c8400d9d721d1400085691e1a18bc31982ef0f6a3bbc00686cd1e0603a62e280758b4e364a006c687000215a47868d7905de1d141fe82071af65a4473993850576338a000c00700ea000400680e9064e3b3a074c6c31b12372c27e8f3d06ae3b4a006c00100ea03a4003800d1d9e129c13142d98da61ba437586ef1da63b5c73687110f7e08044ac4263800e3a6c361800704c609447418e6d047e260c70580e51bd9080e74d86ef04a239b2006c0011b1200341018ea104a239cc6c493ff05a603b4708420380ea03a46c48001074e2f6c781400d800201d46c48e8b049a080c7394001800e00040068eaf11423af2006c00100ea0d4416c80e9001a1e1c0038eda801b001c00682d91da63a6c13282530b81003600682d985b22502006c0e90d5a001c3438dcb001a4e9c4b187010dae201c1688ed686a301d4074800706a2147c253c3a7094d17067418fad1cd9147e00385c086a3000403a80e906a20e9c2a88f110a3e1e1c78a451f8cfe39dc36d851e8cff54941cb8f130dae147eb2f8ef286a3000403a855104d23a92000c0750dfa000428f86832e1a01d400086830cfe147c36a80e90eea1a141a893a70d8a09a438bce991d3e3a9c47983611c391b1603a80e9000219fc34187750daa147c3428351274e09a474c967b1d3d0d4636a87750e2225d412a826906a239a2342c0e90d5a1a1ca528dc901d21ab438c8687274e00e46db89830d9a3662341c67f0a3e1b5407487750e221ab4343868312c625849d389730d8a0e9c1a887171b92376401c93fd1b6e1a146dd435186a24ffa38bc3a7274e03a4356868704aa39ac73c803927fa379470c8685853e1a121d3c821074d) (ReplayFast.packedGroup 6 0x370a07bc3f708020d9c0a5809b0072371c9f980818df209547344063800200d41fb840106ce052cb22809b0b42212436986871b121ba437586ef00c6371c74d8ea31d3e3a947548e6908ce1c441d1820112063a9c35987bf29b5018e20083fd0dd61bbc1d480630c6617bc6e18ddb1b9637441ba85d71a69018e37786eb0406094402e8e711cf606b443340399d42374c7af93f2800f590474340058002212400286f70ad20202002c007000a00e437e8001001b4fcc01a4007800a003400086cf0c5e18cc2318006800b00342b480010d9e11b4411882128660f2400240119da63c4c2eb8ef2800b15a400086cf001a50cc0a9856900024b744be8039000a3a241278e70800b000436788490de215a496e897d00721bf400280f702060d843908818800b0004367800d286618cc42486f10bde15a496e897d0072001436980350672263c23686871042081c008846303365a1403140f7800200342b492dd12fa00e42d580f708c604240cdce7f04a63992084c24f04ca39a2081ce1b049e386207bce91049e39e2008c0111e163a4439b806280231abc07b879500c61c0439b89611da239d4008942700d2531a07bce831cca3a4c075c06900eb1efca63944d0fa9018e3ca8da3049e1c2c7364039801a00140008849006a1b3c4c7846d07fa18bc31980f7007213ec77f8ecf1dde58ecb208df300c6118c39082991e06172471392dd0b561cdc03a80eb0de23c142f785d7038e31aa075ce731d16100c1fe82e51e021e1415d8ce680eb15a441188210791018e0068001007213ec0028eff2c823a2c07b85690d9e11b441188211d42092c1e48e728073003407b8001006a014c91080630ad218d403a814b007101d61fb84010fbe0d9a031c001244208e400686cf0c66118c0314039a872025a006c0750ad200040068039000200146ea963b2c8236dc0818dc480eb01d400086cf040e03ac0848dcb1b1206f2084c03901d701d400280010d9e081cb208ed11d4636246bd89991dfd01d6002800100ea086cb208dd501fa37d2006c97d001a4b7203ac49d0ad2208c000846d10421b3c1e48001109201d401c849d0ad2102c6e940759b4e00e6002810901fa3a34b1d8de6800b15a400088490d9e18d41038005007203ac0cd8dd31b8a06f42af86f500e906f66e28dd31af601d20cdc001131e1c6420183f700720ac42b480f7000200d4029846d0c6a100431982070ac201ac052809127ce4554096811c81ef0004277969c81d700042b480e981d2212201cc5690002212401c80e99b12102a01cc039000200d42b4897d25ba33d442483f707fa10040068507311e4fcc4028803285a515c03581e881031bc40a94039800215a44be92dd006a1b3c23688230c6a18bc103800d28624fca002c07f0e3215a40008849007203a45fb80050a0e0202074c0010ad225f496e800d19ea00e442486cf040e03a46c480058dd20012074c07f0a0e35ec4b7403980fe1c642b486fd0072020600086cf0c6a18bc3198239244233d42a3970d071a018e39094a680731bf403f8569000221242578506801b000436780530c5e18ccb1540078e421722002c56902a500060008569000e00e49ff807d0546001c6c480050002018c1038007007235ec3559525001a3624002807f00021a1c3c480811b024e9c4b182672e1a0e5c74986d70e010206000800502123a0201cc001000a001c6c4803900c609541338e6480c7042474540398072001c6c48005000215a478680f101fa38445668df280730034002825504d239a41d380e8801b001c6c48005000215a47868635001a1e4c77f82551cea4ffc03e899305a6158a006c00d000e362400282071d163a3412a86c91af63992006c0071b1211bc00280010ad23c34410820704ce093477f8e7310be06f437d8730800f001400085691e1a001c0068ecf00723b443c982671d0500e60038eaf001a3b3c0008569000a1a1c31a8d81274e09544b18e6d08a2028c769400d800a001c757803300fe00042b48f0d0d0e208c41082070d8600e476886b50a3250a447c896d001a09fc0318ed30dd21aa42808afa80c71de4a7e400d800e3abc00080391da2146400280330d0e1ad4a1488f50d8611944118821040e536416d801b0d521bbc16c8e6d1daa09441ae8e9a800b00042b48f0d000e1a1c10380050d863624757800d00723b4428c81531046208437486a911a22c9a01cc0071b123abc36180010ad23c3434388231042207c103963b10be0b546f68ed30a363b6c46886a90dd61c14b098ed6801b001c0028d89001a3a0c00085691e1a1dcc3c8885f1da1003600280071b12372ca06827f1d5e1b0c00085691e1a1a1c4118635103e081c3c989831da237b435a8519007223e44b6800d0ee61de444f8ed2801b208c41094fd1da61ba43d28b270d5100160008007000a372c00681011bd900360068045000215a4786862f114d00360038ecf1d060f9c000856902a600042b488de800b00042b48f0d040e001400680631baa1b243c98d7b1b4d01d61278dc280c711bc00085691e1a0fdc3178207008a01c403a826301d637d41938e1300c603dc746406380ea072c13180eb1bea0a141038821104611bc78486f30d521b3478586b100e2011400085691e1a1a1c4c981f5053e39d410f80cd01020ce40a1806303350a1602280010ad2))) (q (ReplayFast.packedGroup 6 0x4b7c32f8433107a26cc4d1942b2c52169c50e865715b9114613d8aeb08da11cc0e58ae50bf2180456e89db2bbe0d0a227c27b15d619641a1440b84f62bac0fa8af110ae1a7c3488ad70e721c8c99343e78206020c56841f5820607d456843c984f607cc575427baaf609ec081869f0d321a44016801b00520eac588862115f615c49d78a770e720c0c39186750ca6193c51180c903d607c405989e115a241bc82183db0876426c3bd81c08757160433c43a9875203e4082904287533e6407f8f2c874f039c0768f2c873b3cec07c9006872f505c1c6c5550cf10d76329810886b72cb4ac38a6c84f7040c1ae827b06b62b421aec46f08da160427f435b820607c4a998a2286af1f8440e435186a22c9c3958a6686a31c8c3928a5484f719e42c0810300361614588937f0aaa505c58a86750ca6194413d944f14462bec391884b01664212051c0a3249d0d0e0f98a1c84f71a7c34885370e71040e08184bb0046006c04a4205883a5412081c4bb0d321a44237846d02060814133870f0f5e0d0c13d825906a109ee081846d08de081413384bb0d221a6438787af068609ec47080230036059c1ab84c3049a48021abc46d049a47d21a8c27b040a11bc2369917232d0d0e13d820508de11b4193d2430986493a15ec02d003611b4239834302b50a66501885113f909ee236846f040a099c25d86990d221c3c10284d9099a11b4237826702062384011801b0f5e48fc126825923e20e748c34267b09e133427184d92579099625f84cb1f75081614c8267040a0994b328b5c84cb11bc236827b0532040c15e8265097e132c7dd87a90f463ef47df8825106a3f044058fc2857b11bc236827b0532040c19387a90f463f9c7f2880b106a3fa2132c46f08da3ed426b8fcb0f521e8c7e68fcf104a20d47e8880b1fa50816237846d04f60a64081884d06a20af41028b510bfe0c9c3d487af1fce3e54408830705f629b41328a8a840b0af41a8846f08da09ec42682990206081419387a90f5e3f9c4088460840b0a6434c846f004611b43058a0307b6542c7d294d715963df41db822b155a081454542bd86a20a6408182670d321a44011801b087a072c1ab85ff0c160af44f883db06b6207440d87df10020894a6b8f6e86b70f6c3d7846086af0a6408183270f521e8c7f3880b27190d46237846d04f6213442d829902062bdc0e58ae50bfe0c9c3d48fe7101621721a1c5c50cae0552132c41d288d040e0818264864f11bc236987485b71a7c34c86910d460b54b6a884b16b90a6614c846d08de61ec7f084bb05b31a4434c870e85ab215c4268b6285331a4434c84bb08de0b5425f829885ab11b423784bb0d321a447da8fb909961c3c7dd42bdb17a2d1c2fd8b38850b2c743918b4c84cf099c14284bf099a11b42658fbb09761a4434c870f04ce161408142a389ae3f2a142c26702061614133846d08de12ec34c8691050a3ed414cc4d70e1e3f2a142c26708da11bc25d86990d22138c26c870f2579099e236846f11c2099413382850afa11bc00d80290cea194c06480f920c90a16236801b0052130c9b786510ca6032407c905a84cf11bc236826504f616142be846d1f721a7c348801b005219d4329873901923f8c795852101ce2c9c79c87770aaa3f92132c46f08da09947dc8fc9097a3f5a132c46f08da099426484d525750996237846d258a130c974424b88de11cca024103820611bc236824a84c7136cbc3424b84963ed42628fb68497134425f8fc682071364081421b862e4272102c41b0ea9080e32695632c5107d638685832d5d072e23784732c45066e23784710b06066a0dec41b08bd066e3b0855e8213207c9b7410388de11b426f84cd257103de386809481d30104b5f4003838e067c00140a3a4d617748924081a04a134ca49407583665d72031c41f2b19014e029810501e63ce2029d0a701da3e52006d339314d001e20b87250c7e20ba002c2fd2a6d00060008005001a01d474e80070b424b744be8e8700a609947704007801a001403a8e9d1dbe000442486d3006a0ce434383fd080218cc0038ee11b121bac3778ec91dd217bc1d488970ba6219c1a18e3b035a388cb2b8dcc800f003400280751d3a3b7c00088490d0e001c1b08e23034a018c77286f30dea1bc4764889710ce3ba2031c005001a01d474e8205000a003476f80751d3a001c1b08e23034a000401a83390d0e086cb208def1dc6028c4b1887f038e000a003c00d000a01d474e8edf0002212401a83390d0e3b9c35780631dca02040518265000e3b8a040c005001a0004424803506723b9c35780751d3a258c4c387d50f7e3ba437c82531cdd01d6002800d1dbe000401a833910921b3c4c786870c5e18cc1ae87211dce172471192dd0b5625f474380531dc21abc0318ee50f021fd41ec81a117d9018e37986f50de23b2444b80751dd1014e00680e9000100360008035001a1b3c029978c801b000400686cf0e4218bc31985c900a64f8a006c001001a00e602986cf27c500360008849006a0ce434385a1007213e427b84eb001a371c7508e9f1d4e3a6c357805d00ea0204754400d800200e427b84f91092003437c806304d2040a031c00110921be471e8dd2801b000401c84f7001900e6000803507ee10041b3814b1092026c031803901ee4fcc04d82690002212437c810384a6) (q (ReplayFast.packedGroup 6 0x59943a2877503f6279c501863d0cbe10bc15e883e8eeb003439687a72cca1d1431f81f913b6280c32f82bd107e10cc9c089d4857b273c209846d1366268cabb882d13da1f3415e85ca8eab2bdc362d869148d0036396858300191ade18382112041003639696650a061e9c3d1846f0046006c23680950eca003442682fb151510de396857f0e5a59943aa8437109a1e02281c84d162910de39696650eaa1dfc3ba847108da1adcc0087a1083e10dc031953d00461a649df846f003611b404886c50a06278455b979f14ed1d563ba872d08e211b43aa86b70cb21e0cc0085430f42498c98a825b2c7600223aac1f30ea91dde04a86c48eab1cb43ba846f08da1e0c3bb879d0eaa13fc51147838afe1cb23bbc72d08da1514c0681f9138207f4a9f8a1c8eeb11c423685690eea60043bb478183e6291a3bbc5690e5a15cc0f9808314451dd60f9872d0f421cdc38c96650eea61a43bb877f909a216c57b47778e5a1c6439b81f30eea1e84c34877f0c7e1ddc417477f8ad211b4238872d0e321cdc0f987750cb2150c05787a130d259944d089a9269622e43bf8a6d15ee0bccb878a8a8eff1cb43a2865f0ef720fc21784350eca29d23bbc40d082e29423bac72d2cca1d145238a090cbe213431f84170eca20bc50689a1086a555a359c47108da33e21aec35d0d651da600082ac8eab11bc23692cb25de130498a474f8002100c1fb831505591cb638b869f0d324ebc3b847218aee15bc593471d883e116238bc27b0d67066c084c02d0046042422486b283971c8c53d41098212599438b81fd03951c5e1ed8461307a6252385c43d2b811c1e2bb99008d8b11bc23686c52be2130436bc4cf1f6d1b16237846d2572098c97546b788e211b43d1879d30011ace6d981e48d5f24544a9468390b65cba251c1510d0511ee22482ea844f471493e8243244d066e0cd8aeb044e54f408c822703362bac23d8a3b003600a418d84a30d5b402c06595b8894704640cd8aeb08f628ec20f822728760d5459c86910d462a943f087d309451a0621d97de844f0464011869903362bac23d8a3b083e547c3578681277e2a1456286ad154a27dc348801b0636298c1138091010a08ac1088f648d5f066c575847b30d228ea0b3c00102cd1ab60cd8aeb08f628ec355c41f07491a1e220817505ad066e225819b29e9147e3ef969283371aac0cd8aa52a2a2ce4322851f08964d7c562842b0d0e5b2c18685c08a3f1f340cd8aa508961aaca7a95150a3e2ce2355c1f713ed066e22594f503ee27dc0cd867f828a19fa0cdc44b0d0e0f040cd4687afee0f96b32811883372ce43e986450336556c1f2830d094d1a1623784732edd17162e296cf1f5511ee0e2819b0d3e1a64348802d0046006c351847b0d0a2a1435586870d5a5b541ed83d102aa500c56282fd2fc91ab6355847b038a00b400d86ad07b60552356c6ab08f62a941e88ac506520f6c34386ab07661a14542847b154a10440cd86990046006c356834907a2500c562822b21ca096412d8f4321d21c3404b46ad8d561a14542847b154a1a4400d88cf10e60f441128ac50d5a10c413898368d5b1ab420e868708f62a94208819b055602bc32681cc8d5b1a1c355868508f60714348801b044e298c5428aa503361a64016802328060844178914b21b608ac0aa83cf15891aae23086878d0e0c6c08c468794c602c43428a8504e60bbc326847b154a10440cd81cd112222e410882888d0b1a0423d8aa5038a066c348802d003654242308a63044e0f6c0aa8211060e436a340c319023111ee29b847a8337008c0cd868100360242341c46d08e6195cc4b4681833627dc3418a3b0d02049c59c8657033627dc08f81f703b2107c57546818d0628ec0cd89f7010a2a94a8a86808d07066c23d4681833627dc59c8127154a067c0fb81a115d60f5c7d4467f88da11ccad0467b9022172a308c4492bf5174eada87231352245429345c5b15a133c26d928089472a9456286990d22008c00d831906362a149df8a63044e0844115915a842b45bc8ad824d1ee5066e081818b023e1a4400d846d08e600a40cd85cb2bbe4ec43ef8a3b26be2a9411281c7158a0edc2518aeb07b60324828904b20460854a1744a3889653d20cdc103161a047c34886a31672191425181bb02ea2b1428f87cd0fc214dc57596cb061a10ac2e097f7033604622e0c40d2ad914de21d95be8a3f128c0818b0d2f7a0462251c3db15d60f4c562842b07b22a941d98103161a11bc236830d094614140d984a729825fda253c41326ea55da251c70d02310b3625182cd1381128e0f9847b83d627da1d2c43b2b510b360fc8a3a84971c343dd403fa6de11b476280011cc200fc35b846f1db61a640118473020609ec2e28efd2956169c47a88fb1672509c9e483a513da1804599823104960b321d2c27b1672040c5808efd08de3b6c2368ec50002207c34c86a30316221430886691e3617442ec8eed101239241e983a5103a3aac27e81fe88c711c42398f190c6d11463d380d0889f285c52395011469102e32f876883eb4f2c33741cb83ea2bc413d8aeb08da11cc42b844f15ae102c39181cb15ca17e43008add13b6577c50e962913424d7c9a58ab32a02114457b41cb84f62bac0fa8af110ae113c2058ad70e461a7c348873908de11b423981cb0bde092c57b87e31566) (ReplayFast.packedGroup 6 0x1a4439c8723001600a44e4400b860610d4a9b400582a600fc13d819b001a11bc2368473000a10ecb3c800b05b2042416d80110aee07cc2d18083148e28d4181974d086a1d244db89b90c7e26bc43889270e461e643378a290dfa1bfc2fc8a23145e14149d881af03c900460a9827b033607cc520400584f6066c084827b0336054c01f93410e420f6c006800b05b20d54ae5841d08de10ecb3c954d05b60bbc16a80110c5e517c9af81e503ce0584069801b2b726064057807f021a21e443d934b12a61ab433785f916a229fc5a682850eea001200dc6990d4620240a9869f0d221ce413d819b05aa00fc17782db001a0b6420e802d00361f8411283371032101484d827131f60a141ad877503960c549ac4011807e4d040a9869f0d221ce413d819b05aa59e416d843b001a002c16c841d0d3211bc016801b0d464d9c0ec939b044a079414a816102ea06bc404833731f61014142801106b60c540e5c1cb15110d6e5b1872316590c5621a874915922aa411587eb06525582014c3150e9e210a011c65f2ae1002e01f800d0d32002c21c831504ea1d54b60400b805a008c00d802900150b6621c831527090b3621d84b882a700fc18d803f083a5222041ca4110a2020a01fc03f02a609ec1664103909a561a041c109148d00fe01f835b010500fe01f8153003600a4065841f005a006c1d2815b0e8d020e227808304f6066c084819b05aa040c16c444fb11a00fc20f8153005a006c3c1874702b60f5c21d845885ab042416a403f8cae00fc353802d00361a021f3d723048e098490e435b8afe020a1a8c99d0427084c12b825b04864792109c3e7048a5eba0a9d35f2cf21c5c13d819b0d3e1a6434886a310120f6c109867f020660341ad84a304461cec359863f06a2054c4d981f3089d0d6e08182d50a06088e386881a84270f6c38b86990d4659e4404843b010609ec0cd869104260b54a9e95bf0f5e2052109c27b033618fc04185690e2e59e41ed82db06b619bc0f982130bf25be4517421380361a4411186a308da2af45998a3508b61f8454f86c5076e084a1adc94d129e4d2c4d186ad06b618f4a8081f32aee28d422d8a9e8c7b07ccabb8a1708b62a3a1adc63d06b607cc8058a468d5b2d045999501157511c627e809488b7006c01486ac85b7197c32e8b5082a7268c0a942bdaa56001a11fc70d0f71054e4179629082e2822041c083001a11bc8ff408384f6066c04182bd010611bc011801b08da054cc6192ed2592025411f84c31fb508fe57d8a53003600a4065947082a7054c041802300361ddc3c541538e3200340a987b706a1054e1a8801b0d22088c00480230106025413d819b2cca054c0818502810708fc041827b0d3e1a4439e819b06a24c6408482da847f003434f86910e825b120a9c31927ee3f7c123920e810709ec0cd80830e4100fe006846f02a6207c13d803f05b6040c0cd823f05b315a42bd8a53162a2c4432f87252b624ebc53b423f903e09ec01f82db0d3e1a4439d83511e1d00fe2c1857f0206294c01f869f0d221d0457d872b0f0900fe0068471007e590c16c403f85b213f434f86910f0e1cec01f823f08b615ec1a8445b8002396c6ea82471ce900fe3c3881f04f60b6c1fb83fd0c5e00fc408845a85b3040c000881f04f6066c529850305b21ebc3d48e611e1e0a0c74b478b95f61cac529478787ee0ff43d7845e8f0b11b475d846f1da2207c13d819b1dfe130478785830a051e0e00d802901951da620187688f03131c2708fb48e5b0024c3e98ba88c719142c981272afd00fe01f8462886f0964121825b1f050f9e8e482492465003600681c584f6066a006c1fd001a07141f3872c84fb17e433741c58e5a1d940e2884d086e040c13e84a383e6288a13ec43b04fa0034237846d09461404a5684608b4707cc50644378e8a168c13e81c50cbe107c1aa863f087659e49af8781001a2c24251845e84fb10dc396801b005210ec13e84b901951e06337894d269620fc3bac435086629ba13ec77b0d3e1cb43ba843b005a006c0148747273618bc32b815b09725be413e82de8ef707e40f989c08e9f10ec348801b0e9e09d4156969f04491dd63b2872c8eab0f3c42146c5953e084452e45a38e5a10dc15e800d0105128e396846f08da1e9427f42bd8ade15cc57d41c5857a1cb4b328437165a006c01484a30f42168c3aa81c5016603243624755889659943aa46c58e5a10dc00684a30f3a5994596856f08de11b4831905920da130427f8b148b4759943bf44a38e5a599415e877f0e5a599421b800d0f025994596856f003600a4c34831b14da032c05a989e857b1cb4b328437165a15bc15e43c98e564c6215ec2bd0e5a59940fe8437001a006c01483c920e603240e2875487931cb4b3282bd03fa2bdc21b8b2d01661b1215ec72d2cca07f457b8437165a003400d8029063629b4065856f016a41ca006c72d2cca168c00681fd15ed00362d1800d0d0a5892006c65f0b460af431f800d0ad21dd433781fd15ca0f242fc8a1d09462b723bac72d0e8a25349a5877a8b470af420d872d0f4e52221a1d1732376093c8ae42bd801a1cb43d3879f086e0af40fe953d2cca2bdc32f8a9515ae15a434886a308da18fc1a1867f0fc22b74abb87d313564cec9728f17124e145c33785a311cd18f6556957716810af6006872d086e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6401082070e1e025c7b68209040e069e0d081a91e823d341248f42833f067c0d081a903563d1a0cfc1a71f52067c7a541a7834e067487d487f90fe22140ca819d21a9221643f8f4b031a3d7243fc1a10352065c79f4879883a00641058207004e0c6cb29977490bf1cacaf74849aa6611c442f884913ad217e0fb81eb143121260f889bc88e30064010867908e2160404a447190f255ec23883db07a654cc350869b0d2600643528207004e217c33a94f10ca221243f08739019206e440981c902ee0c8cc1e880890f355ec33c869b0d26160438744718cea19e4349801900421a9432788490fc20704238881c90cf2bb44258af290bf0824103832510be219caa8486d8d421a4c9a084250e725dd2433c3090626299242fcaed0d421a4c00c8027149a1cec18587252a6628640638427016237d48219379088a0c821d3c72514090e761d3839c90930064015864f0ca6057211fc58d047d20163f588049087213c42c8b5e907707ac5074839810e3d1241bc3b707822aba413c209040e3dba40ac019004e031c80080ca900f29244e181231409201619498568ffb03744c240fb9e6a62dc78e8f3701f640123fdc0b5016630423fac2651f691fce17497f301b91fc600e801301911fbe28f82392e491f46a7887e08f8711140f34791aa6635243c881fd1a591e7e224898508de142c9b84795888a1daa3c8cac70f0e1e446a44787883e194ca21878703b11e4e0f3807308b51e460fc8dad17811e362ce817f0be51e2e012801f0d4d1e1ec43873d26fd1e1625685f08f0726143bfc55501a11dee1ec81ba8ed7079c00281e48ecf1dac3b383148eef0ddc1b991d88eeb44a41ba911c8eb329641088a9a8eab023c046802e8e9f1b6435884c10e011cf6052804900091cc60f383f103b51bce38986f306291cbe3e193fb0fc11c8624480c10a851c6e2be88828e2f4a9c9968375242d1bbe2c9865d0bc1001600293528dc70014be446c5800a5b92359c005318d1ab600297f88d530014c3f46a7800a601213cc00504f104fe002813e8d4700148aa469f800a502a34cc0052d991a4600297508d0b0014b754681800a562a33fc0052fd505ce0028172825b0014096463d800a61ca2e6c0052f15168e00296c28a8f0014b42453b800a1ff2281c0052005128e002971c88e70014b95446f800a51ca06ec00501b911b6002853a88b70014b3b4459800a5572227c0050e6110e6002875887ff00143fd43f5800a58121d1c00527650db6002872e86bb00149da435b800a512218ac0050d5100be002802e85b7011c03884ef093250ccb2c849285b34d945e281eb188d0b56322957e8533011c24a425780020a6412b8e528533000412f82531c990a164cf809a84f70404004425784be0924734423180023a8c72d82451ce908961128c8b190d089639587251a25072e3779752838b0174266937a8337000412a82611c99054e0008e59048e39ca014c0011cc2054c0e58edb038a3c1c0cd8e2f044a3b1435d8efd097e255c47a9427005239f413d82308053054c0e58edb038a3c1c77e819b1c5e000473082251d8a1aec25f895711ea509c1428ddd0b5218cc31785c7055e095c1688e49005235f2142c3b30746028478d4225800a072c76d81c51e0e054c360880f1e361b8c0cd8e2f0002398441188210c663bf42f785d7050a089458289050d520db43778e7d048e01a46ee804706f239241bf87f0850b3bf40e28f070d82066c0e58edb02a618bc31984cd1bba011c8dc94f284f7203c78d85d71df9095e31982af0be1089611884a91cfa019c1578e48838b07140e58edb1dfa3c6c2eb84cb0c6617bc0008e6107ee18bc0cd824904c238bc73e8ddd301637f40ee81c718b1072e0a980011cc218cc0e582251e0e092473e897b057217ca112c19b1c5e072c78d8153000239841fb862f080218cc37688111e320dac1a382251d8a17342d68a9916061af47878efd0f7e1ae438d898d0e1221b468b8725070508960028e2f0002398478c834708020fdc1b58823104218bc31986c10d523bf42e485ab1531072e0a983b3038a028478341c582a6000473081c51bba0b441248e7c838b00041308e6082a700047308eab02a609746ee41539d560004730815304ae3a5a0a9c1531d56000473084030c6a0fdc317840103365c841228e2f06c639f41a0980b00de58f46fe89951e1e0acc2a499191d89054e0009721038a3aac0008e6102a6091473e4153b01658f40a941c59dda071476284d11df9071677681c5008e3bf426289a51db5071678384dd1df9066e0008e6103363aac12e82451bba63ac73e419b800239840cd8ddd04c2091c7838e7d055e0ff40f2419b836a026a0a9cf0f1dda000473084030c6a0fdc31785471bfa0acc28e82871941042608b937101070fc40ec408187fe0fd41b1403f8dd600b601b870e803760846b28d6b0bfa2f32002c27b033607f4002400d9246244a002c00500360712002c081000a00b4236847306ba2bdc13d819b2bbe197c0068add0d0a18ec57285f90cde25349a5803e801b0014006846f0ad215bc8ff8ad68103001450e81f3038900fea80935f156500b60e280052c4900a62ee8f1a80370424002877e80231ac40404005800a054c01f827b03361dec0fc934102121c8414c8a0304f6066c32f89e702a627f401f841d0d3e) (ReplayFast.packedGroup 6 0xcccae4497d8dda596403d4973808e25ca4bac55305cd25ce03884ef012925c6323812b0b6525be2cb839092db00dcc1440ef902e03bc40e496b862e4dda4b4c017002606220c8c11106ee06440b44947928e52ec9fe4967839200d42a249598fbe5ef43f7424f8caa093a377c5f90ddd1c8632c8720874b106c1d24265899a0992131c4d304c523a633e88e88047214401149578086421a3c5c0170f15254e3279516929306c46a143838d760e0a10bc347042d1e463c88c428ed30fdc3b449418002397249ec0011b7d24260008e50920f0004730400790ae001a19dc4150675240e21991a091f701ccb6c48f9ad425d5a47ad7a92d191aa621186a891d31bd4c4d42798a8e09e2473c4193059238622297e891a3105cb43445580021152442c3d9311d11ce106847290db16543c24867887a0baa28fd725131e147a15dc2fb0576082410582ef10da22141f8841d084a5554433488585de2214c3482ef110a234453881f703fa271c4538a8091bf194c33a847188e2516c57348d185de082c9dc48a7abb2056a442d7750e6e082c103988a90db0bec15d82ef10da2214a848311150d2216b038867860a29c2421c20b041a207c21e840485770bbc0ae888484b7210c433424384120aec12191db049249d2121c24304b6487244bcaed0aee1114224889691430ed41949880913f54bc0fe95f2912f2bcc5388aed1113197c0054837906e2a441dd8a8c910f082410390212056091481b4885861a0c1c526484995da29c43a48af2907719cc0bb95fd0aa617d2413ca0b147a1d24521477787a65c1a38bc84d2a011ab6106820708420d8a29ec6a10d361a4c352864f2a2e19cc2c686ac8a730acc3d682aa8817083410393f8871b03441c68984860b07c418243658fc65242182c30503ee26f2187c2491b850c16225869300321dd45098305061e102c42d8859109e28dc51e8a4310921d8c1ec858b1416289424d981305fe0d944138209003200841dd822b012a40b48ee858d0a3647821b2c01900420834103880b0e1a0d9450f80950842022418e96212ef9102e22581fd146e21241ec957b147a1a843498209040e19d43288a250e721c8c911430f8fc610ac206844b040e5c944248a0f146e0ed4194885b061a114c476934b11a6102c1c28a4302c25302182c305040e5c94225884910750c163bb8a43109e1dd45098a2b110a1a4c35287e107b2082c103881b110e0bbc1828421268e0aac29e8539143e1c341878a3c8a73082438b8605146e113433c8675251614e423b8a24910f213c3ba8a13145619143e6842b07761702442c7771486213c5158775142622142158209040e0ed43e984a7244e090c8e24305860a28123bbca2b0eee1f343e98885941e0f6440b483b83fa28da3bbca2b0c8a1a4c35287770fc220ec42c885d147920ee1ec8775142610ac1048207107617048c2824323dd20ee3ba83bb1425201e1dd84528eef1dd4509842b0896205c1d983d9109228dc42d85c105de07ba3bac209041a0f4cb33468d83fa2a82238c1f708e11a0e194985288e307f44f944378c7e1a0a1d4cfeb2282063c88743a782c217821c7c65f107d0e0640f844926f10d0e1a183810eea447a1c0c37f0eee47221a1d23b0eee44a216dc209040e45cc346923c850718fc42698be82bb10ec0ae425984560e02127c5892d4505760ae83f708bd05760ae953d110d089e0f983a683df0824103822682bb057422f8461083e106c00c802b03de54f40aa815b0412081c10a88112aa210dcc19824f034227cc33582ba83df07bca9e8807104a0824103825913960d3c1a382da83df0064015953d02b6055414181ee85b73dd4126915c8507081c41290e3050643e212cc259050606747ba4259833a3e8210ac21504b2475c1238f9c83df281452f81ef1385093e104820721b6436412790de85770824103834282bb4de420f8019004e031c1048207057605741d4904322d6475408080e724be42ac16d824924dd0b6e00c84fd2e0105769bc841f0032009c06386a10d261cecb10815d020215fc79280192c421a84349873b071e2694103800904120b6c8e7438f840e002410491cf23fe1e7416dc24924b905762bf820720424de420f841b0d361a4c00c802b0d4a512c792838f23fe0b6c2ac90390a8619540ae87e1201e41142d6834715310e3e104902b040e40843ce82e58492410215dd3790836107c0ad8019004e031c350869301fe042c1c7873b2c4215fc15d879d20da0824127902e8577042c10480ff205e082c17282bb20e10e3e079810b01fe41bc8038555041203fc819820b05ca420415dc2bb150207cc505425984b2090c7c3415b8d26006401586a508e22124a7887e102b6221c1c7947f110a540c44b88891075225e4248019005611c4a78815b2a061a4c35287e1110e0e3ca3f888515322bf4515808b024608241038f511eaa3d047a1882504863d3c7a287ad0cf122260938209040e1f4c44b8f50910b1a4c00c94f30d4a1f841048207139627a44ee87d30c42278c23b8fc123f6091c8c8438f88e2212434986a529e21f8444380190056056c44289cb13d21f4c1048207111219448a989bd071e04ac44bd0e1048e43aa444c9f90d421a4c10482070e72278c391921f237a091c7f9488780320084048488588e253c400c802b02b60eac34d86930412)) (q (ReplayFast.packedGroup 6 0x25e03280b701d6025ca60825b2af60afa04bc0c70412081c1a78097036a0f72075c0c7041208341e695db0882056c1d882bf101e090a05bc065018e082400c80210056081c0d88db3016e0f341c98399030e05540ad82bf1d2e45cc121834f24fe11c48bc875924da033e2eb9258816f00ac0108065036236cc00c93eb07ba0d7c04b825b057e162ca99853d02ad025e1af83390766031c1048021040e45cc8ed8243069e02840f786b90ea213ec27a927f24da12ec92592590b4e03aa032c0c70412008401582070076019404b82bf2bb60e041f882eb031259a405b81b3101e554205bc0c70412081c1a8880b06d220dc8af83ad21d9025e032803b018e082410580210056081c0ad809707b236cc12d95330b160c14013840b08422044155894b2aa1009e06386a10d2600640138741019e02dc52686a52085025e0ad803b018e0824106820706a20d8c1b486ad07e2108c40583050b76096c2c580c70032009c06780b7110d019603282070412031caa883510032008404b86df02b5025e01d94c1057d01960638209040e0194879916723a2449412382451f2a48c40988811097613ec27a92692486493c4a3880f24d5019601d80c704120064010820700ca436c8728247048a3d148768811101e03dc3b840658076031c1038215222e025c0328343902245ba032c1930222203c10380c70412452c03293e122e21b943df874c812f081c06391170326457c1a1836922de0d1404b42158076031c10a83ad0686064c0d2911e875b081c1b48541068e025e0ad80968687031c104880b075a0d0c4e88aaf0d36216c5604541818e08248eb82452471085601d80c70412081c2a088150faa204410a47d58f9a0d1c1068207104e21243ea89ca90930f6434d8096904f275c1ec8a90902b064c0d18f568ee30834103877104b6056cae3836a8a8300ec1068207026213ec2a087cd068e16ac2e58a9915b21f561b584230609150609884fb0976031c408870d224e49242a081932ecd04c600c80210129025e548885b154100ee06382090032008410390f922e6090c16d834f0076204440781ef24fe49b41a385ab0d721efc3ea898d13164f3c9ea8815012e0de40c5912b022204c240ac4bb09f652ac92547ff8ffe16fa3f0c43526b11de615f96650ee11dd6af587752432091c7f6477584c209247c246a58e562b4a34dc15b2bb20c12113c2270d421a6c34986a516b2212cb6a47718d421a6c34986a50a825cdc57341ff83fe47bc8c282471f651cee122921c8e734aac8f78249230902de5268a19016e2b4a346d217236a091c7f5459f9e620a1c7fb43e787ce5c8c8ae82552375150642d885715d911c62129378857f264cbfa422790ae21345af40c7857e10ec113869b0d4a081cb3281e5018e07cc0fc84710a82290c4de884d2cf24d7cadf8a311012284c50787eb0422471a2a0c43b083e5be49bc862f03b206c44ff884d127511c606381f3044e0afc18d9665087629a4502884d083e24ecb7c40c7844e0afc18d86a10d361a4c35280c704625b5a063c2bf0876089c0f28019018e107ca9696f926f2424431781d903620f5c4f98aa1010a084449e40c7844e5994063957b16b1031e11382bf0636006401380c70632150423882311501150621d937908ba18bca468a3703d60f6c4f9447185de115c20d8471046228da238c0b10c9a11c41188aa088e309cc21a820706760844811437f8c7e54acabb42bf8b3e07f42a08471113e089c34982090d4a4ebcb32935f14e2264c5798aaf0d1a57ec0bb83f1267e2b6439c8a910fc2104c19487d32aee489c78b914913420dcc1bf82be8e731ce440a468d8b3e07f42a093af14e2089cb328af308e24d7c55789930d3608243528ae110121fac11592288b3f15042cf8ae7081a089c177868d0ec62d64427873a8d1b0c742cfc54115ce089c17783171502227c2388425276e0e0459a8b59109e11c457382090eea2b042cf822b26d247bc1ec868c8e772b9c217889f08e220543ba8445106e2b04afd845326862d0a2a0d57b044f089c2a08aed03fa07c40fb8b53147a229c4fc4541844e15041188b528a8307cc0fc8a3d13f2107c2a0967906aa10ec5af8b4916764de442685f90b2618bc8a99367023e0b54553473982860f643564541883e210a118c3a502b5089e118822705de150439c889f060a286420c93af0ee21d1439d477181a2212439dd5310c422b4a39cc227046215043508693084a4d0439c873b023207f408c8ad30e463c3c44b93788e77056caec88de8a83215c12d811902b610841c04231864a089e35086930462106c20f841d0e764ebc2a0898501a215540ad811910ae15dc11393188a83107420f841b0a82056c08c86a10d361dc4349873b044e4cdc0f988268a83215c0ad811884634ebc18f93af08764de44cb8843005218d431786a10d361dc4104893b04ae25044cc82310e461de42a08b290e9229e22a0c6350c5e15ec2af854126c23b824ccc6a10d2608241038739054a15ec2a1855f26c213bc7b7499790ae0464bcc83d702b524ee104801926f239f448381e5048e24ea4a0c9411d4a091473b48158846050c40a95b89327216c4268af29313263c02785ca930f1654259889c93075494c584713aab257442df46cd8f721c4c3dd43a180de0114366816687370e841cd840492ff) (q (ReplayFast.packedGroup 6 0x107458d94fb14b513962f2803104062d3c34d86930c8e119423586a109c91a6e16786930406049409589ef2baa2a72272c5e504060b3c0188b4f07562c1c414846508ce242c27297b10dfe2d2a2f2c031059e0eac2f287d51625179634985fb006220a416786930876179434d86212b7e2cac55580b30ef2539c65d45e5859e4dfc3498467310e058432383ab08ca11aca0b84ab0ed61f8c2f2892d124216c42aa88290d2616841d5846508ce19dc95c8651038e4c048314031859e1a4c37180310386191c38285fb0f261df60b098868e0b19842d1892d059e1a4c1d5988702c21e4c34285fd156a4d7c4ef40318c420b3c0188393144d00c638286e30cc20b3c018890f12560e4c1678693075611ac2338a210bf61d361d39886806320a4167846508d2148c29287230e321cac05794cf147e281c20e831b006212e2382c6390ce91b8e10186e314660e4c16746e384061064349864710520b3c1d28621153a2c6c059812b29d61de2167c69304061d341d5846b08ce11a45678ae30bf60b3c4ec882715ea19849af8ab10fd6177c49687050ad2220c33b8a1b0c721b8a382c2030e9a2b8c4138af50cc20b3c4ec935f156210cc3f5869307562b3c2fd846b08ce177c43789b5107a6144498890d125a2484488846508d213943be8aef0c42523456a86390e0920a62b48678904f1a4c3a6820315c60eac56785fb08ce26143b5966515de15d4068855525d10b3e3a682cf03d6286a3cac46b08d2198447b42cf8d26080c3a68ae307562b3c2fd846508d61e54167892d1242205632285b0859f080c3a68ae3102a2bd4330869307562b3c2fd846b08ce17840b08163059d20563ca869304061d3457183ab159e17ec232846b08ce53040b086450b62247c49585e50fc659a23cac6530d261d3408f81272d062a4a349c6930e9a1e52349d4f10d251ff63108b2a8de711ac23386f28d271a4c59f87d5a82e19e43cfc55526fd1e56a788ada8d2754cc34994f114591a4e101867929e219d42b48b310ca219843498b16859f0b3c55847938cc21ab2006c6430a4a00342d8477988ca11a4059864b0a491dc62a786368d27192c232846b08d2070c05986928c332c5c1aa89e4840754cc10145b588ca11a432495632b0d080e310874d0756119423486190ef2080c50d8acf15aa07ac2b580b313b214940bb95fb2bfa243c48c844501a622fc43e889514e616d4abd8aee8b6b0c0cbdc810d07c201fc2da81cc84071de4310879303d655ec3b8884b040659e44f247938ef2188430c83ab08ca11a45108a270ad655ec51f87230a4624544d4884b0d6620a420987cd14220f5c07747798e9a1e4c43396790ef11e4e50d8af503d61e1e30889d88ef31a6c522477183d659e44fd46ad88d6119c356476b930a1574be7474d8e9a07c43109533144d1d9e22482088e9b54cc362957b0e991d8624989528eb31d64304860316611d664f585fb13dd1d563b0885d0b0a0594338945f0dee5782273c56b09cd1d46afe81770b2a218a1fac425277602e40ec80bf07e91d360f88a3e8e83119423595770fa650da39ec1f714011c1629188250b5d020e04181e48de7168c98b44e788ca119c04384e68dd7125423f801331491b9609a81728dc7070c47246df8ca610949dd801903b11b16206864910b21ace23284690ae21c8cab195b48d5b168c49685e08d5326a448a852a8d4b1f3441787192d8d1a8e49686a1924216c234fd679137d080e23284690ae2080a34dc1eb14011a4e88985248d0b11ac23387eb0bcd1a0625694f72e7d19fe32893bc8c7b1c8c59e46298a1e03aa30cc64d0c92289a2dcc7232c51080e39182028b6b047c0dc4333aa2218a2156c5b50c3216e2098c32d079a5f5c09882d6809709d41f98333055a25ac025802e8b9b10c411582fb0589168e234846b11c9152e2428655028a577c01591ab0b32165c06380bb089e1c1428445478e1a1624284454180ee257a29ecc511096314a29dc25b03c9140e29997a88947142c32c81ef02120ff41fb81e5000a0762084c1090c6d0de64b4837888e309d4176446f87f24df2236c57d23fd048e236812316de04ac5ea41238246049c62b446d98522ea40928d0a88b70104035944f012e024a22cc6eb006e426a00cc0190e79113e00c875488730064379440b80321d9a1ffc0190f3d0fd600c8794876300643b543ad80321ff21d1c0190f250e4e00c8786800b0064002438180321b8a1b6c0190d890d7600c86b2869f0064581431580321aa213cc01904f10c1600c86a285b7006434f42bf80321a1215dc0190d01096e00c867e82e700640b9412d803204b2121c0190c7908c600c85cc844f00642d142158032151a106c0190a75082e00c850284130064251420780325f7a0f7c01908dd037600c80dc82bb0064236415b8032116a0abc019089d055600c8438826300641ff40f780320fd2075c0190745031e00c836c816f00641ae409780321162032c019062900be00c802e80770bfc0f88b668057093c31897fa804f0754010c3f103c9006601380c702ba107442180190042089cc348878804308c40134019818e082400c8021040e0aec16d834f0a9600ea013c2bb018e025c16d877900ca0064015802729e254cc0ab4027812e031c0ad8209040e0d44350869304161a6caec86750cf219440139651268d) (ReplayFast.packedGroup 6 0x119423487590ade19bc4a789111242149436286f28eb307f457146a7815e1a9c52d47418e821d360fc89ee8e83402c54e83ed07d22cc239ec333044606340068b450e7a27d43a0800d15d257ec2228a8305fe0fc499f8b372c062b0c42793690bbe2a8a3a0c00d044606345a2800d0e7a59e44fa473d801a119423481f715d2107c39e8a6126fe10ec0ca81e5166e19143a081d90e8e19640578b210e5614ac48989230de6049c1d28aa28e831914006846508d2047c00c86f3273a249459089150e5602d4295473d801a07dc574800d087612e408c46f388ca11ac40a46c5815e564a356c01903c91aae4e285b1aef607ba21bc0ab0d250cce111818d001a0ccc21b85b1168a219c57445b18b620b3c57145b190ce07e43c34437801a07f40fb8b450c2227d2199c22306662cac0068b5b0ade18fc232846b08d21aac05785251226248c0fe8af5083e10dc59f85b10b5e047c3e687d315560f5c1b383f908b91aae0068b5b0d56047c3a384e48d5700345ad856f0c7e119423584690d56148c4898915124626a42d88b3f086e2bd442d98788d5700345ad87230e562d8453584e50d3f0c6cc3445df82ee050c3bd4333831a2d3c1118333001a2d6c21b84e583fa2bd221bc355140200342724333967e0ccc3e98aab086e1aac57a4437a0161cf21c8c59d02fe04ec9b64333967e00345ad863f08ca11ac2d78923134e10dc57a841f2cf21d0c4a1836c8447177c50d818d1466003451c81f90d3d063623382230d5a063452294c1130a05841998ed90aba03420c6c6ad044606341c8935f14291ab611186c51436003451c884d10ae2914bd88a3e8667088c199800d1472197435646c58446177e00681fd14710cce111800d0c7e28e2111c18d0666177c11186c50cba1794232846903fa2b542b786f30cde14b44a78a4f12221094ae785248de7213442b8af52cca2bba362c223001a2c84574800d0d8a2d54379966516b51bce006884f07224d7c56146af88ca11a435498788723198423584670fd65f8ca8042238bbe1794006846508d21d1c057822316420e44295872b14c202fc05c86a0872300341aa8b3708ca11ac48989230b5e1f343e9971b1545088e2ef874706aa179435785e50de61d042bb8573164a2be4bd88b2b109a0e443f183db04451d0632e874708ca119cc43843b03ce01cc0b0816d014a1ab4017804d1d62154c75646f38e8e02bc232846708d215bc292890f12561df437746af8cba02bc232846b08ce11a458b856f0a4a243c495874c8bbf1b8c0a18145001a1abc59b8aa315d2177c1f646af828a050c357811f0bca1bcc382c1fd15b51bce32e846508d6119c2d8891f124224ac4a796a70fc61bcc2b7866e8de7216c426966915e91abe0068b2115aa2c5c3578a968dc7050435145e5801a18fc2f246af90b60fb2353c46508d21cac29589151352561c081885b15e91a8609698868667063419983e9828a4cfc9c486a086670fa4199938903fa1a8c56d433387d2402c9c481fd0d4e19741f683330fa619b477a846508ce1abc76e8ecb09d63ad2357c46526ba3ad2353ca930d4710ec10443e9801a0fa4805938915460fb459b8145267e1a86af283f3017604e4096802f07e20786b8981e08bc3111406e81e087db19143a043e9801a0fa433083ec87d3003432c83e915d2177e42783ed87ca2d6a199c46508d611a432287d306650fa6006846508d6119c20f835526ce50ec0ec8b3715462b0c08f84130fa60ca4156891f125224ac43a85e10bbe0ddc1a64385825a53020c6c00d031a27d44df863f001a27d432e85d108d6119c35187e32d4e1abc500838510b60b3c4ec438588d211ac49688e508920fb41f183e9126a23744d194c100e60e144f581950d410e1641687cd02c21f8c3a089cd1002274cb508969070a0ecc35346af801a27d435187e3109a0e42351c00d13ea119c23586a32d4e24b432e84691df22392351c00d13ea1a8c4268857140221744fd46a38d462804a608161089200344fa865d08d6119c2f0886f12a219bcb96857713f51a8e3f589d32b361a864ec800d03fa27d21c8c65d08d6119cb5386f310de0fa4aeb420384060e4234dc66f0d5e14920c6c1f90319080e2cc81ee831b06340068a3904062cda349c0b729d90f9600683e48bcb192459044e78cc210cc3f581630d0a0ee41949564870f09cc2e64203801a080c0cac41f08760e8a0c6c00d08d6119c1c386610bca28e40c686450d262c840ca81f715d210ec0f281610bc21ab4498869b121a139c58546938cb20034322866108ca11ac23381f715d2454c21d811f0b62247c49587e90bc106361c386930cc21194235864503191a4e2328eb4832b11942358467032a067435185e08bcb0e1c23285e51d6a0e1c2f285a10ba2119c3718ecb0d261a846e746e3870e1794233869b0d4318ec232846b08ce06540ce86a30ddd1a6e76584ef1b9d1a4e03898a52865179631d866108ca11ac0c6c7950d5a247c0c64387801a0e1c272c1f916b50e1e00681f907c90b3e1d2833c840707dc574418d831a16c2018c22b070d00362728203006220a416786930bca291432994cf22a602bc08f87fd08ca11ac234800c8bcb1f5416744e584061a4c1d586e30bf654cc510420380620b3c34985a104060eac2f28b07169e10f427287590cea5754aa38651153a)))) (q (q (ReplayFast.packedGroup 6 0x56e285969a82a305dcc2c411395d207c40104099895a142c2bd855e804300340108151166e28e40ad8099235a0754590842514c202d40f04099801a00840898ae91472056c0a88b37031a047c04c83f107f611240ed8b5b0c5a073c5518143027605344fa82310bfa077c5a280ad01ed026608f800d0042044c5748151166e28e4322809909462a8c0a1838481330034010811301322ba2089c021001a28e40ad8151166e0634232843b0e8e079c0f2807302260bcc4fa85fd168a219cb018b5b15860fb442583a530d25be45aa8aa327da252434f83192e822984541822b0422453a1f6c11f0c8a00340108a3909462a8c06d82be85e700340108a3902b61b8c3a3415b801a00840ad82f315d20db621d86ad26fd0bce0068021070a00340108a3902b6074408f8151166e1194235936715464d7c56186450fa616dcab488a0839f191442784a282b700340108151166e28e432281cf1642196406080bb22a60764b418ae907e22a8c0ad84a3024e27d409681e4839f00840068a39015e054459b81cf0c56078453080bf01720bcc57481f713ea04b40f281e307f2047425842f3801a008451c80b9017e06341b686a1168a17f44fa41e18c8a003423284690e5614ac48c8915117a26a4ac395890fa62a8c1d28ae905e6213c42c8a8316b61d8c5aa41cf8042003451c864508ca11a40ec9683084a2a8c53087d30e561aa4ac44151801a008451c865702a2454c57481f703ae07644fa80af07e60fc4212813902b629840e78b210bca18620e7d389017607ec09681e082b7003404cc84f02325c545ad4077839e053c04c801902b601dcaa14151801a008451c83ed039e0544551814513ea053c09e81ef0746261404c844116b60ffc5a244e5af6204621f6c00d004228e432b83ed27362ba21ffc4e7158507a607b81e887db00340108a39028a0e160fb89f485d715ecb74402185d600840c68385146617e42ff8a2d144207f450d83e388760f6c1ae8208870b0084175967903fa286a175c02103f226fa102c4b503f702ec060802e814f12d42f84021831a008410280a703f60bac3038601167e219c59842eb940227ac43385f913dd07ee05381fb140227ac2fc847b13dd07ee30386c4814f0654175860b0c0207ec56780a715c50bae0fe89d8840b07f40c68021040a0f8c32b8355267e139456a83f727120ffa102c6690cd6199431f846508d611a428a83ed0a461c64391869b0d4e0e1447b890f0a4a02bcaf295b925ba1a0410285f92aee2a7452582eb084a5c5a1c2c6a70cca19ac334869b0c7e148c391871907da145435586b30d5e19ac31e804d01720e12359ca5714d617e43088a5a8d574edc1aa81fd149d1a9e332866b0cd218fc232846b08d21a9c0578525121e1aac47b46af967e17e4abb8b4f0bbe2aaa355c4651d851a9e332866b0cd21a6c31f85230e460fb4af295b90d0208142fc95770c222a72102d5e514ae2cf410287048d3718fc29187230e320fb428a846508d611a44d089a911ee245429280af2bca56e43408ec30c7b579496e863c8d032cfc555869b14d518f6adc86810c791a6e212959109451a062fc84492bf62a745a5815d0fa61b2c78b463dabca295c21282b32982075413b81410259186639586ae8947119423587d32aee50d42db43e387c618441f18b2b15ea2cfc32c9389273a18148a980bb162604d422783db2bba00ba1f1c4a30e162d3c2fc8b3e804306341f1868100421a6c2fc8601109a197c31f86690c3207f4355461986aa1864353863d0a451aae56d8ad5276e0fb452746a786aa18641f6953f14ad1a6e300884d0cbe18fc4f2866907da148c4e2872313f607f434f89d88a9716242a540218d0217e430081fd00424e748d68adb028a2762010c6810c0217fc2fc81fd004227ac0ca89d8804302ec0608659025a008457f84a322a60f6c09a844f037d0086010933e8d031a0458d869b018202ec0fc81fd13de1a84571469ba73a1d62340c63f0cbe213433485230e462d2c1f68a5b0d3e1d62291c46508d611a4291891513521f1441744af895e031a251cae30bf22b6a1f1c3e3094616d699f83f12bf5128e1f1818d09461814b3c81772bf610a42ef85b5095a07f456745b5909a197c2fa87e3107a26cc4d1957703fa2a4a258c0a503725c4c020802e89470f8cb3c870487c707e41f140ab907a20fc3f187450d01029ea8a85950cae02ac9a881d90b8e075c3ed83f107ee122c39781e5014e03da055c595027a053c04c80ab01ee00bc25895428133165432b81e303ce1cc407b83fd0131121ec3b84ff090e0852233c2730fc10fb639585b487c70f8c0c6436586ca20f21f1c1fd0cd2276421d937f032a07944f5860513be0f8c4f28659273a00648a943e38cbe18fc235846708d20fb447b83e3095a3b1a1f6c63f08ca11a448789a10a46040c39189c50d3e27ea1f1c84d0cbe18fc235846911ee0f8c359858313f50cce390822381b6128a0c6c18d04460ccc39e86a703f21a6c426865f03fa276421d937f032a01cc0f289eb02fe0fb44e6822713ca15bc29686aa8d37213432f96792bf60fc499f81fd0c7e11942348adb07da2a4cadc900b015e1bcc34d8ad48de715bc56a46c583f62b6a353c84d10661d0458d86c5153a0fb4598874d0c7e0d549db86a72bc91b1632f884d0e822c6ca8a8b310c7e) (q (ReplayFast.packedGroup 6 0x5cc37295c885fb4ebc17e474babf60fe40bb813904610bf6b01874b28a61844afe80d32b7a07f40f98c53186e305c11582fb05fa3144426921723b619a490787af0aa6160c90e920909965fb23a5d6032cf24dfc21d88670e950bf617e87493126008a3a5d5bd03e607e45b58b6716f608ac25c8b790aee1d2442892250aaa483a314c0431951166600b9474849f07843d8402badce093c01598b30c5111e605f802e831b16640c64121824211e4ae18525a75e14923a0c0dd03cd1cbe0b681e48a4b11e4186852508f11bcebad89b4841b1f6c10646e38d1e22a22b6c817007e207223cd3af08f10dee3a4827306f6268223cc4792af615b4c7381208adb4ebc2b6957b08f115b623c856d0dc61cbc0f88c750de6103463b8c1f0e9254c43108c628e5f1b8c2b6847919a235b46b78c4d0e92212c20c95310c42356a371c38d08f11996b4c9530812f194c2f28425012e076400e86e48adb54cc23cc47908964ebc2b64479a75e1cbc23c8121023219940f88c7319d61b8c9db8da1070a4d7c68c93691a891b8e65c95cd0dc51cbe0fe84788e43112410485e5884a538a2b6c12108f21794675856d18e6070c20c8721197202c43978daf086a33ac139843b07b60e94bcc8d1907e65d8c1088d4505120ca4a64472f88764d7c4c28d4501a6505cadf8745222a3462390c1212a7e0462371c21f1b2d179609081f30ada179460581f308760f6cc7383a52a7a117461783f32ec60844390872f047621343368c7701a21c4c3d391e08bcb63940904489841215ec244808f0a1115b620f98890241148e426856f0e46222223cc1211ad633440f98c4d08f232642b6874c88f335ac0f98c4d02424d046ad856f19a217942918741276e358c9a08d5b084a1dcc56f935f2cca34a46b7960108620e1468184132aee0ca41bf89a10c0a4d2c6a8883d107e160c38687450e963a143da925d06b21cd437182712f3611e49204759817218ac0b9812d02391d0666885e52682356c2b793b71ac633449af96651a52580411587411a060dfc3028d510b0615949074741884a56e41ec81432ef611ccbd145e58bca1d0464c95cd0e9b087c6ad47419ada15dc2f29341084a356c39188891ade1124a7182088e7b0c64a9e472f987e0edc617421fa712196411181e3043e1cc2098c421065a05d422095ff2e0a0c140984721983e08ac61f429d85260a7420246818fa65f1a2b6c5232b9911ae21d8209028202fc3a3412188d60484272856d17c207c438d8b748adb15b4427885917ea59945f9456d881a07c45ba86530ada2e249dd842507ea02e405f81d9173a0ec417f844917ea194cc558bd70ad655d4340456dab9a15b2382c82127e90fd632983f48de7213c42c8db0824307dc272400d801a0482371c00d0fcd1b16006886a8d670034a6d4689801a1a22357c00d10c11a1621283ec89cb4ebc2728bcb08d61abc2c58be107262dd41d2868529e22ebc5c494fb17d11abe272846b17962fcc3108b9d06060e4c5ba8be126fe034c357884b17ea505caed83a50d0a1d145de8baf222a2e22357d37f01a60f7c3528745282e2fd2342c41d310e4dfc5ba8be101662e741d294f12a3e2ebc5f48159177a5a844b4812b019256f4115900c8d0354b45f944e58d02139434246adacc655bc9e246ab8e465e0a272c1eb08d655ec27246a98c8a1f4cc33458d84e60bd414744e588d631d4272884b18ee16346318651282e4dfc353c5550ced1636aed8c3f074a53c46178c6b08260ee409383290fa60d349c397cc89cb1394310846a89cb31d4631937f01a6163463b84e50d4b1d241ef458da6fe034ca0b874507be4eb460f43df8e4615c418194190f2e0f841ef93548497163412546a185ea09cc468469b8fb21f7410a421b888a1cdc2108275062e59fc10d96b10ed2030c0aa96f50fe51a1634081eb18991a06a99846a8c0312142a3446b8c022fc423581f71ad5199642796651b5d18f621283a28c0311ac0fc81fd1795148e29196650bc90ba618b8275084a1114b3f96b12e8e055417487f301be036430096f48c33144cbc746018c5e0c522f2c85710b635b22b6d3af173913969d78c1e88d711ac272856c8b470ca4aa0456d88d636bc9d7846b023211ac675856d17e21a7c65c8417197209cc17a841f086a0e9468c82e12df2547c1d98d45010a0844194822b04d622ac1ac89031cbd15b65f881eb18e511ae9d7846b059e07e40f98b7488d707e45ce8bf5086a197c426856d17e615dc3a48303001607cc235872516ea2f849a08b888adb213421d81f316ea107c34f83a517122ebcae6821117c2241cc314371886a0dc2295c6a51059149617d8cd08a47213442d8d6e84df22c413744e7887a56a2251c7d32f6911ae32f88570ad908ee8f7823b230911a6ade93e900f24462232c211076e46121ffc4450f8607940b680dc87db194ca2181d90092110429d80a503cd0f960ab804a870b5dec9b395b9028618ac05c812d03ca0fe408e8172860316ec3fb820c85e70f64b7e421f817604b20f0c70d12bd073e10f93a51311063609e97fa8227103442c830128310086365847e801b00840f9800d02260084326800d0042070c0f085a3125a06344fa81cf168a00341f28b5b087607949af81610d0a2b0a0e7c00d039d078600683e516b619845a281cfacf227d40c6c1eb0041) (ReplayFast.packedGroup 6 0x8d6218825882ab0fac1a4404b80961c1439a815702aa5d5206fc3cd065a110416b9761030605f412d81ef0ef9012e18b8275088210944b58769017208d420282e301be012a31ec4410c7909661df825893831faca94478b8f1607ba4c5d3af182d17b62f68812930f07f45c040aba75e02aa15dc9870575237e4268bd090cf216c5e847c990b6040a303c84d10b6327a1b2c0b51801040e4268c528157262c43380ab06ca040c0fc8b9886cb02ac0fc8be6820702ac4c5865f05fa10ec039960326fe034c0fc8b8503e609cc17a8b71083e06545ef884d0fc21d245f283a52e862eac3e482e12ef22f4cb7c87d307ce02244088ffc8157237c05581f9174502ae46f80ab1316197c17e856f2c064dfc0fc8ba117262df4428843303e62d9c20f81952d6a18ac081852d1342181c9a5836491bf02ac4c581f926fe1e5406989c105fa237a4e0c2fd0d4a1a06ae68b8c81571a044c582fd138207e44728ba316fa561c32f856f134214b49a59603032a181c5c98433015527060fc83e4937f07cc5b4468193160bf41d281f9137e2434c34819505de21345c78bb50d022fba486c84d121926fe0fc898b074a0bf44df81952e86270432f88de938357345c1856f16fe2e1c302837e937f573447f490d83e62dea47fc1f316c9237eae68b8e8d8b1b1447f4031877e00c2305c419121906060c381810415181e46f860b0c0e33624cccbdd08ee2fba4b7c84b16ad1a9642586a48d571924355445b88b65252372c1410dc90de60d98378807707dc01d496790b226624a8c95112cd253e4a797409263109449845fd904225ba231c5fd08c521864288860900b10cc40249bd8ee6634a273c41b09cd26c627793aa935f01ac4a5480582c620124d2c56f178d267e4268d68933b213469749998e4661e24cbc84d19ad262e0fe898a93272fb45d993690f21263607b81e4931707e423d8bd105fa2e0442696749313108c0a681d492ff1c8c65f496792ce33541858c7e92cf0c0c17a8c9c815b079c1fd80ad0e61256e66b8c9f2b9a35824a8c31305fe0c24641423584ea08d24a4c23d129217c23e4d5bd0f911dde3bb9740929f4ffca0f83950be917deba093ff283e0e542fb493b808e126a3e4d66d2f2a24ea19ec7c90679252611e895a8f0b208cbf843e583e62d9a19ac1710f0908de8548f9701ca410211ac235080a0cd411b83e4928f094c8e749418b360e2249dd66d2e8a07a2498d45508f124a602380430b8d249603680712a8506060c0897e923707940bf81ee92331cec40e4913a462499412991d09223496c92084d91f25227692d925d09ae4902401c62b11391cee27f873b0a0d0976004825d1f4e091c8f0425d84ba6472016c80300591cee02398b88e731ce439d825304be4572487c009121e097c122920c921f4a6412491e08e771cec8dd490d882630ca483c68b1235240e3f8809291eb1c342c184ad0f721eecc3b875d02ad0d5e7b5835691cb21345d148df973618145cb48d1a20e3f5c0c7913a8c3309dc30c48bdab2e619a454c84d1ac1229e4268d089143138c26b8fb6913f216c42688571ae9225e3dc87b70e06055a444c62b2d29221e8ab836290fb0854259885c8fbb1f74384881c90f305dc43ad5fd060a1dea435c47f0d9623d2430c577111119062bb856f18cd18ee320863b18952176285857f0abd121e2bf84ad0e1a121c04c48498186259a421c18506b51b46245850486b707bc1ad450f808e01440dc421d843a1b421adc50f017a00ba158c2b10392013c1ad483f8f6a075241bc42503b120ae17f831317411f162bb856f1abd17ce31585f28a1f1f1401740b78a1e02da414c30d05f6335a413c36b101a0d8a40ac09b00a91b5eaf882630dae4ae23fec42f086a51ea3dac0b90f690ef61de8bc3076a2ed23c3c18502fe1e1a3f9c7ad0b1d1fa60f7859d21a217c23f3c4b3100617d21e1c59b0be50ef61de83c319f51f161ad91648f6b02fc07b41798d7e1c3a056c62d015905c60bc817088f302e423c47979ab255dc67f476b87f601cc1ad45b1888a079c0f2817f01b905c60b8802e867b0d6c20242fdac060bf42129341067a111413a81e703ca036407b80bf2ef60754449804f0c5e0aac1598405062e537ca00433d8ed610ecb3c82fd03f216c425c8797067a1e56426885717f516c60fc82fd0ed618fc3ca85b08f4f15dc1bf45b1887607940bf937f032a59e4b01886717862fbc2d881ef176a02fc19487d30e8e047c1db955a8f2b07e43b5879505f91e5e2d8937e8f2b4dfc34f85b12cf24d043ca8bab1766148c5c847958cbe10ec0f2817f26fe0654b3c93412c061e545c98b9b173210ccabb856f13420dfc9a58605107a2e5c0f787e3292202fc315939a8f2b0654b3c93410f2a2f7c2918bec8f2b10d432f843b03ca05fc0ca937f2cf24d04331957713424d2c011883d17ca1f8c2b781ef06fe02fcc7c882b27351de62128657112601dc0ec468387721a0a3b5c76b03fa07e43bc884d08f62f42055c58301551de617e876b2c061de41ee879387225dec11881ef030a1e1e07b877d86b618623bcc76b03f207f45ca9603176e08ac17e84250ef2078c0f3818507f65de49f4877d29062e9cbbd861901ed1df685180ed1ef11de6b018bb7172a08acb8c9483174e16c61c885b08ed70bf42f2874dabf60fe4afe817701b6))) (q (ReplayFast.packedGroup 6 0x12de6089501180110e61ec87df110a54ec40e88170662608a1adc44906020bcc0a38766858f15fc1ec814b2e4a5c443ef8655128a17242fe96fd00020d6c1018e55096e09e2146d495038108162bf81ef040a57d4a4087330871096e400825a840b196428581ef0eb608142b040a9903e11240689669130a02a4a6042818652103c477828111960d2a140c8ed11de0d644d18280851751e4145426d888214ea117c22f058e1b541364133917204ca130c7050d9502a6054828c84931e840684247848e09241308f86848f486c1238fee8e4f1c9c3bc825f048a48623bcd1b704a64562393d2a922fe09248f347058e0a22844e7470589a2137426f8fba8de33f64bdf84cb1f8d1b2ec608fd68d57014424946a59fc64c7412a92128d0316eca7298508c171bc403242ad869a11dc30488cf122e0ab22ddc6610e09156e1e9976285c7198440287eb02c60b8a28bd527136d129e247854283d3144c0f4444391d65ffa1f7c32911c60fbc41a88d72a810ef62209762866f10bc9ad42d782ee06fa12dc44327de0b5cb70938c825f04dc0a3802e8227096c089957b025e2f943ea8be707262dc49bf93af17321d2442594f1074a19e45ef8bab02b2155458f412f877a129cc43817f26fe034cb01843b07264ebca788675074a19e431786390b02154cc3b833707c204bc5bc8bc117da2ecc0e180b3086653ec65d8329171a222c1ac841d2dbd04be39186a5109620bc5b38b9b172e26a40598915025d129e9bf8393072e2dec5fd864b01661c8ca788bef074a1a045da43f58b020fd21f6c3030fc10ef628b95950a2e0ef45f08bdf0b26156c5b882cd170a02c4a3f83a517a62eac2fd87d31976553c4b843bd8a2e54b42dd82cd07da272c06686490b0a4ebc1de8b9b16e62e1c21a81c30e561a8417a82732f6a22ec9e68873074a073419f8bac877b0b34c43947f074a129c2b58477077a416496e97a9092a11fc3b7800920de25a4365906d04be20941e8929c8b7754b416697b1074a231a2add52d0a2f53c428b8be502422f7c2ad8661109654cc5b883a5175655dc4d089ab269621cca2c8cbb173202c4a848b848ab7145c3ea8be68a2f53c4090855b17da190c2c985bb17f619841c983a516f22ecc30581c301661f4c0958cbb1116223c44a88f7124626b42db8517106116ee2ad8bed087a12aca9995db09ce2de45d9815901664dfcc4387d329f604ac4b48b8d289e107480b880d08b9156e09086ab0cc20e4c21d83a50c921c8c42583e10b7625bc20e950916ce547c22e855b17222e4c1d9812b2b011aae1c983a50c921c8c3ea8bef16f62ed405986818fa6619c9c18cba8b771cfc06689cb2109156e4c08b9a894f2e0c5b78bd529f62ea21fac4ad28c10fb620c841716c90f86209841916d10ef683993012595044e089957b04b50ec6bbb95868227096c2dd811317ca2f1c0f88b71178e0c4c32993bb07ea2e6421283ed1776076405c80bf076211245f38853077a03841f043bd817224c418a83bd17bd0f865e3842506260fd45cc865303b24eec05c80bf076211245f398ab17a615d43a4885303c61e1c090974d136e21c437f8798877b4da45d5411384b6044c1c68bd1179e4ebc5ca89c71301044e12d85bb022607c45bc83f5084a2e8441583ed085a156c5e08bfb138e0ef4a808bf30ef21e4c4c943bd881a26ec478880682274ebc1c681130d5610bc429857103e22d9c32993bb084a62ac05783ed172e103432489670d02174c4d0861f08ee4d2c41e8b9b0ef22742089d3af139a0e3421683e1138e0ef43a4857102250ef61c684a70ae2194c9dd840d0c92259cc5580af135a174c478899908a654541de43e1871a1104b0181e703ca048406986df094e214c3a486610fc20f844b746ab894e0fd45d14681881a1aaca7095b48b77096c3938be5179e07c45bc8681138e11242dd88010ab51a0634093af17411c9e3938b8113a6271c4e449d397020c2c5e385710e461cfc4c2844913a64ebc5ca49d3856e0c84c2f925e8e4f274c5c287250626216439393af17311c9e39f82b70e4d274e39f93af10b21c8c1898727864249e2253c1f116f5096e08c825b059a096c08c8be317165ec45fc83a51762518c05a84170e56192417a82730d4210d4bda88bb0fa621cc5f5819516ee070c0e6833f279910ae04d96d284b704645f18bcd02be096c393966517f210ac17f9462885727545c58bcd177e10ac2538bb113a654043c98bf0894f10ac20683b5094e114c5f588ed0ef24d2cc04425b979a1104b328bf9109e27545c5804b173e18f40f381e517d6036c12d977b17620bfc5e6884f085e0f0425349d5ab9a518a4e9c40d137623c4b9a84529303192439186a501ce26024e8cb930fd62e72463cb8f176a2deca7d8bee8f770eec1e08ba48e6b1c2439a87ba912f085444b48b5925e231a393c84f2e79185e05a8727116a185c4c049cfa58e4c3426c8fd88feb62a413387f4939b0c0c4158b94939702d40598b648ab7034423d86530ab527269d79674938f27145e8885917f52716425884f179d23ee32489668ab7112440f89850ab623ea4e1c85b10ae357a4e0cc070e4a319a4b5d50102c627023bec85718a118964268c7c846b0ca411a45e38c4a178a3b4c2f12f811c160b187eb26990b8e9cf934c84b31f4cc36404b862e110421282750095) (q (ReplayFast.packedGroup 6 0x79460e8c3d02c254043f589b3136a0dc443785e283ff238c9d78c1c81330264b3c838f05224d7c0ff93af001659e4090865d07b65e64203837f2aee26844d4934b117212dca808c15020208443b441ffacf204842c9865d0e3a30d41bf82d507b654f42b48573023e0c6462f8b2328221a8c04781fe871f17e40904291813259e4090935f0cba0264b3c93af00160a44abb89a126962014a808c1485231e9c38540998e421d0c09080990522181424397ec852357ec21481772bfa1c74413865f2aee1f4c1bf89a1134e15a49a58923107a1f8ca47878d0be60a442c885af0b6611d408f84b10a8502663a181212bf610a4b8487210642254400389a126960e3c3a2926d01321814bf647438e424d7c3a1482783fa309a3a1c7432a0226cc4d193af2aee002a3fad5011366268c003c1fd000e300a3dbc5f906fd1db61dd8c44896f12dc605476783e607f462540df8cba037c3a1c1fd22991c860f981fd18a51bce37995008e3b0ce4347470b83e631f234dc1f318111a6620b946e8d1f4ebc0054007800e3142343c57718f918ee4bf8cb08c4b1f3449945df9ac25404692431590b6267a175c50b05d50a8e32c87430629099e426886684cb62a43fa826704ca0a8a29dc4c925e114b6222876c8a470114bc9450d912a2f42067d26d019e49fa15fc2bf03a907d632e857703ea5d32273c84d178511ae347868b1011119e40f95188873216c42b8bce87db215c31243678e061e943d5850d00c90b763db87b90e06031a163c0a5005d0a362bf958484b71d24233410390b6265a06fc1f52a01002e0fe800b01be040c12d81f31825096e00581fd01be040c6d68cc082070e9412d83850205096e63f8103051a335c32f825b199a15bc211933f0bbe333c090884d0bf214b2146c2830205096e29b900b020707cc60b40df8016040c06f800b07ae096c05581f903e61c745b3425b83f20d6c1f2410383f22e4206fc00b03fa008e0fc8b9480170a3408180df0016008cc7281fd04b5008e06f828d020607f400596650046639421c4023859a229a005c28d0206037c0fe800b0e4263941b3400b88d6037c00581f31869002e14682fd020607f406f84e7058e048432e83db08d6107421d86a300e6079c00a80d305ba15dc005874900461c641f6835d05b609c48ab80410565008e01189b9124e197431f866f0bf207cc616446b82060a340fe80df05fa11ac16344e7851a0bf408180df03fa54fc163cd091a06580431f836726824edc67f8d010ade17e4337935f129a4294678428d8206037c0fe82c7051a639c12dc66304b510e668388511a110a36b3282c70872037c0f9828c8873040c6d682c701be07f4b3288a6858f040c0fe80df09ce0b1cc738366858f0b1c08180df03fa1c2c21c44e7acca0b1a21ccc852b9a087c67f4369816602c464342c782060b1c21d83db2f320fcc2ad95c12cf2048406f81e701a607cc5ff8c35184a09cca8093570b990b1e06f81fd190a0bd413982c712aa33fa163c0df03fa040c10f836684b726f46834103858e037c0fe810304b50d9e0f98c2682070b3c08142dd83e630ca163c0df03fa040c16382dd04b60d6e20f88c685bb07e45d58bb50a462eca163c1fd01be040c16681fd01be040c16383d104b610ec0f3807303ca107c46793eb12d206243a3822331310b1e0fe80df02065be412d42c5a7fe23a442e428d909a30d212dc1f9137d040e0fc8ba681bf096c06f835b0205096e06f81032baa040c06f81fd04b61844141851f024207cc31d865d18a2300c625877d0aee17e415e428387b2050cadc82dd0ecd096eb3280de8207037c27380df0892207ca298985298201cc211986301b602ac15f81d502065dec2398699052e209cb34410391f20f3412d40df83fa037c0f98537020504c61ea900b028656e41c2828d26fd040e098810307b2402c1c288a90c0e09f613982f52f6a04fe3e6853a82632284629865f07b218fc14182fd084204c46268c372a021fac4da89b910de249c13e82c5189215bc33785f918961f7c09f836703cd0b160988c372a0226d443787eb058909f6626863f18a6197c62884390aee09f462542c5858e312c2c985f92cd65a9c0b0849d03ca217434d8366850718fc32f83d9180660fc13988e3082e57346288c490afe0b1461b8879189a54043f589b3136a268c4378283105e1f3438c83670412051cbf397fd06d10d9e43c8c4d07b20fe41f88885189659ac0b0981106ce04dc11842c5886a0cb4aff86872cce034c3f18229107a4d5c16248a187b2050cadc88a105ba11ca450c42307b20e149d440df874a07f40f980df03f2237a06fc3a503f22db45e888a101be2f3a450c52311c62f1c9a08b8081bf10d432f863f0cc623b409088ef178e59d42b78b8101be20f44dc89272a2a228206fc7e30fd6037c5db48efabee089c00f857f0462088cbee48ed8156173c1c895f704091c7621d871d08364dfc0f2807301b60afc3a38acd29865cca471c72510c1233e05588c78cb2454c1b681da9143006c3374895aa022eda429c8252bd920ae3ae850b0bfa0854246c0c7091a5eda403c441065a0f2cbb1480580461e44a808c7484ef09dc8b248018c7e17e42ff8b730a562dba3eac5770ade2f923c3c04128e91de60b086cb8fd65404a72966a85f30be42e4c3bb066d14eeaa297d508e5) (ReplayFast.packedGroup 6 0x14aa1b3c3e92bca14ac057872b2f89018e1b8841f067a07e41c7951f00c60ce427388e504561a7c23482e106ce103c1088e4b07910e3e6d68371867a0dc40f987c886e30cf41c7953f06e221340f98c10871f07e44864371881e0cf4a9e83db063207cc1c7843b2f320fcc2ad846906e208ac1db8e670791164605886b68a87216c4ce452b91522154295418d8e1a1d94b4040b78e1a16243008485031a13fc03881fb283602dcc17452b90b6358225bc22b076e40b221ccdc12112392a1c7c84d18450d2e13994fe867b12dcb32881f067219ac0fc81f308720e3cb3480d10892576c4c2821f067a60c44e1873f06961cac1839266867b109403985e50e5e0cf225bc2cf2cca5054b3298ec895f0edc2d14427a90a53740eb43e3865209cc10883b72b750f26178821104e610c419483b72b562094add434b90b60d2a1c7c85b0ef90dc64268c4486cf21345c7436585e208ac8a5435587b225621a5c85719390cd6210888486431ff466b84311a5d0b6e2ce8334858b17fc2fc8c4702b6312a151c74903ff0ca40ff429d8fd61bca148c70906cd09de2bf882a84b719844b5425990962602106d5150545081e3ea811283035c3c1624155883e233a0a8c001053905263228258827311040c040ef8016330a074c339001502f605e827681bf212caba40cf86ca30ea053c3db037d0056207821100290286a92955080ab05541444015876e0d2a003c007275e0a4400a4007802a599405080150892001c05385690e0e01540a289852bca0824a4a804d01d219ec0e040558142033400380a70e0e1c7400a8449130a038406d80eb0412023c02a40a78cc6001c05093af12a20c84053842724c5029e003801501424ebc1908951014d015624585cb274a0152053c1510242033422482090f06496c2ff97ed011e3c92050c007002a02662fe8449041a11241b88208802b005404c8007002a04842da817710da02842b997ec8143001c00a81210b6a16540bb85f12946029c43697092bfa036c2a997ed01d606e40dd874b008e0eccb9c831d0142227204cd6790241005604c800701be5794c07933f07e604e41fb83f1028a195c1aa825b275e081c0f38015009a010416d85cb10221f5c3ed880d2e720c7410a80cf0aa61ee206fc21f0133026407780df0ade07cc60340df83e603bc04c80cd000e037cc4886a30292023c2458055038258242e5423b8ade31a2077c1f301de08ec38e8bff000e0f6c20983e3071d08ee0fe8c0281df07cc003825b0e3a037c21d83db2a7a0c64bcc800b07e6101c2ad80ef07c608ea185c35d0d45037e04c81fd189257344c5409983e6037c12d8007013215a42b9830b1809026638e8bff03fa300c20983db01320e3e0778c0481bf07cc12d80df000e1c741c7856908760f6ca9e8099063200a4a08850b1056157c162873912fa07921c7c0df04b61c7421d83db2a7a0c64bcc800b07e6101c2ad80ef0476026621d8098847730e460c8211047503be31f865d0bfe03bc312866e84770edc115823a81bf096c06f81f30ae615a400381fd188e0c2e28585fd1056157c257802a81bf1c741858721081e07cc003825b03fa4d7c31f80df015217fc4d997ed13461624295430b83e6209a12dc0070cc60c2c12d83550e7e109c1c783c903fa32721e4c73f071e12dc2b783c8896f07f46af438f8aee4c640fe838f09131c8c64a4427a67e0fc40a2858f0412122c04781e70b9607042a988110da10e3e2bb872526310c2e10f825b83e60e3c32e842708764ebc9af81e7188a30043c88c1501a60c2c12d4427871e1c849d7935f182a30044718790871f07cc1c74409a246496c2ec924c876b0c7c22f438fa75e639c3fa872086e3052424785ca83ff0edc6764027881207fa003c007004e087c1b893af059e0e3c1da95cd03fa325a1dac1fd1ab10dc69d7800b000e009c10f8611059e048432e85f92cca07f43e2837e804f001c6d68007004e0af600b8120804f009c1b893af057a0e3c005935f076a325c647840d05fe07fa1dac1fd2b9a35621c7c1fd199d0af665b8d952b9a33a2013c007071e0dc49d782bd0242001c00bd5fd02ee1d3400b81410962009a15ed35f001607f415e856f2aee26849a58dad0bbd0af600585f905790e3e1b881fd071e59e4b84895a871f07f41b88007024219742fc93af00160dfc2b78dad1ac10dc610f8006854f10b42178c228153314ca808c36800f4ebc00380a905235ec4c734007800e0a4434d81f318c24ebcae68c1c852307cc00381fd275e002c14882a72cf20e3c6318c770ade0af632f837e854f312460195cd182d0a469d781fd000e606c14882a70cba002c2b787b6854f10ec634935f03ca1de461d42918bf21c84624856f26be037a0ffc3b5066d001e31f81f3000d02663868488800f1c7404c898526be18440698007185a302461e8c6b081e1d9c194865d03fe19a4a9e80d105de60f43a28c1d0d3209cc2188c6f054e114477541ff981207fcbd88c6e83ff15dc15e4007813218441c780072f6202a638e84270151001ec7686110242164c32e94c102da05844c2871d104e001c4d089a70fa60dfc49589230b5e15a43778475097a07bc24e97ed011e140204cc71d013230b46048c710ece59e463581ff18de0a4433485ff18ae1624bc44291981259e4635843b0cbe1c7461693af26be))))) (q (q (q (ReplayFast.packedGroup 6 0xc0e0038cda8603001c65242ff840e4d4217ec5811a1d0bde4278d6685d70294c2542cf8fe24622162c84700a21ab215ec4952602011c79442bb9042208c03242a9800e334c0f88c208547001c62081f11a550a0e003903c850301c424c427d800e31ec0f88d7284cf40ac0e390e484c3001c64887eb1971095e4079170847726848528c148443213c63e421f827e0af2103c785057507f629a930083f7098438281fb139e135496641fb89c260d20fcc0071936084468241f5800e5af20f9c007060e326a0adc6432fa1051601282da827f4ebc05541318826114c2e0861d050104a646680148213104c324872b2f6a0fac45e40c384424224a6c9485055211ac797903504aa41f2055d533000e02ac06180ef20164d9c670863926be04c41c282831992334c6408cef0fd65acc206872b0cc2213c461883c818736b49af812907b2402c1c293670c720a0c0a2813f081a0bfc084884f01860546bbb882c828b001c8058d5d04fa326a094c007015634140748d1f109e007464495cd043e344208cc0072d9102aea9980aa816f64143928723195502ae00380ab1b5a334c9af8cc901d233bc42780272a020c244d98c8113464edcabb8ce48157001c05b82ff01d24d7c00e812901560fa46d48d41109e009a055c2ff085a046400384131a9636746d48cbd065205140554129803a4d7c07480b70fa6087c17f81090233213c01380c28213001c6ce97c7197903a6b32800a8187001c69e95cd192102de003800b1b5a59946b98435016e4d7c695801d19360bd418a40b7800e007464d95cd043e3572055c2730c921cac05a97b50d424f343e688bb0c4e110c2e54023800e008a054c725091102660038c811992018e18395a280470844648400b8232001e0fe81f3000e008c05493af03f2002c5b380e9013202ac03182cd11fe08442bf9411001219a48da40ab80c62dc4ae682cd11fd026604c8b7b0cbe03a41f08b670c7e018c5bc82592ae2238c2bb8b71136626e447f89a3124e0bf433781210bfe20042bd8b6e8153008c003945280474ebc011800703f20d6c00580a9083e02ac090843b016e04a40fd8109018504a621d80ab0242107c031856f074607945ef81610d96566c5dd4109887602ac090841f00c607ec1d18bdf2b9a1a7c5c340b7815202640318ba317ce573434f8b8e815307e41ad81090242002c209843b083e081c0fd80a9016e030e1d18b9a816f0424090865d0876107c1d18bdf12de2fb2054c09907462fba011c007004602dc05481f902524d042b480c30cbe018c4c3810b01ea15cc13987e1178a1d1428583332be904a60fc89a4816f001c011800b015204a40fc800704ce1dcc0318151016e2f220a8c0070186197c03185a103f60dfc0909743318904a600380c30132018c17e812103f207ec5e4863d0a1a0bac5db40c3813207e45e840a9800e008c0058413059e02a49a081f9000e261c4718bce8153197c00381f9178e2e544b78bce800f4ebc0548063000e0544a9f823b0016018c00382c5025215cc2bb864118ba31bc35180c302b504a6005823b00c6001c21d82fd02424d7c0fa8c1506520edc09441f584764d7c00582c500c6001c17e8121054607d43c882eb0e2d07d6031800708d218fc17e81210016197411d8413067210ec20e82590e920c0c0fa945910c217fc4d989b70e32268c438882d0f321f3437e83db2a9a20640ff8c3b1872142c32a84852d1e095c2a495af29790a8e63782a318790b16031800705fa04840fd95770aee26849af934b05ed08ee005833900c6001c17e81210132308c11d81fb18e20f6c9af8469188a08ac1db91e30bfe0c2c62f423b80c6001c04c856904760b1439b831b10921a8a17bc7170f2102a69d7815100c6002c60b809918a6001c17e812126be30dc05482eb8fd626d446b84ae859f07e404c815117a10b1604c868682ab195413b93d12b0a0bac2478029040502de2858659179e15fc13b80b72bea00a410180c1094d0426b3c81548207109423c937681331a3c084810328a659940fe81f3020604249d78099182d07ee32e80630f6d02660318103021231442bb80070c22048432e8449041207ec62480990186312c162837e83f7018c4c280d32d320f7a084c1fd02120bf40558659089253044c280730ffe05fc0fd91ad059e165421b42cf80c6001c19c93ed0aaa5072084c103089205444c2807301b604241d18693084a099c060822284cf018c0fc89c9130d042608181212cca26140a8865d103e198c00d82670cb24d0428584670446042424b95b3018216fc371986084cf018c0fc820706fe2f220a8c063003a001a055c06301560bf40034103a75a07e4081826700160ce421e95db09561c4c180803705fa107421e80632982117ca2b839f02a20f9a133d54b02070b3c031800707ca040c03180070c7e23fc17b85770d321d14a0b410380c6001cbd881f316f1018e347833d00c6227c031833d020607e43ca410387b65be4031833d03e60fb2031c33d00c6040c0fc826682830bd4b444103a75e0dc4081801d864204d43728141003a11e2190c5e504120fe421281d50eb207620a0c141026a1b940f780ac862b09cc2078339063a08ac1db821107de393ca4b8e6282070cf41b880630206181c17a935f0a8607f413986670cda103c190832906ce0c543e997b5043e) (ReplayFast.packedGroup 6 0xace0bb87e704860c54ba583852c0657f4afd87770c4a036c07083f907e20fec11582b301d60b5c38684ad0b06121c48c81b52e3d0b5e2fc95fd0a9205dc2bd961b01120b5c3e98f87101a20448a285f50aa607ea159c1b92b92113c8ab84b105650c560bb80bd0ef5021eb0184a306ce189404381772e120e141f78467062a21d42a4431583ea10cc18a43ef810e05dc3f385890a921a1c1f745898b9e0f643ee827887df23d42bd808702ee1f9c121862501125c2419c801d0886070c209838509460d9c21987770cde08acbc091d507de47244128271295a475c1f89816810f18942da97430af6021c2a385490772026c1ee8f8d03e65d2c33742ad88261f4c09382ac8a8f5d0c2bd85cf02be4ebc3c9842302320e441c284670a7616bc4a182048a7702d439597030d41132639a88968947126cb32857889371dcc0054465883e131c7f04449801262bcc428f7e883f0f3c20084dd098a3f2a200c4e109be14ea1e7c6f12f7e138c26692ea879318ac33941a7834e3db21cdc7bb29062e9a1b6c3f12e2d098e1b686d704c61e021c9d2dd06d61b1c24d438f878e0efc692437f8c4a0d9c34085f886db1b5c1b684d5097a3f2a1b6cfbb09924af21adc39b2b4d04a61ad8d5f000a319c094836383d6044a1adc12903ee044a094c35b025214dc112435b86fe04a411295d918ce07c46af41298252087c0f88c668253357c094935f1a7d04a60028c670c9a104421d837f29e2551c6c9841d02561f4c65780b1039a04a4447435791a612ba193c32732363e52193c32709b2133491f425b8b26096a178c07304190b860f882ca85ab07ac165c2d51822112433a8651180e0b2c60793af04b22ff216ac38d08910b2eabd844881870ac406142c9882a563c14742b18632002a02ac891111e22e446680548187001406140efa8760f3c1f983bc8187002c07797b1018503be1d181eb2cf2197a061c3a50186547c1e883f3077a0752061c65d01de0ca41db838f067a1fac005831b0cc608441d180b1082a19340f5865f01860f6c232902323060334c5995d1056222f48c0846b10161c641ab8f6f00564622158c3db00160c6c3e698c9046a1eac41298fd31f508d61ed881c84131e6cb1441d5874607ac32f41b18ff602c463441958c761c943958d9e82971fac8234001880200041b14143881e09cc178821105920a2204cc3b906521f4ca8e400f859a002a002c00f000a59e41ad8113032a580c1c9841f0286002cac683c90bca198c05a872b01320e940774099824e0262007c143000a10ec9bf891b0362052c1c9835b03aa0db40ca84532c06122415b9679022607941d2800f0aee021411581271e8507561c98005032a114cb018489087607940b0967906b6044c20f81d51312047c2bb83b90652104c3e9834d1192234c11a41b1808601043a3414b874a0bd4139841f000a0d6c9bf96b50c560adcb3c8113032a10ec03996030726002c22f96f90bee5de41709743010a052c0d8822b0c7e17fc251864083633c8c7b280b5042215ca0a5c36d001602140a581ab835608ac0d08f428357189c30485fe82973db43d588111fcd0016090813f2b36621cb5081430296107c1ad88f9000a07520a1c3930285052eacd8121027e10ec4b481e4828f06ac0d48fb0800b10ec9bf800503c9050e34f800a809f174422085b503ca079c039816102fa034c0f7815f084a5dec31e84790a9217e400d81d5024e164caf782d50292013c38c95db123e0ac41598367117e24ac17782710cc210d41658835269904de9a0815e823714942c985490fa61cdc3b985b70b6611d42fd857b0c36162438685472de2151443b9325053e1c9c487868f02d502f609b814b028e050c182820902e608c4afe83fd017a144c0d8865b0c6e046cad988168d5b59941b3449b80a2126a1e1c38504561892121c2430786055a353c40d2acd1a6e19883d92c191a66221884f086d1a4e27d804729e5183e0d2866a842f16ac10b88990c1d150e9d793fe85fb193c35342258a860bf461983931a0e08940fb8bb285fb08940f58bb2844b1a4c68b86991a0e59e468d85430876087c61986750cf2194468980b32a8e107439f8225019a41dc2fd82fc8d33087c0f88c328d2753c42a14007800e6132089c0070225071600381c48d1f001c3e74687800e607a33dc0072e6919be00397a08cdb001cbd9466b800e503a334c007157d199e0038b8a8cc7001c640465f800e2e7a307c0070c1d184e00386128c1b001c3064615800e185232ec0071991190e0038c408c83001c67b463f800e34f2313c0071a6d18960038d2a8c3b001c6bf4607800e3642302c00717d517fe0038d408bf3001c6b245e5800e33922f1c0071b0917060038c728b6b001c5e645af800e35722bdc0071aa515e60038d708aef001c6444573800e34422b7c0071761156e0038d148a93001c6824543800e347229ac0071a3d14ae0038bf08a1b001c5df44e7800e2fe2253c00716ed123e0038bd88913001c6484485800e32b2233c0071935114e0038cb28893001c6064443800e313a21bc00718f50fb60038c5a87d3001c63243e5800e30c21f0c00718d90f7e00385788793001c67043a3800e30821c7c00719d50e160038cd286ff001c6cd4371800e31e21b3c0071ae50cf60038cee8667001c65e4321800e3632185c0071a19)) (q (ReplayFast.packedGroup 6 0x4f60fb81eb0a7904e61328239034d045632793e4813b5184032407780ee0194317867480ef019423681e703ca0fd406d80c100ee04549d780170226031416681e52c06101431585ef1292117c22e839f013a115416f802d034d0456032846d03ce079406d80c100ee4ebc062945f0b0a0ed2062c67500c9030632986df2d6d01de032946100ca161403b83f52c06101400b846d0226026c0cf81150ad901de03283f52c064ebc202846d002e0b6404d83dd05be0d4cc6594610b0a0c8c03b880f010501de132807728d1020ea4d867480ef21ac4a84065a75e002c00b9743001e001403281130106030432b814f018a04e42ae81e3002e002cba180c1001e001403281130cae053c062842500ee20fa09cc00f084a18ac03b883f0be103060058083002e0194089974300ee003c00280ad05fe053c06284250182077409c84950f6a02e409e81412fc218dc017859b096a08543848156828318c42ab85f0827b003c03b842503ba0ff431a81848107005c032811300165d0c03b800f000a0504041863307fa18d409e93c7030a0bfc062418580ee003c06087b530de082a0a0c01700ca044c0059743001e001405686570355032e0658385086a0d9a065c42f085a0cf2041c077001e05040ea81d700ca18dc28980cb009a005c0059743001e01dc04181870226001405685c70309020e00780770105032e03b800f019603dc0ee83f307e2572410541d580ee20dc0074157813608f20a0c077001e18c42ce8141084a03040ee81ef2bd211e20a0c01700ca044c007800500165d0c2ca814f018b07dc0ea40c1884a611a032c00b001e001428586590afe5cc4060863700ca166c1bd96fa8183003c32c850b001601dc3198821278e02ec06080f730de0812032c00b0eba1d5c2bf800f0cb2142cbf086370b36031c0328157040901de00b80ad00ee0504062844107e2003c131800503c6090c4a1822284c711041f89865000a03dc4a18243830a044a0a0c0170281031600b80c502835d0c00540c5818a005c0078005029e123a062c00b02820144021800f000a0314c3b82650e061c2403282150a22159c99e80e30f5e19bc19340c58282010c02482430112031479581011fad031600780050282010c0288017048607ec056804904c6038c3378077051a13444888f290f560c740628fdb022614843048606851b0504024805100863edc0808f2684c759b41ee867b2166413c26884df1f45090e2a981e6847b0f7433d85c483ab0e142fc85af0a76119a0d5d603030b053c0fb85490bf216bc312832907720ab20a7c1f70af5050600b80ad00ee61944c6413d8052207c049c2430af501de007814f027a07bc32b80770e61003eb018315002e0d2c20980932da2003c0c2832903560f841f485950016599421b84332e864ebc4a483ed074615ac0a0831b0855050617882cb0e5605020d5c01701260d8a0c2c0170565003e00b83150696024c08981272da2104c15981eb001e0264165872b07d1024e00580172e1e061404981d4830b02b42bf831508760c6c39b88490605024e18a843b03ca0bec15d857f2e1e0d2c056801702fe0a34057809310ba52040f7804d0082121c0ac8413030a1e94131848f03d60fb20c2c3e3064e0b6c1f64093851a061418a834b015a005c15d97b10cda5c3c256823d012606aa16dc1c3025632ec8788f4521e6222c26f82da87c7181430e8007107106ae0ac841303550a3614683152f6219b415d857f2e1e0d2c05680170a8a0fbc25683e287df15fc146854502fe2174a4081ef092261dc10a43e382b2104c11e89b103570fbc3e981ab094e143433381c307c506ae003808503563d2a1f7c60503d60f82146c315002e0aec146857f06f6166ca8c83890a7e0fbc25684112bea1e8404d80fa882312b40568017062a10ec06d81e502b203dcacf881487df61dc1bd428d90420a341bdc73310fa031a146c62f08761d6c146804d28ea079a15dc57f0a1659642fe827710ba12cc24682ba86e30b54333434b815a005c2b781eb07c90c5600b815e860707940bf8842824b04942ad42f1816602d416542db86060c041a5862685af07dc0af82f1022502b61d280ac8567190c0f5850c852310dc0f584e6843b1c94425837b105d02b600b815f02ee0e4410e814d046207bc0c280f703ce083428980ad07fa044c0e881f70c6e126c2f58e552dc615e42c181fd01261e8c132857a843b005c0af96830016196408981f70a8d05dea8a815e82af124444440eb910e06da043c1f10c85005eafe808702ee06fc0dd804301b605cc16d830501c203ac00b961a828710440e1827301620d644458cba810f59e4b8483b307a60f640bb8087294617cc41d80172bce08c428795fb07f61d7c2fa95fd0aa6523c2cd894f0cde055c0f883850a9218942fc849b065204ac2bc82b308ce02c40a1415787a60e8c32183e107da08ac044815724163e0408080412061055e0ab8f7f23e606d42d490e682af15d42b584dd09a20dc41f491f70522472a043c1772bfa021c33a86790c56218a043c0172bfa203c3fc9709129e0f4c30881772cf2055c005821d063a002cb8496790cde09f415482a30456476c427808682af1f9c2a9855d00161ec43dc81570639090e4278320843b57ec1fe95fd02ee1f9c12185f50be261dc407880d0c5609e43f4850f0439) (q (ReplayFast.packedGroup 6 0x21644278c5d02ae317a0b0c44b05b205840becc5f002b0fb400a862118a9058622582d926be024c20683bb08960b649af8093061a0cda00ac15718ba0054623840d10b20c4c3324015a9e2315c0b089a7119a576c04995d5087a551c614841d0fa60054165416182ae317447d8723188e1aa4aea8c2882af055caf18c5882af17443aa40938c4e18840498d23000a30e40f58bb9087655240498d23000a30e40ab8d391a621c8c2b880b326fe1cfc066906f0aaa4ebca0b9081198e1d2469d41578126348c3138005187207ac5dc843b059a162cadf94f1191a34c467994fb1a65024e0fb81f11772087c61c407989261ef424a4075872a01e4a6b80750df61be437a97ac804b0094211820d31320afa03ac2b900ea0e5403c871506fa5024ad34075855e01d42838157072a01e41148161076619e42f1862706420a7404987152b4e0ac43dc800a80eb0e540d9981d00e9055e157839509760de408440918122026c03884fe829b09bc46c4143aa7e002a09dc4350a2e210209cc0c308c104668b5882522dd0376321822b0745013e0af8177009e0ba422282d7088a108c312800f0b6a046423381db2d06191420b80af023e053409d83ad0b62178406e836709ca006c0c4807906fe16ec12d8745125a0bb49d0892104e2214c147404f8272044c0fb838502be07dc08c862500ca599427283670cf608ac027413982be0834afb801f0afe142c118806504465f4c2b0412785f60e8a08ec0170241046e1708466821b53fc459410381320a8c154831d045640aca9295d12b4e40ec82385dd203503de1f081f10bf103ae2d781f107d10316032812081330c340f9407385e20314242404f8b764e7cb9d404b800a0b2a018c00507c9003e31c800b001e195c32c85f90b5e087c2da966506ce00c42a48413024e013c222890103ca012c31282e30132149438c872b02fe119c18b81028097580c025852510be119a027c5f90a9216d403986252c061494af7804f0e56119a027d6030a4a013c1c2407385c6019429240318016003c10f966506ce16d432c86570bf218bc3158423275e0e14075977b021a189403983f901ee0e4409d811d0a4a058401840f78c5e108cbbd810d0c4a0e14b3283670b6a195c2fc81ef03c618640b080f70a4a00c62dd87eb126a23740184073aef6079c03981ef2ef6108c012832f02760afc348829b052e0a54040836b10221eca086c4412d2e07940be876a81d70e142d7846703ea1a84139806511665ed4292892b0f9a16ec3128441079a079cbea878a801f003c31280cba6be057a007c00b0c7218b4315815f019619541aa85af001e1f8cb34948f06ce1fac292400f8a92057c007846701c25d2c1c240e18652110c0598419038610c425788d511b222344d1886510f6073417d822b056e0dbc03286ad0a4a07fc3a282c101d615942b1855f01c207843d887b90e320a941509867068e407a075c5690b060434044857a8197057c0058139088618e432d85f900ca599435693af0a4a032c3f583850b26053c08d814307d619bc075822b02c2055c3a2851730a1055eafa885d01a612742e688b50bcd050e9d79665019604e49d7838500ca14943f5822b01d60584ad6838b0e8a236c42e892f2e5103ae31581e303ca5e4418280db07f20fc40db844f01d5046e2a483290256050c233811b06ae247a0a7c3b307b2152419488e72ba6168a09cc0652cca14943308366826743d43c490f682130f3c20f840108ca3f2205ad4f102b1021ea62916880ab1944a8c400f843e0a0c084805504220c24be5821f001e01540f88211081e22dc04388cd07c202d41a4832926be190a05ac2110a2a09fc06680b502650426007805504220c2408440879166234c10f800f00aa0844184851504fe033405a81cf2042408c192831d07a6021cb8496730ec604840b0984304f904ce2d685ab204e263c82d405584fe087c00780b503f207cc221864b00aa04ac2fc81cf043e02d413f81f903e6145406698a12041015620780550399003e05a827f001e087c0a7840f027207e40f984430c9604cc0e6889111725f2a099c34502665f2a09cc00f043e04e20a7c00f043e0a0a09cc3c10505003e450800f0776052c151400f9142003c09c814b82ea59cc403413984fe228424d85790a2a033405a81393142228415181f3019a1a5434e96650a4a0d9c404814a827309fc0f980b5275e0c743959042818b02d405883e8818309fc0d8409d813a068c0c98f20813b40240cc8f1e810702743b0407780ca636c032807703be17c4315867480ef01dc48d807703d2159a03bc06528c2580c00993af018a4efc03280770b0a03441fa80c1002e11b404181392a6601941fa8141802e0b6209cc4070226001420d841d02b2048c066813902820bc4b2a41418e7e40548099011016e07ac2d28c5d183205043c79018828331741658c39043a317a09cc11304721dbc02381a68107020c00b806507ea026a041d60300264ebc06293bf00ca16141fa801708da04e404140c590060312060c07707ee019408a81e70a9e51f204ec95300a2632a03bc1e700ca02742c2858103ca05fc0c38077080611b400b80db01c607bc2a780c1022a020ca32809b028204e609c8051005a099209cc113033e203c09c414181c6519400b811305b20e9422e845f02b2203c18f8293034d) (ReplayFast.packedGroup 6 0x1cc1f48769038622cca7f935f0c7d0b66abd80c285af160425684fe8597106c1ea95a48557106420b82ca84cf1f0430541b587b6025a0cac5f30ce901e6023807882c3265427783c90be104c68d79199040a4632095c62d0ce9037e9229251040a4992067d243044648fa04bc14f0366078c0f283f1019e194c04b86212d69033e0da81b3029e078c06782d70366053c0f2844507f60fc4022804102560aacb9c80de825755ec19140df87b201140d9814f03ca0fc402083fb0556111400b81210c424d7cb5281610329033e0da81b3029e4d7c0f284452d4a10a41fd83f129820eccabd832301be0b6402280410556188400b830d0e7e0484095819504ce43dc8b581c7068e0b2c067884f0261065681f901b032a17642ed880f22f2495a16cc14f0366078c0da82d785ae5c02133c1f105e227020cad02b05ca4082095c73f032a021c82140df829e4d7c0d981e5088a5a940f194c1036a037c6978c5319ae20a4115957b06464394133812b0082513c6b4948b2e01037e0a781b303ca11141fd83f103c6530416c970122ae0104310957b06460aacb9c841306460aac16f80df0b2231fa06fc591192a327414580de85bf312460b8c510a7a185c16542d9829e06cc0da808f05af07941fc98ab2dfe08c20a7c3d3018903868e891cd040a472a062c0c505ae0f6c070846705b25a941c2831d07b207e4844836481c30b7c0708317001503861ec82d7018a0f6c2a482df06460e140d9800f003a53041b384430c9a06d40f1806501b60484a5687eb07f20fc41fd814f0bf2554c258844f02e6455c02389290a72507431880e101d50b7e16f83db018a06cc0da93af2d4a0f0c73290e507b2087c2a48443038e04ac81585f90082078c101944e85bf0f6c16dd3af0cdd0b660d9967285af03141ed8624818b112c10f82a305ae0c3422581b3298209f416c8027804e031216cc1f107b20f9216bc44b109e0b5c10f827c85af06cca6042c189761c0215fc4bb0c250aee25d8480856312ec23e42ad897650a2154c4bb0c190a9625d8614854312ec254429d8976129214dc4bb07bd00562748014852f136400a42938dfe0052147c4db00290a3626b80148113022400a428b8ad60052138c575002909be26a801484cb134c00a426389be005212dc6030029090e2fd8014847b133c00a4229899a0052111c4cb002908762638014842b131400a420d89860052105c4c10029081625f801483ff12f400a41fb894200520fac49f002907be271801483d3138400a40c189ba0052043c7fb0181009684a8086803f007c01241878dda061a055c2b7015500061fb800083c31b04349402b8a9600aa0efc4170515077636086aa83af134400a41438c120052051c0a30bb2175c894411ba242028c2ed9256815b046c09f80ad0241046e29b811b0a6e050c29b80eb0e565b440eb807305ea09ccbe1800b0f9a0f64bde412d81b604b20ebc7ef07b2075c00a81dd269203ac07b853b02850776c1c81d700e603341d2801501d603dc2b584770e5641643f9905e83af0b2c0f8853708cd0756a2e867281830304658416186d205820e7c30d06220bec66a41b78382067c08941b1a7f60082092c1b90249064e46881b10326068c7ad41b1a20e434c0cc8f48835707ec2848014834f1464094418980e2153408a8498830f13c4b1941858eca08fa063c941018d022e04580148213141c08480148307060c2208013003e082a0bec265002905461c281f70cbd050e9d782a8828311dc00a413984d61da49d088ac821b423c3c39022812712242578576802b04340be857b002a0e346ab401582fa04342bd94f1021a05f42bd8185002a353c32381411aa210640a1935f012604e40c48150827305f4086857b0286061400a84191a9e05046a886610f9a1f4c67e83d90272324cb7983ff1996069c6a6896f030d069e086817d0c4215ea09cc17d021a15ec09c817d021a15ec0a1935f012605046a883b10313212c0c3c6790b0a35520a1c10d030a0b620a0c10d030a050209cc6211a99043609c8185002a04340f5848e827304340bf818503d60052086c10d0cf21614c76410d801610ecadf830b030a00540a18415038602c41ed873d2f3204e41f9827304220ef43b4810d0125050e0a18300830b05f4a9980050af505f60c2801708960b640fb818702f906160be844b030a0b640fb81878e36044a0c2c121027e07c400a417f8c42044a0bec1f102fa087c00a417d83ee123a0b0c2f11855055e1788c61016232aa0a4c09d2025049643f811282470efc6784063878e0f142a44007800e129c2b7812b0c09001e003812507c900561f6801500c6058462f406387da05f45b781571852104c0318c592bb653c40498c5702460ca41dc81490fa655aa0bec17d07da00540b0c84b2af631720abc157074a311a00ac157188e05841f6806318b2005462f818516de4d7c04995011366268cabb817e830b0fb40318c5908c605fea788c56802b055c62383ed26fe018c62c9417002a2dbc23182fd18ad018e1f68157188e4dfc031839718bd018e0ab8c4707da580c049843b2cf205fc42594f10cea317432884b9074a31541658c2902460bc4395806282ff055c62383ed2c06024cb3c8b6f26fe00a40bf8c570c9e16543b8947c82ff055c623868302c30e9461441578896050462c83ed02c2)))) (q (q (ReplayFast.packedGroup 6 0xbe03390210082004402b800900e625e403589af024202940a2802e80cf015c13d4055a7920afa012c2a527260ac2008c0570ba205ac035805522be06d4a5a805700aa457c008911700ea452c2e8816b00ce00948b186e10125009602b85d102d600240399161004a4084033916309ea157409a916880cf015409c915e804b01548af81b500ae17444d7816a802301cc8b385d922c613d48b484ef22c201548af93e105a2452c36d80570ba200240b5855d004a06d403580111296408202ac0570ba205ac035800900e6459c484805522c613d4277855d22d245848b680250d62183c36a80110582436c81089650086029448e802f022e434414d81d10a2a612a02ad1670bb2445c1d980570ba205ac004890900ce515c09f80b7079201a402a82ea816f459c2ec911700e6175c8b8837d01860d42033d1670bb2445c4ab90db034a015c2e8816b00d601cc033916909f645842d480b71296044cc17867f0c0902de02b85d102d60024039816f089e0294034c1012041019e8b385d9222e175c8b8837d1335015e039916709fa13cc27c916922c6458402b915f0c1e436c03385d912ae445a033d16700e613f48b4805722be13e48b084f322c61b64129914b0c1e436c021893f12ae062c88b82bf00ce043202bc05721b601cc2799163016e035403984f322c606d402b806921b503568b385d10bb2062202bc073036a015c2c381130342459a05bc073036a015c2c3811322ce02dc0d090da816f01cc279916301aa06d4034c4fd22d21b6427c916122ce010c49f914b00d20a8448293c9055216842d380b68313595c88b405780e606d427c916109e6458c27e91690272015c00587730e9d015e03984fd22d213cc8b186d909f245848b3896312c24e9ca1388f30542436c02b9512827306d48b385d10bb204e406ad1670bae176406a91708273515c88b40b7a2de0d7c3144073a2ce01cc8b1822322d208148b093df042a00242bf800b22ce01cc8b1822322d208148b094f103c101ce8b3890902720024039857d0b0a05c48b0828d22d21bb4387813900121534039890922ce15f40b89161051a45a48bc81150b0a1af435f916b22de169c9cb8041039202da0b8c04702e101ce09c80090aa2154c03995f5001501ce484818922d2596c8b08139001206a42a680710932459c2c793970f520104021916b0392408486d852100e616a4c388606831301c40c49166835301c48b386ed22d2062614694a122c105c624982990d16062209cd1671212075c06091612cb645a209ac025002103e64349550817706a48b3407fa2ce08a403f9167017603e42ec911706fa452caa88251101e457a08fc80f22d10466083800881f301740c580f922cd0436a3b82a081f30afc49b9427053902ee0c580bb22cd03be2d3967b27260a9206ac399222d030e386800a817707148b840938aba45b2026c11922e5012e0f7829722d207748b040318352065c7b04023801a162c0f2400d83ca0c6c17780c300620ce405d8023001a0fac139967926be012c08f848901260edc11588d511b2232c45888e704d6114c03f86010111003605d935f001900aeb52953527d10036011803106720c6c18c800508d200340e180dd0872392c07c94851bc5003605d96790062104c061831b001a122408f843106525674257400d800a008c018841301860c64177800d01ba190c2188329076e53fcc3588ab11662304135876901ca0e1a006c00501860034bd8866c801b0c6c0f280310672104c06182ef004602c414488b329fe22ec4398cbb0bfe220432681cd0cd222dc45788bf01760cec1ac822f06560cfc0ef87190e521c7c0158689011204e4116800d01aa0f6c0868f68804702ec01880c303ca0c6c18c82112cf2012c32683db26be11a401183b7045647bc0778135009a047e3f182612cd20cca026c22b076e47ac194818b082612bc8f688d51016232c8f191e511ce0d343358453023e071c8ee802b205a0134b7b413584560edc20987190f42092441891e90666268441a835681df47bc3e6882523ce1eac11a40bb800a00c420983390186079418d82ef2f620a4421a80bb06e208442bf80c306e20bbca088009020203d416a82b301de0f4408640ef81de115ca8f40ef8012041c7b440bb878a199c25382730162193419d4031874a00c2055d1e1020240b2018c0ab006215ba055c0ef018602ac09081e527124e7405d8171211604d4017857f096a520403580a681df0c6c15580c303ca0c64177853707ca15dc0589679024215fc12e80f52f6214d412780ef0c81093e330967904e608ac3f585cd027623043a293a10d4647fc2c680130e32093a12ec1e50a6e0c6c2bb857f07ca02c418d94110876030c0c0935f03ce1904115902f0f0e0f6c12e42d584e6040407a82892b8a17320f2c3190636001406682d905e255ec06183a505aa0b84145843b0c921cac35088b3117624ac47585290a4e187c31181e520de1eac836828d20d507963d687af20f60194146820b03ca0e9c09042e1874a0c6418d8005019a0b64178957b01860b5438682ef2f8e1f34c64881d1026044c1e887e305c200c60f5803085c31a8445988d3095e0aca16ac2d50aee044c1ed80ef08d212dc24442df9e66053c85142d9aaf60b64089800503d60fa216cc2d9063655ec05684850ae609cc108840f000a) (q (ReplayFast.packedGroup 6 0x3ee07d92cf04524afa07dc297041a4bca074c26f04c64b3a06ed32103d24c42069c0d325aa4c441378fea81a7034c96582631f89034e0eb82971fbd02662fc81410b5d017602e815f01d20f9404c898501a64d7c32193af0746013406896690e8a1f8c25780dd1189026602e80fd009a0dbc21b805d0886019404c85c081d30174221815f275e0134403840d0c860eec07484370d3203ea07ec0cb0c8503ee19b80fa80bb0174acc843b037a4ebc1d180230c8611a409380dd23920f6c25380852f026074c1390e50342474207dc0650b81008e005802327010176011800a800f001c16680fa800f03ec003817f022600342bf85fd04ee0b72003c17f0cce00140bf8605094e191c05881130016003402e818d0c36197c38c827305ea0b241d2800680bb05fc005852b0c0a044c121805d2e1e197a02ec00b001a0bd421d805d037a001c87940fb82fe002a06fc0ef01bd03c62ae82b50a6103be0748985022619443bf867681bf05fc27340cf9f2a083492140c7845208147c740c581be033c105828d249d02b6220874081330a8c206884f0b910246056815e810707dc0af800f112501d60fb815f001e5a0a02ec43b000a06f40ac4041811602ea01dc04d00824ebc33797390d0a00ec03a81eb018d010602e80410b0219bc071866f013209d4177852c80bb0bbc041805d018a026202ec04105de020c0c280c500b9020e026804105de19bc0e797390e1a020caca858b049613241ee87d908420cc41c981ab0a46024206ac59704f1031e17d8b9481071c3411f97bd10361cd436682668083013416d8041018e03bc0418113011603fc08581f703d60af47db8883189605046244041809a03c4020817707b901060778041018e0352078c64f0ce603be17780f101dd03e640e935103ba254a078c58501060bbc33780992e92163a041c04d010604dc04c40d5820a042c7d340838b1601740e7827505de2382020c04d01aa1134020808306220bec1838bcf172a086c5c040ef80ba073c062c27511c1020e020844d018a194418883bf291a34b2020c04d0082044c22680c506220efc696808328f90106026811301160e3c06a83b3018e60e40204083809a044c045838f018a03541d980c70fba020c23f804181760efc02040bb828602ea041c7dd0fbe020c40e81210f52096c7f340d5861a0e6ca418122818f013404d40c5809a19ea061cff1051a3f1205dc1411f7102862a980a0816f02dc85d90c30416432a05bc0b721720a3486240b7840a088c85e40a59fd63fc41118fd4814354942a882e68127024c83a9067040a4172049c09320b6082c832409384460a3482b407f827e048203ac2fb182d019e0338223040a4b62033d31f04164b4a026c04d2af6019a026d5c3009901ce0599825109604a2033c2ef2a7a0b6a02ec30d06220c1c64e405986ce1fac3124057825e06ec0dc83cb018901567e98fe9040a3f0a026d3af039d012e65d938f11cd01061868d2680670c341888d66805f00bc044804c805f0024019964f0dda203c408802f00ae3e4c7cf8f9d03ae3e3c02088450f7e1ae435e834f0dda012c02a800b01f61e742ac8f9b0dba20d406396610fda1dbc7a289910b420d1c72b405784c6150c3964055a8fa0f241c497a88097150407d40418ba2176c03d8f568067010402a8229040a3e3c025803280ab0104114804d9f3220447d088251f3901060198f91052e48fc020804b8a661ea4b0e4041a4a6496440881ec806700cc7c98229249900ce10a82631f2100be7d0826324c500260178f670066457c004826922d10026019915f005e3d9c02a911700b2459c0cc804b22e24f840e2837722c6010415f84f1126e0024a688251032205a48a590db021e03f4078807d2042423402482c6809700cc8af802f1ece459c128914b009608a4c7191628097459c0178f6700aa445c0cc870d101645bc077800b22c213b48b1807f02fd01068b3802f1ece098c11482970012458c8b0919500e500ce0178f6722ce00cc0f7916900ae458c376826300125934408804c8067015488b802f1ece015c8b1916703320174017805722c6015488b803301f24f82019c02f1ece00cc86d805722c6015488b916703320afc49b94d100ce53e2019c05722c600bc7b38055222e459c0cc804b22d207bc02084eb22c200cc3588255229601f437d807527c20afc49c93a7055a1454b1b811280eb012c8b49167005e3d9c02a91170332015c8b181ef008213ac8b080ef101a45ba033c36f0141012e8b3802f1ece24240338263052e012c004916100d31b04028852f0b7a53ca033c05722c600bc7b38055222e459c0cc805d89da4584077834280af00bc7b38055222e01648b38199045217640e282bf22e224dca1382a10db2047a02ac02f1ece459c02b81ad00aa457a02bc02f1ece01d48b1807f22ce01a48b082970a02019c8b481130b0e030a02ac02f1ece01d48b1805d22ce01a48b0829700ce45a4157914b0dce024c150890500ae0152049c07522c6019c8b491670bae095a03ad167005e3d9c0349161052e019c8b484f1023101a60339169005e3d9c8b386c100d2098c114800922c6016c039c553204203948464069805e3d9c033916909ee0462033c02f1ece459c37e955104d20df402b915f22e20ae40e2916280af00bc05d8f668083002401781071ecd) (ReplayFast.packedGroup 6 0x3e5a04cc09901464c8414792d4823f048c96a811f1fd504ae63587eb187901c69328f95047a493a021c071008502ae055924524ca0a5c7cb411ba84a07dc62840f58076026a03cc14d00f103be3748019026e4ebc9e9401982361ba4345869707b604ac00d856d003203d42b380ef2c3a0b3c0af401982360f6c2b686e90d161a5c1ed81c106c206fc09580f50ace03bcb0e8019027d058e059847e82c307c4637415fa2ae04fe165836d2b7d046e3d780c681230584884407180e24a84102928480e31274105815e8087010c948403b80e200ec063407180da01c42f8862b0185010e940828d251d00ee0da803b00865c9a037c25f232d00ee037809509fa00ea037c06f01b224944ca406f808e01bc3678039023501be0f08973008e06d4048919922ee058c04a806f04a64542048c13f0122058e27c80c6812311d44b981b501224a3c0239701018242bc94681fd01ce413209fc1e112e6011c12f813f012a01bc0b1413f84be07844b9808d09f204fc08c817b1306058e1229202829f1abc4518232829b053c060814c829f053c10a81d72579053e0a792c682c30584102828d22050586880822321fd057e94182232501057610582052641055611192da82a321644258d60829f0814975414d80f2088c14692b88297251c92e40378d7e00dc40b414580ae499203cc079258a4aec10e92cc80f301e4974820b261901e60ff826525e1000603c8000827f0584000413b832a000209cc171000103e607c8000825704ac0004137a8c2000205ac0b50001045608a800082370754000411987920002083c3ab0001040e162800081ef116c00040f588da0002077c7d1000103aea78800081c3059400040df92ba000206cd47d000103563278000819f160400040cb8afa0002063c6790001030e33a8000817f19c400040bd8ca60002059c651000102ae0559243051e3e52055c1ef051a3e3a032c9c501bd0176131931c80b31884000404f8b0a000201dc2d7000100be1d4802f2efe3d8a017c1a30332435a015c55112e9009e282817c804724f41878dd2801b033c00680c7247d003606780c7052e3e42005c95f00264f5a002c119048a0382000c00100160034002805d03d654f4013400f83de4942000c00b000200bc011803b0036057c007804b0d0e4ebc1e1805900564724027831c80b300bc011800b0002006c0af804b275e0f0c343800f00ba053c02c85830a1218042838035091616bca9284490166041c07a8f23289e0b7a02cd3af00460164ade962d03c5016601780890036057c0a780230016000402593af07860e1400786252f023e0c7c080c1051a3dfc7bd87510f5a114401a81211f163e147b28059104a3e244068246809f006c01591e3239247940278089051a088c0608f7923ba477c8f080711329013e734858306ba02ac8f0829f01ea3dbc85a820305d5012e3ef83d90a3e5bcc2398334801f002c017870902ba1c3404486fd0036057c01186250076003c0008065275e04841c283c300b2012c2a48687029a12ba025c7090e06557c06a851e805f07dc0f88027043e0172013c04b0016008c07784e70a1a16d4427802f0cce0c2402780270add00be00580ef09ce16d4427800102261cdc01740b9979217e40f59533189502c61108c50815f49b492582971f4102b60f780c11f25028e0f7829725b502660618fea81234a440f09280810b15542a980768107005c0894081a272176c9854075831e4072031c0a51fd61dbc091405780ae075c146925c80af4904060924480970194003402f8afe0552011c01b26be008c0af40018002006c0af40018002087c07b802f043e032a017c21f00ba07c414182a30d0e0ca4007804b015e02cc05885af11fa119a000c01b00ba07c4000846701620244007815f009a599413e802f00ca04843308059275e0e141e1831d020609cc0c0850b0afe476409d8e650c6e1d14ad98599297d00be19683cb2bfe05d4403946d01b2015a000c01b02be052c00d815f07b24ebc00080bd02da06ea000c01b02be01740f8806507b2108400780bd00021a6c1798b2304f2125c38186370a26142c0b980eb043202cc0408f6f089e612c49d8099051614e482c401f9eee0024aa882451f1a00bc7ca401d8146046a00dd533000b006c00e80050076087c0fb81130016007c0278183044d007e002821f0226196433384270ade0844031401b803a00140f9801b001e007c0ed401b800a007410f85b503e6006c0e9801f88464ebc21381f9063a002200dc005003a07cc005818b010a020c03a9515003e01240279603015a006c18e8f952ef226bcafc4083800a00740f981f9290a018ec508008803b54cc9a0800500760074089813900c6020c05c80bf010a07dc21293af001e05440ec813700ca09b409083dd0c4a058c6e38f8d2ebe3d6414a835a827300149a08113010602e405f800b04da013a09bd81d12ae08c209ac1eb03ee3122097c271051604a2093d3d900f5048e0918229052e4b0a091cfd5040a3f1208fc20d25ed0466915922d040a48c2067c0cf249d045e79d82972199043e0f480e90ede4c72086c01309310416082810d044608f47f1410d9f9a07bc979410baa4a260c2f841059fda4c7411492f8820303f47f18fbd051a3fb207ec0fd259e07bc96b40fd851e0a5c98e40fb81f63f347f182051f79))) (q (ReplayFast.packedGroup 6 0x1861a0838304fe0c9202fd2bd007a009c3e39635008a480c97c832522ae025410086b5053e02dc0368093013e04ac290805e80af0ecc0138057051a088c12f8061230d015e02b806f0766009c030c0450509015e013809b04160ecc01396f7008a097c8c54053804e003600c809a800300640338323039e0004006404b8086012c12f825322a2082c8a7404b826209149089203040a47da012c323088e03ea011c0230336054a008c1ab009e0c8c0e780aa8013031c02780090f060272004c0090032044c00d804f025207ac4258c6880131e7ca0b400580b2001400086fd0012004400080ab1b8a04fc11c80011026638caa8401180020024002855303de014a004c0ad1f2a07a492d400580021bf4066800e800300040478008800300042b4800501fa15a402b8070801300042b481b5000a0404b7b8011004a00d400481b502025bdc27780010ad2001409b80df0cfa084a012c1b502025bdc0008569000a0044277804b00d606d4012837d06a2016496e4025800215a40da80051032016439d4001820200940028001036a033c0a24025800213e4277924d036a48bc002806b00c200940904061823206d49178005020258fc085814a804b496c2eb926106fa052a000c001019606d4002810101fa0512000c1b5000a0404000802524b649740a28223008e124c926868b0501009601281010209009600280c50aa2154c0008005018a0a04369897b075e0484080818b00d606cc0468061122603bc146802480c3491493890a924e6474c919926f06ea080403082c30466228c4528977010d02360338906810f1ad438886b30fca1d4a012d24504a6472a000c005020200ec000849d0189001608081b5000a5c9c090401d8ad2031a002c08d004a17448bc8067000a00740438408800b048c9af81cb0ba245e40da808d00da025402280050011023627e80c6804b019c02c812e8023006403381ab09fe025c046808f02020514008802521da43bc87a825304be002487286fb02ce1b2405a90f70266069a008c019093a00ec0908067012e48c492192651226097c37d801102ce1b2405a92670a321e240944025803206ac04b8101031603bc00c81ab012e0234080814509fe023c0c5814d248a00f42d48025054a146428d893924de41049d3963b05761aec004414d8202019c307825304be3a048e591612a4a4ffc37d816707421b242e59249016a491c2d583450f1208948d49904828b496c920925d245e183c8784101835e01aa077d22b246619ac87640cd819e0422053c5bd108d01aeb39806a8103020497b408789fa00fa035c1e300d64d7cb52801900ce0c8c04b80c70376543427e881d06c20d4200cc0c7019e006402c8086803354f405381b52cf245e401b80192135021e03380a72cf20484066807f028a154c07798e505e2021c094884b01d60a640ab8243020103be05381450aa659e403f82cf01de024a0a2c0a72cf201fc16781b5028a039c1d7881a828b029c077c0eb0531039e05b80e701250336a9e9679014e01fc0da94170956030cbac855108b20354059841d019a03bc14c80930aaa0512077c067011e0e0418f40a7820e016405383db103620740e081bf0b860ad401340a7814e019c1ed953d006e041c077870e814f029c27880c6814f1bb4b3c807b014d040608092f68293374c6e4828d1ba1051e6d588591ad102760a8812880eb02740a480751e55019e02780c680ab019c02a92c1051a4bea080c15d0201051607380b6825744dc146912e822f036437541058382011cb7b410182aa4b5207ec05901b20a62074c1eb01d103ee1928471064503a60958c7080bf017c08886c50905017602e810500ba019407d40838196044a032c6c101d6058c0614007800e0192034c06903b9017602e808308ea0402041c0c301d2154c02e811701da03a47fb855300ba02f40278475016a0e743f8895f08f64dfc05e813d010503a602e80e91fb6075c7f140e980ba0a5c137930e816b02cc065958480bb016405a805d1dfe3aec360834e80bb01742a680e9027e03f408a876f0277049c40940fd847225ec005877481d301742a980e901f9043e0df880f027503a607690be80bb017407e80e92591017607e80b5028a017408a876f2626098c087414581fa02d40a2805d801601720a2c62d01fa02d40a2805d80ba4c4a0a2c76f03ba0bfa07ec0b51f7a3fb46ea86c100b211fc24980d50026257c9f2854d017d02d605a8fbd1baa3f8c0608fdb01fa3fcc065813f804215349fd41278196153415a8115108e049207ecfe301823f6c0658fe301823f6c6ea86fd047203f406a85e90ee903f611c8f711fc603047ed8dd50dfa07f424a884708fe3cb40098f4f0d160d1c02782930eea04a4112932f21ba0bc205ac0b503de1bf407e897b0d4903f60f781e9261e3bc407e80d50ba903f60fe90770aa6039486640b58dfa03f202ac06725e900c6045813f1fd23f0c0eb8fdd00aa3fa40188fe91bb61bb40c58551024e013c05e8fff0b7e051c0d08f53016a0f5c09e413f80aa4f5c3b781dd0026257c06bc0d505fd015609f825b01ae051411480550ede090409041459fa6068c14b910503ba4b0209fc18b027e026c7f4413fa5ea083496981dd033a4432091c05927bd028e06a80b3260101c60a282652485003e03880a30452003a051cf910446) (q (ReplayFast.packedGroup 6 0x1bf43a280cf03560384047812d00d5009e08981eb001e314a008c0bd016604d400881128017030c059800b03ee044c0f880bd275e005c9af8121081a00b40138028805b07c447d82590475002e06180b3275e00b40058112805b02f4059813503d600ba005d3af018602cc005801726be0484016802f817a096460b402d84b216e4bbb8cc480570a9c3b686a680534ebc60d81f11999009e17c8c3a804b001496a402380e6004a010c0d501f1006606a8206801b00340838000801b03ac083801b003200341d28158801b0084006819e8043006401c401180163584007c0d130ba031a005c009043e31243268419001e26cc4d1882d0f9a019c094882f0152013407580c70f2e15a41ec800b2de61d241ff8ccc801f4d7c41985df0239002e0048067025226cc4db89a310e220b43cb87990f9a0f64c15400580021dbc010881c80030004002800b021203f403c400b807a032c9d78001000a013c007800b0226096c090847b004e004406b805100590046013847f28ce01da007c00f00221f0a009c53d10b202c2008c0e3001f0014000800f002206d4abc8085008e000a008c0cb000200140078043004e153c05380050002009c021800f0a9e06c40008005001e013c2aa80d1004e03ac23f881300220e640924011a8ce01dc235400f801e00bc007804f0106002e00280010032002a007d37f0316026c02780050002002e19181cf001d00160058013004a001404d80290aa6013c4bd80010046004401883dd0aa200ac237936b064900c62a9804f12f610fc2a880fb0055004e0098028804b00040058029000a026c090897b0196044c11c825b1ed9001600581b500fe0064014804f0002032c00287f109321a2c02d8031275e0c8a002c0290aa2032c0058121036a0f641e980190aa6013c4bd8001000a00c401280eb0132002400f8243028202247dc4031809a02aa002c0cb006a154400c8553009e25ec00280a1064a03ec1b69649120e0432002c01906460134002823680530164000800b007a045c0d5401d8012010400f400b818e002c009c55326fd002e00b849d01ea000402c81130016004c0d580bf01b200243e580a30042211c02e85ed0326147403a400b802e00042a6804f00b2044c24e80f508f600c400e8029001604fc2f6401d88f6127407a80590226013c2a680310116007406a8115040e008cc718812803b013c010801f1026050c6e8801c8063016404c80090116052405d8115003f051c42582f68003016400080eb0edd0006018801f275e000200fc03300620164033961d001206d409783d300361bb49b0870f0d8600ec4af85410fe2549400c8067009a022400f9423064a0c8c2a6855106da09d4bce403b802e00c2019c031036a002c00980eb00b21dbc08f86ed0aa657f403d4031818e019c04d880f00b2044c04580310052002c7f5814304b6048401d876f00c6154c9bf809b006602bc3e193d2807703549ec82408063203c033803100b2044c06180bd2cd204f2018c0590012026c089808b101e00c406383d10956006c075876f01764dfc04280e880730164089402f836a020a005c00b00d6026a016c0eb0929002e005801381a6004c016802f262a098c7f8402f83de03047ef402d81a6004c06e8fea8027036405f80b30edd002e009809900163fac990802d01964c8411e92f7005204fc409402d9fd608f497b80290aa61bdc0658127219e014c24c400b8026002c01680a503de08a497e402d813200a40658127047225ec1f3401d8196049c375400b803a004c04c800b005e176c09094a30072140c0fe805d005a032c010402d805e176c04c8103005900be7ff81ef266500b601681ef1ffa3dd47aa859f042d00b699891bb20fe44441438216803b004c04c8029001600bc8a2804504b60664090813b0149004e009849d00ca047a009c04f00260074090803f0101007601685f48027012c00581970076004c065801d27e1012e01d801325ee4fc40658045003900ee01d8feb25ee154c867804b12be032c029c01b0fe2039483c404b809e012c376804502f2013c029802d2659014e3768feb0fc6205c0299217049a1a340c380ae80a701f4b1b8082808b022c7f5403b8016012c0cb8045052e00ec027800b0242176c01f8ffe8097032c9eb4045809e002c02281210bb600fc973404580163f140cc803b8196007608781128017007489e80cb003a44f406791410016450c00e913d1c920a3411181ef226a44e409c8f628017007489e800b09fa4f7c89a9141040a44e4022803b22f1002e00e913d019e3d8c7249141052e08a489a91390ede002c06a976a808b026c72491411ec60a5c0f79135228601a4017808280873bbc6e8823d1d99000e013809b000601e403f802701e603fc05b809301960baa001c027007a010c0018101013500f60da809a800701e40298121018a013c1d980570122000c97881fb03ea00f403c8053004e031402783230096602c16980e6807b4b3401e80270f8e01149088323064a455c04a8201056e0a7c05b806d0126027c89f811106e6053a001c057012201e40298121004e03141218003040a1764898806d00aa45f4098405580f203140298057012204841218003040a176489885d700aa0ecc107837d0095000e013804f257a017c098834100c2226c9c894e9025601b400191890125) (ReplayFast.packedGroup 4 0x2c02c800d001e006c08380110006005c00080050172044c0a18009002600740a0890320b50006000805900320082001c0eb001a048400880590036001400180150012004c00f81410486416c00380c303c60ad4bb9400780b20014006800101ee513c00e80490382001a00ac059000a003409080110002006c40d88170dfa1f340048013003e00540a0824301b6416c064984b009206da00ac0230012004c00f81410486056c00a90ba80070164002800d0242004401180010036000c37e80090026007c0a08243258a155485d8025102e1f340ad8015921603b400a40258aaa4ebc0f384410049000e00880010006206c7b586f7056a15749b988088023000402c847b01a259a43fb840b01e200dc4b680050005003e005800f001a006c0f88010803b019c00e402580ce52e200fc067003d001e03380068047019c097401380ce008a008c0670025002e006800b018600940088067017a02cc08d8112804b019c06a80bd02c2359a008c067002e04840598129020e050412180d501660092005c0c30c7202f4059800b002207c40fb83130226003c63493af26be1c8c01540118016030c06a8639017a02cc008800f004e15c462998251ad21c8c20c85d3009a08249a784750282)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39901 : (runProg 6 (evenMask 217) (s39901,get4 s39901 0) p39901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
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
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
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
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [12] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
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
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h62 h72 h79 h80 h84 h103 h108 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s39901 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3032 124),Z6887,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4119,(R Z7598 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1495 93),Z5090,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2249,Z6116,Z2249,Z2249⟩⟩,⟨⟨(R u20 (R u8 Z147 8) 20),Z3417,Z7027,(R u20 (R u8 Z147 8) 20)⟩,⟨Z1102,Z4402,Z7688,Z1102⟩,⟨Z1736,Z5426,Z1736,Z1736⟩,⟨(R u49 Z2495 49),Z6456,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3642,Z7251,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1210,Z4564,Z7789,Z1210⟩,⟨(R Z1866 u108 108),Z5601,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2649 u60 60),Z6660,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z554,Z3827,Z7519,Z554⟩,⟨Z1381,Z4955,Z1381,Z1381⟩,⟨(R u103 Z2061 103),Z5770,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2847,(R Z6811 u108 108),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u109 (R u93 Z3150 93) 109),Z6947,(R u65 Z26 65)⟩,⟨(R Z931 u84 84),Z4151,Z7625,(R Z931 u84 84)⟩,⟨(R u93 Z1531 93),Z5110,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2305 45),Z6200,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3498,(R Z7094 u128 128),(R u1 Z206 1)⟩,⟨Z1134,Z4450,(R Z7712 u108 108),Z1134⟩,⟨Z1774,Z5464,Z1774,Z1774⟩,⟨(R u113 Z2517 113),Z6512,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z465,Z3708,Z7334,Z465⟩,⟨(R Z1251 u72 72),Z4603,(R (R Z7822 u108 108) u128 128),(R Z1251 u72 72)⟩,⟨Z1943,Z5649,Z1943,Z1943⟩,⟨(R u62 Z2745 62),Z6715,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u16 Z578 16),Z3873,(R Z7539 u108 108),(R u16 Z578 16)⟩,⟨Z1403,Z4975,Z1403,Z1403⟩,⟨Z2136,Z5838,Z2136,Z2136⟩,⟨Z2870,(R Z6828 u128 128),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3237 u61 61),Z6976,(R u65 Z62 65)⟩,⟨Z988,Z4176,Z7644,Z988⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5133,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2333 45),Z6276,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z291,Z3538,(R Z7136 u128 128),Z291⟩,⟨Z1164,Z4494,Z7739,Z1164⟩,⟨Z1821,Z5510,Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z6564,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z496,Z3733,(R (R Z7382 u108 108) u128 128),Z496⟩,⟨Z1321,Z4672,Z1321,Z1321⟩,⟨Z1971,Z5688,Z1971,Z1971⟩,⟨(R Z2785 u126 126),Z6750,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4052,(R Z7560 u128 128),(R (R Z617 u80 80) u108 108)⟩,⟨(R u20 Z1424 20),Z4998,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2180,Z5977,Z2180,Z2180⟩,⟨(R u113 Z2921 113),Z6845,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3319,(R Z7000 u128 128),(R u1 Z100 1)⟩,⟨(R u20 Z1005 20),Z4351,Z7665,(R u20 Z1005 20)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5158,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u45 Z2394 45),(R Z6400 u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3589,Z7212,(R u103 (R u79 Z344 79) 103)⟩,⟨Z1193,Z4530,Z7763,Z1193⟩,⟨Z1837,Z5554,Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6608,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z512,Z3793,Z7502,Z512⟩,⟨Z1353,Z4719,Z1353,Z1353⟩,⟨(R (R u103 Z2025 103) u111 111),Z5724,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u103 Z2821 103),Z6777,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4084,Z7580,(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1470 29),Z5023,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2211,Z6036,Z2211,Z2211⟩,⟨(R Z2997 u126 126),(R Z6863 u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3051,Z6901,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4132,(R Z7604 u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),Z5095,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2257,Z6132,Z2257,Z2257⟩⟩,⟨⟨(R u20 (R u8 Z160 8) 20),Z3430,Z7054,(R u20 (R u8 Z160 8) 20)⟩,⟨Z1116,Z4408,Z7694,Z1116⟩,⟨Z1751,Z5438,Z1751,Z1751⟩,⟨(R u49 Z2505 49),(R Z6468 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3651,(R Z7272 u108 108),(R u8 Z372 8)⟩,⟨(R u8 Z1215 8),Z4568,(R Z7795 u128 128),(R u8 Z1215 8)⟩,⟨(R Z1870 u108 108),Z5607,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u124 Z2665 124),Z6676,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z562,Z3847,Z7523,Z562⟩,⟨Z1385,Z4960,Z1385,Z1385⟩,⟨Z2068,Z5778,Z2068,Z2068⟩,⟨Z2852,Z6816,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u62 (R Z3179 u61 61) 62),(R Z6958 u128 128),(R u65 Z30 65)⟩,⟨Z936,Z4156,(R Z7632 u128 128),Z936⟩,⟨Z1553,Z5117,Z1553,Z1553⟩,⟨(R (R u45 Z2312 45) u61 61),Z6216,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u65 Z232 65),Z3505,Z7112,(R u65 Z232 65)⟩,⟨Z1140,Z4456,Z7718,Z1140⟩,⟨Z1789,Z5472,Z1789,Z1789⟩,⟨(R u113 Z2521 113),Z6528,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z476,Z3715,Z7341,Z476⟩,⟨(R u29 Z1255 29),Z4618,(R (R Z7829 u108 108) u128 128),(R u29 Z1255 29)⟩,⟨Z1948,Z5657,Z1948,Z1948⟩,⟨(R u62 Z2752 62),Z6723,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u16 Z583 16),Z3877,Z7543,(R u16 Z583 16)⟩,⟨Z1408,Z4981,Z1408,Z1408⟩,⟨Z2151,Z5846,Z2151,Z2151⟩,⟨Z2878,(R Z6832 u108 108),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3261 u111 111) u128 128),(R Z6981 u128 128),(R u65 Z66 65)⟩,⟨(R u20 Z993 20),Z4318,Z7649,(R u20 Z993 20)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5139,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6292 u128 128),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R Z295 u72 72),Z3563,(R Z7151 u128 128),(R Z295 u72 72)⟩,⟨Z1171,Z4500,Z7743,Z1171⟩,⟨Z1825,Z5527,Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z6572,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z500,Z3739,(R Z7396 u128 128),Z500⟩,⟨Z1328,Z4678,Z1328,Z1328⟩,⟨Z1975,Z5698,Z1975,Z1975⟩,⟨Z2796,Z6756,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z683 16),Z4068,Z7567,(R u16 Z683 16)⟩,⟨(R Z1436 u60 60),Z5005,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R Z2185 u108 108),Z5992,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2934 113),(R Z6849 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3326,(R Z7008 u128 128),(R u1 Z104 1)⟩,⟨(R u20 Z1009 20),Z4366,(R Z7670 u108 108),(R u20 Z1009 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5164,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u16 Z2453 16),Z6408,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u8 Z356 8),Z3595,Z7221,(R u8 Z356 8)⟩,⟨Z1198,Z4535,(R Z7769 u108 108),Z1198⟩,⟨Z1844,Z5571,Z1844,Z1844⟩,⟨(R u113 Z2602 113),Z6624,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z536,Z3799,Z7506,Z536⟩,⟨Z1357,Z4908,Z1357,Z1357⟩,⟨Z2030,Z5737,Z2030,Z2030⟩,⟨(R u103 Z2829 103),Z6795,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4094,Z7584,(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u29 Z1475 29),Z5036,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2229,Z6060,Z2229,Z2229⟩,⟨Z3017,(R Z6867 u108 108),Z3017,Z3017⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3093 124),Z6907,(R u1 Z18 1)⟩,⟨(R u20 Z894 20),Z4139,(R Z7612 u108 108),(R u20 Z894 20)⟩,⟨(R u29 Z1506 29),Z5101,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2266 u60 60),Z6148,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3455,Z7085,(R (R Z188 u72 72) u84 84)⟩,⟨Z1121,Z4426,Z7699,Z1121⟩,⟨Z1757,Z5449,Z1757,Z1757⟩,⟨(R u113 Z2509 113),Z6484,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3672,(R Z7282 u128 128),(R u1 Z408 1)⟩,⟨(R u20 (R u8 Z1220 8) 20),Z4576,(R (R Z7802 u108 108) u128 128),(R u20 (R u8 Z1220 8) 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5620,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2682 49),Z6692,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z568,Z3852,Z7528,Z568⟩,⟨Z1391,Z4966,Z1391,Z1391⟩,⟨Z2083,Z5797,Z2083,Z2083⟩,⟨Z2856,Z6820,Z2856,Z2856⟩⟩⟩,⟨⟨⟨Z35,(R u62 (R Z3183 u61 61) 62),(R Z6964 u108 108),Z35⟩,⟨(R u20 Z945 20),Z4166,(R Z7636 u108 108),(R u20 Z945 20)⟩,⟨(R u29 Z1564 29),Z5122,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2322 109),Z6244,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3512,Z7120,(R u8 Z261 8)⟩,⟨Z1145,Z4471,(R Z7726 u128 128),Z1145⟩,⟨Z1800,Z5480,Z1800,Z1800⟩,⟨(R u49 Z2525 49),Z6537,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z483,Z3721,Z7356,Z483⟩,⟨(R u93 Z1287 93),Z4651,(R Z7841 u128 128),(R u93 Z1287 93)⟩,⟨Z1956,Z5663,Z1956,Z1956⟩,⟨Z2764,(R Z6730 u128 128),Z2764,Z2764⟩⟩,⟨⟨Z594,Z3881,(R Z7547 u108 108),Z594⟩,⟨Z1412,Z4986,Z1412,Z1412⟩,⟨Z2158,Z5859,Z2158,Z2158⟩,⟨(R Z2887 u128 128),Z6837,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3272,(R Z6985 u108 108),(R u65 Z70 65)⟩,⟨(R u20 Z997 20),Z4328,Z7654,(R u20 Z997 20)⟩,⟨(R u16 Z1625 16),Z5144,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2357 109),Z6356,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3570,Z7165,(R Z299 u72 72)⟩,⟨Z1179,Z4516,(R Z7751 u108 108),Z1179⟩,⟨Z1829,Z5536,Z1829,Z1829⟩,⟨Z2574,Z6584,Z2574,Z2574⟩⟩,⟨⟨Z504,Z3760,Z7492,Z504⟩,⟨Z1336,Z4692,Z1336,Z1336⟩,⟨(R u103 Z2009 103),Z5711,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2812 u39 39),Z6761,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z715,Z4074,(R Z7571 u108 108),Z715⟩,⟨(R u124 Z1446 124),Z5011,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2189,(R Z6004 u108 108),Z2189,Z2189⟩,⟨(R u62 Z2953 62),Z6853,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3335,Z7012,(R u65 Z118 65)⟩,⟨Z1042,Z4378,Z7674,Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5177,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2482 u108 108) u111 111) u128 128),(R Z6424 u108 108),(R (R (R Z2482 u108 108) u111 111) u128 128),(R (R (R Z2482 u108 108) u111 111) u128 128)⟩⟩,⟨⟨(R u8 Z360 8),Z3619,Z7230,(R u8 Z360 8)⟩,⟨(R u20 Z1202 20),Z4540,(R Z7776 u108 108),(R u20 Z1202 20)⟩,⟨Z1850,Z5587,Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R Z6636 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z542,Z3816,Z7510,Z542⟩,⟨Z1362,Z4912,Z1362,Z1362⟩,⟨(R u8 Z2046 8),Z5743,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2835,Z6801,Z2835,Z2835⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4100,Z7588,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1484 93),Z5042,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6076 u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R Z3022 u60 60),(R Z6873 u128 128),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 (R Z3102 u108 108) 124),(R Z6916 u128 128),(R u65 Z22 65)⟩,⟨Z926,Z4146,Z7618,Z926⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5105,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2298 45),Z6184,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3489,Z7089,(R (R Z192 u72 72) u84 84)⟩,⟨Z1128,Z4442,Z7706,Z1128⟩,⟨Z1762,Z5458,Z1762,Z1762⟩,⟨(R u113 Z2513 113),Z6496,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3679,Z7312,(R u65 Z446 65)⟩,⟨Z1236,Z4596,(R Z7811 u128 128),Z1236⟩,⟨Z1936,Z5638,Z1936,Z1936⟩,⟨Z2734,(R Z6708 u128 128),Z2734,Z2734⟩⟩,⟨⟨Z574,Z3857,Z7533,Z574⟩,⟨Z1396,Z4970,Z1396,Z1396⟩,⟨(R u109 Z2116 109),Z5803,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2865,Z6824,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3229,Z6972,(R u1 Z42 1)⟩,⟨(R Z983 u84 84),Z4171,Z7640,(R Z983 u84 84)⟩,⟨(R u93 Z1581 93),Z5128,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2329,Z6260,Z2329,Z2329⟩⟩,⟨⟨Z281,Z3531,Z7128,Z281⟩,⟨Z1154,Z4480,Z7733,Z1154⟩,⟨Z1815,Z5494,Z1815,Z1815⟩,⟨(R u49 Z2531 49),Z6548,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z489,Z3726,(R Z7369 u128 128),Z489⟩,⟨Z1307,Z4656,Z7846,Z1307⟩,⟨Z1965,Z5668,Z1965,Z1965⟩,⟨(R Z2781 u126 126),(R Z6741 u108 108),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3885,Z7553,(R (R Z613 u80 80) u108 108)⟩,⟨Z1416,Z4992,Z1416,Z1416⟩,⟨Z2162,Z5960,Z2162,Z2162⟩,⟨(R Z2891 u128 128),(R Z6841 u108 108),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u62 Z3279 62),Z6993,(R u1 Z90 1)⟩,⟨(R u20 Z1001 20),Z4346,(R Z7659 u128 128),(R u20 Z1001 20)⟩,⟨(R Z1653 u80 80),Z5151,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2364 109),Z6380,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u79 Z340 79),Z3577,Z7202,(R u79 Z340 79)⟩,⟨Z1184,Z4526,Z7757,Z1184⟩,⟨Z1833,Z5544,Z1833,Z1833⟩,⟨(R u49 Z2578 49),(R Z6597 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z508,Z3765,Z7496,Z508⟩,⟨Z1345,Z4706,Z1345,Z1345⟩,⟨(R u103 Z2016 103),Z5718,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2817,Z6768,Z2817,Z2817⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4079,Z7576,(R (R Z720 u77 77) u80 80)⟩,⟨(R u124 Z1455 124),Z5016,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2198,Z6020,Z2198,Z2198⟩,⟨(R u124 Z2976 124),Z6857,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3392,(R (R Z7021 u108 108) u128 128),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),Z4386,(R Z7681 u128 128),(R u93 Z1077 93)⟩,⟨Z1729,Z5183,Z1729,Z1729⟩,⟨(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z6440,(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3635,(R Z7237 u128 128),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u20 Z1206 20),Z4555,Z7782,(R u20 Z1206 20)⟩,⟨Z1857,Z5594,Z1857,Z1857⟩,⟨(R u113 Z2616 113),(R Z6645 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z547,Z3822,Z7514,Z547⟩,⟨Z1374,Z4917,Z1374,Z1374⟩,⟨(R Z2051 u39 39),Z5757,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2843,Z6807,Z2843,Z2843⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4106,Z7592,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1489 93),Z5050,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2243,Z6092,Z2243,Z2243⟩,⟨(R u124 Z3028 124),Z6878,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3033 124),Z6889,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4120,Z7599,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1497 93),Z5091,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2251,Z6120,Z2251,Z2251⟩⟩,⟨⟨(R u20 (R u8 Z153 8) 20),Z3420,Z7029,(R u20 (R u8 Z153 8) 20)⟩,⟨Z1108,Z4403,(R Z7690 u108 108),Z1108⟩,⟨Z1737,Z5427,Z1737,Z1737⟩,⟨(R u49 Z2496 49),Z6460,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3644,Z7259,(R u8 Z369 8)⟩,⟨(R u8 Z1211 8),Z4565,(R Z7790 u128 128),(R u8 Z1211 8)⟩,⟨Z1867,Z5602,Z1867,Z1867⟩,⟨(R u124 Z2659 124),Z6664,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u79 Z555 79),Z3829,Z7520,(R u79 Z555 79)⟩,⟨Z1382,Z4956,Z1382,Z1382⟩,⟨(R u103 Z2062 103),Z5773,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2849,Z6812,Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u109 (R u93 Z3151 93) 109),Z6948,(R u65 Z27 65)⟩,⟨(R Z932 u84 84),Z4152,(R Z7626 u128 128),(R Z932 u84 84)⟩,⟨(R u93 Z1532 93),Z5114,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2306 45),Z6204,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3500,Z7096,(R u1 Z207 1)⟩,⟨Z1135,Z4451,(R Z7713 u108 108),Z1135⟩,⟨(R Z1786 u39 39),Z5466,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2518 113),Z6516,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z471,Z3710,Z7335,Z471⟩,⟨(R (R Z1252 u72 72) u84 84),Z4604,(R Z7824 u108 108),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1945,Z5653,Z1945,Z1945⟩,⟨(R u62 Z2748 62),Z6718,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z580,Z3874,Z7540,Z580⟩,⟨Z1404,Z4978,Z1404,Z1404⟩,⟨Z2138,Z5839,Z2138,Z2138⟩,⟨Z2872,Z6829,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3258 u111 111) u128 128),Z6977,(R u65 Z63 65)⟩,⟨(R u20 Z990 20),Z4186,(R Z7645 u108 108),(R u20 Z990 20)⟩,⟨(R u93 Z1592 93),Z5134,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2334 45),Z6280,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z292,Z3539,(R Z7138 u108 108),Z292⟩,⟨Z1167,Z4495,(R Z7740 u128 128),Z1167⟩,⟨Z1822,Z5516,Z1822,Z1822⟩,⟨(R u113 Z2552 113),(R Z6565 u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z497,Z3735,(R Z7387 u128 128),Z497⟩,⟨Z1322,Z4674,Z1322,Z1322⟩,⟨Z1972,Z5689,Z1972,Z1972⟩,⟨(R Z2786 u126 126),Z6751,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4062,(R Z7563 u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1425,Z5001,Z1425,Z1425⟩,⟨Z2182,Z5980,Z2182,Z2182⟩,⟨(R u113 Z2927 113),Z6846,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3320,Z7001,(R u1 Z101 1)⟩,⟨(R u20 Z1006 20),Z4352,(R Z7666 u128 128),(R u20 Z1006 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5159,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2435,Z6401,Z2435,Z2435⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3591,(R Z7214 u128 128),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1195,Z4531,(R Z7765 u128 128),Z1195⟩,⟨Z1838,Z5555,Z1838,Z1838⟩,⟨(R u49 Z2589 49),Z6612,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z522,Z3794,Z7503,Z522⟩,⟨Z1354,Z4720,Z1354,Z1354⟩,⟨(R (R u103 Z2027 103) u111 111),Z5732,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2822,(R Z6778 u128 128),Z2822,Z2822⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4086,(R Z7581 u108 108),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1471 29),Z5024,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2212,Z6049,Z2212,Z2212⟩,⟨Z2999,(R Z6864 u108 108),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3080 124),Z6903,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4134,(R Z7605 u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),Z5096,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2260,Z6136,Z2260,Z2260⟩⟩,⟨⟨(R u20 Z161 20),Z3451,Z7082,(R u20 Z161 20)⟩,⟨Z1117,Z4420,(R Z7696 u128 128),Z1117⟩,⟨Z1753,Z5439,Z1753,Z1753⟩,⟨(R u113 Z2506 113),Z6472,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3653,(R Z7275 u108 108),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u8 Z1217 8),Z4571,(R Z7796 u128 128),(R u8 Z1217 8)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5610,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 Z2668 124),Z6680,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z565,Z3848,(R Z7524 u108 108),Z565⟩,⟨Z1386,Z4961,Z1386,Z1386⟩,⟨Z2070,Z5779,Z2070,Z2070⟩,⟨Z2853,(R Z6817 u128 128),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u62 (R Z3180 u61 61) 62),Z6959,(R u65 Z31 65)⟩,⟨(R u20 Z941 20),Z4162,Z7633,(R u20 Z941 20)⟩,⟨(R u29 Z1554 29),Z5118,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2314 109),Z6220,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3508,Z7113,(R u65 Z233 65)⟩,⟨Z1142,Z4467,(R Z7722 u128 128),Z1142⟩,⟨(R Z1791 u39 39),Z5474,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2522,(R Z6532 u128 128),Z2522,Z2522⟩⟩,⟨⟨Z478,Z3716,(R Z7342 u128 128),Z478⟩,⟨(R u29 Z1261 29),Z4619,(R (R Z7831 u108 108) u128 128),(R u29 Z1261 29)⟩,⟨Z1949,Z5658,Z1949,Z1949⟩,⟨(R u62 Z2754 62),(R Z6724 u108 108),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u16 Z584 16),Z3878,Z7544,(R u16 Z584 16)⟩,⟨Z1409,Z4982,Z1409,Z1409⟩,⟨Z2152,Z5849,Z2152,Z2152⟩,⟨Z2879,Z6833,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u62 Z3266 62),Z6982,(R u65 Z67 65)⟩,⟨(R u20 Z994 20),Z4319,(R Z7651 u128 128),(R u20 Z994 20)⟩,⟨Z1606,Z5141,Z1606,Z1606⟩,⟨(R u45 Z2338 45),Z6349,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3564,(R Z7152 u108 108),(R Z296 u72 72)⟩,⟨Z1172,Z4512,(R Z7747 u128 128),Z1172⟩,⟨Z1826,Z5532,Z1826,Z1826⟩,⟨(R u113 Z2556 113),(R Z6573 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z501,Z3756,Z7489,Z501⟩,⟨Z1329,Z4679,Z1329,Z1329⟩,⟨Z1976,Z5701,Z1976,Z1976⟩,⟨Z2802,(R Z6757 u108 108),Z2802,Z2802⟩⟩,⟨⟨(R u16 Z684 16),Z4070,Z7568,(R u16 Z684 16)⟩,⟨Z1442,Z5006,Z1442,Z1442⟩,⟨(R Z2186 u108 108),Z5996,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2942,Z6850,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3327,(R Z7009 u108 108),(R u65 Z115 65)⟩,⟨(R u20 Z1010 20),Z4367,(R Z7671 u108 108),(R u20 Z1010 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5172,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u16 Z2454 16),Z6412,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u8 Z357 8),Z3613,Z7224,(R u8 Z357 8)⟩,⟨Z1199,Z4536,Z7770,Z1199⟩,⟨Z1845,Z5572,Z1845,Z1845⟩,⟨(R u113 Z2603 113),(R Z6625 u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z537 u15 15),Z3811,Z7507,(R Z537 u15 15)⟩,⟨Z1358,Z4909,Z1358,Z1358⟩,⟨(R u8 Z2043 8),Z5738,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u103 Z2830 103),Z6798,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4095,Z7585,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1477 29),Z5037,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2230,Z6064,Z2230,Z2230⟩,⟨Z3018,(R (R Z6868 u108 108) u128 128),Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z6910 u108 108),(R u65 Z19 65)⟩,⟨(R u20 Z897 20),Z4142,(R Z7613 u108 108),(R u20 Z897 20)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5102,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2267 u60 60),Z6152,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R Z189 u72 72),Z3456,Z7086,(R Z189 u72 72)⟩,⟨Z1122,Z4427,Z7700,Z1122⟩,⟨Z1759,Z5454,Z1759,Z1759⟩,⟨(R u113 Z2510 113),Z6488,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3674,Z7285,(R u65 Z434 65)⟩,⟨(R u8 Z1221 8),Z4587,Z7803,(R u8 Z1221 8)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5621,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2708 113),Z6696,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z569,Z3854,(R Z7530 u128 128),Z569⟩,⟨Z1392,Z4967,Z1392,Z1392⟩,⟨(R u45 Z2084 45),Z5798,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2858,Z6821,Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3211,Z6966,(R u1 Z39 1)⟩,⟨Z962,Z4167,Z7637,Z962⟩,⟨(R u29 Z1566 29),Z5123,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2323 109),Z6248,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3527,(R Z7121 u108 108),(R u8 Z262 8)⟩,⟨Z1146,Z4472,Z7727,Z1146⟩,⟨(R u103 Z1808 103),Z5489,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2527 49),Z6540,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z485,Z3722,Z7357,Z485⟩,⟨(R u93 Z1292 93),Z4652,(R Z7842 u128 128),(R u93 Z1292 93)⟩,⟨Z1962,Z5665,Z1962,Z1962⟩,⟨Z2772,Z6735,Z2772,Z2772⟩⟩,⟨⟨Z599,Z3882,(R Z7549 u108 108),Z599⟩,⟨Z1413,Z4987,Z1413,Z1413⟩,⟨Z2159,Z5865,Z2159,Z2159⟩,⟨(R Z2888 u128 128),(R Z6838 u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3273,Z6989,(R u65 Z71 65)⟩,⟨(R u20 Z998 20),Z4332,Z7655,(R u20 Z998 20)⟩,⟨Z1628,Z5147,Z1628,Z1628⟩,⟨(R u109 Z2359 109),Z6360,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z300,Z3572,Z7180,Z300⟩,⟨Z1180,Z4518,(R Z7752 u108 108),Z1180⟩,⟨Z1830,Z5537,Z1830,Z1830⟩,⟨Z2575,Z6588,Z2575,Z2575⟩⟩,⟨⟨Z505,Z3761,Z7493,Z505⟩,⟨Z1337,Z4694,Z1337,Z1337⟩,⟨(R u103 Z2010 103),Z5712,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2813 u39 39),Z6762,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z717,Z4075,Z7572,Z717⟩,⟨(R u124 Z1449 124),Z5012,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2193,Z6008,Z2193,Z2193⟩,⟨(R u62 Z2965 62),Z6854,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3337,(R Z7015 u128 128),(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),Z4379,Z7676,(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5178,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u111 111),Z6428,(R (R (R Z2483 u80 80) u108 108) u111 111),(R (R (R Z2483 u80 80) u108 108) u111 111)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3620,(R Z7231 u108 108),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1203,Z4550,(R Z7777 u108 108),Z1203⟩,⟨Z1851,Z5588,Z1851,Z1851⟩,⟨(R u113 Z2613 113),(R Z6640 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u79 Z543 79),Z3818,(R Z7511 u128 128),(R u79 Z543 79)⟩,⟨Z1368,Z4914,Z1368,Z1368⟩,⟨(R u8 Z2048 8),Z5746,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2840,Z6803,Z2840,Z2840⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4102,Z7589,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1485 93),Z5043,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6080,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R Z3023 u60 60),Z6875,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6920,(R u65 Z23 65)⟩,⟨Z927,Z4147,Z7620,Z927⟩,⟨(R u93 Z1527 93),Z5106,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2299 45),Z6188,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3493,Z7090,(R (R Z193 u72 72) u84 84)⟩,⟨Z1131,Z4446,Z7707,Z1131⟩,⟨Z1763,Z5459,Z1763,Z1763⟩,⟨(R u113 Z2514 113),Z6500,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3689,(R Z7319 u128 128),(R u65 Z447 65)⟩,⟨Z1242,Z4599,(R Z7816 u128 128),Z1242⟩,⟨Z1937,Z5639,Z1937,Z1937⟩,⟨(R u62 Z2736 62),(R Z6712 u128 128),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z575,Z3861,Z7534,Z575⟩,⟨Z1400,Z4972,Z1400,Z1400⟩,⟨(R u109 Z2121 109),Z5807,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2866,Z6825,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3233 u61 61),Z6973,(R u1 Z43 1)⟩,⟨(R Z984 u84 84),Z4172,Z7641,(R Z984 u84 84)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5129,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2330 45),Z6264,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z282,Z3533,(R Z7130 u108 108),Z282⟩,⟨Z1155,Z4488,(R Z7734 u108 108),Z1155⟩,⟨Z1818,Z5499,Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z6552,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z491,Z3729,(R Z7370 u108 108),Z491⟩,⟨Z1309,Z4658,(R Z7847 u128 128),Z1309⟩,⟨Z1967,Z5671,Z1967,Z1967⟩,⟨(R Z2782 u126 126),Z6743,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3886,(R Z7556 u128 128),(R (R Z614 u80 80) u108 108)⟩,⟨(R u20 Z1418 20),Z4993,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2170,Z5964,Z2170,Z2170⟩,⟨(R Z2892 u128 128),Z6842,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u62 Z3280 62),(R Z6994 u108 108),(R u1 Z91 1)⟩,⟨(R u20 Z1002 20),Z4347,(R Z7660 u108 108),(R u20 Z1002 20)⟩,⟨(R Z1654 u128 128),Z5152,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2381 u126 126),Z6384,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3578,Z7203,(R u103 (R u79 Z341 79) 103)⟩,⟨Z1186,Z4527,(R Z7758 u128 128),Z1186⟩,⟨Z1834,Z5546,Z1834,Z1834⟩,⟨(R u49 Z2579 49),(R Z6600 u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z509,Z3767,Z7498,Z509⟩,⟨Z1347,Z4707,Z1347,Z1347⟩,⟨(R u103 Z2019 103),Z5719,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2818,Z6771,Z2818,Z2818⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4080,(R Z7577 u128 128),(R (R Z721 u77 77) u80 80)⟩,⟨(R u124 Z1458 124),Z5017,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2199,Z6024,Z2199,Z2199⟩,⟨(R u124 Z2986 124),Z6858,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3395,Z7022,(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),Z4388,(R Z7684 u128 128),(R u93 Z1083 93)⟩,⟨Z1733,Z5186,Z1733,Z1733⟩,⟨(R u49 Z2490 49),Z6444,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3637,(R Z7241 u108 108),(R u8 Z365 8)⟩,⟨(R u20 (R u8 Z1207 8) 20),Z4556,Z7785,(R u20 (R u8 Z1207 8) 20)⟩,⟨Z1860,Z5597,Z1860,Z1860⟩,⟨(R u113 Z2617 113),(R Z6648 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z548,Z3823,(R Z7515 u108 108),Z548⟩,⟨Z1375,Z4920,Z1375,Z1375⟩,⟨(R u103 Z2057 103),Z5760,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2844,Z6808,Z2844,Z2844⟩⟩,⟨⟨(R u16 Z796 16),Z4107,Z7594,(R u16 Z796 16)⟩,⟨(R u93 Z1490 93),Z5053,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2244,Z6096,Z2244,Z2244⟩,⟨(R u124 Z3029 124),(R Z6880 u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 Z3034 124),Z6893,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4130,Z7600,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5092,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2253,Z6124,Z2253,Z2253⟩⟩,⟨⟨(R u20 (R u8 Z158 8) 20),Z3422,(R Z7030 u128 128),(R u20 (R u8 Z158 8) 20)⟩,⟨Z1111,Z4404,Z7691,Z1111⟩,⟨Z1749,Z5432,Z1749,Z1749⟩,⟨(R u49 Z2499 49),Z6461,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3647,Z7263,(R u16 (R u8 Z370 8) 16)⟩,⟨(R u20 Z1212 20),Z4566,Z7791,(R u20 Z1212 20)⟩,⟨(R Z1868 u108 108),Z5603,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2660,Z6668,Z2660,Z2660⟩⟩,⟨⟨(R u79 Z556 79),Z3830,(R Z7521 u128 128),(R u79 Z556 79)⟩,⟨Z1383,Z4957,Z1383,Z1383⟩,⟨(R u103 Z2064 103),Z5774,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2850,Z6813,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u62 Z3169 62),Z6951,(R u65 Z28 65)⟩,⟨(R Z933 u84 84),Z4154,(R Z7629 u128 128),(R Z933 u84 84)⟩,⟨(R u93 Z1534 93),Z5115,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2308 45),(R Z6208 u108 108),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3501,Z7110,(R u65 Z221 65)⟩,⟨Z1137,Z4452,(R Z7715 u108 108),Z1137⟩,⟨(R Z1787 u39 39),Z5468,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2519 113),Z6520,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z472,Z3712,(R Z7336 u108 108),Z472⟩,⟨(R (R Z1253 u72 72) u84 84),Z4607,(R Z7825 u108 108),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1946,Z5654,Z1946,Z1946⟩,⟨(R u62 Z2749 62),Z6719,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z581,Z3875,Z7541,Z581⟩,⟨Z1406,Z4979,Z1406,Z1406⟩,⟨Z2147,Z5842,Z2147,Z2147⟩,⟨Z2873,Z6830,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3259 u128 128),Z6979,(R u65 Z64 65)⟩,⟨(R u20 Z991 20),Z4187,Z7646,(R u20 Z991 20)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5137,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6284,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z293,Z3540,Z7139,Z293⟩,⟨Z1169,Z4496,(R Z7741 u108 108),Z1169⟩,⟨Z1823,Z5521,Z1823,Z1823⟩,⟨(R u113 Z2553 113),(R Z6568 u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z498,Z3737,Z7390,Z498⟩,⟨Z1323,Z4675,Z1323,Z1323⟩,⟨Z1973,Z5693,Z1973,Z1973⟩,⟨Z2787,Z6752,Z2787,Z2787⟩⟩,⟨⟨Z671,Z4063,(R Z7565 u128 128),Z671⟩,⟨(R u20 Z1427 20),Z5002,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R Z2183 u108 108),Z5984,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2928 113),(R Z6847 u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3323,(R Z7002 u108 108),(R u1 Z102 1)⟩,⟨(R u20 Z1007 20),Z4354,(R Z7667 u108 108),(R u20 Z1007 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5160,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u16 Z2442 16),Z6404,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u8 Z354 8),Z3593,Z7215,(R u8 Z354 8)⟩,⟨Z1196,Z4532,(R Z7767 u128 128),Z1196⟩,⟨Z1839,Z5567,Z1839,Z1839⟩,⟨(R u49 Z2590 49),Z6616,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z533 u15 15),Z3795,Z7504,(R Z533 u15 15)⟩,⟨Z1355,Z4906,Z1355,Z1355⟩,⟨(R (R u103 Z2028 103) u111 111),Z5733,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u103 Z2823 103),Z6793,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4087,Z7582,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1473 29),Z5025,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2213,Z6052,Z2213,Z2213⟩,⟨Z3011,(R Z6865 u108 108),Z3011,Z3011⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z3082 124),Z6904,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4136,Z7606,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5097,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2263 u60 60),Z6140,(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z176,Z3452,Z7083,Z176⟩,⟨Z1118,Z4422,Z7697,Z1118⟩,⟨Z1755,Z5444,Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z6476,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z376 8),Z3656,(R Z7276 u108 108),(R u8 Z376 8)⟩,⟨(R u20 (R u8 Z1218 8) 20),Z4572,(R Z7797 u108 108),(R u20 (R u8 Z1218 8) 20)⟩,⟨(R u109 Z1905 109),Z5612,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2671 124),Z6684,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u16 Z566 16),Z3849,Z7525,(R u16 Z566 16)⟩,⟨Z1388,Z4962,Z1388,Z1388⟩,⟨Z2073,Z5782,Z2073,Z2073⟩,⟨Z2854,Z6818,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u62 (R Z3181 u61 61) 62),Z6960,(R u65 Z32 65)⟩,⟨(R u20 Z942 20),Z4163,Z7634,(R u20 Z942 20)⟩,⟨(R u29 Z1555 29),Z5120,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2315 109),Z6224,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z244 u77 77),Z3509,(R Z7117 u128 128),(R Z244 u77 77)⟩,⟨Z1143,Z4468,Z7724,Z1143⟩,⟨(R u103 Z1796 103),Z5476,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2523 49),Z6533,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z481,Z3718,(R Z7352 u128 128),Z481⟩,⟨(R u93 Z1281 93),Z4620,(R (R Z7832 u108 108) u128 128),(R u93 Z1281 93)⟩,⟨Z1950,Z5659,Z1950,Z1950⟩,⟨Z2757,Z6726,Z2757,Z2757⟩⟩,⟨⟨Z585,Z3879,(R Z7545 u128 128),Z585⟩,⟨Z1410,Z4984,Z1410,Z1410⟩,⟨Z2156,Z5853,Z2156,Z2156⟩,⟨Z2882,Z6834,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u62 Z3267 62),Z6983,(R u65 Z68 65)⟩,⟨(R u20 Z995 20),Z4326,Z7652,(R u20 Z995 20)⟩,⟨(R u16 Z1623 16),Z5142,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6352,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R Z297 u72 72),Z3566,(R Z7153 u108 108),(R Z297 u72 72)⟩,⟨Z1173,Z4513,(R Z7748 u108 108),Z1173⟩,⟨Z1827,Z5533,Z1827,Z1827⟩,⟨(R u113 Z2557 113),(R Z6576 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z502,Z3758,Z7490,Z502⟩,⟨Z1330,Z4680,Z1330,Z1330⟩,⟨(R u103 Z2004 103),Z5708,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2808 u39 39),Z6758,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z696,Z4071,Z7569,Z696⟩,⟨(R u124 Z1443 124),Z5007,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2187,Z6000,Z2187,Z2187⟩,⟨Z2946,Z6851,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3328,Z7010,(R u65 Z116 65)⟩,⟨(R u20 Z1011 20),Z4368,(R (R Z7672 u108 108) u128 128),(R u20 Z1011 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5173,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u16 Z2455 16),Z6416,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3614,Z7227,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1200,Z4538,Z7771,Z1200⟩,⟨Z1847,Z5577,Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R Z6628 u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3813,Z7508,(R u79 Z539 79)⟩,⟨Z1359,Z4910,Z1359,Z1359⟩,⟨Z2044,Z5739,Z2044,Z2044⟩,⟨(R u103 Z2832 103),(R Z6799 u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z789 16),Z4096,Z7586,(R u16 Z789 16)⟩,⟨(R u29 Z1478 29),Z5038,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2235,Z6068,Z2235,Z2235⟩,⟨(R Z3020 u60 60),Z6869,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u124 Z3100 124) u128 128),Z6912,(R u65 Z20 65)⟩,⟨(R u20 Z898 20),Z4143,(R Z7615 u108 108),(R u20 Z898 20)⟩,⟨(R u29 Z1508 29),Z5103,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2268 u60 60),Z6156,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3458,Z7087,(R (R Z190 u72 72) u84 84)⟩,⟨Z1124,Z4428,Z7702,Z1124⟩,⟨Z1760,Z5455,Z1760,Z1760⟩,⟨(R u113 Z2511 113),(R Z6489 u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3675,(R Z7289 u128 128),(R u65 Z440 65)⟩,⟨Z1229,Z4588,(R Z7807 u128 128),Z1229⟩,⟨Z1924,Z5633,Z1924,Z1924⟩,⟨(R u113 Z2720 113),(R Z6700 u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3855,Z7531,(R u16 Z570 16)⟩,⟨Z1394,Z4968,Z1394,Z1394⟩,⟨(R u109 Z2110 109),Z5801,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2859,(R Z6822 u108 108),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3216,Z6969,(R u1 Z40 1)⟩,⟨Z979,Z4168,Z7638,Z979⟩,⟨(R u29 Z1568 29),Z5126,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2325 109),Z6252,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3528,Z7122,(R u8 Z263 8)⟩,⟨Z1147,Z4475,(R Z7729 u128 128),Z1147⟩,⟨(R u103 Z1809 103),Z5490,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2528 49),(R Z6541 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z486,Z3724,(R Z7361 u128 128),Z486⟩,⟨(R u93 Z1293 93),Z4654,Z7844,(R u93 Z1293 93)⟩,⟨Z1963,Z5666,Z1963,Z1963⟩,⟨Z2773,Z6736,Z2773,Z2773⟩⟩,⟨⟨Z605,Z3883,(R (R Z7551 u108 108) u128 128),Z605⟩,⟨Z1414,Z4990,Z1414,Z1414⟩,⟨Z2160,Z5922,Z2160,Z2160⟩,⟨Z2889,Z6839,Z2889,Z2889⟩⟩⟩,⟨⟨⟨Z87,Z3274,(R Z6991 u128 128),Z87⟩,⟨(R u20 Z999 20),Z4336,Z7657,(R u20 Z999 20)⟩,⟨Z1637,Z5148,Z1637,Z1637⟩,⟨(R u109 Z2360 109),Z6369,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u8 Z303 8),Z3574,(R Z7181 u108 108),(R u8 Z303 8)⟩,⟨Z1181,Z4519,(R (R Z7753 u108 108) u128 128),Z1181⟩,⟨Z1831,Z5538,Z1831,Z1831⟩,⟨(R u49 Z2576 49),Z6592,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z506,Z3762,(R Z7494 u108 108),Z506⟩,⟨Z1343,Z4695,Z1343,Z1343⟩,⟨(R u103 Z2013 103),Z5713,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2815,(R Z6763 u128 128),Z2815,Z2815⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4076,Z7573,(R (R Z718 u77 77) u80 80)⟩,⟨Z1451,Z5014,Z1451,Z1451⟩,⟨Z2196,Z6012,Z2196,Z2196⟩,⟨(R Z2970 u60 60),(R Z6855 u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3339,(R Z7016 u108 108),(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),Z4380,(R Z7677 u128 128),(R u93 Z1070 93)⟩,⟨Z1712,Z5179,Z1712,Z1712⟩,⟨(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z6432,(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3632,Z7232,(R u16 (R u8 Z362 8) 16)⟩,⟨(R u8 Z1204 8),Z4551,(R Z7780 u108 108),(R u8 Z1204 8)⟩,⟨Z1854,Z5591,Z1854,Z1854⟩,⟨(R u113 Z2614 113),(R Z6641 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u79 Z544 79),Z3820,Z7512,(R u79 Z544 79)⟩,⟨Z1369,Z4915,Z1369,Z1369⟩,⟨(R u8 Z2049 8),Z5749,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2841,(R Z6805 u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u16 Z793 16),Z4103,(R Z7590 u108 108),(R u16 Z793 16)⟩,⟨(R u93 Z1486 93),Z5046,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2240 u108 108) u111 111),Z6084,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R Z3024 u60 60),Z6876,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R Z6925 u108 108),(R u65 Z24 65)⟩,⟨Z928,Z4148,(R Z7622 u128 128),Z928⟩,⟨(R u93 Z1528 93),Z5108,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2301 45),Z6192,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z194,Z3495,Z7091,Z194⟩,⟨Z1132,Z4447,Z7709,Z1132⟩,⟨Z1765,Z5460,Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z6504,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3691,Z7320,(R Z455 u77 77)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4600,(R Z7818 u108 108),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1940,Z5643,Z1940,Z1940⟩,⟨(R u62 Z2742 62),Z6713,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u16 Z576 16),Z3866,Z7536,(R u16 Z576 16)⟩,⟨Z1401,Z4973,Z1401,Z1401⟩,⟨(R u109 Z2122 109),Z5810,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,Z6826,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3234 u61 61),Z6974,(R u1 Z44 1)⟩,⟨(R Z985 u84 84),Z4174,(R Z7642 u128 128),(R Z985 u84 84)⟩,⟨(R u93 Z1583 93),Z5131,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2331 45),(R Z6268 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z283,Z3534,Z7131,Z283⟩,⟨Z1158,Z4492,Z7735,Z1158⟩,⟨Z1819,Z5502,Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z6556,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z492,Z3730,(R Z7376 u128 128),Z492⟩,⟨Z1310,Z4659,Z1310,Z1310⟩,⟨Z1969,Z5675,Z1969,Z1969⟩,⟨Z2783,(R Z6747 u128 128),Z2783,Z2783⟩⟩,⟨⟨(R Z615 u108 108),Z4050,Z7558,(R Z615 u108 108)⟩,⟨Z1419,Z4996,Z1419,Z1419⟩,⟨Z2171,Z5968,Z2171,Z2171⟩,⟨Z2893,Z6843,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3317,Z6995,(R u1 Z92 1)⟩,⟨(R u20 Z1003 20),Z4348,Z7661,(R u20 Z1003 20)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5153,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2383 45),Z6388,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u103 Z342 103),Z3579,Z7207,(R u103 Z342 103)⟩,⟨Z1190,Z4528,Z7761,Z1190⟩,⟨Z1835,Z5547,Z1835,Z1835⟩,⟨(R u49 Z2586 49),(R Z6601 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z510,Z3769,(R Z7500 u128 128),Z510⟩,⟨Z1348,Z4708,Z1348,Z1348⟩,⟨(R u103 Z2022 103),Z5720,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2819 103),(R Z6772 u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z722 u77 77),Z4082,Z7578,(R Z722 u77 77)⟩,⟨(R Z1460 u84 84),Z5020,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2209,(R Z6028 u128 128),Z2209,Z2209⟩,⟨(R u124 Z2987 124),Z6861,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3399,Z7025,(R u65 Z130 65)⟩,⟨Z1091,Z4396,(R Z7686 u128 128),Z1091⟩,⟨Z1734,Z5189,Z1734,Z1734⟩,⟨(R u49 Z2491 49),(R Z6448 u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3639,(R Z7247 u128 128),(R u8 Z366 8)⟩,⟨(R u20 Z1208 20),Z4562,(R Z7786 u128 128),(R u20 Z1208 20)⟩,⟨Z1863,Z5598,Z1863,Z1863⟩,⟨Z2628,(R (R Z6652 u108 108) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u79 Z550 79),Z3824,Z7516,(R u79 Z550 79)⟩,⟨Z1377,Z4952,Z1377,Z1377⟩,⟨(R u103 Z2058 103),Z5768,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2845,Z6809,Z2845,Z2845⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4108,(R Z7596 u128 128),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1492 93),Z5088,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2246,(R Z6100 u128 128),Z2246,Z2246⟩,⟨(R u124 Z3030 124),(R Z6882 u128 128),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3035 124),Z6896,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4131,Z7602,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,Z5093,Z1500,Z1500⟩,⟨Z2255,Z6128,Z2255,Z2255⟩⟩,⟨⟨(R u8 Z159 8),Z3427,Z7039,(R u8 Z159 8)⟩,⟨Z1114,Z4406,Z7692,Z1114⟩,⟨Z1750,Z5434,Z1750,Z1750⟩,⟨(R u49 Z2502 49),Z6464,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3649,(R Z7265 u108 108),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u20 (R u8 Z1213 8) 20),Z4567,(R Z7793 u128 128),(R u20 (R u8 Z1213 8) 20)⟩,⟨(R Z1869 u108 108),Z5604,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u124 Z2662 124),(R Z6672 u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u79 Z557 79),Z3843,Z7522,(R u79 Z557 79)⟩,⟨Z1384,Z4959,Z1384,Z1384⟩,⟨Z2067,Z5775,Z2067,Z2067⟩,⟨Z2851,Z6815,Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u62 Z3176 62),(R Z6952 u108 108),(R u65 Z29 65)⟩,⟨Z934,Z4155,(R Z7631 u128 128),Z934⟩,⟨(R Z1552 u126 126),Z5116,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2310 45),Z6212,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3503,(R Z7111 u108 108),(R u65 Z227 65)⟩,⟨Z1138,Z4454,(R (R Z7717 u108 108) u128 128),Z1138⟩,⟨(R Z1788 u39 39),Z5469,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2520 113),Z6524,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z475,Z3713,Z7340,Z475⟩,⟨Z1254,Z4608,(R (R Z7826 u108 108) u128 128),Z1254⟩,⟨Z1947,Z5656,Z1947,Z1947⟩,⟨Z2750,Z6721,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z582 16),Z3876,Z7542,(R u16 Z582 16)⟩,⟨Z1407,Z4980,Z1407,Z1407⟩,⟨Z2150,Z5843,Z2150,Z2150⟩,⟨Z2876,Z6831,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3260 u111 111) u128 128),Z6980,(R u65 Z65 65)⟩,⟨(R u20 Z992 20),Z4188,Z7647,(R u20 Z992 20)⟩,⟨(R u93 Z1594 93),Z5138,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2336 45),Z6288,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3542,(R Z7144 u128 128),(R Z294 u72 72)⟩,⟨Z1170,Z4498,Z7742,Z1170⟩,⟨Z1824,Z5522,Z1824,Z1824⟩,⟨(R u113 Z2554 113),Z6569,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z499,Z3738,(R Z7391 u128 128),Z499⟩,⟨Z1327,Z4676,Z1327,Z1327⟩,⟨Z1974,Z5694,Z1974,Z1974⟩,⟨Z2792,Z6753,Z2792,Z2792⟩⟩,⟨⟨(R u16 Z682 16),Z4066,(R Z7566 u128 128),(R u16 Z682 16)⟩,⟨(R u20 Z1430 20),Z5003,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2184 u108 108),Z5988,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2933 113),Z6848,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3324,Z7003,(R u1 Z103 1)⟩,⟨(R u20 Z1008 20),Z4356,(R Z7668 u108 108),(R u20 Z1008 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5161,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u16 Z2451 16),Z6405,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3594,Z7219,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1197,Z4534,(R Z7768 u128 128),Z1197⟩,⟨Z1840,Z5568,Z1840,Z1840⟩,⟨(R u49 Z2591 49),Z6620,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z534 u15 15),Z3797,(R Z7505 u108 108),(R Z534 u15 15)⟩,⟨Z1356,Z4907,Z1356,Z1356⟩,⟨(R (R u103 Z2029 103) u111 111),Z5734,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u103 Z2827 103),Z6794,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4088,Z7583,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1474 29),Z5028,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2215,Z6056,Z2215,Z2215⟩,⟨Z3012,(R Z6866 u108 108),Z3012,Z3012⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 Z3087 124),Z6905,(R u1 Z16 1)⟩,⟨Z883,Z4138,(R Z7611 u128 128),Z883⟩,⟨(R u29 Z1505 29),Z5098,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2265 u60 60),(R Z6144 u108 108),(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨Z182,Z3454,Z7084,Z182⟩,⟨Z1119,Z4424,(R Z7698 u108 108),Z1119⟩,⟨Z1756,Z5447,Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z6480,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z406,Z3671,(R (R Z7277 u108 108) u128 128),Z406⟩,⟨(R u20 Z1219 20),Z4573,(R Z7798 u108 108),(R u20 Z1219 20)⟩,⟨(R u109 Z1906 109),Z5613,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2677 u84 84),(R Z6688 u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z567,Z3850,Z7526,Z567⟩,⟨Z1389,Z4965,Z1389,Z1389⟩,⟨(R Z2082 u72 72),Z5785,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2855,Z6819,Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u62 (R Z3182 u61 61) 62),Z6963,(R u65 Z34 65)⟩,⟨(R u20 Z943 20),Z4164,Z7635,(R u20 Z943 20)⟩,⟨(R u29 Z1557 29),Z5121,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2316 109),(R Z6232 u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z247,Z3510,Z7119,Z247⟩,⟨Z1144,Z4470,Z7725,Z1144⟩,⟨(R u103 Z1797 103),Z5477,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2524 49),Z6536,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z482,Z3719,Z7353,Z482⟩,⟨(R u93 Z1286 93),Z4649,Z7835,(R u93 Z1286 93)⟩,⟨Z1951,Z5662,Z1951,Z1951⟩,⟨Z2763,Z6729,Z2763,Z2763⟩⟩,⟨⟨Z593,Z3880,(R Z7546 u108 108),Z593⟩,⟨Z1411,Z4985,Z1411,Z1411⟩,⟨Z2157,Z5856,Z2157,Z2157⟩,⟨Z2885,Z6836,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u62 Z3268 62),Z6984,(R u65 Z69 65)⟩,⟨(R u20 Z996 20),Z4327,(R Z7653 u108 108),(R u20 Z996 20)⟩,⟨Z1624,Z5143,Z1624,Z1624⟩,⟨(R u109 Z2356 109),Z6353,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z298,Z3569,(R (R Z7157 u108 108) u128 128),Z298⟩,⟨Z1175,Z4515,(R Z7749 u108 108),Z1175⟩,⟨Z1828,Z5535,Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z6580,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z503,Z3759,Z7491,Z503⟩,⟨Z1335,Z4691,Z1335,Z1335⟩,⟨(R u103 Z2007 103),Z5710,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2810 u39 39),Z6759,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z714,Z4072,Z7570,Z714⟩,⟨Z1445,Z5008,Z1445,Z1445⟩,⟨(R Z2188 u108 108),(R Z6001 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u62 Z2952 62),Z6852,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3333,Z7011,(R u65 Z117 65)⟩,⟨(R u20 Z1014 20),Z4376,Z7673,(R u20 Z1014 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5174,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2456,Z6420,Z2456,Z2456⟩⟩,⟨⟨(R u8 Z359 8),Z3615,Z7228,(R u8 Z359 8)⟩,⟨Z1201,Z4539,(R Z7775 u128 128),Z1201⟩,⟨Z1848,Z5580,Z1848,Z1848⟩,⟨(R u113 Z2605 113),(R Z6632 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z541,Z3814,Z7509,Z541⟩,⟨Z1360,Z4911,Z1360,Z1360⟩,⟨(R u8 Z2045 8),Z5742,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u103 Z2833 103),Z6800,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z790 16),Z4099,(R Z7587 u128 128),(R u16 Z790 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5041,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6072,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R Z3021 u60 60),Z6871,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6914,(R u65 Z21 65)⟩,⟨Z908,Z4144,(R (R Z7617 u108 108) u128 128),Z908⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5104,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2297 45),Z6172,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3488,(R Z7088 u108 108),(R Z191 u84 84)⟩,⟨Z1127,Z4435,(R Z7704 u128 128),Z1127⟩,⟨Z1761,Z5457,Z1761,Z1761⟩,⟨(R u113 Z2512 113),(R Z6492 u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3677,Z7308,(R u65 Z441 65)⟩,⟨Z1231,Z4595,Z7810,Z1231⟩,⟨Z1930,Z5634,Z1930,Z1930⟩,⟨Z2731,(R Z6705 u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u16 Z572 16),Z3856,(R Z7532 u108 108),(R u16 Z572 16)⟩,⟨Z1395,Z4969,Z1395,Z1395⟩,⟨(R u109 Z2115 109),Z5802,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2864,Z6823,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3228,Z6971,(R u1 Z41 1)⟩,⟨Z980,Z4170,Z7639,Z980⟩,⟨(R u93 Z1580 93),Z5127,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6256,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩⟩,⟨⟨Z267,Z3530,(R Z7127 u128 128),Z267⟩,⟨Z1148,Z4476,(R Z7731 u128 128),Z1148⟩,⟨(R u103 Z1810 103),Z5493,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2530 49),(R Z6544 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z488,Z3725,Z7364,Z488⟩,⟨Z1304,Z4655,(R Z7845 u128 128),Z1304⟩,⟨Z1964,Z5667,Z1964,Z1964⟩,⟨Z2776,Z6740,Z2776,Z2776⟩⟩,⟨⟨(R Z612 u80 80),Z3884,Z7552,(R Z612 u80 80)⟩,⟨(R u20 Z1415 20),Z4991,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2161,Z5956,Z2161,Z2161⟩,⟨(R Z2890 u128 128),Z6840,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨Z88,(R u62 Z3278 62),Z6992,Z88⟩,⟨(R u20 Z1000 20),Z4343,Z7658,(R u20 Z1000 20)⟩,⟨Z1643,Z5150,Z1643,Z1643⟩,⟨(R u109 Z2362 109),Z6372,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z3575,(R Z7187 u128 128),(R (R Z326 u15 15) u39 39)⟩,⟨Z1182,Z4520,Z7754,Z1182⟩,⟨Z1832,Z5541,Z1832,Z1832⟩,⟨(R u49 Z2577 49),Z6596,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z507,Z3763,Z7495,Z507⟩,⟨Z1344,Z4696,Z1344,Z1344⟩,⟨(R u103 Z2015 103),Z5716,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2816 103),Z6767,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4078,Z7575,(R (R Z719 u77 77) u80 80)⟩,⟨(R u124 Z1452 124),Z5015,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2197,Z6016,Z2197,Z2197⟩,⟨(R u124 Z2975 124),(R Z6856 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3382,(R Z7017 u108 108),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),Z4384,Z7680,(R u93 Z1076 93)⟩,⟨Z1723,Z5182,Z1723,Z1723⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),Z6436,(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩⟩,⟨⟨(R u8 Z363 8),Z3633,Z7233,(R u8 Z363 8)⟩,⟨Z1205,Z4552,(R (R Z7781 u108 108) u128 128),Z1205⟩,⟨Z1856,Z5593,Z1856,Z1856⟩,⟨(R u113 Z2615 113),(R Z6644 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u79 Z545 79),Z3821,Z7513,(R u79 Z545 79)⟩,⟨Z1370,Z4916,Z1370,Z1370⟩,⟨(R u8 Z2050 8),Z5754,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2842,Z6806,Z2842,Z2842⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4104,Z7591,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1488 93),Z5047,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2241 u111 111),Z6088,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3026 124),(R Z6877 u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 (R u93 Z3147 93) 109),Z6946,(R u65 Z25 65)⟩,⟨(R Z930 u84 84),Z4150,Z7624,(R Z930 u84 84)⟩,⟨(R u93 Z1529 93),Z5109,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2303 45),Z6196,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3496,Z7093,(R u1 Z195 1)⟩,⟨Z1133,Z4448,(R Z7711 u128 128),Z1133⟩,⟨Z1773,Z5463,Z1773,Z1773⟩,⟨(R u113 Z2516 113),(R Z6508 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z459,Z3707,Z7332,Z459⟩,⟨(R (R Z1250 u72 72) u84 84),Z4602,(R Z7821 u108 108),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1941,Z5646,Z1941,Z1941⟩,⟨(R u62 Z2743 62),Z6714,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u16 Z577 16),Z3868,(R Z7538 u128 128),(R u16 Z577 16)⟩,⟨Z1402,Z4974,Z1402,Z1402⟩,⟨Z2133,Z5813,Z2133,Z2133⟩,⟨Z2869,Z6827,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3235 u61 61),(R Z6975 u108 108),(R u1 Z45 1)⟩,⟨(R Z986 u84 84),Z4175,Z7643,(R Z986 u84 84)⟩,⟨(R u93 Z1590 93),Z5132,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6272,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z290,Z3536,Z7132,Z290⟩,⟨Z1161,Z4493,Z7736,Z1161⟩,⟨Z1820,Z5505,Z1820,Z1820⟩,⟨(R u113 Z2550 113),Z6560,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z495,Z3732,(R Z7377 u108 108),Z495⟩,⟨Z1317,Z4671,Z1317,Z1317⟩,⟨Z1970,Z5676,Z1970,Z1970⟩,⟨(R Z2784 u126 126),Z6748,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4051,Z7559,(R (R Z616 u80 80) u108 108)⟩,⟨(R u20 Z1421 20),Z4997,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2179,Z5976,Z2179,Z2179⟩,⟨(R u49 Z2895 49),Z6844,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3318,Z6996,(R u1 Z99 1)⟩,⟨(R u20 Z1004 20),Z4350,Z7662,(R u20 Z1004 20)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5156,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u45 Z2385 45),(R Z6397 u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u79 Z343 79),Z3585,Z7209,(R u79 Z343 79)⟩,⟨Z1191,Z4529,(R Z7762 u128 128),Z1191⟩,⟨Z1836,Z5550,Z1836,Z1836⟩,⟨(R u49 Z2587 49),(R Z6604 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z511,Z3774,Z7501,Z511⟩,⟨Z1349,Z4718,Z1349,Z1349⟩,⟨(R (R u103 Z2024 103) u111 111),Z5721,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2820,Z6774,Z2820,Z2820⟩⟩,⟨⟨(R u79 Z767 79),Z4083,Z7579,(R u79 Z767 79)⟩,⟨(R u29 Z1468 29),Z5022,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2210,Z6032,Z2210,Z2210⟩,⟨(R u124 Z2988 124),(R Z6862 u128 128),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨Z141,Z3413,(R Z7026 u128 128),Z141⟩,⟨Z1095,Z4400,(R Z7687 u128 128),Z1095⟩,⟨Z1735,Z5420,Z1735,Z1735⟩,⟨(R u49 Z2492 49),Z6452,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3641,Z7248,(R u16 (R u8 Z367 8) 16)⟩,⟨(R u8 Z1209 8),Z4563,Z7788,(R u8 Z1209 8)⟩,⟨(R Z1865 u108 108),Z5599,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u20 Z2647 20),Z6656,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u79 Z551 79),Z3826,Z7517,(R u79 Z551 79)⟩,⟨Z1380,Z4953,Z1380,Z1380⟩,⟨(R u103 Z2059 103),Z5769,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2846,Z6810,Z2846,Z2846⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4118,Z7597,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),Z5089,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2247,Z6108,Z2247,Z2247⟩,⟨(R u124 Z3031 124),(R Z6883 u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39901 ok39901)
