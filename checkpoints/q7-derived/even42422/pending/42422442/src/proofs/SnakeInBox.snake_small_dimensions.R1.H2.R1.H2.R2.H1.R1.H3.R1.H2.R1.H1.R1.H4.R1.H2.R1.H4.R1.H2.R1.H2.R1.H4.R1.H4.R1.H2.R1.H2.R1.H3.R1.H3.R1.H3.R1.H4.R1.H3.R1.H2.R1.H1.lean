import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s40065 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 6124958618387998687240) (lf 57349)) (node (lf 11745452171) (lf 13422362691) (lf 7305793441184017317910) (lf 11745452171)) (node (lf 1035945575462789314) (lf 9150404802561591132190) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449976939) (lf 9371954913417183887446) (lf 7449976939) (lf 7449976939))) (node (node (lf 7305658333200028598407) (lf 3391869) (lf 8781695088973470040072) (lf 7305658333200028598407)) (node (lf 12282388627) (lf 1144052856904466556) (lf 1107982276497424422) (lf 12282388627)) (node (lf 16309199059) (lf 117659287601196) (lf 16309199059) (lf 16309199059)) (node (lf 112434676557187076642734132) (lf 738668406630473742) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 29139004465171) (lf 1144000075715338268) (lf 8781532961585907662860) (lf 29139004465171)) (node (lf 1515577) (lf 13422362640) (lf 8707800059272789360708) (lf 1515577)) (node (lf 1810635) (lf 9371954891426951331886) (lf 1810635) (lf 1810635)) (node (lf 8121131065) (lf 747687700647411739) (lf 8121131065) (lf 8121131065))) (node (node (lf 34636696838159) (lf 1008901984982138926) (lf 792716007721582612) (lf 34636696838159)) (node (lf 16980091061) (lf 9371765730346996776988) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 116561118134336) (lf 1876163) (lf 1876163)) (node (lf 3449251) (lf 1130533261190987832) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 3342663) (lf 8781325793804024987656) (lf 1335435)) (node (lf 130304007577765) (lf 14228676692) (lf 7305658340891777351716) (lf 130304007577765)) (node (lf 57729796874309) (lf 117658348077086) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980484269) (lf 747682759421771784) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476770955) (lf 95662008287248) (lf 6124985642184786214924) (lf 11476770955)) (node (lf 134702591025331) (lf 1008893184392282128) (lf 9076861025044543668262) (lf 134702591025331)) (node (lf 134704470204565) (lf 9298276000423524368428) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513076) (lf 1044920335231418382) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1237015) (lf 10603749406) (lf 792716007318929422) (lf 1237015)) (node (lf 136902151184567) (lf 1144031961552699408) (lf 9076897071433748742214) (lf 136902151184567)) (node (lf 6510321693) (lf 9298059832039456702516) (lf 6510321693) (lf 6510321693)) (node (lf 136905708339384) (lf 1098968479434702884) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 123158188507292) (lf 954862082686738484) (lf 8560036929110215540756) (lf 123158188507292)) (node (lf 12953575607) (lf 139648446742556) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 9298276011418640646208) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 1107993270875504708) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 9002758780282980319240) (lf 9463472261)) (node (lf 11142328850567594852390) (lf 963886879429279828) (lf 7305739405685070168100) (lf 11142328850567594852390)) (node (lf 128106595131529) (lf 9372080983420424912926) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960177) (lf 1071941932593037320) (lf 16040960177) (lf 16040960177))) (node (node (lf 94568470126724) (lf 116561319460880) (lf 6789140486433576091660) (lf 94568470126724)) (node (lf 31339772796967) (lf 900815587817930768) (lf 1044943977013116998) (lf 31339772796967)) (node (lf 135804116164759) (lf 9297978763947629002798) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775538359) (lf 882790749048438804) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118209782145171) (lf 783720904101576748) (lf 6789149494732342476814) (lf 118209782145171)) (node (lf 1548467) (lf 9150296715071022415900) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 9372062981116543303732) (lf 8523604055) (lf 8523604055)) (node (lf 1139548160517701820) (lf 1130533259983028262) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1026919682631049378) (lf 963870386754863158) (lf 7674737328758622568468) (lf 1026919682631049378)) (node (lf 12953559217) (lf 6715389548831227346974) (lf 12953559217) (lf 12953559217)) (node (lf 15369543845) (lf 9150593976835685220424) (lf 15369543845) (lf 15369543845)) (node (lf 3473695) (lf 1130537660848177232) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543626759) (lf 3285391) (lf 8560172030501967134728) (lf 1543626759)) (node (lf 8781505959783715651726) (lf 1144031964036055126) (lf 8707800041680603316260) (lf 8781505959783715651726)) (node (lf 7449665551) (lf 100067101294636) (lf 7449665551) (lf 7449665551)) (node (lf 16577896691) (lf 1130504670935449612) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361898509) (lf 783715955829489692) (lf 936845488912203788) (lf 44531361898509)) (node (lf 135802505339063) (lf 864791188308672528) (lf 7674737348549831868472) (lf 135802505339063)) (node (lf 6510256201) (lf 116559910174766) (lf 6510256201) (lf 6510256201)) (node (lf 9372063017957968232630) (lf 96767426347030) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 253979) (lf 1116999921515298860) (lf 7674674275065304383502) (lf 253979)) (node (lf 4362575925) (lf 8264925057125391384604) (lf 4362575925) (lf 4362575925)) (node (lf 15101321425) (lf 136351656640566) (lf 15101321425) (lf 15101321425)) (node (lf 8523620417) (lf 138004548419692) (lf 8523620417) (lf 8523620417))) (node (node (lf 8486322024707295297670) (lf 954868679756505152) (lf 8560027923010472411158) (lf 8486322024707295297670)) (node (lf 11953940565910645915652) (lf 9150368773764572102686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577847527) (lf 138553498501216) (lf 16577847527) (lf 16577847527)) (node (lf 3457327) (lf 1130537662861443182) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548883) (lf 3506497) (lf 9002650693891923230728) (lf 548883)) (node (lf 1417261) (lf 963880277192015907) (lf 7674737329858134196246) (lf 1417261)) (node (lf 1035945575395639430) (lf 105563719991326) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 9372063005305799114848) (lf 16040943819) (lf 16040943819))) (node (node (lf 40133315338245) (lf 3359103) (lf 9076870015751124008968) (lf 40133315338245)) (node (lf 31339638579237) (lf 864776894657298448) (lf 8560118003799113007142) (lf 31339638579237)) (node (lf 1744981) (lf 139649520484396) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 747682759824424974) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182981046450943836164) (lf 783715955963707422) (lf 8781695091172493295628) (lf 10182981046450943836164)) (node (lf 4362543159) (lf 1135017065582231568) (lf 9003056050843736145988) (lf 4362543159)) (node (lf 1827019) (lf 8264961099116549947444) (lf 1827019) (lf 1827019)) (node (lf 991337) (lf 828752495148040219) (lf 991337) (lf 991337))) (node (node (lf 10551960982613777399822) (lf 1135002771931029550) (lf 6125057704176870785044) (lf 10551960982613777399822)) (node (lf 9298023808193998979228) (lf 9150449837458353291292) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892547) (lf 138551351017536) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 1130538758749208632) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 7231862342004387381256) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 15033172035) (lf 9002758795676143108132) (lf 130303739076749)) (node (lf 57729259970569) (lf 139648580960286) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960495) (lf 828747552714588168) (lf 7449960495) (lf 7449960495))) (node (node (lf 7453250302387237781643) (lf 100059182293008) (lf 7674512144379207122956) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 783720896249823248) (lf 1044936280431722552) (lf 134702591025317)) (node (lf 1098995421161226388) (lf 98967723868206) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040562678857908) (lf 1130534357884059662) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10256777031044682629126) (lf 963877533244899358) (lf 9076473702282449567758) (lf 10256777031044682629126)) (node (lf 16711622837) (lf 1135043453861691408) (lf 9076897090125446414440) (lf 16711622837)) (node (lf 15101305045) (lf 123157382692916) (lf 15101305045) (lf 15101305045)) (node (lf 2072827) (lf 138000521805862) (lf 2072827) (lf 2072827))) (node (node (lf 417827) (lf 1008913530995081268) (lf 891809493175287828) (lf 417827)) (node (lf 12819292335) (lf 9371900838335818137628) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 117661166649416) (lf 7852564549) (lf 7852564549)) (node (lf 3277079) (lf 1044943973456347206) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3195235) (lf 936845488643768328) (lf 10000375941)) (node (lf 97318524510375) (lf 1117009266760155220) (lf 9076626836764408348708) (lf 97318524510375)) (node (lf 8560226109437932765320) (lf 7895990184446622285868) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906709713) (lf 1107970729612066824) (lf 15906709713) (lf 15906709713))) (node (node (lf 2080514063) (lf 123156241842192) (lf 8560027917512914272268) (lf 2080514063)) (node (lf 65424767508503) (lf 1008901980485435408) (lf 1107994371796418630) (lf 65424767508503)) (node (lf 1108007568553951430) (lf 7822284274044454305838) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775440087) (lf 1130517865612050452) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10134659209) (lf 864785697394393132) (lf 8707610878401625505806) (lf 10134659209)) (node (lf 1564851) (lf 94568469331996) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 8265006136212335362102) (lf 8523603999) (lf 8523603999)) (node (lf 115457101795695841518534718) (lf 1130537658029604902) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368103) (lf 1008913531129298998) (lf 8707800032884510294036) (lf 1368103)) (node (lf 581699) (lf 7895981169550786134046) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 9372062992111659581512) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 1071984265065775208) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764917767) (lf 3195253) (lf 9076680864566774104072) (lf 4764917767)) (node (lf 11879702701) (lf 1135030259721961539) (lf 8707908128071660404772) (lf 11879702701)) (node (lf 12322920488879407054862) (lf 9297978762848117375020) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16577880243) (lf 936833944040112140) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389073414974177288) (lf 864780749122306076) (lf 1098975075497836556) (lf 10035389073414974177288)) (node (lf 100617327796375) (lf 963870381587218448) (lf 9076689898154307928120) (lf 100617327796375)) (node (lf 1549291054145634376) (lf 138550143057966) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 2039929) (lf 882790749182656534) (lf 2039929) (lf 2039929))) (node (node (lf 1269907) (lf 1144008871808360492) (lf 9076626824669780443150) (lf 1269907)) (node (lf 4094074925) (lf 98966515908636) (lf 4094074925) (lf 4094074925)) (node (lf 876645) (lf 9150539923744552026166) (lf 876645) (lf 876645)) (node (lf 8120967233) (lf 138005085290612) (lf 8120967233) (lf 8120967233))) (node (node (lf 3825524745) (lf 1008911880586788928) (lf 7231871356900223533078) (lf 3825524745)) (node (lf 1026937276696404162) (lf 98966650126366) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781927) (lf 139654889193596) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 6051162634893771505672) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 7674512142180183867400) (lf 1204357)) (node (lf 11068532857727317475340) (lf 1117002669690388552) (lf 9076734915458884042774) (lf 11068532857727317475340)) (node (lf 57729259987013) (lf 9298023791147809767454) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478765) (lf 1130480481410842632) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13490004101) (lf 3539327) (lf 6789041407241773760524) (lf 13490004101)) (node (lf 31339638464533) (lf 1144000075715018768) (lf 8707745999584586399782) (lf 31339638464533)) (node (lf 7852433429) (lf 9298113870836938735660) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028021) (lf 138000521609230) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537312389) (lf 819744752982736926) (lf 9076897039547911536652) (lf 10537312389)) (node (lf 66524816023605) (lf 16643981328) (lf 8707800060372300988486) (lf 66524816023605)) (node (lf 2056403) (lf 105565196386356) (lf 2056403) (lf 2056403)) (node (lf 136905775554793) (lf 891802896575283236) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1302685) (lf 1144021519413788718) (lf 7305649324896429572116) (lf 1302685)) (node (lf 4362592287) (lf 7896107269240841109532) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 9150539929242110165056) (lf 1925283) (lf 1925283)) (node (lf 3358987) (lf 1130517868833275972) (lf 3358987) (lf 3358987)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 8707601867903835865096) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 16644595832) (lf 891809494249029668) (lf 8707655931444491223180)) (node (lf 114912455614661) (lf 8265105202209998159902) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718443) (lf 891797947497889800) (lf 17114718443) (lf 17114718443))) (node (node (lf 24740957921293) (lf 105564055535632) (lf 6051207673089068548108) (lf 24740957921293)) (node (lf 134702322458773) (lf 11543085072) (lf 891820490170613828) (lf 134702322458773)) (node (lf 5839151127) (lf 9297969756748374245422) (lf 5839151127) (lf 5839151127)) (node (lf 66528440148023) (lf 1130485979774369812) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12282159251) (lf 1116979577060089886) (lf 7231862345302922264590) (lf 12282159251)) (node (lf 499755) (lf 6420178592157042720796) (lf 499755) (lf 499755)) (node (lf 16980353181) (lf 8265096207105371308084) (lf 16980353181) (lf 16980353181)) (node (lf 2072701) (lf 1130511269750145062) (lf 2072701) (lf 2072701))) (node (node (lf 1466531) (lf 1135006070465912884) (lf 8707691946493453205524) (lf 1466531)) (node (lf 17114325167) (lf 9150593952646429409308) (lf 17114325167) (lf 17114325167)) (node (lf 16443580645) (lf 139651399532616) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 1130534361642156102) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 1098975075229401096) (lf 13221666949)) (node (lf 131403519221903) (lf 1135023662652096579) (lf 8707745998485074772004) (lf 131403519221903)) (node (lf 1663051) (lf 9371729710346070769708) (lf 1663051) (lf 1663051)) (node (lf 130857723298000) (lf 698139315498287116) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 3154370575) (lf 138549404860432) (lf 7231871351402665394188) (lf 3154370575)) (node (lf 93696104730989123407855654) (lf 819754091852234768) (lf 1108016362028974190) (lf 93696104730989123407855654)) (node (lf 1108007568553853078) (lf 9298023799943902789678) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310421687) (lf 1130533258775068692) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12416376969) (lf 13087637548) (lf 882802293517877262) (lf 12416376969)) (node (lf 1466539) (lf 9150359765465805717532) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 109963377180726) (lf 17114587351) (lf 17114587351)) (node (lf 1148555360443547838) (lf 138001864065092) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88859811120685952352403462) (lf 1144014371850010678) (lf 9003074038853966594068) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 9371720695450234617886) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 136353669906516) (lf 7449927719) (lf 7449927719)) (node (lf 3326247) (lf 1108013062084804712) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3211639) (lf 8781541966586139164680) (lf 11208302727)) (node (lf 1466419) (lf 1135043456478969976) (lf 9076897052742051069988) (lf 1466419)) (node (lf 5436416017) (lf 8265006130714777223212) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867123) (lf 1062934733606715404) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1204243) (lf 10469531676) (lf 7674674273965792755724) (lf 1204243)) (node (lf 135802505322663) (lf 1144014369366392848) (lf 9076861034940148318264) (lf 135802505322663)) (node (lf 1549304248956256328) (lf 9150539919346505515054) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 8121147497) (lf 1130531059885998102) (lf 8121147497) (lf 8121147497))) (node (node (lf 10478164998020038606868) (lf 864786796906020910) (lf 7674737325460087685134) (lf 10478164998020038606868)) (node (lf 8389107757) (lf 9150395794262824747036) (lf 8389107757) (lf 8389107757)) (node (lf 876647) (lf 9298167919530025418806) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 1130511270958104632) (lf 3187075) (lf 3187075))) (node (node (lf 7046897701) (lf 1116999922857476160) (lf 828759098526203926) (lf 7046897701)) (node (lf 1026937276495052932) (lf 9297969747952281223198) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712016103) (lf 9150593983432754987092) (lf 16712016103) (lf 16712016103)) (node (lf 3211577) (lf 7231754255613330292744) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 7231799291609604079624) (lf 1204359)) (node (lf 95119232770189) (lf 1144024269602144328) (lf 9076897045045469675542) (lf 95119232770189)) (node (lf 7047028807) (lf 8265042151815214858270) (lf 7047028807) (lf 7047028807)) (node (lf 16980484331) (lf 1130484879457419272) (lf 16980484331) (lf 16980484331))) (node (node (lf 5033271307) (lf 89620801110032) (lf 9002650696090946486284) (lf 5033271307)) (node (lf 93089501971846011145191444) (lf 864777994168942608) (lf 8560226090190170095654) (lf 93089501971846011145191444)) (node (lf 117112149942421) (lf 9371909854331165917228) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 1130511268139532302) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295408773) (lf 864777994370547742) (lf 6789068429939049660430) (lf 14295408773)) (node (lf 106115288719541) (lf 1117009263874179088) (lf 8707908146763358076998) (lf 106115288719541)) (node (lf 9224371956932425629850) (lf 9298023803242437673012) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905708437736) (lf 1130517866685792292) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1843359) (lf 12080930868) (lf 792724803814735892) (lf 1843359)) (node (lf 8523341879) (lf 117658213859356) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 9150548936441364922432) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 1130533261996294212) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3293529) (lf 7305658325498614562824) (lf 4630618117)) (node (lf 1433647) (lf 17046986878) (lf 1071953479344177188) (lf 1433647)) (node (lf 114912455614601) (lf 9298167906335885885470) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718383) (lf 1044920334828765192) (lf 17114718383) (lf 17114718383))) (node (node (lf 774704907278172292) (lf 548880) (lf 7674521151578461880332) (lf 774704907278172292)) (node (lf 9002839869819446395028) (lf 1135001672419213328) (lf 1071964475265761348) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 7822239238048180518958) (lf 65426780905495) (lf 65426780905495)) (node (lf 113038991888536552793096246) (lf 96767426330644) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14429708439) (lf 1135014319085289502) (lf 8781388847497343172622) (lf 14429708439)) (node (lf 417835) (lf 86871887822876) (lf 417835) (lf 417835)) (node (lf 794719) (lf 9150593965840568942644) (lf 794719) (lf 794719)) (node (lf 139104664527037) (lf 1130517866820010022) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99517413499013) (lf 864791188510081078) (lf 7674728321559367811092) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 9372062967922403770396) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 9298113886230101524552) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 1130531063778312272) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3244397) (lf 7674674271766769500168) (lf 1006706695)) (node (lf 131403384938639) (lf 1117010363385823299) (lf 8707755005684329529380) (lf 131403384938639)) (node (lf 7449747527) (lf 8264952087519248678956) (lf 7449747527) (lf 7449747527)) (node (lf 130857454665904) (lf 1130494775330652172) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 95668115988618) (lf 139651063988240) (lf 9076545758776975998988) (lf 95668115988618)) (node (lf 101717107957911) (lf 1008905279020367888) (lf 8707746009480191049784) (lf 101717107957911)) (node (lf 8120885333) (lf 7896107279136445759534) (lf 8120885333) (lf 8120885333)) (node (lf 140204310192311) (lf 1107970730417373204) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1515657) (lf 963864884029186092) (lf 1062946278613024782) (lf 1515657)) (node (lf 2056363) (lf 7379481341585722294300) (lf 2056363) (lf 2056363)) (node (lf 6510338129) (lf 9371846809433940754486) (lf 6510338129) (lf 6510338129)) (node (lf 8523849825) (lf 138002669371472) (lf 8523849825) (lf 8523849825))) (node (node (lf 819750800901554310) (lf 12886237248) (lf 6789140491931134230550) (lf 819750800901554310)) (node (lf 11953940565910847266882) (lf 95668115193886) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040927463) (lf 136353804124246) (lf 16040927463) (lf 16040927463)) (node (lf 3506477) (lf 1099008061853302892) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355835527) (lf 3342711) (lf 8707800026287440527368) (lf 13355835527)) (node (lf 7717969971) (lf 1144050657881211000) (lf 936845490657034278) (lf 7717969971)) (node (lf 15101206729) (lf 109962706092076) (lf 15101206729) (lf 15101206729)) (node (lf 68727329169461) (lf 1107970729880502284) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161191059) (lf 1008913529384468508) (lf 9076626823570268815372) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1008911876090232848) (lf 8707755023276515573828) (lf 9076653869361651925142)) (node (lf 680011) (lf 9150548926545760272430) (lf 680011) (lf 680011)) (node (lf 66528440295481) (lf 1098963531296833558) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12684861581) (lf 11678277678) (lf 9002947934765865107470) (lf 12684861581)) (node (lf 12953559197) (lf 7896026204447548293148) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 9372080996614564446262) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 1130517868027969592) (lf 3285391) (lf 3285391))) (node (node (lf 3154485291) (lf 1144019866924638272) (lf 7231952421693516349462) (lf 3154485291)) (node (lf 127008023060679) (lf 100066161770526) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241481) (lf 9372062998708729348180) (lf 15638241481) (lf 15638241481)) (node (lf 3473723) (lf 9002641686692668473352) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 792711608869699592) (lf 155653)) (node (lf 15772016811) (lf 13423370312) (lf 8560172038198548529174) (lf 15772016811)) (node (lf 963880284776317062) (lf 9297978755151535980574) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040960235) (lf 9298276023513268551766) (lf 16040960235) (lf 16040960235))) (node (node (lf 1122313) (lf 3416479) (lf 9003056017858387312648) (lf 1122313)) (node (lf 16308953267) (lf 711654505045000208) (lf 7231952430489609371686) (lf 16308953267)) (node (lf 16309215443) (lf 123156845821996) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028083) (lf 738675560569667598) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29139004465157) (lf 1144021518205829148) (lf 8560181039900245147660) (lf 29139004465157)) (node (lf 35737953558581) (lf 954873077803057168) (lf 9002947964452679057476) (lf 35737953558581)) (node (lf 2056413) (lf 9298276001523035996206) (lf 2056413) (lf 2056413)) (node (lf 8121131113) (lf 747687708499165220) (lf 8121131113) (lf 8121131113))) (node (node (lf 10551816850382935736334) (lf 1008913530592428078) (lf 7674521155976508391444) (lf 10551816850382935736334)) (node (lf 12684992669) (lf 105563585773596) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 117660629778496) (lf 1876131) (lf 1876131)) (node (lf 3482023) (lf 1071957876786708536) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3359055) (lf 6125057697579801018376) (lf 1597579)) (node (lf 103915728511117) (lf 14362632278) (lf 7674593222366639472676) (lf 103915728511117)) (node (lf 44535120437257) (lf 123155906297886) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127590573) (lf 1130494775062216712) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624254603) (lf 107214061027344) (lf 792714907673067532) (lf 13624254603)) (node (lf 134702322573477) (lf 1116979577059786768) (lf 882806693846089784) (lf 134702322573477)) (node (lf 1098999269653364932) (lf 9372062976718496792620) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618382004) (lf 1130531059349127182) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 30238650327059) (lf 954849988058832926) (lf 6789077437138304417806) (lf 30238650327059)) (node (lf 16711622839) (lf 1117015860944044048) (lf 9003056057440805912656) (lf 16711622839)) (node (lf 8389369941) (lf 9371846808334429126708) (lf 8389369941) (lf 8389369941)) (node (lf 136905574121656) (lf 1107975678689460260) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 303139) (lf 954870335466537012) (lf 8707610881700160389140) (lf 303139)) (node (lf 12953575599) (lf 8265096193911231774748) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 9372062987713613070400) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 1130538759554515012) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 828759097586679816) (lf 10000343173)) (node (lf 11142328842320922066958) (lf 963886874261880899) (lf 7674674287159932289060) (lf 11142328842320922066958)) (node (lf 128107132035209) (lf 6715398563727063498796) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927441) (lf 1130534357481406472) (lf 16040927441) (lf 16040927441))) (node (node (lf 1171471) (lf 117658683621392) (lf 7231862344203410636812) (lf 1171471)) (node (lf 34638441930775) (lf 11677319184) (lf 1062958375522631750) (lf 34638441930775)) (node (lf 135804653068487) (lf 9371765740242601426990) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672231) (lf 1130511268542185492) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 118209782210711) (lf 878297596391964716) (lf 7231871352502177021966) (lf 118209782210711)) (node (lf 1548459) (lf 9297870667660967264284) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 9372080995515052818484) (lf 6376054815) (lf 6376054815)) (node (lf 9335178535360133824700) (lf 1071947981182058534) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1026915284114751620) (lf 963870381587324982) (lf 8560181044298291658772) (lf 1026915284114751620)) (node (lf 12953526449) (lf 7379472335485979164702) (lf 12953526449) (lf 12953526449)) (node (lf 1892455) (lf 9298167929425630068808) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 1130538760359821392) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3309935) (lf 8707745983091911983112) (lf 2617368583)) (node (lf 8781505959783715618958) (lf 1144031966183538774) (lf 8781587017975575740452) (lf 8781505959783715618958)) (node (lf 12322920488879407054918) (lf 7822239236948668891180) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16443662547) (lf 882790748511567884) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898505) (lf 878297595318222876) (lf 1044931879969292300) (lf 44531361898505)) (node (lf 101717107859607) (lf 900819985864507408) (lf 8560181064089500958776) (lf 101717107859607)) (node (lf 8120967253) (lf 117659421818926) (lf 8120967253) (lf 8120967253)) (node (lf 9150697582724241866934) (lf 138000521674774) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 221195) (lf 1135001675037114412) (lf 8560117990604973473806) (lf 221195)) (node (lf 4362575917) (lf 9150368772665060474908) (lf 4362575917) (lf 4362575917)) (node (lf 15101305041) (lf 138550679928886) (lf 15101305041) (lf 15101305041)) (node (lf 8389599329) (lf 130853696135278) (lf 8389599329) (lf 8389599329))) (node (node (lf 3825524773) (lf 963875884313002048) (lf 9076536757075279380502) (lf 3825524773)) (node (lf 125908377215173) (lf 9297942726354516951070) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 139653010145376) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 1130538762373087342) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 9076437670186895654920) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 963880277192015939) (lf 8560181045397803286550) (lf 59926403915789)) (node (lf 1646665) (lf 7822284265248361283614) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 9372081019704308629600) (lf 16040943787) (lf 16040943787))) (node (node (lf 4899086345) (lf 3383707) (lf 6051171644292049518604) (lf 4899086345)) (node (lf 31339638579221) (lf 10469212176) (lf 9002839861568947552294) (lf 31339638579221)) (node (lf 5704933397) (lf 7896161321232462676012) (lf 5704933397) (lf 5704933397)) (node (lf 139104664576181) (lf 747675611723776014) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182981059645083369476) (lf 783713201077731358) (lf 9003056020057410568204) (lf 10182981059645083369476)) (node (lf 66524816023607) (lf 14227767312) (lf 9003074065242245660740) (lf 66524816023607)) (node (lf 2056415) (lf 9150404814656219037748) (lf 2056415) (lf 2056415)) (node (lf 8121032761) (lf 828752501791981604) (lf 8121032761) (lf 8121032761))) (node (node (lf 10671546511) (lf 1135014320159031342) (lf 792723704303091732) (lf 10671546511)) (node (lf 1564735) (lf 9298023790048298139676) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 139650862661696) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 891820488761327684) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3244369) (lf 7305649318299359805448) (lf 1089541)) (node (lf 130304812884109) (lf 15033983072) (lf 9076545771971115532324) (lf 130304812884109)) (node (lf 7047094345) (lf 7896161313535881281566) (lf 7047094345) (lf 7047094345)) (node (lf 7449927727) (lf 1130504670667014152) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 100066497314832) (lf 8559955859918876213260) (lf 1155085)) (node (lf 134702591025301) (lf 810742494416699408) (lf 1062950678941237304) (lf 134702591025301)) (node (lf 9003002017000365523092) (lf 7822230230848925761582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 1098963530759962638) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044238822162438) (lf 1008895937332641822) (lf 6125057700878335901710) (lf 10256777044238822162438)) (node (lf 16711688377) (lf 1144050653250650128) (lf 9076870070726705397868) (lf 16711688377)) (node (lf 16980386013) (lf 136351522422836) (lf 16980386013) (lf 16980386013)) (node (lf 2089211) (lf 828753601303609382) (lf 2089211) (lf 2089211))) (node (node (lf 1351843) (lf 1116991674574110772) (lf 7231952420594004721684) (lf 1351843)) (node (lf 12819292319) (lf 8265105201110486532124) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 123158724870216) (lf 7852564517) (lf 7852564517)) (node (lf 3293463) (lf 1130531063107223622) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074117765) (lf 3309923) (lf 1044931879700856840) (lf 11074117765)) (node (lf 105015240155303) (lf 1117009263874179139) (lf 7305793448880598712356) (lf 105015240155303)) (node (lf 1044945627757707400) (lf 8264925065921484406828) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906709681) (lf 1130538755527983112) (lf 15906709681) (lf 15906709681))) (node (node (lf 3154255887) (lf 123158389325840) (lf 8781388846397831544844) (lf 3154255887)) (node (lf 30239992635415) (lf 1116988373152940048) (lf 1098992670099800144) (lf 30239992635415)) (node (lf 999917328870719638) (lf 7896071250339426730030) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775440055) (lf 1044920335634071572) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12416376981) (lf 900814494413422636) (lf 8781397854696597929998) (lf 12416376981)) (node (lf 1564843) (lf 7822194192156302082076) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 9150449851752004452406) (lf 15101321431) (lf 15101321431)) (node (lf 140204310388927) (lf 101166882185272) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3691372583) (lf 1116992774085738550) (lf 9002947938064399990804) (lf 3691372583)) (node (lf 614467) (lf 8264916051025648255006) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 9372081006510169096264) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 1130534363923857512) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 7674737322161552801800) (lf 4765048839)) (node (lf 12953460911) (lf 1135030264486920288) (lf 9003056033251550101540) (lf 12953460911)) (node (lf 12322920488879407022094) (lf 105564659515436) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16309182643) (lf 1130517865075179532) (lf 16309182643) (lf 16309182643))) (node (node (lf 1225023080250851340) (lf 900809546141335580) (lf 1107982274752593932) (lf 1225023080250851340)) (node (lf 135801968418983) (lf 1008906378532012048) (lf 8560226100085774745656) (lf 135801968418983)) (node (lf 1549304248956272724) (lf 139649654702126) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121147509) (lf 1130511268676403222) (lf 8121147509) (lf 8121147509))) (node (node (lf 1269899) (lf 1144021519279570988) (lf 7305793436785970806798) (lf 1269899)) (node (lf 4094074909) (lf 7822230220953321111580) (lf 4094074909) (lf 4094074909)) (node (lf 942181) (lf 8265105215404137693238) (lf 942181) (lf 942181)) (node (lf 1729451534465302624) (lf 135251742646390) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 7046897703) (lf 1008911876090257472) (lf 7674593214670058078230) (lf 7046897703)) (node (lf 954873085387358340) (lf 7822230222052832739358) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15503777959) (lf 8265105231896812109908) (lf 15503777959) (lf 15503777959)) (node (lf 3408183) (lf 6124949611188743929864) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 8559955857719852957704) (lf 1335429)) (node (lf 11068532865973856059404) (lf 1135017070347386952) (lf 8707908120375079010326) (lf 11068532865973856059404)) (node (lf 40136939708425) (lf 9371810767442782191646) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792429613) (lf 698136016694919176) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 109960357789828) (lf 3178881) (lf 7231763265011608305676) (lf 109960357789828)) (node (lf 64325255864357) (lf 774706000279355408) (lf 8781532975879558823974) (lf 64325255864357)) (node (lf 64327135043605) (lf 9371900847131911159852) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 828747553117241358) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12147990677) (lf 819741998096760862) (lf 6051198666989325418510) (lf 12147990677)) (node (lf 8120639541) (lf 16912449552) (lf 8781587036667273412678) (lf 8120639541)) (node (lf 1728667) (lf 7822284277342989189172) (lf 1728667) (lf 1728667)) (node (lf 136905775554745) (lf 891802894427799588) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12953313437) (lf 819754099167117364) (lf 7674584206371291693076) (lf 12953313437)) (node (lf 8523358271) (lf 8265042150715703230492) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 9298113881832055013440) (lf 1990851) (lf 1990851)) (node (lf 3195149) (lf 1044942876092203076) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3178841) (lf 9002749773083725561864) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 16912769148) (lf 936845490522816548) (lf 8707709976289488486540)) (node (lf 128106595147973) (lf 9150548917749667250206) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943791) (lf 1130512367248523272) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652990688889487364) (lf 109962102112272) (lf 792716007184711692) (lf 9887652990688889487364)) (node (lf 6936804533563976614036) (lf 954857684640038928) (lf 936856486444400708) (lf 6936804533563976614036)) (node (lf 7986667591) (lf 9371756733043346669614) (lf 7986667591) (lf 7986667591)) (node (lf 69826975031351) (lf 738675560972320788) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14429642899) (lf 1116999920575774750) (lf 7305649321597894688782) (lf 14429642899)) (node (lf 516147) (lf 6641539521041959993372) (lf 516147) (lf 516147)) (node (lf 1135030266232471708) (lf 9150539922645040398388) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8389566573) (lf 891803996086911014) (lf 8389566573) (lf 8389566573))) (node (node (lf 1351717) (lf 1144013272338382900) (lf 8781478922788425629716) (lf 1351717)) (node (lf 17114325151) (lf 9298167905236374257692) (lf 17114325151) (lf 17114325151)) (node (lf 15638241477) (lf 7896161336625625464904) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 1130537660177088582) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3228009) (lf 1107982274484158472) (lf 13221798021)) (node (lf 96218744414351) (lf 1135023667417153620) (lf 8781532974780047196196) (lf 96218744414351)) (node (lf 15772246155) (lf 98967589650476) (lf 15772246155) (lf 15772246155)) (node (lf 130857723297968) (lf 1130484879725854732) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 783713206178758790) (lf 138546787147792) (lf 7305658327697637818380) (lf 783713206178758790)) (node (lf 93696104730989123407855638) (lf 864790088797028368) (lf 7305793459875714990136) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 9371810776238875213870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 1130534358286712852) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1220745) (lf 954857689941966892) (lf 891809492772634638) (lf 1220745)) (node (lf 1466523) (lf 9297933718055750565916) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 7896107283534492270646) (lf 14967038111) (lf 14967038111)) (node (lf 1148555359906676926) (lf 108863463579718) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 100617059360903) (lf 1144014369366499382) (lf 9076861015148939018260) (lf 100617059360903)) (node (lf 1663171) (lf 6715398556030482104350) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 138552693194836) (lf 7986798663) (lf 7986798663)) (node (lf 3375405) (lf 1130538761970434152) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 9002902895471056437256) (lf 13355786375)) (node (lf 3691421747) (lf 1135043453861691459) (lf 828759099599945766) (lf 3691421747)) (node (lf 6510223377) (lf 9150449846254446313516) (lf 6510223377) (lf 6510223377)) (node (lf 68727597867093) (lf 1130534357749841932) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 13087506460) (lf 8560117989505461846028) (lf 1543675923)) (node (lf 135801968320663) (lf 900825483422728208) (lf 9076897063737167347768) (lf 135801968320663)) (node (lf 1007709) (lf 9298113871936450363438) (lf 1007709) (lf 1007709)) (node (lf 991351) (lf 1062934734277804054) (lf 991351) (lf 991351))) (node (node (lf 10478164998020038606860) (lf 864786790463569966) (lf 8560181040999756775438) (lf 10478164998020038606860)) (node (lf 8389107741) (lf 9297969746852769595420) (lf 8389107741) (lf 8389107741)) (node (lf 942183) (lf 9371954895824997842998) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 891813891691561016) (lf 3195139) (lf 3195139))) (node (node (lf 7046733833) (lf 1135012670153392192) (lf 882802294054748182) (lf 7046733833)) (node (lf 1630279) (lf 9371756724247253647390) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 9298167936022699835476) (lf 15638257865) (lf 15638257865)) (node (lf 3359035) (lf 7305541231908302716936) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 7305586267904576503816) (lf 1335431)) (node (lf 130303739125901) (lf 14227767331) (lf 792724804888477732) (lf 130303739125901)) (node (lf 4899528713) (lf 9150485867354883948574) (lf 4899528713) (lf 4899528713)) (node (lf 15906726061) (lf 698140414741495816) (lf 15906726061) (lf 15906726061))) (node (node (lf 5033287691) (lf 107212987154448) (lf 9076437672385918910476) (lf 5033287691)) (node (lf 93091568025198314593337380) (lf 900806791724777488) (lf 8707908129171172032550) (lf 93091568025198314593337380)) (node (lf 134705007206597) (lf 9150593961442522431532) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461493) (lf 891797947900542990) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14295670933) (lf 900806791725080606) (lf 8707529813608332689422) (lf 14295670933)) (node (lf 12416639157) (lf 1135023662652096528) (lf 9076843028238220197958) (lf 12416639157)) (node (lf 1810525) (lf 109963242962996) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 1044925283906158628) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1581213) (lf 12080144436) (lf 6789149498030877360148) (lf 1581213)) (node (lf 4228243487) (lf 123155772080156) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 9150593972437638709312) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 1130534361507938372) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483200005) (lf 3342681) (lf 7674593206973476683784) (lf 2483200005)) (node (lf 25841409253391) (lf 17046683715) (lf 1098975077108449316) (lf 25841409253391)) (node (lf 128106595147913) (lf 9371954882630858309662) (lf 128106595147913) (lf 128106595147913)) (node (lf 1144045712696983726) (lf 1130531058946473992) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 85771370446980) (lf 1597456) (lf 8559964867118130970636) (lf 85771370446980)) (node (lf 9002857884217955877012) (lf 1144008871808172048) (lf 1098986073030033476) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 7896026214343152943150) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 113039213253971785714155574) (lf 138000521658388) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 12282159239) (lf 1144003926154002462) (lf 9002749776382260445198) (lf 12282159239)) (node (lf 1007667) (lf 7822131141761518780444) (lf 1007667) (lf 1007667)) (node (lf 8523620447) (lf 9298167918430513791028) (lf 8523620447) (lf 8523620447)) (node (lf 1139548161054703836) (lf 1044926383417786406) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 125906229502117) (lf 12215148598) (lf 8560172037099036901396) (lf 125906229502117)) (node (lf 12953575609) (lf 9372080982320913285148) (lf 12953575609) (lf 12953575609)) (node (lf 15906676901) (lf 9371900862525073948744) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 1062963871671484496) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3309933) (lf 8560117987306438590472) (lf 1543577607)) (node (lf 7010555477762724118670) (lf 1135024764781297750) (lf 8781541981979301953572) (lf 7010555477762724118670)) (node (lf 5436399631) (lf 9150395803058917769260) (lf 5436399631) (lf 5436399631)) (node (lf 129757943038128) (lf 96767426265100) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 95668115988614) (lf 734173611149213724) (lf 828759097855115276) (lf 95668115988614)) (node (lf 135802102669491) (lf 1116991671687872528) (lf 8781532985775163473976) (lf 135802102669491)) (node (lf 6510272585) (lf 8265042160611307880494) (lf 6510272585) (lf 6510272585)) (node (lf 135805189939383) (lf 738675561106538518) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 101165137297544) (lf 1008900885470511148) (lf 1098975075632054286) (lf 101165137297544)) (node (lf 2056347) (lf 95667980976156) (lf 2056347) (lf 2056347)) (node (lf 794719) (lf 116560447045686) (lf 794719) (lf 794719)) (node (lf 8523849793) (lf 127555161251944) (lf 8523849793) (lf 8523849793))) (node (node (lf 1035927981531652258) (lf 12885450816) (lf 7231862349700968775702) (lf 1035927981531652258)) (node (lf 11953868501719538221060) (lf 7822203200455068467230) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577798375) (lf 138552827412566) (lf 16577798375) (lf 16577798375)) (node (lf 3359023) (lf 1130537662727225452) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 9002947931467330224136) (lf 11208417415)) (node (lf 12282405043) (lf 1144052852273938467) (lf 1044931881714122790) (lf 12282405043)) (node (lf 15034097864) (lf 7896107278036934131756) (lf 15034097864) (lf 15034097864)) (node (lf 112434676557187077582389332) (lf 1130538755796418572) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013723795) (lf 1116982328255512604) (lf 7305793435686459179020) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1116998268757737488) (lf 9002902928456405270596) (lf 9076626847213796245654)) (node (lf 104576584825608356753915930) (lf 9298122879135705120814) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147449) (lf 1130537656955863062) (lf 8121147449) (lf 8121147449))) (node (node (lf 14832345229) (lf 954858789453594670) (lf 9076734911060837531662) (lf 14832345229)) (node (lf 16980123837) (lf 8264961085922410414108) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 109964048269376) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 1044936279022436408) (lf 3293443) (lf 3293443))) (node (node (lf 11745468587) (lf 1144021520621748288) (lf 7305739397988488773654) (lf 11745468587)) (node (lf 118210990497927) (lf 7822239229252087496734) (lf 118210990497927) (lf 118210990497927)) (node (lf 16712016073) (lf 9372081013107238862932) (lf 16712016073) (lf 16712016073)) (node (lf 3506491) (lf 9076428662987640897544) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155655) (lf 3440961) (lf 6789041405042750504968) (lf 155655)) (node (lf 15771984011) (lf 954873077803057219) (lf 8707745990788493377558) (lf 15771984011)) (node (lf 1035937878814244998) (lf 9371765731446508404766) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726091) (lf 9372062999808240975958) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140924423) (lf 3506557) (lf 9076842994153359736840) (lf 1140924423)) (node (lf 8929043885775664726162) (lf 783712100156669968) (lf 7305739406784581795878) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 136350985551916) (lf 14430134419) (lf 14430134419)) (node (lf 136905641320661) (lf 738668412469018638) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 46732801187861) (lf 774708756708950046) (lf 8707754992490189996044) (lf 46732801187861)) (node (lf 3825655861) (lf 963880277192015888) (lf 8707908145663846449220) (lf 3825655861)) (node (lf 1810587) (lf 9372062977818008420398) (lf 1810587) (lf 1810587)) (node (lf 66528306077753) (lf 96768030367780) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960965571011592206) (lf 1116988376039227438) (lf 8559964871516177481748) (lf 10551960965571011592206)) (node (lf 16980091053) (lf 7822284264148849655836) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 123158187999296) (lf 1925351) (lf 1925351)) (node (lf 3514795) (lf 1130534360702631992) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3408207) (lf 792723703497785352) (lf 1335443)) (node (lf 130304007577741) (lf 14362001475) (lf 8560036937906308562980) (lf 130304007577741)) (node (lf 7047028805) (lf 136350046027806) (lf 7047028805) (lf 7047028805)) (node (lf 1135037413930598572) (lf 96767426232328) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11476787339) (lf 98966985670672) (lf 6789068428839538032652) (lf 11476787339)) (node (lf 103916265447589) (lf 1134993975837704208) (lf 891813893100847160) (lf 103916265447589)) (node (lf 990909030104334484) (lf 9372080991117006307372) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9150688575524852891828) (lf 1062934733740933134) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 47832447049751) (lf 963857187447529502) (lf 7305586271203111387150) (lf 47832447049751)) (node (lf 12953526453) (lf 1135030259721961488) (lf 9076861048134287851600) (lf 12953526453)) (node (lf 6241820701) (lf 116560312827956) (lf 6241820701) (lf 6241820701)) (node (lf 1024123) (lf 96768164585510) (lf 1024123) (lf 1024123))) (node (node (lf 319523) (lf 963869282075697204) (lf 828759098391986196) (lf 319523)) (node (lf 12953575583) (lf 9150539909450900865052) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 9372081002112122585152) (lf 7315693637) (lf 7315693637)) (node (lf 3162391) (lf 1130517868967493702) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 882802293115224072) (lf 11074084997)) (node (lf 11142328850567594852366) (lf 963886881576763476) (lf 8560118002699601379364) (lf 11142328850567594852366)) (node (lf 1044949476249747652) (lf 95669054717996) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040927409) (lf 1098963530357309448) (lf 16040927409) (lf 16040927409))) (node (node (lf 17043571204107) (lf 117653516083216) (lf 7305649320498383061004) (lf 17043571204107)) (node (lf 31339772698647) (lf 954858784151683088) (lf 1071965574777389126) (lf 31339772698647)) (node (lf 122609976533143) (lf 7379562416274619760686) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204444672215) (lf 891797948303196180) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7896026205551422750854) (lf 810742501865848876) (lf 7674593210272011567118) (lf 7896026205551422750854)) (node (lf 1548443) (lf 9371657643955939688476) (lf 1548443) (lf 1548443)) (node (lf 1040479) (lf 105565330604086) (lf 1040479) (lf 1040479)) (node (lf 2089087) (lf 1130534359494672422) (lf 2089087) (lf 2089087))) (node (node (lf 1026919682161262724) (lf 963877534855512118) (lf 8707754996888236507156) (lf 1026919682161262724)) (node (lf 869299194305118384) (lf 94568603549726) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449944167) (lf 9371954905720602493000) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 1062977065811017832) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764852231) (lf 3342703) (lf 8781532959386884407304) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 1117015863829921888) (lf 9002947946860493013028) (lf 8781505959233624260750)) (node (lf 12322848423588385046542) (lf 8264961094718503436332) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16443662515) (lf 891797947766325260) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361882121) (lf 810737553593761820) (lf 1062946278478807052) (lf 44531361882121)) (node (lf 135802102669479) (lf 12214255632) (lf 8707755016679445807160) (lf 135802102669479)) (node (lf 8120868937) (lf 123156980039726) (lf 8120868937) (lf 8120868937)) (node (lf 9372063017957162926262) (lf 828747553654112278) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1286299) (lf 1135001672419401772) (lf 8707691943194918322190) (lf 1286299)) (node (lf 4362575901) (lf 9297942725255005323292) (lf 4362575901) (lf 4362575901)) (node (lf 123709958095056) (lf 139650191573046) (lf 123709958095056) (lf 123709958095056)) (node (lf 8389599297) (lf 138004682637422) (lf 8389599297) (lf 8389599297))) (node (node (lf 2617548809) (lf 963875879145463872) (lf 792724803948953622) (lf 2617548809)) (node (lf 117111478853765) (lf 9371729702649489375262) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 138555109113976) (lf 16040911015) (lf 16040911015)) (node (lf 3391797) (lf 1130538762775740532) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 792714907404632072) (lf 1106053)) (node (lf 11068316684945203691532) (lf 963880284506996808) (lf 8707754997987748134934) (lf 11068316684945203691532)) (node (lf 44535120453701) (lf 8265006123018195828766) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234301610) (lf 9372081032898448162936) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9740205138888510980100) (lf 3473791) (lf 6124958620587021942796) (lf 9740205138888510980100)) (node (lf 29140480991253) (lf 1116978477548142608) (lf 7305793449980110340134) (lf 29140480991253)) (node (lf 7852433477) (lf 8265096202707324796972) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028069) (lf 1130494775464869902) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537312403) (lf 878297595452440606) (lf 9076842996352382992396) (lf 10537312403)) (node (lf 8120639543) (lf 14362001424) (lf 9076861041537218084932) (lf 8120639543)) (node (lf 1826971) (lf 9297978767246163886132) (lf 1826971) (lf 1826971)) (node (lf 991289) (lf 828752499644497956) (lf 991289) (lf 991289))) (node (node (lf 12819095695) (lf 1144009973803499566) (lf 6789140490831622602772) (lf 12819095695)) (node (lf 4362592311) (lf 9371810766343270563868) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 7896161332227578953792) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 891820486613844036) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3424597) (lf 7674584199774221926408) (lf 872488965)) (node (lf 6936768500368374268044) (lf 16644333688) (lf 828759099465728036) (lf 6936768500368374268044)) (node (lf 5436416009) (lf 9150539910550412492830) (lf 5436416009) (lf 5436416009)) (node (lf 8523735087) (lf 882790748243132424) (lf 8523735087) (lf 8523735087))) (node (node (lf 15944059559947) (lf 100060054863888) (lf 8707529812508821061644) (lf 15944059559947)) (node (lf 134702859460773) (lf 819749693805658128) (lf 1098979475960266808) (lf 134702859460773)) (node (lf 1098999269653250196) (lf 8264952088618760306734) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69827109511255) (lf 1130537656418992142) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10256777044239291965446) (lf 1008913529518686238) (lf 792723703900438542) (lf 10256777044239291965446)) (node (lf 1116998273120780468) (lf 1144052852273938448) (lf 9076897092324469669996) (lf 1116998273120780468)) (node (lf 16980353237) (lf 138550545711156) (lf 16980353237) (lf 16980353237)) (node (lf 2056435) (lf 1130504672680280102) (lf 2056435) (lf 2056435))) (node (node (lf 1368227) (lf 1116999922052169780) (lf 7674674278363839266836) (lf 1368227)) (node (lf 17114325175) (lf 9150548916650155622428) (lf 17114325175) (lf 17114325175)) (node (lf 6778560549) (lf 136352864600136) (lf 6778560549) (lf 6778560549)) (node (lf 3326231) (lf 1062958374113345606) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221601413) (lf 3342691) (lf 1062946278210371592) (lf 13221601413)) (node (lf 97318524477583) (lf 1117009268907638868) (lf 7674728330355460833316) (lf 97318524477583)) (node (lf 1044949476249747592) (lf 9150368781461153497132) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906513073) (lf 698136016963354636) (lf 15906513073) (lf 15906513073))) (node (node (lf 25840603750411) (lf 136350381572112) (lf 792724803277864972) (lf 25840603750411)) (node (lf 65424633159703) (lf 1135002771930857488) (lf 1099005864239333480) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 8265006131814288850990) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775308983) (lf 1130531059751780372) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1237129) (lf 900827139401121836) (lf 9076545759876487626766) (lf 1237129)) (node (lf 1564827) (lf 7895981168451274506268) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 9298023804341949300790) (lf 17114603743) (lf 17114603743)) (node (lf 1148555360443678942) (lf 138001058758712) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3154436103) (lf 1135007172595253302) (lf 8707908119275567382548) (lf 3154436103)) (node (lf 680003) (lf 9150359766565317345310) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 117661971955796) (lf 7986864231) (lf 7986864231)) (node (lf 3260711) (lf 1099005862830047336) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 8560181037701221892104) (lf 9597689991)) (node (lf 12953460909) (lf 1144037461594194016) (lf 9076843009546522525732) (lf 12953460909)) (node (lf 12322920488879004368910) (lf 7822284272944942678060) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 9224480056519836713138) (lf 1044920335097200652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1225023080250851336) (lf 900827138327379996) (lf 7231952416195958210572) (lf 1225023080250851336)) (node (lf 135801968418967) (lf 1116992771199516688) (lf 9003056044246666379320) (lf 135801968418967)) (node (lf 1549304248285167688) (lf 7896161322331974303790) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 66528440393833) (lf 1130517865746268182) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1286173) (lf 810743601377476654) (lf 8560172033800502018062) (lf 1286173)) (node (lf 8389107765) (lf 7896017197248293535772) (lf 8389107765) (lf 8389107765)) (node (lf 827459) (lf 9150548930943806783542) (lf 827459) (lf 827459)) (node (lf 1729451534465302592) (lf 138005219508342) (lf 1729451534465302592) (lf 1729451534465302592))) (node (node (lf 7046750217) (lf 1008913531800387648) (lf 8560036930209727168534) (lf 7046750217)) (node (lf 1026930679425286276) (lf 8264952079822667284510) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 9150548947436481200212) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 792710509358055432) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 9002677715489687502856) (lf 1597573)) (node (lf 11068532865973856010252) (lf 1144024267454660680) (lf 9076843001849941131286) (lf 11068532865973856010252)) (node (lf 5436416071) (lf 109961766567966) (lf 5436416071) (lf 5436416071)) (node (lf 1639378441399517284) (lf 1130481580922486792) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1138699) (lf 3211649) (lf 7305550241306580729868) (lf 1138699)) (node (lf 64325255864341) (lf 783713199668314128) (lf 8560181054193896308774) (lf 64325255864341)) (node (lf 102762974726246480931749908) (lf 8265105209906579554348) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641205941) (lf 1130504671069667342) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14295474325) (lf 878301993499017246) (lf 6124985643284297842702) (lf 14295474325)) (node (lf 8120705081) (lf 17046683664) (lf 9002947965552190685254) (lf 8120705081)) (node (lf 2056395) (lf 8265006135112823734324) (lf 2056395) (lf 2056395)) (node (lf 136905775456441) (lf 1130512369127571492) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15100797085) (lf 864790095440904244) (lf 8560027921910960783380) (lf 15100797085)) (node (lf 4228309039) (lf 9371846795140289593372) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 9371900858127027437632) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 1130531062973005892) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409392645) (lf 3211609) (lf 792724803009429512) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 16912449603) (lf 1044931881579905060) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 9371909846634584522782) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718439) (lf 936833943771676680) (lf 17114718439) (lf 17114718439))) (node (node (lf 95118293049483) (lf 109964249595920) (lf 6789077436038792790028) (lf 95118293049483)) (node (lf 9002857885867424759972) (lf 1008900880973791248) (lf 1044942877501489220) (lf 9002857885867424759972)) (node (lf 5839052823) (lf 7084369475098456277038) (lf 5839052823) (lf 5839052823)) (node (lf 113039213253971786519593046) (lf 747682760227078164) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 10671546503) (lf 1134996726899245086) (lf 7674584203072756809742) (lf 10671546503)) (node (lf 516139) (lf 6715326497336932417564) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 8265105214304626065460) (lf 1826911) (lf 1826911)) (node (lf 8389500989) (lf 891803993939427366) (lf 8389500989) (lf 8389500989))) (node (node (lf 3557138469) (lf 1144013269854871604) (lf 9002839851673342902292) (lf 3557138469)) (node (lf 9371810785588483047582) (lf 9371954881531346681884) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638241445) (lf 8265096218100487585864) (lf 15638241445) (lf 15638241445)) (node (lf 3473693) (lf 1130538759688732742) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7231862348606289805445) (lf 3309929) (lf 7231952413996934955016) (lf 7231862348606289805445)) (node (lf 131403384971431) (lf 1144030864524427348) (lf 7674737337554715590692) (lf 131403384971431)) (node (lf 128656485138570) (lf 7822230229749414133804) (lf 128656485138570) (lf 128656485138570)) (node (lf 1071986469257216176) (lf 738675560435449868) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 86871016292486) (lf 139648916504592) (lf 7674593209172499939340) (lf 86871016292486)) (node (lf 93696104730988573316399126) (lf 12080021520) (lf 7674728341350577111096) (lf 93696104730988573316399126)) (node (lf 6510272597) (lf 109962840309806) (lf 6510272597) (lf 6510272597)) (node (lf 140204310323415) (lf 1098963531162615828) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1515669) (lf 954857684640227372) (lf 936845489046421518) (lf 1515669)) (node (lf 2056371) (lf 9371720694350722990108) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 8265042165009354391606) (lf 17114587295) (lf 17114587295)) (node (lf 9408965512754617893054) (lf 138001998282822) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127005875364007) (lf 900825489529700416) (lf 6125057705276382412822) (lf 127005875364007)) (node (lf 1728707) (lf 7084333437505344225310) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 139652204838996) (lf 7986798631) (lf 7986798631)) (node (lf 3391789) (lf 1071986464089030764) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134610055) (lf 3277175) (lf 9076689871766028861448) (lf 10134610055)) (node (lf 7717953587) (lf 1135043458626453624) (lf 882802295128490022) (lf 7717953587)) (node (lf 53331750363153) (lf 9298023798844391161900) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727597867061) (lf 1098963530625744908) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10134659219) (lf 963856087935901724) (lf 8781478918390379118604) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 12885426192) (lf 7674737355146901635140) (lf 7010591510958326464662)) (node (lf 778315) (lf 9371900848231422787630) (lf 778315) (lf 778315)) (node (lf 8121147449) (lf 1130533258909286422) (lf 8121147449) (lf 8121147449))) (node (node (lf 85837127663780156267462668) (lf 900815587818102830) (lf 9076689875064563744782) (lf 85837127663780156267462668)) (node (lf 12953559221) (lf 9371756723147742019612) (lf 12953559221) (lf 12953559221)) (node (lf 843811) (lf 9298276005921082507318) (lf 843811) (lf 843811)) (node (lf 3219847) (lf 1130512370469748792) (lf 3219847) (lf 3219847))) (node (node (lf 7046897673) (lf 1135012667535679552) (lf 891809493309505558) (lf 7046897673)) (node (lf 5839069255) (lf 7084369466302363254814) (lf 5839069255) (lf 5839069255)) (node (lf 136904835915977) (lf 9371954912317672259668) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391803) (lf 8559919828922833928200) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3260743) (lf 7674521149379438624776) (lf 1597575)) (node (lf 103915728511141) (lf 14228414548) (lf 6789149506826970382372) (lf 103915728511141)) (node (lf 57729259986953) (lf 9298059819944828796958) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980484325) (lf 1130485978969063432) (lf 16980484325) (lf 16980484325))) (node (node (lf 80396297311661228071944203) (lf 94568939094032) (lf 5534689831825006821388) (lf 80396297311661228071944203)) (node (lf 93091568025198314593337364) (lf 10603446288) (lf 9003056034351061729318) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 9298167914032467279916) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664330421) (lf 1130512367651176462) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136348821) (lf 900827138461597726) (lf 6051207674188580175886) (lf 117110136348821)) (node (lf 136901614297269) (lf 1144030862041055248) (lf 9003074066341757288518) (lf 136901614297269)) (node (lf 6510321749) (lf 7822320306140008218676) (lf 6510321749) (lf 6510321749)) (node (lf 136905708437688) (lf 1062939682415673380) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1843357) (lf 13087703092) (lf 7231871355800711905300) (lf 1843357)) (node (lf 8523341871) (lf 136349911810076) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 9298167925027583557696) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 1098986071620747332) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 8560036922513145774088) (lf 4630683653)) (node (lf 61026049777679) (lf 17047249022) (lf 1107982276363206692) (lf 61026049777679)) (node (lf 128107132035269) (lf 9298275992726942973982) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960233) (lf 1062934733338279944) (lf 16040960233) (lf 16040960233))) (node (node (lf 94567463469188) (lf 116559171977232) (lf 6125057699778824273932) (lf 94567463469188)) (node (lf 9002857885867424645268) (lf 819750793317302288) (lf 1107993272284790852) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 8264961095818015064110) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204444672243) (lf 828747553519894548) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14429642887) (lf 1144001175226966046) (lf 9076536752677232869390) (lf 14429642887)) (node (lf 94905178124558540946620442) (lf 7895918118056491204636) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338079) (lf 9371954894725486215220) (lf 6510338079) (lf 6510338079)) (node (lf 1139548161054703804) (lf 1130531060959739942) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 125905692565637) (lf 954863187500105782) (lf 8707745989688981749780) (lf 125905692565637)) (node (lf 12953575601) (lf 6420241643651337650206) (lf 12953575601) (lf 12953575601)) (node (lf 16443547845) (lf 9150548940839411433544) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 1130533262801600592) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3162479) (lf 7305793433487435923464) (lf 2617319431)) (node (lf 8781505959783715651750) (lf 1135024762163740739) (lf 9076689887159191650340) (lf 8781505959783715651750)) (node (lf 7449747471) (lf 9297969755648862617644) (lf 7449747471) (lf 7449747471)) (node (lf 1990771) (lf 138000521592844) (lf 1990771) (lf 1990771))) (node (node (lf 783713206178758790) (lf 878288799225069596) (lf 882802293383659532) (lf 783713206178758790)) (node (lf 105015777091751) (lf 1135006070465789968) (lf 9002893914660080746552) (lf 105015777091751)) (node (lf 8120967255) (lf 9298059828740921819182) (lf 8120967255) (lf 8120967255)) (node (lf 9372063017957968363734) (lf 747682760361295894) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1269787) (lf 1008913530458210348) (lf 1107982274886811662) (lf 1269787)) (node (lf 9224227824150015983770) (lf 7822203199355556839452) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321745) (lf 117659958689846) (lf 6510321745) (lf 6510321745)) (node (lf 8523817057) (lf 138004279984232) (lf 8523817057) (lf 8523817057))) (node (node (lf 1035923583015338118) (lf 13087801408) (lf 7305649325995941199894) (lf 1035923583015338118)) (node (lf 11953940559313576148996) (lf 7895990176750040891422) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 139652339056726) (lf 15638257863) (lf 15638257863)) (node (lf 3408175) (lf 1108015261108060268) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 9076734907762302648328) (lf 13355901063)) (node (lf 12148170899) (lf 1144052854756982908) (lf 1062946280223637542) (lf 12148170899)) (node (lf 5839167571) (lf 8265042159511796252716) (lf 5839167571) (lf 5839167571)) (node (lf 112434676557187077582258228) (lf 698139315632504846) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 7748434236364146507923) (lf 1116999920441557020) (lf 8560172032700990390284) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 1135012667535654928) (lf 9076689904751377694788) (lf 9076653869361651826838)) (node (lf 1827037) (lf 9150593962542034059310) (lf 1827037) (lf 1827037)) (node (lf 8121131113) (lf 1107970730551590934) (lf 8121131113) (lf 8121131113))) (node (node (lf 8117414155484147122316) (lf 954858784151855150) (lf 9003056021156922195982) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 9150404801462079504412) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 7822320312737077985344) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 1130531062167699512) (lf 3318163) (lf 3318163))) (node (node (lf 11611234443) (lf 13422362659) (lf 8560117995003019984918) (lf 11611234443)) (node (lf 127007083520135) (lf 7896026205547059920926) (lf 127007083520135) (lf 127007083520135)) (node (lf 1117020816129425608) (lf 9150593984532266614870) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522875) (lf 5534662808028219293704) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286739) (lf 3473729) (lf 8559928836122088685576) (lf 286739)) (node (lf 8633859947400709554314) (lf 954873085252239432) (lf 8781532967083465801750) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 7379562407478526738462) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 9298276029010826690656) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140924421) (lf 3539325) (lf 9076861008551869251592) (lf 1140924421)) (node (lf 1482805) (lf 819740897712504848) (lf 7674674288259443916838) (lf 1482805)) (node (lf 8929188018558074372242) (lf 138550008840236) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641320629) (lf 1130493675953225742) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182836931262867980292) (lf 878296495940796446) (lf 9002902897670079692812) (lf 10182836931262867980292)) (node (lf 66524279136309) (lf 1008916274136809488) (lf 8781695121958818873412) (lf 66524279136309)) (node (lf 1827027) (lf 9372080992216517935150) (lf 1827027) (lf 1827027)) (node (lf 8121131065) (lf 138000521789476) (lf 8121131065) (lf 8121131065))) (node (node (lf 10551960982613777399830) (lf 1135002774548742190) (lf 8707538824106122330132) (lf 10551960982613777399830)) (node (lf 16980091037) (lf 8265006121918684200988) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 136352327729216) (lf 1990887) (lf 1990887)) (node (lf 3383707) (lf 1130537659237564472) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3457359) (lf 6789140484234552836104) (lf 1597587)) (node (lf 103915460010125) (lf 15033720928) (lf 8707610890496253411364) (lf 103915460010125)) (node (lf 4899512329) (lf 138549069316126) (lf 4899512329) (lf 4899512329)) (node (lf 1957999) (lf 138000521560072) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 107214463729680) (lf 7231790286609372577804) (lf 13624270987)) (node (lf 101716973625493) (lf 1144001175226662928) (lf 936849889374634040) (lf 101716973625493)) (node (lf 1098999269653364884) (lf 7379508373079091216430) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298262528114529304756) (lf 1071941932995690510) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10256632915856606773254) (lf 963857187447791646) (lf 7674521152677973508110) (lf 10256632915856606773254)) (node (lf 136902151184565) (lf 1144037459110920208) (lf 9076861061328427384936) (lf 136902151184565)) (node (lf 8389369885) (lf 117659824472116) (lf 8389369885) (lf 8389369885)) (node (lf 1040507) (lf 96768164323366) (lf 1040507) (lf 1040507))) (node (node (lf 352291) (lf 1008905283517022260) (lf 882802293920530452) (lf 352291)) (node (lf 17114341567) (lf 9298113862040845713436) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 116561655005256) (lf 7315693605) (lf 7315693605)) (node (lf 3211543) (lf 1044943975603830854) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 891809492369981448) (lf 13221568645)) (node (lf 11142328850567594819598) (lf 1008922875703066708) (lf 9002839860469435924516) (lf 11142328850567594819598)) (node (lf 936859236700815496) (lf 7822203208151649861676) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040730801) (lf 1130537656016338952) (lf 16040730801) (lf 16040730801))) (node (node (lf 25840603766799) (lf 117660831105040) (lf 7674584201973245181964) (lf 25840603766799)) (node (lf 65424767508519) (lf 963865983540641808) (lf 1098987172541661254) (lf 65424767508519)) (node (lf 135804116066455) (lf 105564793733166) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204444672183) (lf 1130512368053829652) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1237141) (lf 819749701120606252) (lf 8560036925811680657422) (lf 1237141)) (node (lf 2056381) (lf 6420241642551826022428) (lf 2056381) (lf 2056381)) (node (lf 778271) (lf 7822284278442500816950) (lf 778271) (lf 778271)) (node (lf 8523800687) (lf 1098969578946330662) (lf 8523800687) (lf 8523800687))) (node (node (lf 8412526040113556504708) (lf 1008906383028650038) (lf 8560226080294565445652) (lf 8412526040113556504708)) (node (lf 565315) (lf 7822194193255813709854) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 9298276015816687157320) (lf 7986815079) (lf 7986815079)) (node (lf 3309861) (lf 1130533264412213352) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 9002893888271801679880) (lf 2617434119)) (node (lf 106114751783085) (lf 1135030262339436640) (lf 9076734923155465437220) (lf 106114751783085)) (node (lf 12322920481182422974478) (lf 9150404810258172526636) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16577880275) (lf 1130512367516958732) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224988445433233416) (lf 819744752848519196) (lf 1071953477733564428) (lf 1224988445433233416)) (node (lf 135802102669463) (lf 954863182198259728) (lf 9002902921859335503928) (lf 135802102669463)) (node (lf 12691900407449786155080) (lf 136351119769646) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 9372058511608756486326) (lf 1130504671606538262) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1302683) (lf 1144008874291871788) (lf 9002839848374808018958) (lf 1302683)) (node (lf 8389140541) (lf 9371729701549977747484) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 8265096208204882935862) (lf 843877) (lf 843877)) (node (lf 8389402689) (lf 134152231018612) (lf 8389402689) (lf 8389402689))) (node (node (lf 7046750245) (lf 1008911876090232867) (lf 6789149499130388987926) (lf 7046750245)) (node (lf 125907571875973) (lf 7084360459103108497438) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781959) (lf 139654620758136) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 5534653800828964536328) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 7231790284410349322248) (lf 1138821)) (node (lf 11068532865973856059428) (lf 1008916280780783688) (lf 9002902903167637831702) (lf 11068532865973856059428)) (node (lf 4899528773) (lf 9150449838557864919070) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 698134917183275016) (lf 1941613) (lf 1941613))) (node (node (lf 13490004103) (lf 3506559) (lf 792711609138135052) (lf 13490004103)) (node (lf 64324987412517) (lf 1134992876326060048) (lf 8560172046994641551398) (lf 64324987412517)) (node (lf 5704818709) (lf 9150539918246993887276) (lf 5704818709) (lf 5704818709)) (node (lf 139104933028053) (lf 96767426281486) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12147925139) (lf 810737553727979550) (lf 9076861010750892507148) (lf 12147925139)) (node (lf 4362543157) (lf 15033171984) (lf 8560226107782356140102) (lf 4362543157)) (node (lf 1728715) (lf 7379562419573154644020) (lf 1728715) (lf 1728715)) (node (lf 8121032761) (lf 882795697320525860) (lf 8121032761) (lf 8121032761))) (node (node (lf 8191210140077751713934) (lf 1144009971319988270) (lf 7231862348601457147924) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 109961632350236) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 8265096213702441074752) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 1130512371275055172) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 8560027915313891016712) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 16643981379) (lf 882802294994272292) (lf 8707709976289488486564)) (node (lf 7047028745) (lf 9298113863140357341214) (lf 7047028745) (lf 7047028745)) (node (lf 13503584176538450182190) (lf 1130511267736879112) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 24740957888523) (lf 107214597963792) (lf 8781316788803793485836) (lf 24740957888523)) (node (lf 134702859460757) (lf 864785690750451728) (lf 1107986675215024184) (lf 134702859460757)) (node (lf 1761367) (lf 9150395804158429397038) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 698140415546802196) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10671546515) (lf 1116982328389730334) (lf 6789140487533087719438) (lf 10671546515)) (node (lf 499763) (lf 6346391615862070296604) (lf 499763) (lf 499763)) (node (lf 14832803997) (lf 139650057355316) (lf 14832803997) (lf 14832803997)) (node (lf 2056427) (lf 882796796832153638) (lf 2056427) (lf 2056427))) (node (node (lf 1400995) (lf 1135006073083625524) (lf 8560117993903508357140) (lf 1400995)) (node (lf 12819226783) (lf 9371909845535072895004) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 138551887888456) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 1130533262130511942) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3178857) (lf 1071953477465128968) (lf 11074183301)) (node (lf 131403519221927) (lf 1135023665269669972) (lf 8560172045895129923620) (lf 131403519221927)) (node (lf 1044949476249731208) (lf 9297942734051098345516) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638077617) (lf 1130481581190922252) (lf 15638077617) (lf 15638077617))) (node (node (lf 2080497675) (lf 136352529055760) (lf 6789149493632830849036) (lf 2080497675)) (node (lf 93694038668630720082395158) (lf 1144009971319816208) (lf 1108015262517346412) (lf 93694038668630720082395158)) (node (lf 1108003719927611542) (lf 9150449847353957941294) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310421719) (lf 1062934734143586324) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1515671) (lf 11544059948) (lf 828759097989333006) (lf 1515671)) (node (lf 2056383) (lf 8264916049926136627228) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 9371810780636921724982) (lf 15101321375) (lf 15101321375)) (node (lf 1148555360443678910) (lf 107763951951940) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 30239724199943) (lf 1135007169977540662) (lf 9003056024455457079316) (lf 30239724199943)) (node (lf 1614019) (lf 9297933719155262193694) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 123159530176596) (lf 7449927751) (lf 7449927751)) (node (lf 3309863) (lf 1130537662458789992) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134560903) (lf 3162487) (lf 8707754990291166740488) (lf 10134560903)) (node (lf 105564995961004) (lf 1144037463741677664) (lf 9076861023945032040484) (lf 105564995961004)) (node (lf 1712209) (lf 7896071249239915102252) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 1130531059214909452) (lf 2007157) (lf 2007157))) (node (node (lf 1225023080250834952) (lf 10940022812) (lf 7305739392490930634764) (lf 1225023080250834952)) (node (lf 105015642742935) (lf 1135007169977434128) (lf 9076843020541638803512) (lf 105015642742935)) (node (lf 1549304248956272712) (lf 8265096203806836424750) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 8121147509) (lf 1044920335768289302) (lf 8121147509) (lf 8121147509))) (node (node (lf 10478020865789331144716) (lf 819750794189783086) (lf 8781532962685419290638) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 8264952078723155656732) (lf 4094009373) (lf 4094009373)) (node (lf 827427) (lf 9150593966940080570422) (lf 827427) (lf 827427)) (node (lf 3162371) (lf 882806692436803640) (lf 3162371) (lf 3162371))) (node (node (lf 3825508361) (lf 1116998271643877440) (lf 8781397859094644441110) (lf 3825508361)) (node (lf 8412670170696942895236) (lf 9150395795362336374814) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196222757368004680) (lf 9298122900026426048596) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473719) (lf 6789032397843495747592) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 792716006916276232) (lf 1138823)) (node (lf 97318390292645) (lf 1144024264971190339) (lf 9076861016248450646038) (lf 97318390292645)) (node (lf 44535120453641) (lf 7822320294045380313118) (lf 44535120453641) (lf 44535120453641)) (node (lf 1639370194860933164) (lf 698139315229851656) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1006739467) (lf 89620666875920) (lf 8559928838321111941132) (lf 1006739467)) (node (lf 64324987297813) (lf 819741997224149008) (lf 8707755006783841157158) (lf 64324987297813)) (node (lf 134704470319301) (lf 9150548925446248644652) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641074869) (lf 882790748645785614) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12147925125) (lf 864780749256523806) (lf 792714907807285262) (lf 12147925125)) (node (lf 11511308769138242404404) (lf 1008922871206674448) (lf 9076734941847163109446) (lf 11511308769138242404404)) (node (lf 1663131) (lf 9150449850652492824628) (lf 1663131) (lf 1663131)) (node (lf 136905641238713) (lf 936838892849070116) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1581215) (lf 900827139937992756) (lf 8707601874500905631764) (lf 1581215)) (node (lf 4228309023) (lf 116558702215196) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 8265105220901695832128) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 1062957274601717828) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 6789149491433807593480) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 16913031292) (lf 1062946280089419812) (lf 8707709976289488437388)) (node (lf 128107132035271) (lf 9150593953745941037086) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911023) (lf 1130517864806744072) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293049477) (lf 1335312) (lf 7231799293808627335180) (lf 95118293049477)) (node (lf 9002857885867424759956) (lf 1116987273641295888) (lf 1062957276011003972) (lf 9002857885867424759956)) (node (lf 7986667543) (lf 100067235512366) (lf 7986667543) (lf 7986667543)) (node (lf 113039213253971786519461942) (lf 1130494775867523092) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 12282224791) (lf 1134993975838007326) (lf 8560027918612425900046) (lf 12282224791)) (node (lf 1007679) (lf 7084261378811794538524) (lf 1007679) (lf 1007679)) (node (lf 6510338135) (lf 9150548929844295155764) (lf 6510338135) (lf 6510338135)) (node (lf 114852565098911132447113276) (lf 1130512369261789222) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414894044026257412) (lf 864791194952532022) (lf 7305793440084505690132) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 9298275991627431346204) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 9150539933640156676168) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 1044949473161969744) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3195245) (lf 7305739390291907379208) (lf 1105927)) (node (lf 105015105872015) (lf 1144030862041055299) (lf 8560181053094384680996) (lf 105015105872015)) (node (lf 7449747531) (lf 7896017206044386557996) (lf 7449747531) (lf 7449747531)) (node (lf 130857723101360) (lf 1130493675819008012) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 95667109314694) (lf 139646432993296) (lf 8560036924712169029644) (lf 95667109314694)) (node (lf 101717107957927) (lf 954862082686615568) (lf 8560172056890246201400) (lf 101717107957927)) (node (lf 5839167561) (lf 7822320302841473335342) (lf 5839167561) (lf 5839167561)) (node (lf 140204310323383) (lf 1130537656821645332) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12416360585) (lf 963864884028997667) (lf 1044931880103510030) (lf 12416360585)) (node (lf 1400987) (lf 6715398554930970476572) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 9150485880549023481910) (lf 1843297) (lf 1843297)) (node (lf 8523849849) (lf 114361021718608) (lf 8523849849) (lf 8523849849))) (node (node (lf 127005875298439) (lf 900827140743299136) (lf 792723704437309462) (lf 127005875298439)) (node (lf 1613893) (lf 7379481342685233922078) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 123159664394326) (lf 6912794663) (lf 6912794663)) (node (lf 3457325) (lf 1130534364192292972) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208351879) (lf 3309943) (lf 8560226073697495678984) (lf 11208351879)) (node (lf 3691405331) (lf 1144050655733727352) (lf 891809494383247398) (lf 3691405331)) (node (lf 1513262256791027728) (lf 9371810775139363586092) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 66528305913909) (lf 1130537656284774412) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013707411) (lf 1008895937198424092) (lf 9002839847275296391180) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 954868679756480528) (lf 8560181070686570725444) (lf 9076653869361651925158)) (node (lf 1007711) (lf 8265105211006091182126) (lf 1007711) (lf 1007711)) (node (lf 8121147497) (lf 1130534358420930582) (lf 8121147497) (lf 8121147497))) (node (node (lf 10537312397) (lf 900827139535339566) (lf 8560226076996030562318) (lf 10537312397)) (node (lf 12953559213) (lf 100066027552796) (lf 12953559213) (lf 12953559213)) (node (lf 876611) (lf 9372062982216054931510) (lf 876611) (lf 876611)) (node (lf 3260675) (lf 936849887965347896) (lf 3260675) (lf 3260675))) (node (node (lf 1400875) (lf 1144019869408149568) (lf 1107982275423682582) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 7379517371482252951582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016101) (lf 9298276022413756923988) (lf 16712016101) (lf 16712016101)) (node (lf 3440955) (lf 8781280757807751200776) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 8559964864919107715080) (lf 1204363)) (node (lf 97318390243469) (lf 14227767363) (lf 7231871364596804927524) (lf 97318390243469)) (node (lf 5436416069) (lf 116558836432926) (lf 5436416069) (lf 5436416069)) (node (lf 15906676909) (lf 738675560167014408) (lf 15906676909) (lf 15906676909))) (node (node (lf 9597722763) (lf 95668450738192) (lf 6051198665889813790732) (lf 9597722763)) (node (lf 101716973740197) (lf 954849988058529808) (lf 9076843010646034153510) (lf 101716973740197)) (node (lf 134705007206549) (lf 9371954890327439704108) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040563618513108) (lf 936833944174329870) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7822230220957683957892) (lf 10940039198) (lf 6124994650483552600078) (lf 7822230220957683957892)) (node (lf 12953526455) (lf 1117010363385823248) (lf 9076861042636729712710) (lf 12953526455)) (node (lf 8389402717) (lf 8265042163909842763828) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933496) (lf 1071946881670430756) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1843393) (lf 954862087988478004) (lf 7674593213570546450452) (lf 1843393)) (node (lf 8523341855) (lf 138548935098396) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 9371954901322555981888) (lf 7047258181) (lf 7047258181)) (node (lf 3195157) (lf 1130537660042870852) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 8707610875103090622472) (lf 4630814725)) (node (lf 11142112669538808283150) (lf 963886874261880867) (lf 7231952429390097743908) (lf 11142112669538808283150)) (node (lf 114912455598217) (lf 9372062969021915398174) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960209) (lf 1130533257969762312) (lf 16040960209) (lf 16040960209))) (node (node (lf 94568470126730) (lf 116553870237712) (lf 792723703766220812) (lf 94568470126730)) (node (lf 1499191) (lf 864786790262095888) (lf 936857585956028486) (lf 1499191)) (node (lf 118211661586583) (lf 9150404811357684154414) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775538391) (lf 1130504671472320532) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14429905047) (lf 1144021518340046878) (lf 792724803412082702) (lf 14429905047)) (node (lf 1564861) (lf 8264852999531353325596) (lf 1564861) (lf 1564861)) (node (lf 778327) (lf 9298276004821570879540) (lf 778327) (lf 778327)) (node (lf 1139548161054572732) (lf 1062940781927301158) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 810742502000967812) (lf 954863182198366262) (lf 8781532965983954173972) (lf 810742502000967812)) (node (lf 12953559225) (lf 6641602572536254922782) (lf 12953559225) (lf 12953559225)) (node (lf 16443547813) (lf 9298122893429356281928) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 1130534362313244752) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3211631) (lf 7674728314962298044424) (lf 4764803079)) (node (lf 8781442908838841073806) (lf 1144031961552699427) (lf 8560226089090658467876) (lf 8781442908838841073806)) (node (lf 7449698319) (lf 9371756731943835041836) (lf 7449698319) (lf 7449698319)) (node (lf 7986913395) (lf 828747552983023628) (lf 7986913395) (lf 7986913395))) (node (node (lf 9346855575561) (lf 774708756574732316) (lf 891809492638416908) (lf 9346855575561)) (node (lf 105015777091735) (lf 1144013269854748688) (lf 9076680890955053170744) (lf 105015777091735)) (node (lf 8120885321) (lf 9371846805035894243374) (lf 8120885321) (lf 8120885321)) (node (lf 9372063017957968363702) (lf 1130494776001740822) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 237595) (lf 1116987276527599660) (lf 7231952417295469838350) (lf 237595)) (node (lf 1548349) (lf 7895990175650529263644) (lf 1548349) (lf 1548349)) (node (lf 794705) (lf 123157516910646) (lf 794705) (lf 794705)) (node (lf 8523817025) (lf 129754184507500) (lf 8523817025) (lf 8523817025))) (node (node (lf 1035927981061849222) (lf 954868685058244672) (lf 7674584207470803320854) (lf 1035927981061849222)) (node (lf 97926681115941660810297348) (lf 8264925058224903012382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 136354475212896) (lf 15638257831) (lf 15638257831)) (node (lf 3440943) (lf 1130538762238869612) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 8707908112678497615880) (lf 13356032135)) (node (lf 16308936883) (lf 1144052852273938499) (lf 1098975077242667046) (lf 16308936883)) (node (lf 14430150867) (lf 116559775957036) (lf 14430150867) (lf 14430150867)) (node (lf 112434528969722038816768052) (lf 1130485979371716622) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1220629) (lf 1144003926019784732) (lf 8707745985290935238668) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1144019866924613648) (lf 8560226106682844512324) (lf 9076653868811560468630)) (node (lf 1810643) (lf 9298167915131978907694) (lf 1810643) (lf 1810643)) (node (lf 991349) (lf 1130538756467507222) (lf 991349) (lf 991349))) (node (node (lf 1302559) (lf 963877534318641198) (lf 9076861011850404134926) (lf 1302559)) (node (lf 12685058205) (lf 9297978754052024352796) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 8265042170506912530496) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 1062950677531951160) (lf 3326211) (lf 3326211))) (node (node (lf 15772000427) (lf 13423108168) (lf 9076626829067826954262) (lf 15772000427)) (node (lf 127008023044231) (lf 8264961087021922041886) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 9298167937122211463254) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 6051171642093026263048) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p40065 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15e43229482a953017c1e481ad0bbe4f5c0ef91df057e0b9493394530972529e40c881d10fa21843c487a9011a5296001812aa94749540f49223246652860d685df28cf522c0ee540b8bba502c219924d078e00cca33540b87a2101c9da84892815527e17281dea93b12d4a4c549b8646077aa4cc14b23bd523e1e3803307be51a4247948f24ca0aac8c95497825603cca4ac1552325502e2468491249a502c8c954938f621ef2a08c20306b91aee926843308091adea08880e8ae71aec2b986b6a92300cca34548f80660f7ca34848924ca16c4372548d8b621a92a45d47f2913093493184612269521e2ef93d6a90b12bc37154838c02498aa40c3c90ba612cc1fb547f849e4f2aa3ec05102b551d6a3e902d00e251d4911547d83da022c911807f24aa17241e4807b23be015c25a83f7103e210c42a947b8e1217baa3cc155248551de1e38155232612d424783f707be4de440d547583d60564921546d903e51b42f75473801a005c2cd926128e3089405e546f8b1a18eaa36c84310a951ae2309262a8d30f1c2d49467891a0f7a268d41f2269133e267850709a14e5603f9394a8cb11fc26654638cc216f42cb546182a6464aa2fc48f07bd5176a29945ba8aa04aa423c3cf108d5166018802d218d515e1e483f702525156a25881ca8a7174c25c83f685fb179c039840685f70bec1a482fca8a316c438b85fca89f1d4431d544d8cc21c4c371440187a21002a25c8610f510af603c840485730af41a082b8906301fc41854498272154c2665447822a14bc25346b58af21ad4424887f10e1511628184fd075a1d42a21c6c70f451aa60d5804b037d1a8e354857f0d451d4e1a3833f0ea51f5e43387d6a88319d433b8d92a87f07e4122543d89321462a1dc09f017150e633086a085c319842de86a085b70b8416d835ca86f0ea417a5435813e034aa19c09f01791b9633086a48dc31b842c386e483c317a40f053f187464fc2a18c0d703fa027c11a542f879e14a41f8542d91221ff619e880b0ff91fb643d87eca85708bc11b81fd017550a636f86dd05e6132aa13c09f017550960b581650175508e240866ca84321fc434541f813e0352a0ec1af03fa00a2a0dc01b0b2d4bce381870f25e550661e4806b07ed21ae430886aa82f09ec1ae5415835a17942cb5413a8262b743398ad6a82719d433b8b1aa82321fc3c553c780324f1aa07c1fb04b520b643d882ca81b165c39686670a31502e02883eea6ef068c9bb81b6a8130f1c1ee540790fa2062a01c72d280550161e3859f08420f72a01c6630a3150060fd80a501a54ffe34e873ea7fb04e42a9818e818315541d98752817f02fc00780c0a7f71cac2a886d90ea14fe63a782e504c54fde0b0839b01a206229fac6990d12165a3a0c72b074e15343a885e106f614ac3a0860327d14fce2a693eea7e307ec1338260a7df1cac9f6c3a70ea54fae3c087bea7d31ca439f87410cc216dc2cb53e7835601142df82a903894f9602883ea8eeb002c3ba8772a7c7182422a53df80fa4f7a9f0c72b0d7a1d44283866ca7bf0f4426385e708114f761d88754a7b716cc1f453d9a7561e329ebc1ad05c6077a9eac3230e411e8e1d6874e8efb1df43d153d38e8e18ba24dc3870341125e24b849b0a314f462ab81a0a79f177c0ef53cd8bd21c829e5c1ad0bbe07729e4c0a504a6034a9e3c01f01a94f1617386e2906f1a5c38f47798ef220dc27653c3a65e2e723aac72b0ea94f061e781ab00a600a2156c2a3055a0d729dfc43327594ef62dc83f0a6df0014000936ea77721fc3cf485d90fa2172436c77d10d93a9e7548ea70a314ee62e0805307d94ede4218814a6df042c9b784eca76b12bc27653b3831603629d8c6610dc54ebe21b93ad8bba4ea2054c16b0151092e125824906b94e1e9c383dea757218441b440387a2100a9d4c3d108094e561e89394a74f09ac9d053a58a4e148464e53a399461d8c65253a187460f129cfc465273b1e0c3e0539b8aa24e663958752a72f1cac0f085e50bd21d529cac5eb08094e4e2f481dea72306b40f0538f83f609829c6c3d108114e2e1e885eb08114e260d685eb03c1208e4458822a70f042c9c2c813270721843d0485990e621629c0c6610d3d4dfe9b884e8a6df4dbc3cf537d8a560e049bdc7290e814de643f880e906317ac0ef482f90b221cc4084827911620ba3c1c783104d1f5644187d48f0f1e1c411846a8f031e044185377902a210c3e3537586ee4d6a9b9c4ed26e3203c9b7c87f10694db63f3887b0f651d3e395874ea6d7203c43f8850a6d3059c0b580d4a6cf07ec12e53658af61b7a442d33711094d8e2f086dea6c30bfc9afc35104c94d760d781b106b94d6e0fd8232a6b30d0c12e535780da024c00780d4a6ab0e3499f53538f061e64075535190061ec644187b08f37202407587858f0a1e6a9a7c8030fcb220c3f2534d87a60f5428c48b3916a22cc014534b86e2149c99a5349853e4d0a9a3c07d08094d1613d934383f60df41ae534182be149c0b8533f84e60b4a423c5bd07dd1f2643e87c881b3036400b80da8ee31dc44238578a67b22343f0c8670fc11f6e44587da81eb03d4014533b88fe129a440c88311014ce640087bb91161eea3e1c8450f8522264458888a66f1e143db533582be02c40b9933381d64cc63d888830f2d4cbe64280b11621) (ReplayFast.packedGroup 6 0x502ca3494ae90c706b4a4d43dd829e477a157c80f091e21fc41a84f082f302140438179218e037ca339233226a488c0d281e924860f0c15794b3249a0f1c43182bf28ee499c2ea83dd04720744a4c87ca87bb0f1c325926107ba20bca2d547783d2490c0d2867b291e498440a884310b61f3ca2d823904a207442e89262a8b709bc322820924c64e1e3008616855f05e4863923328ce488c0f4924307860694043808524aa175c78b82af24ce495432292630f461d1c0a784cf09661f463798e04855f07a4921867b0fa20aba78bc3c9065a0a1c0aa814f2326477c25a80f307ee206c43f87730f3e002c05681068fa308e42eb83c9034a0afc17381d123be1f443ff88210f4312d41fb42af8bb60f0c13782af065a218c1be8155249a08d41e78351035e07fca3182ba855f175c1e482bf05ce477c0aa9193096a03cca2d83f682f3021c0428179244607a492192331e2e1e8491192670baa52cc92683c7034a0f0c43182bf055e44d49c3823903a21f2c43f880f07be123ca4a5387a4ce19143d192630e8e08f43798d0490c70f1c196828702aa053c8c991df01e6123c9c342af813e488c93385d5296649341e381a5057e52ac11c81d10f9621fc15747a19e2e52cc92683c70bba05e4911923303d2490c04380850cf64984a4788151026210c430884b0f9e218c3d09477226a18be0d2864524c6174411e86012906074431782bf0e8a1b7aa3bd4b3249a06941e194ab0472094493185d103a20afc196828702aa053c8c991df01e6123c0854f1782f2021c0428f1724a951c6334835c9e2f488c2eb83c9246607a492181a502aa053c8c991df01e612d4a3b83f7249a206c40e804d10fe218442487730f52002c0958095057e0b34a38926724c2176ca58422381e604aa0bcc0871e323c5c0d685df03ba077c1d4923328fe0924931948b29664934111948d05d205e2a46d2670b9a3c6478b948d05ae05e60bc835ca91b477c93384b7057e490c17c86fb04f60a0ca568815101e210c43f8877106a1ae4276865f291952b61e3946907be523693284892919088e2ef81ad03ba09240ef8f191e2e52740bcc22302f202faa45c5df035a0774a459254a90b062c06a546781be48cc89a93ed849a4f2a9dfc5890b1600a2432c4bd0a311ade0179494855f203c1ef848f232605dc02480ba8297497c157814b0cf649820a5c6b70296168c9328717248607a491185df10ca519c92a46b782961c4433d92650b4649820a5d233029615a6a59924d0c961694930414b8d6e15a491181e924864954933805d0ad6159ca4084b3103e2064421887d10ee1e249df926700ba0b340a591dea77f1bcc35c46b78ad2488c91981e9248601742cc856d0ace3c642ed867b0bfa498432285a30b4a4994926866108664954a56944d0dbe12bc2a893ed07ee0cb440c82ab10fa464c3c4802f011915a62cc85670ad206b42ef81dd03be17f411c82bf296e499ca42924327ae477c02d93bf249a169401992610c7a1adc93153bf88664efc92a54858bbe5212a5bc5df035a077c33d82e524c2490c2d294a329664932a5ac6bd0b2d529e02f94808ccb19941ae549d85d60bc41ae42af855e497a9dfc5d3294d21a63ff8878855f19ec15746bb90fe21242bc467b8c9648ca204c1ad03bd0abe930886907a2177415786e90812499c9df922303d2490c38b92650cbe1ccc35d8033091a51a433d886d90da2052a2cc87d10dd4efe43482af08124984432c5dd035a077411c9267246651fc1269263226a016443293bf249921962e6860100661ade046878f0ffe21949e944098bba0f4438a924303d2488c0d681df0d9a1022157c8692966493415786b7244648cca2c923324ce175402e803324c2191493186f30e8e1804046878f0ffe219431781cb15d9516693386450f46498c37994588d6f21a415794b3249a1774a42924327ae52748ef42afa966493401982af244601740f492430d6e523a157c5dd035a077c15781dca967177421994a98b6617f2a4ec05b078e00cc046878b293321fc40783dca90b499c0d681df0df648cca3f926324ce1e8ca2cc74716550abe78c8f1705ca0bcc17591df00b648cc12582af0b6616c49269265006651a435bc6b701190abe921923323be016c2ee80830bfa09ac219924d0e1a00cc57d808d02b60c3c3c58adb10fe0abc407946924c921a693092550792516437488690b86177c2ec85db2446498c93381a503d21804921871724ca12cc3a3865f0d6921a6374805f28ce490c38a87172952499c93292230ba65204259865f0e66206c40f887f108621a443b867b0d72124416694992325519e0f49223246606b4a335459a4aa4984a5192432952488ca2c85870af617642ed92630c02499c2eb81a500be0f24a40881b103221fc43e88490f1215e4046865f006600bc932924d2326128415586a4a8b34984a5492232466175c02f945924ce5204259881f1086218c43b864524c61bcc30087470ae6072c3175459a952488c2eb94ad034a017c1e49485011a00bca2c9193293a0fdc40d887f109252c6a4184d10dbd52be2d9924c89a33c64322926301821184268548587921e2c3c7887f0ffe21244109483290a0fdaa56c2bf00be529c8ef82e724ce520440c887d0f12052e046802f0296464aa53c05f079212d4a5383f6a957027c06b54838cba)) (q (ReplayFast.packedGroup 6 0x4934003859f035a077c2f5857300e6077412792630b8a1c3c2f7885110fe203c9309460a4cb01cc9d45261807a3c5a92fc0732327178c9d4502d8b7205e2422c3a926891ede3db833d108a1fea43cc0710109077e2b9815303be21a60ac85728f5b0b343d647a98aa24f720efc00724861fcc92a8007248610648c985c9079215cc0d6807110d2477c07984b510f20fdc933881d0bd221843d48223057e077a434c14d0ae51eb609586b910d21eb278cc1ad05e64e4a43cc3c928b919fe3ba881a8ae7001c81681f5248615cc02f867f24a920c622793a88ee7519c09545739e3240b400381f5248607b4911877300fe021493386f70ad2477c25b9233035a17ac0ee824f24c620c415f82230f5a1ffc43c85728ee7001c81681f52486053c3b950c7835a0b942f481da8ee7477c3b98f19a326001c81681f528f121260d681df03ba0b5c1254773800e40b492a81ed244606b40fa924324663c6403b91350ee6499c17285e903b6093ca354773800e40b40f6922300ee44d420e84b90ee6037c42490c69e3340b4079800724aa10741e481ed244606b40fa92432466021493394530972207443087a902560afc0ef81d90bca5222042c1ad01093c5e1e3859f28bd35b60bf81a090ef4d441dc47a187921e8207cc0f90a31127624e943c90cb124c1efc3c707bd217e1c0835c83c301ec0d682f303c12126919800728e651d23f9c1eb244515a60d685688cff017433f81ad24451e960d682e5106119fe02e805b2446477c2b4c2e31061101603c938c810b17a4a4f400980fe4e2a003c569010a102c92f85dd07a2212491987a524be101438a92670cfe0b342ea80670e2e499432f86e9096e1ae443c87ff0f5a04ac00486450c96498c93085a3000d101692f85690bba0f44042840b0fe6101481647f3a4be15a43f9808490af130c43247f3a9661fca40ac3d1102921269a391de8f9b0f4403e84c7080d19fe92f85690bba0f44042840b0cfe488a3d2c56924be1774042840b07a21e94202c07308091e963e687a4902b102c20247f3884e49323e6d25f0ad217741e88085081619fe03f8404800f17340034569a466495433f87cd205a01b489a856924bd1f3692a841b01091f2e43f88568cff4954042840f249a102c20d812d205918be2d484930cfd04b60238092820f222c3f9833c800f180435c887110f221fc3ff88490f5a15e4003812a810b497c0428057020e01fc03e807300f2488c8ef902d226a069443b862f0dd21c5438b926724ca0b342ea84b70cbe1ae443a887910c21ffc3e6878d0f5a0744095812d0006031c046462f90ee01e489a8073205a01f48ef807f2446177402b92332966493478b83fb0c5e499c16684b70c8a498c37987471ada1e8c702462f878e192c93085a5291e2054407887f10861f2c42f884b0c5d3c5e78c85fd28a216bc93292610dfe1ccc2468dc71b6e14b439d487780e601fc3d2d223291640b2083c08524be1e940ac8106903303cc3cfc48f007a042a083d25f020e021235bc49109d90f7633086dc820f4954a2d92230bae40b43d281070dd21c5438b926724ca529c259865f103e210c43b86b9059a0f72083c7a5029e516c91187a500ae00348ef80810d6e40b492a85d7079212d41fb881d10c21ea440d887f0f3e06940aa9193005e03cc09582bf24660f0c78b832d218e0a1c083816d284d1ade81692550bae0f2425a83f7103221f43c486b701191dce01780f30ee602323d2d25528ee01c491185d7248601bc8ef82c50792015ca0547738f1221f43d2878f0ffe20843c5887f0ee60f241fb81290aea033c005548b83d2490aa2ec4b905925172a3bd02d248607a4911945b80ee44d492a92330ad31914a3544ad87020aca042d25f010a40b4a418085205a497c0ac814d248649542b491df095a12d40348441249a5234a3044ad857e0b1425645698ad2490c03480930026011c021924d2326522c374945b244612d42ef81df057e51daa45c0930086464c023924d002601a41e484b52916488c162948d8e1a51daa45c5df03be17f415f85990295520e1e885dd08761012a3fc1ad10614f3e36682fa895b488c0d693ce895312a427f84aca8ef03cc247812b09da519e3d687ff1075516e92182c50bae01a41e4940b896a0fdc40e88610f5204ac079946090df1b3426743ef879e0fba33dc50f0a1213222b7c35104b515b602080928ad305348ef44d1888252a20a5c03d091e03cc1ef812b101a021e43e87a4810b497c0a58085010e1774a054085810e02142b49232810f021c374925500be134438a871724ce519c93244d1a946490a0bcc3cf009a0fb2043c179244607a4921925500be021c9339481096605540a7881d2326477c43080f3059a1ea40954087a4660f0c043805f010a15bc2b685670cf649842d192650cc2053c8ef84b507ee207443087a909a2431c78b82bf292d13460a791df0bb6055426891930dbe03cc15f812a82f3522c919408582f21ba4043945b0e2e4994042947724aa1c54933923328fe488c1ee85d5096e0b34437547f8bba06b49eb947f03be477c93182bf096e173443754778e2a499c38b92650dd2519ea4084b3103221f441984ed09225252a2dc179248607a491192330bbe528492a940b87a217ec202486f8cbe1ae4438886f10fe21f44078833281515ce3a38572a817) (q (ReplayFast.packedGroup 6 0x4eac40e44b1a90212cc258409b8136001c2ac8f0d88b648822acc1590ab13c26295873a8ab3026c003855908b6495a6a9c59b0bdd156604d800703d6354a258c81d275613ba04dc09b244a026421a921f000e102c2588153231112c62af82ae8137026c093d13703d6056489741098bc64e3204dc159013210d49f280070816053404d8153248a47841629195019b03cc01e848f27fe0f1c03181a5106a20cc9bc8775010e1f241ef81270ace03340e8409b800e0264205843527ca053403181a503d6054c8ec8f091e1a0f1c8c680f3007a1ffc247880d10261dbc9c193ab0136025c40c810909e213b41b5852102e6156425887f90f5d0abe15787fea7cb493c0f5923ea7c7124427853db8e1a44ba9cbc70d24594cd629484a4a4bb00e4a025249878a0d0417a51e3896e48f289dc33f05fd21fe2d187330d0121ce2ed87150bf90266a058873013201040a6887f223a44cc25a806902a605648898c1b225e44ac16285d7044651541fb487f90fe001ca05845b2275475601e9468a277001c918864524b521fe43f80710ada0262742c4b323c521fe0ac940b10fe3a06897913703d644aa43fc00710fe354e22d924090ff116c92b81eb244121ce003887f27fa01cc43993da90ff502c43f4ae38a0e159243fc87f000d0f762ed871107b921fe43d925b0c8a4fda245c28101f90b0e99a922c813302640a680070586122c88e887f226612d46d4487f80e621cc6a991368917001c04c82c3029a122c9fd815310fe0184003845b249643148c883c70072025c079848f07b620344fe876e8917001c04c82c3029a122c43f806102b2054c22d924b24ae43148c89241078e00e4a02859f0e1e025c079880d26f21dbc42885750bdd2826038888a90ff116c8ee482b896a12dc92e455d90562042245c00701320b0c0a6807305fa21d40a9815905f6122c030887f0aba038486081eb217921fe9369225059a50a22aec55d247e4634924921d078e167c166887e8abb157490f918924560f1c2cf82c910ff12dc0a5455d858a2b8a245d1e123b207ac8ea42c390fe01cc43993e281330534a11908b27ca001c04c913727f644cc9cb86452259026688e8e811d0a011c6a99133079201a425a85c914120fdc40d881d28964eac89d85590aba054c0ac9113225e03cc01a82230e1e04a43ba82c309da02640c4848b28af1f1427d513b89de13a438184892275354e88e807305fa21d489e912b059a12dc37b8d531b7a514e19182faa847508ca1ec5b3008e0fb2a14c4b71aa5508e0ac940b008e001c22d9257248207ac9108c1b80e2024a423c4a1108d2fde5fb830d1835502e0398402a7ff157c27853fd882a44ca9fdc07310e54f9602393e527f316cc1f653f7882a48c29f9c555031d4fb62a68564a4b7116c22e925aa7cb001c9f2807310f53c567888f150a31002ea25800aa6c30ea49b053e5800e100c43d53e38856107c92753db885644da9ebc7230cc21c829e4c5b907d944ee1f785bd22754e5e22d845922714d5628384a6a66b48d4930c1eb2435222e12788838bca077243fc41f082a492a43ed383001521ee215841524ad21d62f5840690e7177420348678bd250a206dc07501b521860349456909b0eb49fc484b86de4cd2421c1ad272d21061e79462907f1ca49ff47418e824fca0b8c15f02e1060e0b08182831305840c447378e4a1cda0dbc1a3036d05ce0af817282eb057c0ba416f82be05ba1ecc3c707b10f6e1e383da87c30f1c1f0480b86064d520c3c161030d06160b0818483a306940e843f787920fda3a4c7270e911ffe21292608f8b202c3e247b990161ee23bfc7ff0efd1e3e3ff878e8ef7210c3bd4839908620e240fc843103d1eae42187aa8f33219c3cc47e790f61f9a3fbc8830fed1dde44187768ff3222c3fc409d911602723f4c88b0fd120f64308874905721cc415479390fe1e4a3b7c87d0edd15e642685788ff7212c2bc44fb908213ea3fcc83d09f51fde41f84fa867b1fec19e47f58fee0cf23c8c7f906791dde3fa833c813b1e4404e400b8eee002a3b7c76f00151dee3bd800a8eff1dfc00553bd8bc6100217ec3d105f94ee620d94a6857b0f4415e53938e5a508a3a9c54d0ea54e260b393fc87a70f4c9f153478a8e4fda9a2c3cf27c9499e1e793bca4c70f3c9ed525580f64f5a926c077279103f60b480fc8cdb1cb43364207835e081a3a6c72b0e991d46395875083bb06b40ee41db835a076a22ac3d308a905f60b2817c838f06ac0e341c5835607120e0c1ab0381070e0d581c283b306b40ec43eb879e0faa1f8c3cf07e11836397860c8e7f1ca439f473d8e521cf239dc7290e75101e1e88406850b06c4142448787aa121a0dfc1ab037d063e0b3818e8e871ca43a143ed879e0fb21f4c3cf07d13c6603d8f188f9b179c3e6524380f6521a919c07727d9488e1d693fa81831cac06051df80fe4e2289ac3cf277121a6032806b225520561a8834b05ed1fce014858903b915ce23f84c8800f15cc0a6800681b706b406d813703b1077e33086e6800f15cc00391df03be018489a806924aa17ac919823780e206b412681dc83bf21a42b9800700e2077c3f985eb102908c61188343046d3c5e366871e800f21a4003480f884a3c5a003d223000e07ac92147f3800e490c3f9857303be01cc2f593a92466077c2b99243086a) (ReplayFast.packedGroup 6 0x182c10353e38b1a15f4352532d85520712995c05307dd4c969b59408a63f0934a55530d843e19528e9c075290945fe2d9843d02f1211e0288846a26716cc9f1510f895e4e32432c2a70389212603e93ac8f17177443242278b5a502210ec11b056d062e0c58075283d02ce9958063210e02cc015821d264e522c113910f009a012c024930d24de474c0f285ad25424b3c919917f00b2193c99280e3011a1e2c9bc9472844f4b3c10e9327005600340078063210e089c95081e503d249bc9788053009e4c348e99133044e4a842da8849263e1744031908700ba1184046917f0f161e249bc87c928d24cb438b82a901ae070411c826703a20afc196513380c6421c072945a9093018c84385dd1092039406f932522fe219621b82bc9093018c843805d011a1e2c9bc8e84844f48cc8bf8461292a4c7a10ec02b001a003c031908703da07cc95092cf24de014c027804b261a474c887821d263e11848bf824d01ad08762cf8063210e10a40f9926f259e07d497881ed25423f7c7ee948f0bd645fc424805901be0874152808d03821e2c2df937910ca4cb2059d32b00c6421c7ef8fdd044e443c059913324de522c99381ed03ea107495092f1259e526498f548ba59e018c843842d28b544ce0319087081607cc0f29327254244cc98f807f275944ce031841b210d1e4e03d94668167018c843802d1fbe3f74a45931f226645fc02c80df011a1e2c3c980b3264e07b40fa81f325424bc4967926f293301fc2f58849292f087415281be8167018c84380df012e02cc93781e5254201fca4ac45d275e4c92059c063210e00b42da81c3041202ca9f1c43307d944ce0319087005a523c9939133259e4c9491980e52542079402e81e924de023497885b50f161e340e2937927560a9c15491d3265a5254374855f27c55256a5994692619523e03c8063210e07b495092cf049a52362f581dca917018c8438fdf1fba1164992846122fe44cc99381ed03ea07cc95092f1259e49bc03b824d03b2077416b82dd0af607140e182a5042e0d72899c64f259d089e0319087044e49bc0f292a1259e07cc993923322fe4cac3279132844f018c843948d25e2089c95081ed29155236031908703ea522e9679327043e51d2113cfdf1fba4b3c113821f03861aa42bd857d053e2124125801703b6081c16e835c844f0a9411354898b7e0712a43c4fd099951e61be935aa8ef04cc07e54758b6a070aa39c48f07bd089e11381bea8d712d420a83f6a8cf177c2da944b881207740e28845038544f62e081c4a2730d2c1194063a59e018c95080712272512ca31930d084a519a89cc06325422824995913922fe44f4230931ea8cf193c9935463808e10fc04952178b82070a89ec06325422824995807102a6474c90b910f0082024c21a843b261a4c9c2e2859f0ffe4de4428913d0bdd485e03192a128fe0afc038815323a644e48bf8097006a512c21c8875012612bc0238045027e4c349379217078e068c030800b81e6002c095544b80c64a84504932b227245fc899c45d2649447610f81c280c705348999327242e018c98f812d80e6520a031c15323a604b489c917f00c6175c3d084b5103a512c11182c5223951863d084b50ef31de440e545f81e6025c01a867f879219fc3d0545d878609baa2ac045037d04b62059455264e1064212931f261a01cc0965455a8aa516e327932490fb00f41e380f310fa2062a2ac40b08561054993931f232301cc9d6518980e610ec0495139a8ba01b489c930d23224c9c0238093086a4c7c8c4840b029a485c03484b50f422074a258223057e056497881eb254209340ec5139a23a01b47ef8fdd28aa49bc0229139264e07ac9508237049a15ec0ec81c3038a09ec10e821706ba0eac06c5139a8b6102c919843b25424c7c2eb913928bb054c8e951399d0a44e4406545b80da024c022926f02b24bc4a2ac1f103c64c9c91992a0a323011c2208092a313170c2e58237254144f6387911ca273501c3d0814d242d44ce0f5911d82b24bc2889c7eb05a53a1601e9190963f2c7c59184d51631220e12c85e52721052e12c8882813712d47424099813601c48c48099271644ca04cd18901360264205814b2272173c0a6911d00d212d43d0881d289601c40a98159222644bc11182bf059210242f4913c82970f24038840b0bca102415f8153029a444c88e8069096a088ca25881d0f42159c2e4814b226e110489847a180d21e828ecc65f28d21ae441e88129e1b12d48ec421b8436181c786542987420f12a11c7d70f21496e13d82b2a313462492d53ff8bd207729d8c2832725496e92d93b124614ff61018596a4b7026c038800711164e2c92d53f7896e1ae29f2c6970d2a0fc29edc4a107e14ec604d8071271547763058f0d8142081a415c82b23b921863ff80cda6d617ba04dc09b019a05649ed40cd819a026c003845b013210ec3868159248103162eb83c900c60694079803d0eea031443048698bb64ec2066c09b02b21c24386924481370264205809b08761104066912b226644c443485d7029a447425a83f7103a4eac786524b891e13b2786c15309da123c88940cd8132026c21d80071e1a46240665191891e0f6a8c4c45b000d033604c809b08761104925840b000e05348ee815902a649048c882c50199049e1d6835c8137026c093912a8ab3)))) (q (q (ReplayFast.packedGroup 6 0x16847a594e103565552a70c0371eb616847a5895129c2555c387816902d600a41e783d11e9e3d4c2cf8153029a3ae477084b526e5555e022955583e23c12a70c42529c25552a41c3cf07a2112a2d0d557006e3d6c4a885a12aaa053c770816902d60564a418029079e0f447a9844b096a2832a41d4831eb5555e01b8f5b0b42053c0b4850d02d6551c0149483835606b478281e71e49168601b8f5b0a1a144ca418f25010a3dacaab8ee1099a1684205841910ea3d4a2d0c4b70dee16840ac8e248b4316840b4816b03e63c149e0804f1e9e3ae416b93712495555e0b4850d0a26059c171c2e3028a15a42645555881610949e48f4ea9c3011c7a7548383ce07b478280451c494efe266938c969b07cc78245a18b3e16847a780531e0900de0b4816b169a00dc014955d1eae143428285650abe28aa268c68f0e7d00dea708e25006e520c7a9403792a200dc20a86491ead00dea708e251cb606ac7828037035a3c945a689510b5e555440681e31e9613441138f4e89a34efc282851309a2110438b83ef02ae129aaaac1ad1e4a01ac2eb81ab1e0a05a40b394070f4252041fb8ee11ed612bc0a282e703c63d2aa70c1ab1e0a06b40f28f24a77f05a40b593be969b25443248b4d1e9e555c7128427002600544a895550c7a55847b18f57068a14341a685050bf615949cc855f1bc6377c3a387571ed653846f055619eae143428285650abe36aaaaac5dd2ac255547a955638e8e36c2ab0c357069a05ac0b385d90bbe097406e5557969a555aaafc5850c49555e7a7804500863ae41a28357045a396c0b285050a26123c2529557172e02c4585555d8c9225425a6c951169a396aaaacf5708b63a3a5a6cb4d087a10cc7ab8f5308b218f47b14b4d808e38943248f5701ca10b47ab850d0a0a157c2b28b0692a30d5c1a2823312a23d7c72d95551e9e011c71280511d72014c782820b02ca143428981f303de0794aae8f5b1e963c9404292430bbe3dac2668ee1081212dc5a68c8b020a0c6c62b555d808e38940298f0500a2141428983e5094e07cc0f781e51eb63d2c79285df28a1555672d8f5f12a200ac0b285050a260f5c2d2955504163c14022804f1c4a3ae4252842705ae123c40b8b971b4e1e3c058808d00be017402d8f531e4a3b849c583f9027e1022aaac951068a0d5c119955d009e3ae41eb9554aabb0f5c4a8834506ae08ccaab805502aa389478281ef1e95555e78280431d72555c14881591e95555e1a283532aad556e9b48ea4aab30a1c3cf555798a6056415955558a0a144c252848f18fd554e2149408aaa31d8c642554faa9e014c0238e1eaa9f38b40228f0eaa97016c1114951868a0d5c1198f5f1cb62544782820b2a9555360f28e2492a3396c1a28357046605a40b2816b035600a44a888f3016222eaaa5c16902d625444a78028907f14b41c0883e8ef312cc3bc9480aa930aa40e0554787aa0f4426555458b7216dc25155438aa61b340a184ccaa830e1c298951b26f61a0ca9948058fda2012a9fc72f2a7b182428c553b835e06b412d55398a761c9c0af85210fed54de23f84a4aa6b0ac4a8f55338c3a18642cb55318d161a6c2cb552f8b0e15ec352552d889e111c2ee938caa571484a935529811603ba10ac50f0a121332108c21506620842a93c36f016205caa92d2ff20ee104c98755238a5e1a3ca8dc3870e7d537e29894dea44f0d8ca8d5031a06249a40f69226aa431634353551f8b7e071aa8ec3b104c71b142a8875084bf098c1a5825eaa3707e410955198c72544aa7fc6d929fd545e08a84a4aa2b205412e551387624e62a88c62d0489543e33a86771b715436295937aaa1717a40ed55098cf20a72a83c48501f954161bd937aaa0713fc266550180ee0762a7fc13f05f153f63f3829aa9f715449f754f981560832a7bc5bb038553d608387d3041d53ce34882b4a9e353ac12254ef8b760702a76c6c70ea153ae3e187e2a9d3072c11f54e786720a6aa72c7db0489538e2df85bb0e85538630c93e8a9bf0e1c9bd54dd8c72510aa6dc6910e7d074e0e994368ef71dec3fd54d98c3e535e30d8596a99b0e14a6654d58d1e0e14a69c52b0e7d534608d84a6a99f1fb43df54cd8a561e42a65c5bd07d953262f281daa98f18e41d8825d298b01dc13054c383ca49eaa60c22d297f16ec0e254bd82260adaa5dc47f09950b460e582d08f2318849bd4469a73a11a2120c27303961e443f08240a85b1c9c3598273285952e62f086dca96f179c20054b186a208baa57c47f094552b61a5822ea85b50b43a454ab87460982a53c10502e9528e2f39264a94316fc0e0549f88aa1462a4dc4a70946526602893c8a92f013c0df54958b6a0702a47c07d0805522e3cc87c0a6e7123c01e937307bd52162da93fb808a070a995c43b27f503d603a80f490bf1a9434f827b10bd03de07b8284910701dc4415327876615543a852a180f2464a35bc7030d6d421e3228232855b003c05282ad0389052e03b814a85af00bc21394728167012c0e1406380c6421c16b92a1016607b499352cf8b824caa059c0b30c8a4b3aa34c00d0389516e02785bf05620712978c04d07d549be2e0805307e13f7e05183d285af0b5c96742dd8eb62bd216bc0b30bca018c8438fdf1fba093c0ee81db002e0034322932703ea07cc978926f05ba0b5ca4b835d042e) (q (ReplayFast.packedGroup 6 0x524440b878f011a193c05d80ac916706ac02b8f97001656447dd81690a1a1414289816b116638f421c8fad11d63f64251848d160a023c0a480291de6551cab84b05ab223eec00588b31c7a23ac02b8f9708723eb42e4859f0356102c0b4834506a605ac767803d28e62034a0387a11de601bc0148581038a054415b48eb801656447dd88b31c7a10e47d680571f2e167c20593e71efe1c3ca2d8ecf26e607ac25984b51e7e3f7478c8ef2916717b44598fad07a25664ac948b380ae020c2f6800b07e6112a044c5bf2659015ead895911f76002c2188fad087e38f402f843d1f8a172420581690a1a1414289816b00ae3c749e080530b820224767959303ea01dc03d8f7f1d4a3bcc265932d096a517c7ec84a7092228fa044c05701123c72062c4a129c102262e080532b223eec005843f1c7a10f47e281f5038a0a9c7bf4057ab223eec005843f1c7a10f40f98fc4801722cc582800b1d4a01e40368fd480172c14459800b1de601bc03e8fd4801703147cb88b3001a002c02b8e3d00623c742e083ec80af002c02b8b05018a3e5c04495ad1c7a39c401a95a880af22cc03995af1f5a048479f850d069a0d4c289815909963dfc17a84b5058a2ba2005c8b311d638f40398fad079256bc79f81a5018a3e5c02b95ad1ce2025c0ac81531efe3b3c25a82c5001556c6ad68e70ab5f2c14459807f00e23f567d6841b1c792c160628f971166015c4758e3d00da01c4039806f1d4a3cfc7d68ef32b5a054c0d285d71ce2517c76748eb960a23ac7e24b05818a3e5c459800d0a0a144c0f981f51e3a3dfc2e081c5265a56741f748ebab223eec3278f5e818b3d7c47588b30a1a144c7ea8e3d00da01c4039806f1d4a3cfc7d68ef30996175c25a87a1160a206c06295a982a63b3a7eac8eb07ae22cc28685050a263f5479f807f00f63eb477995a91efe05542658ecf094a12d42478db2ab5356447dd81f50c9e3f127ead5911f760724327959291d723ac2138e3c91d722cc039840f1f5922cead48fc511d63e5c21295af1ce24da475288b31c7a037c58048b3916623ac7cb85050a26010c2528ecf1297123c6d348b3a6d223ac7cb95a91f8a05a40b58ea5116610447d683d123263f5401448b3ab5e39c40b4816b1166037c0498e3c91d756bc73895a91f8a0d5c0b4834502ca05ac1e793c1046a56c401493691faa464c7d68419116623ac058894a9fab3a940d68f3f06ae0d347ea8265047a25e2ad8c16b02d24f0478e95a91f8a011c0f98e3cab5f56a47e2816502d656acad780b9043e3c740f9856d1c7956be020804b1c7a07cc78e55ad809a5092ad5c357068a05940b580bb017e012c11755a9ab223eec9d78fad26d23a9423086431fa9569e2e785d70ba63f5479f8fdd049e431aaccc16902d606b403f8028ab2356447d695a72b31565ead48f1cab23565c78e95911ce250940208e3d2b5307940f981ef1e7e3f149df8f7eab4f565c78e936900da38f403b81e51e7d568e12880d8ab33116c7525597ab2239c40259424ab2302acacb8ea52b22568c79f5591ab2238f40e495971d4a564c7af95a700f23eb422c9598ab4f565caad55a580f21132ad1c16b02ce01dc4a895a1849a034a06ec24d01b95646acb95911d49565e0b4816b01c2568c71e95a11e7e117422d8fd51f5a0f442f18073275210ec7e29597116e00a2acbc0452b2d5686ad18e3d015601c44a88a092b41568e05595a32b4e00dc03f95a4ab4f5684ad1824f2b12569622d8faca77f490c2ef850d0a2601fc9df55a3ab263d7c32295a188ba3f52acfd32d038a567615384a6ab37102c04655998c8a3f52acbc1e71e3956562a48188ab273cfc0f68fc48abb1574a0440dd82d6059c03b80dcaab355e43269558a6d717bc9b5925cab2301b49b4558bab162be4591875f164d562eac58aff0ed22caaac5c7610eba2beaabcc1672b160d5c1a69579006e01dcac7c25d01b15636286834d2731562eaac864d2af219240ac8e2506ae0d341308e8f2b1656247a7558b9ec611847a9558980fe5232ac3c803077156163eb8806ab071434289958180fe17ac2b493beaaff02142664e9f9e3e07cc7e44e699d3e39a406f80e11c6939a670780e31cd13a7e7098e4d01ca3a7aabecaa515321d6c5534e9b8a2e143428285131d3e3a9c22c8e9aaaf7059c0d055798c7e55660b2850d0a0a059c2b281a09e9f3c940f68f5a9d730c941e24e5b8d8a1322056c03706ae14341a685131cb602b474780df1c4a01bc03880731dc2096c7a984cb096a056433f4b9181962f7233fcf251dc20d341a981671e960bd41628bfd018e32ea056c057001a0594286851300da01e403b80751c4a3d4c7928ee101ca00b40d285d71eae3d3c265841b096a07a45c88f4b015a055433f80f31d713d3e20585d70f4207a440d8f4b277607b40f281551eb63c1475c85b5087a071407995591e9d55de2c18028aaeb16e4023843f07d955ce1e8850d0a0a144c0a9814d02b2129475e84cb1dca3dbc7b9848f2ae312d452253bf810a4efaab7c3232adb04fc36682f8aad705a40b583cf008e00a2ab4c6830cd9559e6f18ddf0ebe3612ab2c13f02b554d60279534aac300542cb48c1918e1354460555d883238c2aabc58d0c49555602f83f6a9c30ac408f45a18c06505201bc0371eb616847a594e103ea3892a70c0371eb6) (ReplayFast.packedGroup 6 0x5740b28167011a069c0d4895711ea249452f836f03021c9ca7a408d82463b640468e788247016425481670efa3b2c76a8ec11ca210bc2e386f7292212348ec83c7012e205c61581230efd1df60468e6d1cea398c35bc42f0dee524432f886c811b016406f809710fa3e4c7ce842f0d6e4f6404644a18a1a144c266802b2a9e385c7078e1b1c2639241e38819091e03cc04b8061096e1e7451f876e844b268c0db8a410942387c71c81a3044a06dc1718e1b01ba384c030877d036e0b8c70d850d069a144c042888b0eaa39242668e41096e1d1c5904225836e089406e8e12844b06dc0b2822501861934734477d801a01fc3be8e312aba383c2e4945f02aa385a250c9a3036e29041718ae909421e2403f8fa700ee3a2423086411d3d1e264d181b714820b8c57484a11e3600c402d850d0a2602147e884cd101e20843c4808d0816106c43a8fa69043501c9dc938b1f4d203e4d181b714820b8c57484a102ca203c74480df1cda089611280be85c705a4286851302ce01ec78c82e2894307cc0db8a4113461284006888b1d3e2084ac18f10904311844078e828943016c0f981b71482268c71084a11d6600bc1e7842f035a145c0b4850d0a0a144c0b5959900523c5403b85c91d121e84410878f011a037c3be8e54894316e41e7842f035a145c0b4850d0a0a144c0b580512b3200a478a807b0b923b6c25a87a1103a4eac1f88489094213b43818f209c4307cc5208f0f1c4205547594e2183e6145c28685050a261ffc247880d1026501c9d58e211e460214863807f00ee093c78a8e8908c23a7a710c42f27721bdc78884ed0ad212dc76d49a3836e3884475c9a311d638f24d1ce29134638e2710c1b700ae19344e0800d1116037471a49c1938238e471081eb1c5138d671a8e931ce23ddc0fa8fb69d273e0c0fa8fc89ce3117475081f51d2538d671a8e1308ba39026d9ce711c3e38840f18e288efb05940b5877c948336cc5208e3890db21b43174e899d4207cc7414ae99dde07cc76d49c193822ba2738ce7103de07a47814e719e5607947854e3d9ef607cc78548eb83ea23aa6d9cdb31e76079478d4db383da07cc7814ae99ef607b47954a419c42079c70f49c183ea07a479d49a383e207d470f48eb9c7207bc78d480f82d6059cad0477d844a02e233fc5bb0452070a0dbc14d02a606dc3be815902d21434289816b101e19fc22184410876132c47581ad00e200a44e08a410a26141425281591d5e3ba42478ee1068a0d4c4d149c18a2614142528159068a0d4c7628f8b091e3d4c4d1c8b313820acc14889a2948305ac0b48071035a00a40b384b5118e24a45828a092466032474d49c1916648cc04c48eb8a1a144c2658159069a0d4c17a8a4111d60b140f18ae9096a023c4e04ae98a2e143428285131ea622cc78a49c182d205ac4e089c5005123ae2898505094a05a40b58eb51e6623ac797467f82b21df44078c1b012601b4039867f1d123ccc792864508c23d0a33fca410a1a144c265815906a60d3417a8357058a078c6d9825b1ea63a3c25a867f15d136ce45986451e223a0c2308f1e94833b740f18ee111663b6a407ca411836203c7954a419d7a3b940b4850d0a0a144c0b58441087612947b784cb1ee623ae24784b5148a29040478028901f3b9403381a51d7a1434289809300da01cc74984cb1ee612d42eb880f2aea40b47bb8e5f082a517a407cebd0a0a144c2528f6f091e103c6d9477d801a01043258036836f05644758045036e1df47bd8f1b03c63cea3bec77d03e207ac781477d9e16079c79541b780820114023802b036e1df47728ebd001a010401b8a091f0617140238f6f0056203c212880d280e021c3d08f73291a51fc9c5824d057e12bc74987c780c2088a3bec00d008a020c0f88edb1d66553c2cf870f084a4dcc25784b527163c420dbc34506a60acc7778ecb1ef63c6c73680f305223e4c2d68ecb02ca141428984a50f3e123c3be8ad716d61f1c05881b691d705640b483450a0a0d4c289816b11d63b2c7bd8f5b11660acc78d81e305223cec0d680712ad600a47c984a5091e268a475c15911d638f479281eb1e9538f60388b05a84a00da4a8c445012523ae0ac816902d622cc47581f103ce3cac0d680712ad655cc01448eb8a2e05a428685050a2605ac76d8eb31e1607ac78181ad00e255ac01484a51e1e0f44aa3848f2ae23c52459c04500af0884a7b400bab223eec005840b00ae3e5c4598f1d007e16b44758e3d088610e47e28fad0b9207c47bf81511de61e8440d937928e6055c76748eb91d63eb402b8f9711663c742d6800b0816254477984b503de3dfc7af95a72aaa206c9bc82d702aa3b3a4a8c00b010623ac02b844b11663c740f281ef1e7e490c7bf48ebab2e22ce02b8f970016102cac88fbb11660034015804b008a013c4a88e3d1d9e23ac7d684371f8a1ffc58288170f1e07b40468f3f00b252341268ea4960b22cc0228e3d001a012c73880df2ab523aeac88fbb116600340258951001601141f980570c9e112a459c8eb28b6002c20588b31f8a56447dd84371f5a110c71e805f11d63b3c02b8f97091e2c142898505094a16d41a281c505523dfc7ea8fdd0cc24dec34f4fd58df61de2582c6e90e221de403148ebab223eec00588b31f8a110c71e84371f5a017c02b8f970066102c0b2816b1fb2))) (q (ReplayFast.packedGroup 6 0x1ea66f18f731a524f6413486b70d8618e4a89850d0a12255c3d483b125e617ec395887d0e461a5464193f306fe4d749fe864d24654ff65158f8b0c1a165a9f9d23308de308c9308b9b27b7032442553d98d6e1b0c31c94430bf60ec432993d90e461a5431282031f4d4f6635b86c30c72510c1d893c983f63e9a9e0c38f07222f7a7cbd3411f2d4efe0478f6f02694ed60f0884300ee0cf2441c883108601ec0c753859abe4e14672538b861232f29c2c1cb061249ca7c5c35106860d5c7c5535984fe19b29a4c2b5056e4cb602781c292bb256c4ae8596a63f1a5439152f384fe1a1c9f052618a4e2e6a3d4c6c50f5148ce7818fb707e1485e18489c8826b155409a818ea23b05940d04fd98aaa3f627eec37d26864d7413f85969fb3051c0c74fd1a68e0e6ca784fcda9ca1eba165c23f0596060a7e4c7bb03113f163d88ea09f7702ac0be4edd8dae3b727dbcf03001a011c9c6844c9f5b03040d048098f0a20227d3c25d1ed609827d0c76519353e761d8872b0dae1b447c54f978eca2ec27c5d35d27fa0d727c1c0c917fd3dfe1c8838d17fd3dde02594749e5f0d9c7974f5f871e3d7a7b9cf671a513b3e1c88ece9edf01e42254f6b80ee10227b3cf471b093cee3b28f3b19f93d8e2fd86589ebf0e3465e4f5b8352165c7abc02301ad3d4e1d8938e9df31cac06c83b103f63be4a63941e9e9f09fc1ae4f4b879e0f442224f4786523c8a7a1c0c703113cfe09281829e77072c6b74f338afe15ec3714e9b9d360aea797c76519fa3c741c78f149e5720043dd87651e393c8e3b28dde9e430d749ae81ff0b2d3ba61be8ee89e3f032c0648bde9e3b33f49a38c369e37032c4c1429f86fa1cac1d8863904d207ec9b394c7045e0a7c04293430a1a1d52788d4311e22569278ad33907713c4603694309e1f01341f846678cce165a785c06d06793c0e227844500e64e3277ec07103b13be60fd837d011a4d2411640a5814a081a779c0c91ddf151c0c44ee9845e3b9614f835c9dc315541d98754823b04740be4edd8da2165a76dc48109453b663b28d389dab150c0c44ecf81920622765c80107713b1631c82690ca53b06137865a9d7b07fc3064eb58eca3822759c04b22393abe06582449d5704942a181869d4b046c2544ea18a4e549a74fc5971d1e075417b4e9b86a208d274bc60706b93a4e0d982109d1f1b0436585969d131f6c4004e8382ee0aca73ec5fb0e4139e60c88c3a9ceb032c11f4e7186fa09a40dd8e6383f608ba724c6330c6e165a156c16b055923d61d188f48bff10bc2ff42af884a0aba722c5bd07d139062e28d529c7b0eb4a7f4e3588fe545a718c37f297938a6034946a82c700f4a39409d82c60272710c1f124c120861c08820902f0dcc40b4e1f80ee4c7a113c03f044d386e2df95489c2f109ca484e138b6a0712707c6f725e516ae2de85aa969b014c90b4b2186f65432574c5312a35298e220943c90eb01fc43a4a5fa9ce0832520c54d075a1d4251fc3630771268e292952692af18e406049258312522c07648f584d64d641e2487d89fa141c436c69729a121ae09b83ab05e92086348873c902f149c0b9480f88de03aa3e8c6c50e391e761d38d7a8f1304540be477d8c4e195a35bc3b10c721d3a33fc6c3296918be1d9855501821d4431a94b4867b0ecc9f942c1871a07e41dc833d058208fa0c6c18d076203622ffc59f29221c0c06645ab80a24f6a269c5e9081112e6801915703da44fa250d12d227e079480142e382ce036473442d7801a4ea2112c14d099906de03b941e83530074a0d41a7887a4f220c0c6610b2d048e21893c8811b002c046812303023d3c0d3815d006e01fc09181811e9e069c0ae803700ee3d4c747846108b63d8c31f8f56834f2d347ad4181836e3892091c63d1ec606dc091815d1c4a060401b81a700fe3d4c03b84611d1d06060c081a90b5e048c0ae8037001a0714286834d0a2618f438a88732af24e6418c86e107f6132a0c0c181035306dc091815d1c4a00dc03d814f034d0606091815d006e06dc1ab834d02ce06042ee85df0bb2563c04041818246057401b800d28ea16bc0e2801d03560d4c2898181055219b4a6b41a79e4a07a47a5418186a6144c091815d006e0034a3a85af003a06dc0d5861b0b2e19b4a2d815a82bb012c33f4123836e38940db815d1e0a07bc7a5863d02460d5c1a690c7298a0212091c34d0a1a18f49cc8f6324863b840d185df035a16bc1a985131ed64efc09185cd0e8e3d4c2698f670cda0f2425c865f0b561bac35a8a630bfe165a091cf6b24863b8428685130e2e18f47b184cd096e048a0aecf252a9a3c12046c00b0c960232091c7470fa10376090815a80af014c02b408d801606dc0b48167134608940d985bb00ae08840279549001a00ac02981c1050e023406e954f1c72385c722859f084a51cc247870310264e0c9d5886b103218bc70d865f1c920b9c9da814481bb0374091814f1ddd048e0f6814f1db9037606e8ecb1f9a3e4c2d4815c81bb07b42178eb51e8e048c797408d801608942dd822103820a1c4d1954900ae014c02784a90056003402581b3036e14341a6851305c60374042888b0eaa13342508181011a3a8473e8eab1d2e10bc091c123292106067778ee91d5e3bf435b8ef8811b023425b8fd11f423b642cf815d85ae048e9c28818811b) (q (ReplayFast.packedGroup 6 0xacc15b81ab0d0e53242cb89c9242e0b060e59140826b3c7c1be872b26ba4bcc2cb8a0f125a11c42a3808b124904be11486350c621cc41438745042e1cac2aa83b3032204bc3ee8cdb026a5394362944e826b2d84293847113060ecc1be872b02ce4d742aa86350c62189c1b38cf707ea14fc23588250f6205c407f94e5289e3eb433f412f87660df4395816726ba08a42aa86350c62030c78d818f27123f6409a812f1f8a09fc1608fad0b2d3f161be835d056606e4a0e47dd87661cac0b381911ebe18d4318862706ce1f749c48fc507724c9c3628f3a9f8b0df49ae88011006201c3ed87b10f3209140fb835d04fe3d6ca4880ab102e03ac2388b928fbb0ecc1be872b02ce4d740c88f5f0c6a18c431383671f8a20041dc93270fba4bcc90b948c8fbb1f743714fc587660df4395816726ba15547af86350c62189c3ed824503ee0d7413f82c1289e1aac7e2948d8b2e4d4e34a85f70e453f1678889c89f5b06ec34a82b8858309fc31a86e3264d08a6114944305820eb413d80c11f5a044c1bf82b303660594395835d03ee3eb41b387652732326c78e84fd0f7a05f43ea94f89f5b1d947e24f2b9896336c5b085271d9f11c442542c18452510c398948d06fa09ec3d4422981823c7c39882870e8a085c1148fad1abe044c1bf80c11ebe3caca7f874f0e9a0d2427e8535056605f40d980ab0582336c5ef818908e21e169a987c085830d9c39287850f821f0c3cc87e1184603ac0b082c108e231f23c2c1891d9e30640fc8471041a03ac3c287d8a9ff3cac0608f5f10021eec9a18bdf031214d43a6534390021eec9a38c229e5703047af86ab1e563e8436294ff19b62f7c67b81250a86060c3e087bf0f061e049a154ff8d8a1aac9c5c3670e4a308c0b093470f821efc3e187e10f061e041608c7d192a151c0929343a6860fd427c84ba9e5703047af88010f763cac362938b17be3cfc67b538b9e561b1440086ab01823d7c9c54f2b81823caaa7bcbcb1d422cfaa78cc4b1d422d829dfd3bf18c94d0e23883f508c908a69a18731050e1d1410b80c10e9e1d341a484fd045206826aacd5517fe022ca73c471124908a61be811302fa0acc114821f08f6195aa72c76519f94d0e0608f1f26854fce99c8186a6874fcc36286ab01823d7c1b393431ebe4e2c4008d5f06ce4ff29c5c7bb1e222ffc7b98d6a9e231fa43ed81cb06123c429a1ccbd17be33dc9c5812526860ee2a68cb3f1ee62eaa9f9c0c10ef73d7c1b387651e3a1eec4008f3b0771115e23f944684f30e6c0c44277847e0ce416a41cfa29e5404939409d84f605941bf81131c620acc2df8f9d03864f7402593f28063032c1ca81f906e21c940af85270162212c75087af0f6a1f6c08387990fae08fc122827704f2039c109820d0ba2073c31484570c2600c404e877a9ee7031c1cd8ed490fb06843d4c3ad0e56059c435813706ba0cf40fe807701ad1d2e6c282179ee634a46f187a910fa085c3a54eef8fae1ed23a5cf1f0e963bbc7d085fb0e421b0c06c826f03b653927d0cf1f06ce1c947d0876519fa35bc61b8f1d02c23e0e3e087bb0f861f8440082c09e5f1eec7c14eef81b209bc8a7474b8e560df47778f3b0bf61c8439186c30d7a1a540d081650226485c79786310e964d742cb4f2f82ca0df43958f2f26ba4e64a6c85970a123af2797c37d06920d2c15981ab29b2165c329860d043e14040be4eef81b23c7c7af8367077220043dd8f831e5e17ec39086c303b645040e58eef17bd4e16061833c842f4e1410b81910eca030467e8627019650929dfcea116f53cee18a83091add3c461688339047d220e0dc9426842f0ecc0b3872b06fa4d749c280c1264e18c431a88830c8a19043238f1104fe19841ae821705693c46371938906fa3d6c0dd8f10910703040c883b30aaa220c31a86310c4e4c9c0b3872b06fa4d749c28f5f1e764e2c06593bf0bf21f747cbc6e31eb64e223eec36704fe19841ae82b703ee03fc12287dd0f623e5a9dfc0c10c6a18c499383b302ce1cac1be935d29ca534432d861f277e3d6aa68c0c10c6a18c4993863f29a1539689f94e183d6455aa68c1910766059c395837d26ba4efc7ad81bb28560034a1853bf86fa0ecc0b3872b04fe19841ae82b7056a07f408d926f277e035a79dcf3b24e54e161d985550bf60304391888329a20df41379384a9af030431888f911ee18baa68d3270d8a030431a83b325e61a5431881a9271a17ec2aa81670e564d747ab8841031e053422554c5a86a0034a1954bd92ba165c0fc8982a96b4aac39992ac9d070df410c8e82a9230df430f81bb04693d5e06086350c6218bc0d48f5690fb21f4791548d834251ce1be83ad04f61cac0b281131c620d7415981bb043205f4297869f0b0e1b4417b82f928d701ec0ee545f80ee07727e2cf1d19362ec47e287bca87b1a7c15b482f905e185aa12ccfd19362ec41c78fcd83f23f34750487d8bf61b1c39047a990fa1ea46f1895728493e0e5ff85471f0550967bf863906ce1d94a898d6f186e14d4064818928371eec40093fd86120ee27c1cbff1f0606229f9c4fd02f94f669b393698bd23e9a9a1d339030521f63d48de310fa34a2919c27b0c720ec4395826903f64d0c7a994c726d13b3e7678bca90fb1cac31c95130a1a211429a80c11f42377c611839101920c5451f93390311) (ReplayFast.packedGroup 6 0x13fc4108f5f065204bc9ec861d0c320a849da87af0fb621f40d0932707663f6435e935d1ead21f641086190c3a1a441c0873f09fa0ae415b81ab069209fc3a893990d8619fc31394bd13063c6c122471b81660274317c62110410a8647c88f70cfe1d3438d93590bb2165a059cf5f013a04bc7058d710166382c1848e88816704bc6b88f5f17660d9415080b30f62200c9fe42a1825e0ca47d68a6b14ce068412ac0c10c6218ba059c0ff023605c42928df2813b04bc9ec887d02ca0dfc08982a104f60c6c71882b30b7e3554422809d0a6202cc0be409d84f605941bf93d907520d74422811306360acc71885bf1c1629ac7ce82f704aa02726aac2a104f621f418d811306fe0acc0978d550a6205f40ae94de9aab0c6c13d811306fe05949ec8e0b19fe0eb4a39835d193a07dc1b1944f18723c7c9a38fd10f7a189c3ea93991f2e13f47dd42a190fa04bc6aa82a09f2f0acc1ae81b303ee0832797c0c90f0935566aa94df032218847bf8f2f1ae6382461d8c9f0616546a797c6392a2614d47bf8c23019206243dd88011e7628fc6414d559c1635c48ac8f96854321f4089837f025e3554298817d0322539c57494df0c1e02ac7af82a11e5e0c2c67e8c9b186e0d8c0fc922709ee1f4a797cf5f197a31949138f2f0fa50a8630780ab1ebe53fca9482a11ade535c64d42a1a98a0a84a86815928ba0aa4a8b55299ebe312ca8dd343147d545e06386f322ba431c250550d82ba0acaa7fcbdf179628fcac2922685430a8406c8f1f229e192ca7cc70922c5539e6aa94e58c42537a6aacd551c0d535e1b181f9147e13dc4004d559ebe35c41858cff032230e4063833199fe3554a46880107720cc4413c827047d53460c88c3889ef1eec06382cb859613dc0c454c7a69a4fa277cd4931de53a4e3d893b50faa0e0477c8c830d3a02c4749542581fe046c0b8816f0a4a02c464653b58a5a3be2749c7430572183c7494eaf87661554a6493b51dc121f609793d91d5e09ec18d887d284a4bcc7058e09176a327c1c080b1017e06840b3886b04960c5486d5491869608d2a46c7bb268d4f6639587291c1521f6757827b10fa4f6439483811bc60684a27c3ad02ce04dc060835d067a18c405253d9825e3abc70581a104f604dc43580c102960cf243eceaf04f60df443e87290c421cf4345869b27b121f61be812f1d5e09ec43e8e0aa84b55ec42253d98342059c09b886b07560d7417c85e903fe06a40ee4eaf9d5e378c979c95703413e5e1c68e0b1c0e32744ab830b147e4d0c61c4eaf9abe3cec7af812f1f2e48cc40187b11d12382c5da883f1df13a260d092330182189c744883f1d5d48ce1dc8a3f06ca2d3a757c80110061f6c3d88ef916c23abc5a74ef99b9e268c6414e89993a3be47448a3e9f2f378c09781a10e560df47af816707660304993935d0c6218d435592330c421cf4345869b1f2d48ce5d98cff06ca032c7a3c3b91e22200277cccff193a3abe0fc8eae9aab072c67f412f9e8e04ba14fc2690c720a7c6aa8f530c1e3be26aac3af04d207ec31c94c71dc202149b34a6f87223bca097c75b025d20269ca84ce842f04f41fd84ce825f48cc537812f042e378c31c827b1c620dfc08982b30b7e027400a81c2842f04bc9198731050e085c0c8811306fe0d9c7bf8d551b8a35cc61d8471019220226aac6392a2613f429a817d01564bcc7bf80c91de6506c6aa52f39efe2ffc97983090f32201c1dc538b98fa2f2c04580c929cd4d0e40087bb1de54bce60c84712a5148ce537812f0e620a1c3ad82170342255c6e28bb5125a327c23880b10f6a1e64a9451dd841a06cc15c4f43829a0cf40d04a6f825e3d0c3ad876523ba044c0b2837d04f60ea491988451c620acc5368a6f1c121cb439785bf1d3d47763ad91dca2b309a40fd91589e8704bc3ad876523ba0df413d923314da29bc7048e831e8606828eec26903f6378c8acc3b10c724f6435b4fcd8612271a7d0c2fb2b1221ba7a1c167075604dc17c8e8f1e571cbc0ff835c9d070df40dd869505690b2e0b087bb0fb60b2c08349c99e3e56524aec5491e8524b664f8ea1176904be097882290130c2404583b9101203b2411c75b1bc51f760368092845353445b04135967e031c5b0412f8452189c09781350fba09ec1d686310e5606840b2837f022638c41ae935d0566477410385bf02fa008c76e94448fbb0eb413d813703220cf417c80c30d8e1d94a12413599ca08a409781351f421ba406c8f1f1ebe189c39882870e8a085c0d081130fba208c49684af0e421c7431e86450c861a5c722911722a245648aa85a5083e4dca496cf1f06ce4d0c1dc938b058e091c61188278fc61f0c9a348239e3e1aac362934327151f765ff8c6503f23f4209ac12f0452189c39882870e8a085c2aa83b3032204d4061818f271204840658c4b19b62d8467b84711d420fd429f87af1046209c23184f909761ea63559326826b06440978731050e1d1410b8f2b04520ecc0c88f5f025e18d431886270eca5094979813529ae3f344ae413583221d949a99424825f1cc41be812f04f61ea41d6827b06fa1cac0d08165022651cc1ae86c71d0651140be412f86fa08a431a86310e620a1c3a28217025e06840b28113026a26044c194e51f5a165c13f877b8d0e0ada09ac0d91e3e3d7c1be86350c621dec7d681350692))))) (q (q (q (ReplayFast.packedGroup 6 0x7d48004135826a031c61c94f717960dcc3da80b103f21f5c106554983b252b43278f1f2a52072c6af5529a11a45140729000aa1b32f468083991391539e1d083a503b2034c1de94adaa9e52b45b08c4b0162436c0f48feca95b553c0e594aca98702c484754ad97fe031caa449c999fe34045ef89c929e1517606580eaa89f4cc4077407780ee0274a274fdd9fba48d4a61904a9fbb3f740f681f32435513e03b8d84a86b0e5c492485390b2214aa00c351054608ba9dac729264e03042aa85e1298d4d0606f9042a23b52b41e24fdda04a079c81a4077864a0df403b8fc58746099c1e24077832e0df403b8f97874e3f720e7c37d0d36188c39e407784da01dc1be83c50742357a03bc2bf039e01dc0ed94c90bbe2ece3108652839f01dc0cd82bf06fa1884317937b078a1cf4280834b0d161a6c1178233035606e405d94270046073c67e830d17664d8cab84bb38cae194c30685970be611ea0e7c1cb176501de03b81cf0746496a269c4cf00e2134a785c37326812d3e6f094351b3d073e7ab81cf1b0927b60e580cb227d0a7e2f88720839f01dc1dd8077074227b40e4829f03b6540477e85df07420e9478f81ce93db01dc1d08d5f00ee0e9414f8b4f13da2eca4e4c7af0f762722738c4830d7e1a1c9ac4b4f839633924f6c077074a0362422c14d099d0a7e1de807780ee211414f8f0b1eae367c42294351bc121169da807713da1cac422807713da18e403b9401276a27b40fd93690e9d27b69da94011eae3c2c4f489ed00ee2d3c0ea8e711f892d3e7858f57169e27a44f68077223a500403b93b51eae3c2c6cf81fb289e37825a7cf0b1eae367c4f489ed00ee37840b38f97169e4cf27cbc1671e163d5c6cf93b5280227a44f6807703f637847cb944f9f4e17a42ef87570e42366aa1ac329267950067ab8f0b00ee4ed4a00936713d227b488ed11d1f2d50067ab8f0b13da27a403b93b526ce059c7cb53b584d201da7e2c8450e5a1cbc2cb4f67882241aa785c3251e153c9613d82f49e1701dc133957a9b2f54346cd40779b2e01dc7b38de09c4301bc7854d97864a01da5d9cf1f227d221e0e582ad818e54a20ebc1cb2069060632184468277221c39b411da0a21ccc82640dd817608b203bd4e71eae560c06e8ccd13d227b41be944f023a09ec03b8c0d0342031c0b281131c623cac15981bb027601ec0eb818105f104ee0ee85df2ae60ab4aad407784f633340e4813b00ee01ec19e82f91b3e1aac9da413b84f607742f4813705f1047666681db2a02177c065955a81bb3d5cac194e701ba352413d82f513da0534aa6945d034204ec09881651f8903767ab9583199a539c0e58bb3181a06840638113227e466408e807500da03748f2411d9e4a3ca41be9401286a0d74116811d0546363c937927f092649d25d9cf572b0633340e594e724e60c346cd8f25072a27a44f6837d1b2e1aac7108f2b1d0619fc5d94d97a5024c9c1648d9f23ca1acc09c8d969c433d5c4f489ed1bc209fc71087110bb649fc39994d924f93886939927b1c420a8c3915583a9ce55ee1be83c4aaf3400c84780e522a9556e801955b229d55ce7138f4d03ea3d72ab8cd010d5e3c7c8b4556b8d624abaa27cefd00e209eca27555da0063fb40709048839f400c0e7955b83ea455aaa7d035227e037c866554daa9a3d32156c2ad01a5553679481e91c4d552689f900303d2453aa94c0d9227d545e8a79121058a44faa70d13f29c2453a863cccd218e0764a808d4900f60ca46cd8e931b2e1ac4a8b8c0d018e04948945517999a35241ca81c91d5e2ece5d98d9eaa1b022c6bf87570e9553fe3a585db28a1539e136925aa8bf17a4a2f54d781fe0acaa62c06d0126003c06954bd890e1462a39c8172662039aa2ec27b10d5513e0ee85e9029a0be29ecc74b011635fa9dac39d17654cf63ab8d9aa4b73d5c6c24bb38c5a15145d9933d0e9148ce13d86c705ed485e31393989fbb09b41e24845908a02b604680ad0c1e56aa7e2c37d06ba3f1408b941c9fb35324a85874e9f7701c49ff4fad84c2096c2f28f9d80e210227cbce710c6618dc724872d1fb90b56a6782d49eaf0edc04e4f3b8d8e4c9a738c61f1ce12ece3168bb2823b14bc08e4e93aa16477c0ec807b099d2ece0658246969f09ec74188450e5a2eca097c95d187102765a78113025e0e04298817d032202741c9875f15d2537c3488621193630dc1b18e9306023c6e9a183b89d27326c1c99343147e3cec0ae925a9aab2f2c4ae8c4a969f02745a783291aa93a26a938c82969f3a24097809d0ebe2d3c6ef827b1d252d3e5cd812f013a3a241c98b4f100648cc79d869110423a4c90b81b104fe54cc2f887229d270e0434888210c3a4d225a7c7b1169e50947494b4f86ca0d8c5a74e89825e18bc04e8d558ebe377a5d9c27b108a0ea43978e9e94d71a5c08d82b891f3178437340b38ebe381a04ec09d016604bc47c8de2930718f439148f98d220e0439f84fd2a3121f617c871b826e0682097c12f1bc10a862fd844c81670274194812f016609ec15086910702378c36394450e7d0a867058cff075a38f4363838f1bfe0be417b8137039230e40638f730f821f841238627288502ce04e80b305420cc63488ae8854302cc0978cff032230e40638d711ebe0c2419840b39bc602cc04e869107021cfc38d850509fa) (ReplayFast.packedGroup 6 0x96a777c0311d9f0dd49d04e97872e3bca73ac72d1e9d27ae130825b0bca1022413c38129b502ce4f580b280ef4d7403b41d7aaba55e406f80e321c101de298816529be4ed430180c08063075c03b8ecf006202740c8831b104d075e0eb8ecf00620274666831b1a92072c1ca807718e207e45c3883f1d2e1f6c73a4ecf864a00c275ac12127092d3e33887708167382c0598d9c93d7279c4f54827999a31c46068d4903f2031c1cd81cb104d075e0188b4f0e8a01dc1438325013a0c6c0ac90c7199a36746a4826f27b2075a745c66126ca1a7a5a7c031064a02745a74e89944e28ac0144d55875a53b2680c2b30b7e0ada018c031013a00c46c249eb9d6a367a4f3c75b267927066c287e3904637823a5cc9d0eb6327a18bc2b50b764d22138c88f0e9104bea4580e68063066c5cd8031070204bc41f873d0c1e339418b836f016207e43f182139dde084a018cb9b1eae00c208bc1f9041900c60af812f00ee0a1c08b8d9d199a31c439283710a4e3a8405881f90f5e1ed43eb820d03660ae413882b5067e00c46cd87570e9500c675087af0fb607e44f589e7028e00c48118d491b3e13de36382f884e309c413d8107072a352208bc375025e01dc27b83a7032e036478f811713823a240fc8ecf1aaa09ec3dd8fc91fb23402744c077274a2f2c7449346938304bc03b8cff189653c44e08bdf0f5e09ec3dd8ecf13930cd477941179e3e057c0978077022e09c413d89c11f923f641ca81cb1d1624b44e4836f03f2041c6aa49c99796151c9c5492d8bf61c8a27bc375139224b40cb84f69aab02c41b780770f5e1f4ca1291dc89ef04bc03b8f1d1aaa0dbc0fc8ecf04e209ec27b4ecf81620dbc03b82b5056e06cc15194249aab01dc64e8c9b0eae327a496c9c906ea04bc03b8197022e3c74138827b1aaa0dbc0fc84f79d9e382c4968c3b09ee1eba767c36f02be1c9c08387af1d4237826aacf1d274a327c6aa8e898f7a1ec474449c980ee065c4e44117856a0adc08b94750e4504be097925a8e971d2c6bf80cb1d9d408e1ce80cb2a21050e2a98143031d40162f386de825f065c0974b93872a0e746b9412f825e1a7418b8b9319c93a5e3d787e2848b0e6c3dd87db0312091429a92169727308c5cd87e311d752343d744f78f7613dc4ae8d728fc7268c6e7431780ee320a171c5e90dbd0a8e777820c845307c493d413b8f7204ea09ac3a7078904be0cb813506ea0a8c13d83a1056608a4097814704f63c94a2f82f8845304d41ba82a304f60acc08d83a100ee1cac0a981471e4a0be436b86d10d8e077434f80170afa16c410388eb06b904be03b822905460e8418b8f1d025e3c7c09a837504f60acc08d8153028e3c9417c81c9035a56242f4866103ba00748028b9305c61f8c434869f1d1e1c443978e970ca12e4e237864f172616ac2255005a006453c0f7912c9e3b0e6c1ce8c3a862f01dc4e442a3845204d403b82a3074e3f6478f80d913820c5c7e442a381b20a8a3f1c627048e308c3f18de30f8625725c9c0eb01da022c63e80b1172521a62db85b10ca11b2e81b902303e240f2151c229026a01dc78f82a32ab60c5c0ed81d90bbe542c03d8efd0af6056c2c3811b0e421a7a18bc1cb0d9644fc8a0912b211a400418681f1029a451c88f864b059245248a6820b0e22326a114c19700ee04d41ba8317045209ec15981170172005c0a38f2527fe0be2114c317015604d403b8f1f10d23f6406c89c11f923c7468086cb04c64d1c114947318713c763e087990d96039a680cf1d03960c348a049c199fe32f45ef94f1072e3be2434c1351e3e01dc05582a32ab60e5409780e71382003c00680d310d1270605580770546556c1ca812f01ce50ec05c801710d30764365c1cb228207bc895412f8f2a1eec365812f1c151b2e3cb87b10f2a1eeca7b895d12590a8e65e8d0107320a8a18bc077026a0dd41a4838b074e0e841598117287602e400b81d91e3e0a8c03b83a1074e556c1de81472a2d0a8e67f8d0117be53c4a499594826b065c03b85bf0562070c007800d008a012ca73801505462d340d580d310d204d478f83170d9607742f286d70e9d1b2e17b86d11dba1a7c31893ef0a0e13f4252413590d216fc03b81c3001e003406982b1008a012ca7382a3169a06cc1ba89c9026a0c5c36581dd0b0e161434f82070fe20d74289850509491fc6288850309491b2e03b8f2505ee04fc33086dd07ba161410389c10d963a541ae46cb93824454746835c862f0edc18b81dd27961b2c39043178dd20afc14382f70e220c5c8b19119055e457a18bc3170fe24de4802911583d607a48035005a22a450c3ff9146939334045ef839f139121a62df80770386003c00680d3008a012ca7381b303b252b48b2950d1e3e54a44348fc92a9e458c80281ed22813f266b893bf17fe1ebc1cd85471f9121a632293ef0e9e1544434552996c232f46258cfd01620c34848550da95a543409a955b03964504a94864f2a9d459603b85bf03860114025800f001a034c158801129ce00ac5a681b322ca098c0a2815aa2cb0764a5691650c1e1934aa481352ab6072ca94554999fe2d8462594f101621ed43eb8210a2cb1ba40ec950d026a556caa4954f22ca458c802915f2282166c2e58429264a17baab8c0e52009556e6b893bf1ae62ffc3d7839d0f762572aa7c1cb228e)) (q (ReplayFast.packedGroup 6 0x30aeb1c84dd09c630aab1ccc2d09aa30caa00c37d280124ce49f875d1265555e2bf9556ac6f18741f8563587da004c2cb56339d56278ab18c5830b221892a3bc5bb27f509f613e9476aabf15ecaaf4ac7957a3aac563562f8cfa02eab16c51f0a422e7ab15c349272558a6007800d01a53c861be8f20ac4f120c36784ccac4b147c290851d174d55deabb83f0ac4716e41f44f0f8b723c3ab0ac349067e0aea607d615181d5886ad58036a48b00dc28c522580e640be0228092a04f02c459c4ee5808a1f72152c2a51dc9049e395827b024d1b2e817921d204e079c0f986caa43b40bc0fa81eb0d95409e81381ed243940be817922503c607bc3655225a512079482d502fa48a48940f4902eac2716f434f4e9b86fa01340288e9aa4f7584c939927b03ea40d2b09d613209607ac821561383da07a49544d99ac2636642718d8cac3f09f408780fcac3b04e4265561b8b6a21cab0cc4751b5d585e2c3857b0d3d01d603a806d02b5585618a83091801303e607830d17e90b461ca82d0ac27137426a8d90ac230adc330943d9a0250f2b07c36306ce2ae2b06c5930b121b8ab05d3d929263aaab04c019001a047a11dc39b02c208ea9a8c68526a1581e2c985810d4953de29694f6ac0b0e4c1c88c3a81f7059c07d818e80f701ec265553b8a0a54ec04653858a5a4fd439f42cf8cee4e1211dc7bb0fd2041c0c1823b059d3b6613995bc85d70c0c76c8e9684970bac125560182ca5802b01d3c72bd5580629894c6aba716fc350545faba6517c69d55d38cea574a71ac52f1c694936926949ca2cf1c3437f9166a9f31c34a7c5561ab6255842cb40fb81f60d72acad5951a750bb629784a480ef0ecc0b2872b070e01da07dc2ed01f550461c69410a847003ca1155ff82b23f729a6c00f001a0352142c1c5003215fc1424667a69a199c28c46e58dca1d42afec30f0626366aab0c1a90046034a8cdd19b235e079c8c65141a28244bc0f39162811302242df9560abf70e6c49255f9850a0d72311c6232bef1a3439e55f5836a48b2af9d4a129de1ceaaf8d0cd1fda07b487155ef8e1248d2169c397060a09cc16955ed863e0f1207dc0fb2bd719a414255e98d56579e13995e5872e0b4aaf1c52d26f5529e1b58525294d57860af8161167d0a2e2db86a682eb1a5c10e410382be040c1458174abbf0e8c13395a8abbb056422555db82b21c82aecc1e720ed575e063892492bb0e744ae55d58aa65192ae9c6731a615746a5094ef0e79573e1bd959187425642ae6c2732709572e1bd84d0853b0d8414e55c986c20d8c62c55c78d7e120c26455c5a096106482355c38cde1c62ae0c6bf0d925362a06c5e7281956fe1cb839f1ae556f60fc83690eed1cde1b68736ab77161ca37428f82a605f2107c7d50eee0a3c10755b986063c527abc02100363d5aadbc14d067950461819410a70b0dac9c255b58186553a9c2d38527b156cea498f72ab63008400d80d2814f029c22a55af8d8a5192ad6c2e1094d517e33b8df2a6db0dac9ec936d28bd19ae3358485050956a619583c4ab0b18849a4873cab07560c68a95851a11560ead495852b0556a66cd83071a91569e14182f6853709cc14d55a58eb630e20efc1df0e4556861429599803e004405d55978c1e19bc39b534f84e60c0c9a75595860635c2ac9c6cd0e4140de81b8a66ab230c841e244d18a5a13429c2c1052709563e06b818eab0b0c0c1858d38ab070c446b7557b871a0e4c6b94ed98f763b62a7ed4fd0fe955e601080130171556eaad8748aabb0d0c0db555b8c4e0992aa7c1370679552633086deaa77183ca8255298a5a1cfaa8bc37b0e7d5446346873aaa1b041433b829caa1317742cb54ff8d1e1c8aa7bc68f0e75508e00680d682870eac0a1428b85220a2ca11820c82070da408154f18cc254bc36f428d851a083276cc801147d1dfe76c8d1486730c0c6b94289871a28fa081c7af0f6a041c3eb833905120832080c10102061dfaa76c22f29cf012c70954cf850652b63429392902b092440a4247808a0712121c247066a090a7d0c6cd027e3e82a46c5b50461522e3258720a8e719bc38e5411a822202aa2fc1052a1150961689411900a0ee29ffc6930e454f661b58525020a05c2755c3971d554efe2bd86a0a76b1ec40b8513d80a644f29d2c7b30fce0a62169c1250a860b4ca678186a69f0ee49a7829aa74316c4350538ba71634241878d48a7170c141848d14a70b4db414e53518d26165a09dc52706e604ec40b5349846608bc9a0c04b29111a060108013017519f60258049056515ae340856b0cf94586878905901be458292dd0db2682453a018c03124b54cf6348892ca42f1c2487951dd802e003405e51658046005405c4eb98a920e7c0c3469d87021a742968742813b0e7caca403180620e8c04e838104d63ae28a6cf4f008a0aca113c40b044d45269a88a3ea22b391c3998e3ea18f0fe42264eef871a0ee26cbc5b50b620ae24f3c0c92869027692d809d04d600c204ed0c71dde0a1c04e832902b2366c6ce8d970dfe1c2437989e720a2412ca7f9052a18f0c94777503d8b1a1614371503793d21d6c5364fc9a55648b410590da84bb533c16741b784c206dc12e4f5781aa54ea7a7c2b31a02070a777ceef24b515161cc85450d661d2274fc27b0d2a1a1c74f4f1f8e5e504278ec9eb00f6) (q (ReplayFast.packedGroup 6 0xf2428187290e56144407f849323aa12ac40687c9280e5adca0c85e1095e3f2c37082bf03a218b43148df9169e37eab5cc72d0e5617a417286dead6f1cb439586dd0dbe12bc17294191e795ace37e85eeaa9b38fc3268e2690cb013c43255479f0207d471f46eb8de21bac7e74a4d83da3d220d4c1a90c9e29342fd85b51a9652d628885030946142c1f986ab09923d44b598f68a05f12346f64a4d835217ec32785b50a0614440d58d4b09463d448178a4d0c92018a526c72f0e5a142c394872b0bb61b7c36e85972a8e19241738a4d1fb540be30785110a0616d46a584a30c9e1cbc396850b0e521cac0d5902f0bb61b7c36e85972a8e0b9c7b48a4d891a29345298707296940be0d485110a0616d46a584a303563f9424685f30e5e1cb42cb86ff14993a4628885030946142c1f984c91fb63e64b5980629a971cb4394945b0fe21a7a0d4c1a91d22193c32480831a96177c2ed85f11ec255347b6902f2d7e3da26a5c5b50df21cbc3968347069e1ca439581ab0b2e17f46a58a131432539c19483c50eb6275a748c6430c9e3d926a5c5b50e5e0d6439683470356165c32480150466070a0d4ce910b6a1cbc3968347069e0d540228443012601bc0ef81a90c9e176c2f882ff02b20f147948f6d1a963d32b59c48d0dde12cc6f64e918c9e389a37cc40b0df23a4489a96b8a05f1d1c394872b0dd61ccc2f88e0c9d231be40228e911c2644f481796b31f5540be37c8e91227a0114709840f2d663e52748c6f908163a4489a96cc9d231be4748902f1f5656763278f54a05f40bc37c80711e6e07acace4e9188323a42acec6f90816140c28896b32d6e4b3c9f3959c9d2340bc0368e910c9e191c75184611f953a46817806d2da23d742ec8f6508c23a42b68d02f003a1cbc39681ab2d4a165c2da840f1f2940be205902ead9b5b3420f840f1f495b367c784151f211be620586f9244a5b32b65d6c91eb91be637c96c92d963e5420591348df35b2c20581ed226a4e5479846ed8dd21be43768f712d7e3e7ab67c64d1ea15b36b65840b226a38bab65c4252d92109c71d840b24495b260d585b52a1120c623785eb00fe20c2b63c0332809597e397872d07a2597a802c72d0e564012b62c41123a95afe39687292d7d5b0e3818f9ead833ecc3768fb4ad7f0aa4ae955098e5e1cb41e89508ad7b012c10f9432ad771cbc28a835b0a16140c7d18f8f07a25032062c0530189554e0f58f40805b00b42cd95529a970b1c394872b0dea352c6ba875b1aed5ae6b5c8e2f08363e3ab5cc40f084e38cab5bc4191ee95ad638586f11f115ace20c84251f1d5ac60a68ef0ad5f3dd40358f2cad573ce40358fa4ad4b1cbc39681ab079e17042cb569b8b46167624683d88abb17242e58f3688ef167c2ce8f9e83c316942ae847680cb191c32180bf21c65a9405f806483bf01c481740658c8e11e47f6925f21be1064323847924be437c321863f21ca166cb5590cd2d36423c03296af0bca172438485ef109e501c1fb9481095e43ac0f0887905e618e40ef86e0ad5f1724b5756abad56497c86f85cb0e1217bc42794070f42053485956afa1661c24b56d46d0f415aae92f841921bd5a9605f86430c8e5a9487181ed21995aa600683eaad4f16f4b3e56a5817e190c3238479272a5a92b4dc2592d355a9687181f303ea436c85f90df1c3644d42e490e90bfe4372b51c327274d1ae625985d30d715a863889438ad3f0a9c354423b87220d8413983b904762002138c549073a4d1c31687c304e1536e1c0852b29b54dde2d69376a6830aa49a0435386a60d3417a569d858a264a261c4c3296d3f367e689e8ad37066406c5699843e2d32a0cc5d728315a5e2e78770ad2b4ab424692a2ad27066460e56918f623c2ab47c33f06821f3443a82f4ad1b078c81d568ba08a103c823568981fe12a2b43c54b29755a162948ae309454dde9bb83e0ad0701c40ee568190ea1b34a3f511d86ee4472b3fc37b0e794f4e2e693d2acfb14a499d567b865624b2b3ccf0b2926061ab3bc27b06360872b3ac3b10e9d59ce2ee840088d30344234567186d605c2a34c1db03b215eca34566f837e0704006857b081148ce18e9232976709b45d94623870a188a79fc3971e7d498628f9260a85b0d5c046860f068a08ca120c3950481297e1b48a5e87330e64a1651d98dde4762b36cb9909aa2e5a65ac399196959ae1c9838f071a330ab34c2b5108e0acab33c36f02e521be09f886eaaef0cfc17c4dbfa90655dc2274a07940e36fc26a8db8940f136c2708dee8fe71fcc50684d5140d29ae2f386e6948b0ca453547f389b61384522427d835a1fca087c10f04f949e682481e524f1599629d853d0a6e30d2b31c5bd07e12b1e5638a9484f3031c13c41bb846206ec2fe5661802e003405c565f8bd6165ab2eccf309aa33eab2dcf19099159660f981e525310816102860cacaf4154208905688274b5c20992e29d373a6c1f544078af6101ab2ac349067e0ad2b29c01f002202f2441c37d045e220c11956518a621d0ab27cfdd054a3d7471394b183da3ca233ec0bb037252c433e564d8a422a2ab25c521109559261b28172ac8f16ec312427d890a09f2b22c13f1e49590e89a83e9268a16f415c5641a09207a493c563f8b6216d415a563d8b660fbab1dc51f0a3a364ab1cc5210a3a2e5a74dc0531d35) (ReplayFast.packedGroup 6 0x1cbc39681ab1f7a1c2c2cb85db0bbe3f0cb5588611cd63ddc68ec21f1eb121862d287a1101a501ca40470b82ba00b47de870b1f7e180441e85a50b6a1be400a947504122184759894b9cd620be41787a090c300b432b870b82ba00b43228f5882bb1be4397872d035634740ae85b504a317642cb87290e5636da0aecd1d04a21c2c0ae82211cde116c727814b1cba3ca4025802d07e607b44308e268e17094468e802d07e61cbc395865b1bde1c2c22d8db92d7a39640f6894b1c2136e674681ed03d638540ac8e948e1739bc025821f2866116c75142519a3a20f401686f90e5e1cac22d8db90cb637bc3858fc71d463cf42d287a104a201ac40694070c761784a408fd28deb1ba437586f52d7e3df2385c72b0e5e34746f7883d08b61be492e8ded101a4de4a0388510e1537be12785e50c751c2e37486f90e5a1cac3859419095e37bca5c96b49bdf1c2c0f686e9107a167c2e4802d07e61be4b5f8def12965acc7234def8dfa3ab26dcc83d0df208846dc8f5d1bdb17242cf936a9b7308842dd8d1d1b721c2c6f681ed1eb91c2e3748f3d0dfa1c2c7a496bf1e5937b67ae8f291c4e07ac37e8f4d27ce3da26dcc72d0e521cac2d08a3d0eae28da68ec4591a3a3f5c1108f649b6f280c51e8a370bf61d5c5184d1d88b200b441e86f90b4a34747218033281220349bc940710a236dc7b285b500661be47598e7301ca07862af81e09b6f390c1f9872b1f9611242e481f503da354c6d895551f0a3d1437486ad2d723f8a68ec60f08b2145428585030a2236dc68e845b1d4d347668e8fca9b6f1cbc1ac872d068e06ac2da948508b63aa46a5823304d23d6c2f98ee49a9701b402294270322507a68ec5ed005a0fcc4a5483d805a3e4441e8f951a3a3e6431e8d4a9a3b00b47c88d1d1a9711647cd4d1d8c1e20f47ca85b50e5e0d643968347035617642cb80150386421c41e8f950b6a3acc7a84a4d83da3cc2110c72f0e5216ec110862492970114430c06d12a120f60168f9108b2116c7cd8e9902963cc40f581ed1ee20564717481f9fb6057473b47f1822602fa3e4c5fb08891e8601c94088acf3b440ae8e52835317ec7a540db82ae3b5a016c1a90df21cb439480db005a3e5471d805f0ace1e842df945b0fe23b34353848f0552056c3bc8f7d1fa607a478c8f3c8f4306a40168f9501b60fcc22586f90a061ca428884a31f9e12346dc8f5d0c9a1ccc7e34567835200b47ca83f301b6112c37c85030e521444374816309463f3ca878707091a1bbc68e8f7d1fa60a9c3e48ecc805b036c1f9872d0a161cac288802d0dd21c0c37b81631c8e3f940f688671e91058e2df8d4a805b172406d86f9005a38bc0f68f311ea2191c3268f9b1f323904427940727721e847d18f191dd500b60b185c903520fcc06d844b0e5a1ca42b3802d103716fca2d86b985521fc4353402d8352036c1f9844b0b92058c2b3859f0df200b42dd864d10ca1ae47238e190e3f03348ea46b98bfe3da2016c5110a06128c0d480db07e6112c37c802d1ed21ae47b0402d8b92036c0168fdb0bfe38fa016c5110a06128c0d480db07e6112c016871f149a391a38fc6f90d731ca42d4c48d0e6636e2016c5110a06128c0d483f308961be43948647005a391c24691151b7100b637c85a91fc239044289379005a118473b8e1f1d5916a62e485fe8acf38ac2b385ff1f0d159e37c945b0fe2252c75f41638b9206a41f980db08961be40fa81eb0e1e38bc711816328b61fc44a58e1882c738bc18083f30896140c28884a31c8e1234a308db71c3a3c6438f40db83521be402281630b7e516c6a593e703861ba42b380db0b3e16a475f81eb1d6e3aec3268a09043e3b447698e531c8200e499240db8df206a40b1945b0b7e352c9f385670b921ba47b896b703d63cc47a88a091f36390442794070f4211847758e99049a036a2d4c6f90352058ca2d85bf1a96159c2e486e90b3e21822b3c6e91f2a3b34247814d1de212d4a30856726e511de259936f1fa9058e0d486f90a06144425184771f2a3f3c0b196b11efa1c1c2d484b526e6054c7664163891a16a41f986f90a161ca428881571d9a058c4099383275605442658ef1096a492c40c86751bdd11de37c85c908ee1ae47cf881b0f423bec0a886b90df2172423b8f9f10361e8477d8f8703d61c3c7a48f691e3219345048fdb1cfe3f8240dc6f91036207c9bc885502c63b5c0ab8f8703d61c3c7a48f690c9a28247ed8e411fc11ae623b85c90df21c0cb5686b90e0611dc41e814d1a6f3b7c0f58ee6907b172437c883d02a2055c4308eb0907b054477546b98e0611dc2e485110a06128c0d486f91dc634dc3d0881d107a37b424684911f463b0c32f86b9057e0b247ce8f710af621926f6c4b50a160fcc28884c90e3237b269bc50b07e6144428184a308ee3b8c264870303523a440a88eff09661c643948e031bda19e424684911a6e0a9c7614e9188ee3b8c0d4871f1d2252d47b64e9183521c7c28583f30a2213243818503094619345048e911cfe3f8c7cd84b3205d39fe23b80450df20d1c1aa8e4108c2180442887cb1cfe052415b81bf0412185a73fc34f06aa0be473f824d1df93b8e2e486f90bd23c64a3687a11dc6282411b8ef708c239faa36c7030b921be4a3656b7ad9e3e62718ce31017d1f267ca85a92d723cf403585d7034a)))) (q (q (ReplayFast.packedGroup 6 0x21442f7870301b615aa0abc6f907b2123476b8157109d13b6153860f07a2022423786f90e5e1cb40d58e3b1c8638bc2f185970b7e391c38184ed1aa621449bc969a89db38ec2e58e2300fe222c32d42a781121be430082a71c7638bc2cd85c51c4e13b4708925d101a20449bc885910a218546a9845d1c2a16a4711824d2b1116a671783c7034a07ac3b88e2b0ce2206c72344ed9c5e1be475985bf0c22391a153c2a70b36180437c84ed0b7e1ae47cf96c31c8221443e585a88d731be427685bf054e171435c88511aa605642b546b98df20224308859b008a0d543e59379270e49743ff82091cee3b5c0df81571c61184638f969a89db0a9c02280890c4e183c23781c3261a01140e182090b3600b437c81ab09da5aec37685ff9c82214c9c344ed808a070c104850b07a206ac281872f0a2a0d6ca0685c50b36022437c938710b61f2c9db885124ba354c37b8e7a854f011430086f91f2a16947ae82a703863acc104882f1cdd0a9e2df8fcf1f2a057628187290a22128c24687331ba50226016815d054e022427686111f5513b6b648e330886190c3858fb081130a9c0ae802d011213b47d545c78b8617642ed85df1f623ed479b86010cbe06943b844ed805a5672255cf750bbe07a479b4089854e5b247ca80891efa07a479e96c90356597c2df8fcf00fe17ac7be86f91c2e123438388132756443c276408982ba0224b6482a709563f2c3008f950b4a206c7e78e17102221642d4c7330c2912ae15396c902ba191c7ae42a782ba0a9c2558f9b0c8e3d42255c2a702ba16a42f6802d0b8e12ac3828fb0895712ac72186472ae5171e2e384ab1c86191c71345c7903602242cd802d0df238cc7d986b926f2214438185ef0b8e157443c8fb48b5317b40ae8089005a1be404185ff0dd6206c2d447058c8e3d522d4cfb30a061ca4288844b094616a2375c02d0ff517fe153815d0dd6206c3828fe10fe23d142e585fe8fe351fc1728fe30b8e17fa382c64710791bae153815d0dd6191c0fa8f848dd7020c354c5ed2ae515ae381870f1f0d0a9e0ae85ed0fe21bacab9815d0dd60a9c3f885c5011215ac35493790e0a07d4427cf711f0e1ffca2d8ebe8e0b057404482a70dd617143f8856b0d524de40fa8e171ee11aa62e2859b0df206ac42885ef03da07d4796965f0b7e1c0c7c3456b8112166c37c8e2b0ad6214438785ee8ad738bc044859b0c1e1be49bc94210f42384410f8eb30d5216fc1438e470e1e123488a856a8dd70a9c3f885c50112166c37c86eb10a24de4427881b0e0a21fc7178e470f42475470888611c3121fe40d93790112166c37c81ed1e623d243d091d51cb23adc430c21f2d3d206e39687291035213e713883d8e0a52c2375c0890b361be42f786e92d7e1bac37e8e471fca07b4b5c8f488dd71ba4b5f85ed0dd50a9e3f885c50112166c01686f91f1e3d5471987fb054e4de442881ed0bde3cdc37496b92d7e5b02153c6f90f42399c10f93410d523ecc15391d51d8d1fee0fa8f748fe302242cd802d0df212ac7c78f550fe23dd43878e4110a24de4a1087a10ffe399c763821f28b61aa47d98287091a21fa3f8c089005a1be49f386b91f661c7e9bc870310a23902385c0450c4e1be41ac850b069e077c3ee80931e6e3a74132806f047a2b040c780c917ad1c1628585112b011ae60168f8f0df24f9c7d991d502ae3b1a044c02d01123ebc3268f5481135b240448fc70c9a3d72308c4ab1c7502261e8872f0e5a06ac04485e30b2e16ec3238f60811318443268f991fae171432684ab1c7e00cc37c872f0e5a06acaa381ed1e8217aca3f925501120afc1728ef51fb6018c25b91d88c2306ac308965f0b763d82308cf2903da5534255c439244905760ae88611f7905760ae8f91005a3e94b648fb90b3e1be430786111f821c0c2558fbf1c8221449bc87a1261a39aa255c02d1f4a5b247dc86b909563de235cc02d1f4a5b247dc86111f821c0c7c8859f0df21ae479c947f0ad20afc1728eed1f86197c2e385ef109e51649fb46b9805a3e943088fc11f221ae4b648fb903da055c71b46b9ad923ee42e587030b3e1be438f8ec88c2300b47d296c91f721cb439481ab0b7e516cb2f86b91e7207ac7bc415d805a3e94b648fb9068e0d540d584931f7a05747e085bf28b6386ca50965f229a3ce40f68e36895707d40f58f591c6e282479c44938e5e1ca4b23415d8e6619bc7c885030e521444251848d1ba500b6016883d02ba1c2c7dc859f1b723f04430894b092639ac35484ab054e3b24b62937910a2172437c96b28957012c0e186a9068e0d543f88d00892700b441e815d0e163ee46dc8fc110c2252c7de859f0b920f2437c872f0e561e849bc88510926525c1538f7903d61c1479c8f591c8237bc7df44938b3e1e849bc8851276e3f0428187290a223b24255849318fe286c6e986110ff619c42f7494b841220f4016815d0e163ee42cf86f91f7a34747df8601129600b4385930d1a3b05740168ded1a3a39aa6f6c15d005a1c2c7dc872f06b20d1c39580ab046637bc79c81ed03d638dc0ac8f789b73167c37c872f0e5616fc7ac82211d663ef473587a1102221646f68209270e3efc6f78f3903da07ac6dc4ded8b7e070c70d80451ef207d471b4db99c6e4f9c7bc470b82ba00b4385886184423d62385c5b502ba20f401683f30df2) (q (ReplayFast.packedGroup 6 0x3ef42cd85fe81b70224037802d2d4a44f40ae8f7905523f0438186ef01b5057637d870f01b73f0c2ed8fb880df00b489a802d01b601bc89e82a9087a0872037c02d02ba10c4037835b054e00b489e80db28b65a9437c926f050e12240fa81eb1c3238cc71184770bd2392a0aec16301b600b489e86f90e521cac967869702b901be1ad82a7005a44f406d82a900a61be4285834f0a060d54288843f1dca077c9128093259e21b403794bb05ea34dc0c78dbd1aae04945fb435b82c600b489e86f90a061ca4395851106b610fc967886d02b90d6e153802d227a036c15496a50b8206ac1ad84ab2d92597c2768e3a895738cc2558faa86b70a9c016913d01b60aa4a2d96a50e5a0d1c394835506b64b3ca1e843d0a2a4f3479e451583d238ea1adc2a7005a44f406d945b2d4a0a1c37c84890d2e0d6c21e8ecd1c7611dc7e985e909db07a479e435b82c61be4394872b02b90a9e016913d01b60aa4b5286f906b638ac1538f7d2d92176c2ef843d09563e24b5792cf09121de21adc02d227a036c15496a50b86014c37c843f244a024c9678f7500de1224a308ee6854f00b489e80db055217040d58e2b06b63dd4b2f82a686b7036c016913d055238ac37c805f06b63e243bc83d9891249ba1adc0db005a44f415496a50bd20a9e0f68f2c82c7058c016421d8e1a1c247be416388f244d20aecdc11b921d646e340db805a17042818511054e00b4937802d227a0d1c1aa821c811300b40b1808902ba036c1ad913500ae10d47d784591fad0d6e2f6846f0cb1036e06d816302ba00b4b5285e507b2015c1ad43d99e8207ac7c040db87b2022401685c10a0614449f380da892710d4a0543d9a4de00b21adcf4d03d63ca2153c865094e49ba0b1c089005a058c220815d1f8e015c7ae4163a26a00b2044c15702c6022415396cb1ea90a9e35481638112057401685c10356015c7d78f812d92597caa98fc68113057401696a50112015c71f81571f02551c0f48fc70bbe3d020abc02d02ae49ba044c46f0e5e00b41e7872d0b820224a0a96a50bbe1962044c02d2d4a02247ae85d908b23d92044c5ed005a022489e415d82ba00b4b52913502c61104b6485d91c661164721416388de00b430796a502c61784328425189961b820b1c02d08de49bc0ab913d0a16140c41b856502c65ad437a8fd282c7377c2398b1082bb183c237802d2d4a44f42e08b4d079e1cbc28a835b0a16140c39581ab0106057489a969904da17cc937844d02ae597ca06883702c603945888b1504431d7c57a41639cde39640f58e6082bb11bc01696a502ba5b242f1865482bb00b4b5282a70bb23d9422c8f5482af00b42e080530a061444acf40db90ca129a044c35906b60d3cb279572805b00b40ab96c901b6020c418808882af036c01696c902ae52c47ae415782ba00b4b6480db02ae3cf40b181e91efa206c7e787290e662c4a0b1c02d2d92036c04480e301ca3a8cb5e8e6e82af036c526815d01b607b40fa8f2d1036055a0aec0db010600b4b64808908de113c01696c901b605741108fc703da4e547a0415d805a5b2406d81ab1eba3d840f685bb2cbe3ca2016c02d02c605747d74163805a3e3c0b18fab0b3e022423780db010611241e386f90e5e1ca439596c71b5e27f4406937903ea07b44288f551eea3cdc40d8def1f663ec430085c5169e39020b1c0db005a3e3c01986f9035616d41ec8faf0b4a5024408885902c608249c382511f61058e0168f8f07b23ebc06d80330df21694a04880d0b6a0f1c397872d03565254a3a80150b2e177c2e38f371f6607a41548f7481b7022401686f906b20d1c0d580db0b6a5b24719948502c60f6411982511f62352c24942518e5e1cb412843d9805a5b242da86f90e5e1cb4394872b035618f47d88db70b2e176c2f995631f69058e06d802d2d9238cca4282091f1e16d437c82211d663ebc73385a50f42204442c93870c8a3ec206dc08908de00b406d8e331f5601141ec8e6712a200b40b18faf00e23cdc2ae84ec87b30f64022808908de087c8ee895089db02240168f8f0df249749bc81eb10a23dd46a9881b0dfa3eca249c45d1d390f660448163054f11bc32d4163805a05761108f5481b7057415380db1c7e088471340db82c6124c7b0816307b2124c7eb859f00e6222c06d8f4089270f44397872d035616ec11085970bc63d921ecc3d10e5e1cb40d58f991f3616ec2f1859682c7058c7cc82211ea1058e2e280890df2167c0b185ef10a24de492e87ff07b2207ca2d856687b31be42e2859f02c617bc42893790b39058e1e8872d03561ba40b187030dee3f6c7f284930bce5362153c15d1f8e08847ae415d87a21be4397872d03560a9c276815d1f2a3f2c2f185970b7e3f3cb4d8813270605340a981591de23b347be8295103105760ae8f9b07b23cc40ac81eb1ee10f665048f5082bb01cc1a7850306aa14440d5815d0bd651fcb2f85bf094615ac4458fe1091a1c0c9c68dd107b255b22b5c1ab02ba597c2df8f6903560574b2f85bf0a22140c2518073091a06acb2f85bf28fe17ac9c683d90e063c5c6e843d98a1614442b4957e82bb05747a2815903d63e120aec59b07a21cbc39681ab0bc6165c2df80db02af05747a440db8b9607ac0d5872d0e5e0f442f185970b7e022437c80db280a4de4428947a81b71be401e815726f2) (ReplayFast.packedGroup 6 0x25820d4c19f035228ac06d8a310eba28f23bcc15d146d171e1ac85c68deb1bd445180c912191bd606880cb11350f3e93c800683bb07743d042a5a4e6079c95441dd854a245446e80db0ec2077447642a58ef223cc13586f51176245446e8581002a008c394819b06f602ec9d382a506560c943ae81c7079e001a152c26b0746160400a837703f64e9c11682a5038922ee48a88dd0eba22ec0d48a30917722ec23a8a02922b036c51e483d86ea20f246ec0db11ba2774483c761147923ce06d858f0b1218ea476c8ed13f61d744f848ed8ec21da453c48dd81b6163c2c4863b0ef218fca82852d06f659fc9d3832b064a581a3bcca3701b61de2463c32b274d21460da90be8ff7284c3ac8a188fe71fcc3ae876315011fce53c875914e91f26a2687508df30324b2545c7805a08ba28ac37b078913de3c281888853099c2e3441d86ea2372103c2072bf10a3e20e905e83030c8c27b40db81b614540c086f90a720a3c463892908e603241c88157141a0bb421446f98a2a036c1db8557003a008c4ab80d703223d0c21486b885db020c492428f81b614540c083b70aae0684176815d0df20a3c26a8a528df310a43f945158a2a1be4a6f8621070e14c400a8023017a05f408987fa8df31be406d471f8762214230ac385114e1884af196068a2b036c1db855703424c9c4768139026e58321e8c3b304c50f3e4d681b512c10c663dd8eaa83bb0f441e781570f92275a06dc5150b12160400e8015004622ec47980d513ba036c30a891d03ba24340659155227e072c48a8319038a44b425081e70126110c8ab461584da09ac483890d0196592c38f40db8a72008c00e80d50b12160400a80db04da09ac0e181dd04d609b4064893f01da24943cb839b0f62250ca958614927f020c49f91450786193c365493f83ca07b4003864f226d036e00e802301aa032400e80db123b0e9c31c86b710a2097c04288e3868604d206dc5890b020f4400e83cf03ba247409a832b02b20c7c47180db097124762c4801d03ba160400a8377077e070c896914f03c644fa479c19713b923b600e80230aaa0ecc4ab958e91c70e9c9f7874f0aa2583246ec3270789145623988ba86330c6428a48d98a4223ca465c39b2bad23063dd8278916b1d7446c48af805a512a176c11505d9229e1c286210e791e461c2879090ff0e3c1dc47fb95d2581c08a87fa851f00540118531070e537c31080bd051d10a62fd9482882710a4209905a90db200c51f486583f221860688fd090b714b4429c6212a09214631c8260909f188473143d5874e098a176c3cf07aa0bb2425c38702f920f618c942889ef09ec1d684f68853595c20e842925a520de13983070d625792418c361105f0c3c78d481f8d4a2ba240dc5532c391fee1e783d50a5a1292382c5fb0cb50576382815d13b91fc60ac892c82bb05743d0c6711455058e32380c082bb065c3bc815d02c60cac3d081811136231c2fd87210d561b1c16988ae8f43065c3bc816302ba0a1c398858107a200742c983cf07aa008c3f885fb2cf6112c35380d502a61e8425280cb09fa546448647f18046065c00e80d50ef203243d0c3a70b020574143816306561cc42c483d1003a164c1e783d50bf659ec22584450e421a9c0a986c7094a102427e93990c8e53823bcc7591479058e0cd867102ae283c28f832b07a2007401188ed0eb228640c08a0d0a6e058c1bb894d032e22d406a9165123a0324a9580b1212a1ebc25a87bb0309058e0cb8135274e2474136897701a222d43b8894c82bb1c14338815702ba283c4eb89970a3e0cac1ba816311da1d6450c81352d4609b44bb88b5129a032c3b8c4731095058e0ab870502ba066c4eb415d8e0a2774338815d0eb20f3c1e885fb088a11bc2258083065659ec0b187208e3f066c46e46158336238a0b1c19702c6229c46c8697030223020b1c99d02c60dd4b5186970e3e24fc4c886152bf51c7e0b181810d8e288426a8929138a25fc06594348e171a5c75247058ce21d9c51541638a6a14ec29e853702c51bf61d692328df31da43b38a748ce319c40cf89dc8ce31ae433885fb14621ae423c86f90d521d9451b46f98d7219c42fd8a3d0ebe28c237ac01d002a2c12376c26726e919c633886b88dd7152c26446b982ae280a354c52b27d919c61e883cf08f2111230ac93f018e2642308c54b099517fe96192310416437a2e3c3a3281d170e9608425256116a629584ab8a9615920abc1570816007400a809282af12ac213841b079e0f442ce81570c9e4ac22cec41b085e109c97b456b8aa21462255c3d1079e055c255864f2d1512ae1e883cf0956159e207841920c11576388874e8a2b0dd409a44ed807e4dda0c0c551030112ae82e8431884a41b20abc15707a20f3c218447788523d9a218c3d920ba105482f43d9883e103c8354157884e055a1adc31b2c890aa61349478854f0dd4b51421d819202720c0c3d107aa396a0b1c3d107aa24a472d893e82bb232c01889a882af0f441e7842d08364bd2066d25d0842033206dc1810bf9022625294cb094d01be295951680af179c420402d805a0f64037808902ae3de401696a50df2015c7dc96c90bb6177c06d405780de02240ab8f79005a5a9437c80571f7e178c2f285e101b73e94b558fd51f85015e044806f1eb2022403780db005a2d3410486f900ae))) (q (ReplayFast.packedGroup 6 0x4c0d58021034e39244b1895b045202e444e8e4f0e661d647198e4b12ce190c2ae4e4986f2004c0108e490172393a724c1ad0356082c7244e4f835a06ac8668fed03ca42fa71fc1af036238bc1ae499f933e29c44d78677149d267e71f899f0ce626aa725d23b24fe07948284e49a04a48b4723c1e92435390e916904303ca49ca71fc6750cf22922718c08d1c624d72148c1ad0356001c86a90f121720a448544e31ac6238c271dc1ad03563f7271bd0bf219a078c86d4e33835a06ac1e780e5208640940f190349c6306b40d5923724fa0efc0f192aa85230a44b4e4e2f8026006c01081651c5702e401b4e2394ca269c33a8a669c3f0e941bd935c9c3b0fb425240dd86ee004c0d781ab004209b406e423b8a9614a423f933b0e2613320d3c19f1332069c11d89f311a2066449a8391106108ee11d89d8905f1accaf2423b8e4a2664417819d0332225c44c875b11aa15344a595191156227c139830304764db40908125117a34dc4614e1b833a23fa417ce1b072220ba70dc199123d20be4cc836d105d145611e85149c331d6c46a4e1187220e4c49d40d7803600844ab80d69b7b09cc9b64db78a5215920d3c19d034d277e23c8564834f066448f88b70332069c4158391299a26f451f894e937b0e449a1482b833e276204dc09b1055069e4cc81a7033e0c3c48b41a7933236f40cf81a71296098c4de89df06060e446db49bd8d52252c0cf83010f7a1ec44de8defa9ee1924a7f41a79b7a2664a6681a69bdb39441488e54834f37b40cf81ad035e37bc7088549073e38644748949136e0dac05881a70f5e1eec4448eb9013a257416480c32ab625c270cce1106c20c0c4a388e70162069c70ac7af0f7608720d3c301002626f40b780ff034d38464fb830313a1380e182830f136d37be0098021017237b4180852b035a006c0d882f505ee05346f787110e76192432580d503ad37be1808d4a9bdb067c18788b09b7b0cfc268838b133223bc50e88b71b733be49ec49dfac6626da4dec9df0606239c9ec89bc93bf23a49ec89de9b6f3bcc4554d57827e4f3a6a9c68f2675069e29594f70d1e12a439184a7034e2b8a6a5c1ad03561b2a69bc5512b5d34763ac89a697ef06c40d589cb29e6264a427c269109d2d3e0b28729070e4d72582c90f018e25b2560c95f128a19d44b14a818a9a546253cc33f05e929d647d80b112bd294e52689f30ec627ba526c7670ed229c251ec6c30d7a1fcca7b4a378606579a518c61914624e6427e850926f60d0c3064a31867e0d2c9bd8a2b8a021832510c8cf0f451b5636a899094370c0cae64a19861e0ee2509c6390ea9283e2ee8404941b00c458343d98b3a0f64501c56720b927f60188b228177005c00680ba93f7049418386b1072e4cfa385c70b226a29120e9c27b03a527c613d831b056d14fe29f847107ea11aa4eed181096a46a24ebcef308e63cba0c1c121030527162d89380935b1b54367859693530364847420f841e1cda4cec53d04f1084e05882132a55265e07f9690932315443a641238a56152c2b294f70d1e59f4a5794bb00a2048a4c5c3810e7d25fe2a6852b0ea225349cc446988d24d1a4bbc5db0cd2165a4b5c2c9058a4a02163d1f7058e47924b0c091011e00a24a8c73f09fa14143a8935d0cfd005604f8049002925362f0937b0c0619f24a5c6c71481250e03c8402927f180c2f185969273500c24b86a69267039c9988172925317ec38c474f89a253dc1a0833f27c21d3c31a87f2923b1b1c9ea491586aa1ca41a3802d05661a9a486c54b0ae5049e37181270db903d60268f0f07e216f43a140a38c0a028c22a4015802a03d2483c0152c69240e00a8f2091fb00549c248f3802a4d42476c0152b81237600a8e9e91b300547c54255802a0952467c0151db919fe00a867e8b4300542d048bb802a536245ac0151c91228e00a8e8e8ff70054aa047f3802a54ca3d0c0152a611de600a941c8e8300549fa46f5802a1d0233ec01527d1165e00a859680530054014467187925a5a30ad3a90b0a11522c9d3af001a44ca2c7c5510d8a1d322c4c04707d50946285872b0a22401412845818e5a140c39485110d421a8c2de84a48963017c20d84b08a2b2aa40648bbc858700b47948f0703ca389a13ec5db0db908462bd86dc83bb05f425284a7009a532a0e1c35106860aca0d4c1b5042105760ae8d8b0ed2379a0aec75d0ec2361a06dc6612b4d00563388a2b01b619c45158907002a27720abc54d0e9903362cf80cc804f0eb49cc4023874e145200ed15d250208f49684015803a09b41bb8023004e066c31080150c2a0c9433e8156802b009c00e8621033609b41bb8581002a18bc0e2942a804f0074136819f14561fcc01381970656036c0ae87fb15021aac3ac898b04e224e20abd1390789009e00e83772b2207742c483a3279100760cf8a2b0336236400e819f1456009c46780db1169009e00e8197033606a40cf8a2b01b6009c47e875d1205009e06d893308de4f6c06d87a0803b1de41bd832b032e4e9c0ab8a030bf616242c785930b02558400e8027002a008c13e81c305861bd474042c38b12163c2c985812ac200740138015004609f40e186f522820a960f181f1228d08a616182a503c608a23fdc1571cfa1fea3f9c0db0fe5226e1d3874e8d73054426741a983521ae23d0c96b0eba) (q (ReplayFast.packedGroup 6 0xcfc2a681a70e5616442c585830026006c0d881ab00424e3422a88610652291415983f102a6111c3fe8a2290c3069c01285950356158c52294bc8efb117c5408025003615340cc83b7034e1cac2c88595035600849cc868108aa2914243877d0ac6191c922477d8b06004c00d802101a6069c2c585950362159428289032c6209bc32d85fb0126075c461877d11791ff650e877d89ae27fa2a0c62710c111f631d865088bf28e447786af0ffa1d6c0d581a7148a0c041b281ad0362296c53e8a4f0a820e4c292847d033224d43be889108be0cfc1be82f512c604840c387bd0f62549c468445f87261c9c0d3836502be06c40d582b301fe05c43d787bb11121fe40c4845f0e91224618489cc8ffb1abc47781a7065206c40d581991c221ff43ad8a611276150c44b88910242061cb3c87bd01fe1ec415988d506fa3a844b348978356069c19487fd0eb629840cc893b0a8638440d889d1024a1bc4b3c837d29ad22460d581a706521d6c0d681b11e4a50dc19f898d056603fc78587af0f763dcc46a47fd833238440d3836514b629f449a85410ffa04844488125139922460d58a45149e149419481ad03623c94a1b833f130e0acc07f81710f5e230446847fd9e2a061a3bec541035a06c40d586ab0d66273417d82f702420cfc0c382b30f7a03fc9da46f194fa27444b388d5071a452475046af8d5e29f43b28a768d5f1d7c3ad8a7086f3059c1bc455d87220e3448843bf8eb227ca1d2c767135d0e663b3876114f90de639583b326b90b0e5268a650eca299a15ac75f1429041e298884a806f00dc0838379067e06c40d58327056a0acc0a382c3035a0b1c388822886f30b0c083803707420e9c19f858b0b2a06c40d586df06f20c940a382b286f306b419282c786f20e6416391f087330b344b5927286f34abc4b591f68587041c01b83a1074e2744143833f05861ba41938bf7139a1d640cf89c685870b0c1d08595074e162c36f89d1035648f44e581ab0eae0de43788747139a2c8491a863d24710b0e1d089cb0b2a0e9c2c586df035a0b0c379928085870cfc0d881ab03ca078c1dd82b302a6410a083c0370742160c2ca81ab020e0e6439882c30d420e944a38993036a48ea1d2c03707460e9c1d289b30aba259a1d2c5830b2a0e6439882c30d4200dc1d383a10b161b7c08383a303560e944a0896d130a06d43579270874b160c2ca87310d4206b40e5927e85870e6401b83a7034e0b0c3be803707460e9c1d2855d13650e961cc81a7006e0e8c1d2877d034e0e641df8d1c8efb069c1cc803707420e9c4e88759138d0e963ac8980873300dc1d2839907462424482890f03f20da41d08911071609cc1d3893b0e4e22640cf819b1256236c0af87b72a550e6601b83a307420e9c1cc89b312ce27442aec98d077f06b40d581cb036a486a1ccc0370746006c01083a501a605841d0838b0ffa0e640cf819b0efa0de41df895d119a1d7446443bf84e61c9c3de95bd077d0e663fe80370746006c01083a501a60e84009819b01721df41cc894711561574473477d8026008405c8945114a23942aec0c729850e663938161006e0e2c13983990f7a2574468889d2b96157445e4399806e0e841c5877d2b7a572c1cc47fd806e0e8c0108013004a25044c3896d113e1ff4ae5819b12f6047c47080b90162041485147fd874626143ae819f13011df64e689631db226ba1bcc9cb0eba271a083c03707460e841d383a507161df4083896314fa26bc49a89cd130e07e4393836902c209cc3bb87bd12ba2342083c107006e0e8c1d083a707161c941bc81610ffa26cc4b389d1131a0db40fc82730eee1ef44ce88d48ffb1d640834379820e00dc1d383a50eb224ea083c77d06f2069c01b83a307420e9c1d2838b12b629b449589c71302269c53381f904e60db40b08727020e1ebc3fe819b11ed1ff675088c88efb19bc1bc8ae9006e572c1d183a1074e0e941c583991472266448f8a1d137625e42aec27302c20da439381f92b7a041c3de87af12ba4f6444b4399806e0e8c1d383a512ce2514482894112a6237c9ec87af0f76257444e43798cde00dc1d3837900de0e644b383bf92be1d744ad439986f200dc1d383a107460e941c58399135629dc49789cb130a1c9c0b082732b7a1ef44ae88cc873319bc03783a7067e0e6439f852d0eba26cc33b8a54873319bc4d386772a52291a1bcc037158258c41d283a707420e8c1c58379077e267c33785910b16160c2ca8907295e1df453e89af126a27344c38a5b06d205842a481f90c5a0e621bcc99f0a520de21dfc55d08f20de67118379077d15762ae877d9c6626622aeca7d14e226bc49a89cd130e1c9c1b481610a9209cc35781f90ffa22443be8748877f29f43ae8a7086f31d8c3ac8a768587259c3ac895a806f00dc1bc81ad02b20b0a1bcc037068e0f1201bc013035e006c0d88021006e0dec5a78e2b06b900de1bc81af003606c41df803686f315741bc8e3f12c63924718895e9c7f06b40d582289c631d8c0cf895a86f3157471f8e31035a06ac1bc82289c6719d4516437986f20dd4abc8e331c9317ec009801b012500de1ae81652af200da719c5830b2a06ac3508e330c1e06ac7e487330e0229c2719d0e9041648ea2aece311c7e0dd41df855d1c92160c2ca86a1035a06ac5608e4a8abb0efc1bc8375035a) (ReplayFast.packedGroup 6 0x87437841af817209ac2568021804202e206bc0b901ae00860d781ad0c720ec4132801b0042255c06a40d7817208d413589f307320f0415a40b9817208d413683710e56035c1d684870b221a0622f89d88b230b0c2aecf3b0341035e1b882350b221a0406b855d116e234206bc1ad03560ecc2aa80c101ae063c32295b7029e1b2a2aec5910aba1a0405c826d113a1d9c1b3892b1f9a3c6a44ec23514651a0611a83bf0b2302e413689d8890f05941c1935c86e302e4136823506e2234470c88b086e30ad41cc8371090e27cc4b88899034e06740cc88e9122e257419487bd132e2292243c75b0783067445e4371856a0efc4fb42b5873240da05cc5910b16160c0d6859506e209bc1e183bd078202e40b2819326ba55843408e8d1282078c74a40b98026008405c826f07820ef41e18371035a06c40d5889d26ba059c6d981531e9e121c15a489d84de004c01080b907860dc40d684871cb224d40f18e6091331abc4f7875713ed150629489de877f067422f4379833a23a21b8c23511a2227444f872506e20de445887670eca1d6c46488cd11aa284c4a58899115605840688f83268d0de644f889d03f208d446883bd07820efc46a88ef06f2143444c854127310efe3ac83be9427065422f48b78ece23221dfc19f119108d611a88b68587294c16189e887330e641df89f6942306b40d58e4293ff2d3402784a893a354ac64349cb8ec22cb24ddd47f2cb5180ea64950b0e9901c632c86030cb5011603880450b7e22ba4d9c2ef05d20d723b7c0f300c21dba140c2812a0d26be360828305f1269e2b2815526a92666296868f29ee187430c873f0e320d042f893930b2d264e2fb93fe931b09a49ad4987870e59424c2c5b10b5e1cea4c0c54d0a52277c2fe497b81e60b2409549798d2e24b43854977a8860c8c36386310c6a23cc38e474f947a1a3c3a7491186c2244246ec31d11b924561ca8f10903f11cc40f45678e5a245223bc41b0acd1086210847692db107cb4d4793805a1e4a4b5c02d28cd12ae29484aa92cf06c44bb49638646355a4afc52d1aa5256e1bb8fc492a70ec4509494f8a5252ba4a3c5b12d4123661a588d8848f16d412345c7868e171a4a2c43924bd25060168e86927700b47834935805a395a081c36f020524be39494c6923f1ca4b004277872a09da488c38d269d23761d488dc921f588c74d490986c25042483c301243905d61948174920b0c8cac948d986b2236247fc551135a1d4247dc2830cd922460d881ad112104c61408131286d23be0d781b10e560e9c1ae48e787620d7246fc3912b723aaa14ec30304e60a72427c385109d1a0606580c912110a46239945c846b0a441c281af0356188411a94df0d010a460098021017a0a42430c1550949207e065964a856b56c40d58e5f1c9a37b458242918e52207c14882b506f6237c1de935d0a0a5414326826b2b6239a215ac8e7103e0ad413788610342255c256c4ad13b1218640f8291035a06ac43048e7856a004c00d802500423a22430c10702aa1b2c425c64b29bd12b63b08a388523207c0a98107090e05640a984ad029a1ca4148837b077a54ec9ae4291835a004c0d881ab04de50dc41590cf2182079c879864f2312191414890ef08b243d2415ce03132a0c244c9481f903e054c0ac882b020e121a415c1ad035638da256c1b1035612b240fc81f0a62218240fc81f1096218240fc2b5103e05540a380370b0606b400981ab1c9e08a42438113022a0fc441589d9133221ae18795f4905700dc0d6895b1292254c4a28947061e138cb4a82c70e22257a40fc037056a06b40d8881f03420554435481f835a044c0aa8115028e0bec40f8e3b0e222ba240fc5830b2a207a15ac19d05691bc60cc8916856b20ac47081ad03620ad419f838111ce0c0437882f705ea23842c58595029a04fc36e854d27321aa432186471c751bc637889cb060626aa473c2b5299a0edc47088e704de2a0451c875f1459239e19f868111c2162c2c181ad0356066447b8f570bfa56c423c81d702b2239a15ad4cd0d022384295872926f623ec9ae82b5033223bc1d683a911fe1d7c51c48ffab6226144978a75018e423a477c8ef06020c2418a830f17ed23be34094cd056a239c0ac886191de218472748e7a99a1a0486d848790c223ba15ac19905690f66243949e856b14ac9bd864d0c9623841db94cd0e7e1a042c58583003616540d58021056a1a9425586a90aca239c283886101aa4e341ec8d4b013223fc4af81b5135523fe18a921687b3160c009815902aa113470e42b58a564dec326864b11c2162c009801b004a008441f963711fe05643548dbf27520f6415a8a1091ff06b40d881ab0566054c36548fb8a1a38bc326856491ef57fc11448e791d223ec3af88fe91cb18fc326825e91c3536c0d348df82ce1ca470f48db933a031c3c248c3a072079c83648c186463e8245ec45f14cd22960d881ab06fa0aca448c32305ed0e961d289a68ffb540c2b246f186220c2c4c9445f94661ff40d6845f034e0ca46ab81ab0b16006c0d8868111221bc436282630e420cfc2fd82b32752225e0a384ce8de323bc378875b14651bc64e883090de122460d681af036206ac1be82b3046a08b40a9864b0d95222611a864d04592186058894e88bf117c51987fd8eca28b23bed5b31d41117e22f877d069a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240426d84d5140a17ec48e89bf060621dc48088a12a5622fa4cbc9010ec228ec37a89010ece22841b28a5d0d5e273c1848979136209cc4cb86ab146e24dc4ab94251311265e48093270d6e24dc4c4855f119125e61948978932b2654131833f0c5a134450f499594ae29fc4c3d4f70026187430c897f8d921afc05c49778c0a4dea4bac273060e0b3a4b9c6311461125645083c7079a041424a446da73a11b20fec1ff03fa527a4b8c1251d564fac25d496187ca00a2498c5b70d49248e4988922929b297426e8a7292934d1c4b9493189c624c24a0c94114b2138c521494189ba1354525493f924e135449149358a5e4cea14fc2350d920a7a497d4df15d218640d3892b8c6a1b5248fca5d07aa27d2316c6c50aa218b453483c9079654642c793271312235431389370a720344236939d0311246e1e483cb0a72118a48bc53d28ae2672485c6350b1d23c61d9938891730f241e5853908c92286478890111720644490819b13b611cc45049018c5a28a247fc32b1cf923f63b3876114fd234e469875911ad0a6614c81b512d103d61c3853101ea041c02885ab07e216e44c348c9873622f2316c62d119123ce0cb893c91df152ca3248ed8d060ad2316c8b90c5a28040cc892108e22282474c401080615ec00683ec91c30fb44a748d1880252dc46848cd919a246a46fc5290aca141c34794f72d0a526425348a18722228246ec5e70579228606488a091ab0e3c1c8890a91a318d40ab48cf8afa1152203c3eb07d2003420348cd92ea22f606888a091630d341a28596905314ac2b2462d8c5a066449047f784f60c6c71e462d88f218b43fb88290d5222f2414c62d10521aa423788b1019222e2458c39111430f241e58547273e0622414ca3b0fef15241e483cb105211bc45c80c90fed20a62a4839f0e4e058445c88291de61ef4448819d0a4a23c2414c62d0a56287c0cf89db0ebe28bc34789a712591fde23288290f8a0272316ca35119206742a388b10e4a05841e683cb119a1fdc3de8a6f0c5a2a0445048cd8a4e23c2458ca350a8e067446483910eb61c940b083cd0796235c45889009193067c4ed48bd833e27e2458c52728ae3bca36cc6d9099d18b623c83cb02c222c42a383cd0e4a1fdc28d80d1079215942a693470f821e0c236862d147522c63de9346816702cc45887670ed21d8470648b1816622c46d0875d1b4922ee3b289fc916f00c457c48b580622c92458c7590ec6368a455cafb0ec62bf2452caf9164a228e3b28b22913f58646f0489d83f622661349348912f0e54a74489187960f343fb48418be6113a415d45f1a7237c433c8e068ff712dc25991fa8fe7283468f47ad840202a23d0c34926bd1d3e8fd84b323fd1d0632f86ef27ed004e00989988deb004c3a746f1802623fa357c01312ed005600980148d03004c510467f8026258233ec013127d199e00989ac8ccb004c4a64597802625fa02bc01300ad165600995088b23004c333458b802623f22c1c013123d12b600988f2890f004c47643a58026237212ac01304a90e6600988ce86f3004c4974371802619fa161c01311750ad600988b48547004c451423580261fea0d8c0130fe506b600987a08357004c42041a780261d020a8c0130de90376009867c8173004c2cb4029802600a201bc6650e7d00961a087390cd900860da8a5e802708d4009401b8c5a2192009c0130042037401b401382a202e400982b506e22762009c0b90026009400d858b004206b40d582290bf64ea4362889681730b0c529819d0171004e0a8858b00364e340128021035a06ac11481a70362004c1d282b5054617ec1cc8378874b17ec1b8837993aa0fd44f14013804206b40d582290b16160c009801b05860de42fe898108f20fc40a9952c8363009401081531421069e01081ad035648c493b81e3254905460aa8025804206b400d802503560e9424381a7056a0a8c0d8833f04c6051499384ad02a21c547ee44ad804206b40d582290e220ae4415922d0de246920d8c2a3004206c4415814f029a28420d8c1b103560ca415941a7890e069c1948487034e06c40d582b306fe1a02243c3a50042162c2c181ad03560b0c1bc814f0452121c2c88981133e1abc91d4487804206b40d582290b220ae21d2c3a5035606b401088f6874b00840d681ab074a462c8cc81e503c640340ac91a4874b00840d5848723ae0e94256923b0e2e1642256c0f30b16160c24886ff0b2a1c542564595835600840d6921b00ce478c91e85d50cbe1eb21d2c1ab004248b42ca870d057248ec14a83a4890f121c2ca86f183560ae435782970dfe0e961d281a71355165601081ad0b221c4417d82c7136e27341b88767138d16462c585830b2a1642357c021035a49fc0f192ac890f00842c58583035a16540d58159090e392c38b859185860de44c0869e890f162c2c1829709221bfc24384ad85860de44c08a48890f121c19483710749121e1948994874b0e944ca40dd8336037222fc54b27190a8e1d682a2878340c41e0929b03ca41fa1e0c1f303ce40fa1dfc3810d490e661848fcd0ece27321bcc8990d5e27ca1b8c8e1077d0a8e3638890835f0d8446f40d7836a0a8a05cc9d908be289a010c1af0042035c05c826b046a0ad43ad845f02da386a0d7c02101ae02e4134826b116225244fb81af13d20de475087af0f76) (ReplayFast.packedGroup 6 0x22fe1b58172915b1b1c6ed47c584aa17dc194931e8d8f1b1c0cf87c4912302eca0f47c58d8e1f1454088ad1b051fe618087228f8b1b1c6c188ad117e06644a58ce311720d9c6108d5d28364d1a363c6c7076e1f12363cb0d0d8e1f143fc8913186222440188d3507220d9c3b28dfd0c72510c77995b91ad5244e3fc87c50d8e255c44847f98ece360a363c7c50ff233dc1b38b0d006234d43638c31071e4d1c3dd880114311b1e3fc8b0d0f8a33dc36388918eb63802363c0311a6a0e3c1b38765264e37f435586c7019635ac1818f46901f0e3c44847f98ece1f1658687f91b0609ac3e280311a6a244c64a819b17563a8405887af0f6a1eec3cc89191bfa19d43ab813b1c02183c4ab86391862195c064880e92332c340cb8c310192027434c8e0092271f141bb88c71bfa065c31689128f8b2c3448c819b08e62c3448d87630f8a2eb464b89572c960324619491b961a065c3ac8699175e30d464c80b10192228248cc377118e065c31687c4922f099c1928ece92271d5c70049018396090c13b86270d56226a479c0c91721235e13c88d5a92654aa3fccd830ff2375c3b18dd88ff32c341958197033623546eb88d30ff2032423988db11422d7a46ac37704da04d46eb87591bb9234e64080b1173123361808720919303f401448c587260e4461a476f87324c9a14cc2990edd040614c81008d770a6435d4579853215e23bac2990ee91ad614c86b4917f1d946ec48bd88f24fb245cc391071e2f72456c75b1bb913ee1bb84fa8e6f148c33c873691434ccc40b47858f0a0272449c4450bce3c0a448c38d1975217613982d0824f39d4093482d903e325a3e2c7590f892096136841c8ff32cf45ee881f17911f163b18e048f7306d44884023874e214c13688a709fa008c3a893990bc20c7ca26476d84da56a234cc3a70c7209ac35b94432b521b0c1d8c3431f4d06de0fd83b10c7209a435b9367036e19a42f482c3131918b631c958d076209a49b38f530d6e1cac1bb924d22b115de0df94a113fd13ee136959088db0cac09a43cd8bce20b21e5c48301710f262a8833f068a4e64a9f86f0878f154423f852d0e521cec9bd8699067e0d14378953d27310cde38e87210cae1a0c2f881b085330f24480875d14760cdc1d38299079611b431886f085330a645178337079a0f1c1e583a70de211b648084dd14490f3648083c90eba28ea1e3c5850b1a0f1c19b81b1146254142968299145e24043ae84e314ad0f2e19b8299120215ec2be855f07921d743b183cb079a29fc4a68551032e546449b88c913110f361bd858a879724041e484e30eba157c19b82991282295c0cb85512a32248c464897c87930a6451743c78532240451a8763145d0cee29681a70e750cde14c890113b61da45174299866e0a6419d83c914fe1c9445089010a42057c1e683cb0656235c23689691d420f1c3d7446d91422404290815f079a0f2c0cb895b127a245c4c743c98676240419b829911420f341e587592a720f243de87b90656234ca958965032e256c49b899d13110f1e1e387f886770cdc19d87b914760f2645089010a42057c1e683cb0e4e14ec27d433b8532572c19d8a1e878f14f4479433b91424f6414c95cb123a23f44cd42998532276a19bc9010a720cec15f8299078e1f141e483370e4a0a6425783d5123e1bd445f89e087931ba414c874506760afc1e387c50e4a1db4449885d12020f242368919126e572c49f43c9914227941e48a5d0f7a572c41387b10c5911b648085771d5611b42af87c111921e0c9e9891a8f8b2284480852102be0f341e584fb0f8a20941ea826312320ec44a448259142057c480852107960f3427d87c507923aac49043c9924e3a5c46243c787a24c9c4ab82550d863abc2fb882d078e22840af89010a42224441280c10c4e157c48d43c7878e0f247c68fa90b823cd40f38f12905b4e349ef8079067911b64808537079a0f244b8433b8676118e19186c728860eb435b86350c6211b423180b88c5b290c9ec89a488db17dc3904463935e51acad3433b91420a6419d8725120214840af83c9079626e41ea89c30a6e2244412855f1172118c31380c1115a0324489433b92020cec4dc89cf07aa572c4e184d5137d0cee1e483cb0d8e355479d9443288a14d4313833b0ab61adc4c4934701a211b22adc6c71aaa141c24a9445288618d431881b12a2202e224ac2832ad10cee48c89372a0a1904ae7429992021d8414c8a3b071a0e3c1c8833b1226255c4b7433b9e761b1c35b88d4853324043b088a106ca1d9c290815f079a0f2c45e89950c5a233447e89b527b204142ad84e10f5e1ecc50b87f90fce20b42fd833b092a241433789d3114e0c0c14c48fd9ce22084348832903621b2438e48cd917a18b448087670ec2265445fc26307620f4436288a112021484413899b27b2157c27087b3119a20b42fd95c3092918b648087670c5a23f245ec9010ece265c45e8a5109aa297245ec99712021d844508521147622fc2af891d117a290c4ac93d9114e1ecc337882d092922f648084db09aa28144aa85fb0c42188c762825512fa22f449f48bf917e266c413c729104e20841c0869109fe13f430e861912a20dc41a4866d0e9a18d40d8491d9202247452189a109b60ca4348892d1409247648084d509c226945058329267922fe51288a106ca)) (q (ReplayFast.packedGroup 6 0x12342478153239528369818153092246e2505c0472cc528160038a0503e2078c94c4a05a5d6079c9434a01832e03da4ffc84909911bb613381fb06ee530437649fd829a464426746b987f21c8435c844a93f31964038863a93ef1c5432d49f597ca1d645f149f399be1d6466e49e1833603da4e7c2330b7608b2335c5110cd60d72054c029016a02a2455c51f19d1073e4bf95eb1e5503de2ab80f7039e562c91188ab0c42229ca7283c70cde273c4f08afb15122b8457b897515a527863b48b1915da2a3450d8ada915722ac3b48767165123ae56e8acd16362a9454788eb27b1073e07b81cf0c46229c34189e113df2bd440dc7611629073e589876715e903de07b881b13de229c0e7868b02ba22764b98667017218d44c8481b93de229c3108385113a03dc4f788a70f2214b49f184ff0c42537c1c2855702ba068499388f10cce16fca188079103527be07b89e589a227924f4c36d06d62e2a4f2cd870ec636224b4ccd10ec6333a268c7690ece379207bc55701ee53940d080f709a211cc4f2853b0f22140427e84ff0c5e14d4311862102725124aa184cb0d5625fc4b483f303fe18343138749111a1e0c23580cb198d279607b8623114e1a0c4f084d11b15278e065824281ef03dc268879d9b121d646c540f787a213442ab84730342242c2c7879d0c621b142a880b9090603dc4da479d84c61544a8c83d101b2249c36285f701ee1e7423d87190e4245dc2de815913ab10bc212905e89a3155c4ea94e50342275431188a70d0627843c884ff0cde18bc26894e50ec2550c6978ba11baa286c6b249e1921625cc05c49df861e27624eac9d513b71d9c3b08de893b30e444ec49d58ece27524d8c4ad136127562c7863104c60e2c36283d11216488c4ea8e71017217dc34a871893ab358c6138d2d13aa29ba4eccf15133927561b095b8924f03240658bd491071114023844c85531544a8c41b984d207ec1be82a9045e220c32980bb0372249a4e9c6590cae17c416149cf914e25cc49581ac939b179c2ed844c921f0fa42de890e939702ec11949c78cce26424e1c47f099201f4a3249b18d8a1c642fd89b0937f0e4c1c68c0492ef2d144ce8b6686f325dc1bc49b98aa235524dbcc0b17ce4f6459b49b188fe15443628d37136226424dac4cd1363132409e9192935b4b3c11849aba7522696b04815a8aa704e42a9944911ba132a353c6a70e3125f6a09897d1631268633184c8933f0f9c225499b860636f2473cd23172a04146dd4755889a111c2d983f08c131cac0fd88e6831b0e0c01480b5022205f207bc6c5042e17ec07b814f0e41043e89a85b30d9503de0c886c50aa21cac1c181651312133410a810f0906121405a817d022200a43bc80a9031a03643aa835d04b2258c07b40a78c12029a49ec93d185926660648be2932f265c68b8da10cf236424cbd4411a3219cc68949958c6218324c7c86f272a258a48ecb2b09c62c72087c3830226043c48e498989fe521a4becb290cf22b6a4b8c60d017124d6a9b82e1126925be54c8aa30eca2a92210ce13227a112a147d52508420a3c97a496b872625a61ce8cb488eb11d46d84965890613324acd13d2912128a4aad39525424d9a021c043020d19b6241866c926f04f449b491d82fa02d605a891c92a318844c6494d88aa16342c286de929307ec134822c92830c34168493f98261d64608493d8cf219cc5f74937826600a248fc91f16561d8c596491f8eb21d74594491b923630fc3b18c4092371d643ae8c3c909f213c3b389ca909f2bfc3ac8afc803f22b414e837b0c42229c48c801f131a4e9c9a0884e923309b4011c3a12bd9007e011891f115a0a74429852d118a246449b88ad1236008c462891f0dc20a74453826d0c420dec1929401078a0d2c11980bb2c5e076400f8145058e3572011c8ad00460a7249bcd5d1a4e37644ba8dcc923f22b4453829d04da18841bd862f2b520d2c9a4491b832e0a7248ccbad0eba2eba462c19b053922e635586b6905b0e6435b47f98c7e45522bcc3710c6a226a14ec7f9105a2c34456829d299a15e44698d83118a3774640836318422e642a48ef301921ef43dd84f70f62200423889a3077236a46e6875f06023764347892c905b2c34456829d299a15e446980bf15021fe447980d9211e1aa4a66852b00ca19343a9937a901f032427b42cf8622268c16787b10666561a3fcc199053915e60ce829c89a30e142684101820215e214ec29d1bad14d61c28621113a229a14ec29d0a6a068235ec6391462546427e86b70d861af448f81b12a2114d66c187610a6a255c6ee4535961a22e46c187610ed20a743fc85351bb91fe65d6882d19f114d658688ad053a360c3b487610a6a22e44698919104e156c12a891b101e17dc3fc964917311fe63d888030ff20ee245ccd830ec21da414e88ad11720682493c96b04bd248e31183709173229c29acddd264e030433086350c6202e43468dd8853b22b458694df0c3a18646c187690ec2248c14e8ddd0d6e0dc46ec429d88e623cc45c8dd918423774198823515d219bca6f86190c3a0dc42ad86350e9a14d40c484f70f7a02ac3f281071a4e357407f829c924722b403b8ddc9243138c645491f86e259d2146c7d506c20e3c0fc828d2b79247605b802892370d941b08b6c923314845cc462d92ae18b2489c5e90dcd) (q (ReplayFast.packedGroup 6 0x1d8c3ae8d0694a72e843ae8b9c94a332243ae8c84949f2e7c3b18b9c949b55446434a4b961625d45454a49956e1d8c55c4a4786e659e440b80ff01560adcacb8232948b2f3c3b18bcc948730043b18c02947b2d4c3b18b5094772df43b18b7e947335e43b18d76946b316c3b18c5c946731a43b18c66946335043b18d42945f2ee43b18bba943f2d0c5e7881f15490e761ce87271db11796b1695cb2c7110762f2946a864f0dec34888210c5e10741938349062d24762f986588ef3289c48e43e784da0f9a23ac475162902a63bc80a883bb143c0ee45798b0a15e24f4c36113d126fe1c889be92a30e144a845358c5e14d200fc07b003d12563608494938b1c444e249398b7a24e20eec50103b9084e1b782128b070e1c2c14a15871e0e445f04a0180f62ac24f0c973070221140d684ff0e7a18740d8866726b1273e1b38365173d26c63b0847316291bb6376858e922f11cc57a4845870206b439f46ed921618c44d8469b8a422d6a0e7c6cd039d1a566ca87591b25114e5c58763171110a63ae8cd2850b207c639426787021a6c39e42058ed2328a0e3c26f03ad03de73886950171013e22982048097071c027804b020d010e020804280f703dc1bb807b04ce065c48b819b00460e8c13381fb108a27ac00680bb0dd9020614289ea80f703dc0cb80d9139e10a40cd885b08fe09b404083770aae008c171891f11d615441d393ef026a18d41f3807b0cd6053ca5d89e10bf2034425c49e1a752187c23d80bb143e196a4e7c0f70852065c42d826d01020ddc1ea832b09f656a41a4817501b203a44e789e10eb22b3456e82c115dd27865678adf15e20b0618282c0939f24743ac8acd01a22a9248ecacf01a22a9a47dcaed0ec62bba475cacb0ec62b32214c081085223ac47d862f123a272e3ae8b1091f70204214891f01ee23ac1928197010223ec3ac8acd154a2c6c13886ab1cfa138458448fb81ee0ddc136802301d2065c06c842901022b3c5538af10396034489f48eb885203dc1bb826d004623ac42988a7126e53c447d83c5029e262249bc37704da56a447dc34b2b0923ae07b837704da008c0cb84290102066c47d875911d523ee56f88fb060a2bc247dcb2d15e22c7456f8dbd152110a607b826d0aa24fbc33586d90852229c2df85b111ed22460688aca885303dc1368377026a065c192819b0602488c1ea808111d61d8c58c8aed151a36f456d42e395461d8c55240e991823a4a056c0b502ee541a040c0f70102099c07480ad14022244154895b0746099c0fd837727e210a431b9255004651fc267825128e20b8a448c19b108b4d3444889170dd919ae3188a308b4318c405c43e786ee056409a43cf83b653242ef8652869b45840f491448103285407b808129f603a41bb8197004603641e78e9307ce214c31088a7176613fc27e86570be610dc1a643e7923603242d08de707ce1d643a38d751a06072c8a545a18eba1d8c6f443e79bce1d641388d02879f11cc06c855708f6195c310891b019245521a6d5490991086668287591a0507fe47d84ce837b032c0648be08103020407b819701b103f63b18de6810303a407b8377142a008c04085d90c7a03f449b95bb0c76190c2be81ff046608bc02589e1033616841a69189108903f604080f706ee28541d383c502b20c9436c864303ae539c23983ce810303dc1bb8a15004603a40408159078a05341d38937145e133a040c0f706ee285401194c924f603dc50a8377004603a40568081126e0eecadd832506ee008c0cd814f099e178c31d82c303fe3cacad08232810303dc1928557142a0ddc01194c9015a15441d387510c6a18c40aa814f0d9e199c161865b08f603f426580810896121433583e70ef103f62ab80f706ee28540118551074e1d4436786350586196c23d86310cce066c39594c9015a12f41fd80fd2b3257ac1ae821911ed03f64e78231037a03f22d0c5e50b42272c9c845c78b8e0ddc77483c494630e9c3784a2f928a178c4fc4937a6c61784a3740dfa08e037c86f4055828e053402a8936945b4dec39e852d2a5d28a60ea8976944719dc61746d9ab123a4c09f86d88ad71cac2b54a1f8b5e523250bc3f90bb6133a07ec35101fa1de24fec57f26c9278619294e692ef1b6c17d48fb89061b7a446c5e72a910d3e241834e90870fec0404749a72a528c17d453389fe13f44c494a309950a0605a817702830504140434f8da623ea03dc5511086477c03d40e981ee0ddcaef80f706ee28540748a17078a0d2c317958481d3155c074834f0bf611ea1a7c0f7142a0ddc50b959101d23a4c1e2834b06920d3c2438711223a08cca7382b702a60d321a7c0e90bf627f407b8a1506ee285cac88e93069b11cc50f40e981ee0ddc50a8a17078a0e2c1a7834d06960d244f0819707aa1c8424386c9223a194c11980ab1fbe28a40748175144503a639084870ca6189c32d846f0d56155c299926f10ae112c04180e90a761d24446879901dd03a651380e90f2a1e5c3dd87b112ee205c6f44a298aae285450b8721090e11ec32d4a278192032c5f24a239446194c119822f0c76012c2be81c4944b53b41194a238c36121c256871894431c8c93d82290122522250fd641254d28765098722942f0cac07b4a1584da03da509c44514161132508c007142241640f29286942307bcb464a0d941a) (ReplayFast.packedGroup 6 0x339c41f8769199613646644243840a1b5c2148243199d10a636b876908511476290851d16b92dc626c8b5c92d30c6c09f86db05f617ac267428596c61d8c5b2420592d21da410240a5850a02940cb8cc696db2d8ca958c4c96d7161c9df4285850a02940cb8d108fbf13743ef4b058162314a53acb710ec62dca518ca310eb22eaa530c22928aa49ea3e2cd230eb2348234acb750eb22dca229cc5d0eb2317a142c197014a1a54142829d0f8a13746c3428587a206440cb807b0dae114c142876314c22bf2142c28515f529865c5881f18e91a5634a819702b9213e3588af08d2b065c0528a61109e0a7453a837d0c5e05d426a869494eb2bd440f8c6a909f01ec47e8a75103e213a530c19714c12b7626a84dd174929860c88b829307135426d8d7c90371ab43598aec8fbf1354699463595ba2db2268c7610ece341a121c7611a0908163b38d02824f37743588d64814b049c12180a50ed232ba052c12704860edc2ab87610ed21d9c6828acb1a062c1403b80a4824f090c09387691a55049e1218127035b1da4588412789a2090c1db8127160a0572093c4d104860edc2ab81910ec20814052d32701820ecc05f838102ce25cc36b8635024e06b4052873d1e8633ec31f81d6840b081440f8a608d83148428e8ba489a31344121c6c1048618bc37e871d8ec234ba360c6c104862b54413881a8d83090c360871d04860edc3b08cb307a21bd414e84d519551c76413876119d51b0612183b70d821d8438e8983053a1f7c03b86f515bb13545b5498387a21f7e0c88b748e3b090c3608761076e1f7c14e871d0dea207c26a8c548fbf0f4438ec81f18bd1b0619481910d221d84410871d0d822e8238ec8210c1e1d8434883290d2e3224360c98301811a5e0fc82128487090c34b876719611a5e19487610ece355c683432fac962d92121c69704862b72168c6c1299d090e38e80c11e76189c99386ab0ece3434065830903962454121832f05a21f7a38ec7610ece350a34bc7670ec21f146f4417586521a5c0ba96770e3a1c8c13f85f10dcd2b763b38adc9aaf4d4c12a48f58c7223d26aac273072a56f48894d5392ae02ca6a5c947287216dc3294d37a9de52543294d3583da44aa12ec12504ba3cfa68ec27303963aac092825c841f0db43928881041d3466191815a98233044819926b03da48a268bc3412275344e008800d028933ee32080c0982330440f381f32081304694e81e52105275667d89d5182133ee20f842b085a418267cd077083241aa67bc05107d933b67db966299c72f2c0da8bec90f721ec003486182aa56b44304cdf8b6e54843124cb58bc202e253cc52d0f211a76296869c8dcb08c411985bf06961b924f0c6b70c721fd42f4825e92830d0453c47778eee1fac4a0486990d21a0219dc973264e03042f0833a9257186430e81b112fe29ca1ccc9730da20e6216ac12505aa3aaa279c6f324790a363d8966702de13cc1464845a9d650fa2b7c3b72bfa0c5469c42ff8ade0bfa025c3870a62538c02547f592e61adca8c84fd01b90906139872704821fd43a382d18fda0b42378c97314ee227437886670d1258aa1ccc9730676069c30e83990361107620e93468daf24ac4f0426792e62114a2286d704cd2eb61b28bac99430daca864c95899e262433e937a85971eec1654c81862a0ee253bc47f14ed0ce619c8d3c87330e649d845978702165a63bc5f105862892634c6390d6e1b0c7d34c67a92609e2620c529094d15162a28eaa922b24544008c2c986317dc30f865a985b0e3c9fe4a4187322902610c46121bd1a2e34581b090db06a418787d510d9250e4a18400905f09cc4174c1383624dea5d6d3d9061e21da2e3c1fb074609b41bb88530c42229c28285c726911d0e5d687bc8cd719aca7d469d870a1d0c34e934898234bfc21390769287250c6004c0b93ba123c8f984b72579280e2ce8a029803178c5fbd39504bd2f9e362815697ab360426c8d86979b34ac3b48d10977335143b48d60976730243b48c24908b25cc42286d18af62eca133c6d1073206c41334bb38c6a1a0218ec26b0c720c724d1cb111ba232144d18b9c862f18bc18b4baf95ca02c46304b95990e549c5894a5b8eb2309a517cba10eb22e7a491cc250eba30a237ec9730f22229c311892309fa2e5220ed33906c70d8c43f4181a8861bf420e818091c70ddc7cb488f99821d8c65f484d86f6546427e882c863b1c7c42688e2862f0e043488821063a09ec18b47c394b61d6451745458f86223c2a24bad8f6222045234bab94621d7469f482d92e620b430e937a972b1a0c3a6863501712e4631c944322b106de0db8608969f537c29895170b6e15e411a4b05914e25cc99380c10bc206b256fc8a710a625cc0d684fd0c6a4fba567c35106860ada560ccfb19da572c67c4aa7a9ee004c30e861905450bde39082f905ee17c4a354a918d061c6253fc393072230a253ec36306ca2d224d8c9b1122d29de2969545078d29d653a8c770ece329253ac7610eb231d2539c4832ad10816539820518ed29ce3b0875d18e529c69d187590eba3282536cadf0eb22b72534caf10eb22bba533c3a9282d247631b891c94cb0e4c61f493f927e1d843b38c4094c32e343b48bb894bb06d45e64a5b97761d745db4a5995221d645474a5797c61d8c5f04a5599d61d7467342198432)))) (q (q (ReplayFast.packedGroup 6 0x28622c7c58f13c91fbe36287208b1f1fbc03d951d0d8a1b641e5826f050e24421e5c58f0c62242c2a885fb0bee0f2c4da49118e32528447b4787896a1e1a3f7c463122222b49e88957264e03041e686ab0c4e136c26a89e9179e278c3f78d4493c709542fb8af313c62bda5e7c2550bee331466489e398de0f8caee47ef979e072c3f787e113c527a699386ab13d21d9c6b1838d061e0ee440087e919d22f3e182885c965f11cc589487f86c20c3c43f4911915a064426a8b2f17221adca8c86ab0a0e34741398911060a5792488cc09050e1d9c5e78c99185e24443379446965f2cbc5e88bf51a8a1d9c1b089df19812cbe6ab81af060a2cbc6634d579812348e3b38c269a3b35143b38d6298070d847774bf595de1d9c5704bd197ea1d9c6014a7397a21d645e7426384c60d24539833f0d8a163c64a89890d1a1cfa683cdd509c236c2682d3a52ce124ae9ec8dcc913b242c1318349067e29cc49595f711391ede13981f90f6e4f62012c5070049340e5a1825d16fd34060da81f90e4a0e54139830529ea1ccca7e4cf5868255da52eca5d0eba06d45e84cd397e21d8c5f74caf94ea28ec5a0828504bb034412e4b4196821d8c5a14bf3968a1d645a14b8197021d645bf4b7597e61d645f84b2f87363472516c1b5165d21a6516875916e91a061d68973273221a434084fd0c3a1cea1e6c3cd264d2dd65a981b516e528b65ba8b5490a70c04af447c9874e0dec4298621114e13f451687c892d725ac66983951a9d32ae13d8d00936b1b144da858e84bb072c12e469d8c421a7212ec273060a097235cccaf195517d62fa86b884bb0e5c12e4cf387525452640c38f190133761db95fc88d3151c23443798a120de24d3c529134d147e1ca851e99b30dec9d346c7895e1b1a368c5850da129ce35f8a728af315ec2bc4cad840a32b2317c2870c5d02061a88080926b14bc49a42cf86ca0b3a668c3852b090de62808378806f1cb401b4ca5979e2ae410e8ca4967b52543914b3b967a135459d4a039406361a667c31300411a862db86a08d731b2435c4ccb82aa041a65cc369036a325a659d47f1fb932c608a895e995f135426e8dd0995737642718dcc993306d45f84c97860a0a6a645c33f2ab92afe0688abe96332c6c3b28b1896eb06d45ba4c7b8a422ce24f0c71f0686278263ac7611ba903e608f816901f1227e2ab889f162531ce7a181d698df264c12a4c6da42212d498b4c5d836a045a5a3c1b5168d315646c860c986b0c34ab54b8986620682193c8210d221c8c325832691ab2e24b1243a591aa3dca1bfc11306fe059413d83a9074a27c25c4c19b2c752d9e63684d518dd24865b3892117112ff61c08bfc813f2acc04f8aaf09aa0f545864c0586ea2ff619293a697cb360c5ccc4d51b012e265b38c9696972d2c2718b5096cf135426e8c8e96bf155c14e8b1f89ba2c7a5aed02717892d66a3f84090bbe113223bd47f08ee1022560c5dd0bf928e6b1f85fc9407138c6c0473d98da138c639459d8c9a1cf2269d47f09a511de2f484ce8863280c2ce847708610e9678f83a491af205cb338ab883ff07fc26547438afe15ec3734697980a1d64601462f803e1b1c3178205014a22b40cd883f161a02fc46987432cca1a5c13c87bd0f622e64a958c8b193213843ae8c7b192e1a44b3d469797922cf461a86970eba183c4108c328e872c341d3826708e603644798fd911b642340e58bfc8d8f1b1c29e862f040a029403d874311ae066cb1687f70eb22c4c5cf827929262e523fbc7f71741235e03d853d033620fc47e8a530fee1d744d18c6716211fde29e8b1511ae32223a1c07b064a0dd41ea85510fee4fbc09a86d70c060364313864714721d0c3b18865156d28e61cd853d018e11cc4eb88cb01560d36041834c93b728e43ae87591ae9209641287630eb237e2412cdfb0eba37da3a1c86515711b1e3178205014a01ec54e8bc50336207c59c462f853a18bc07b88fd13b603dc47e879c8c5f279436b815c8a3f07e4a74409f9566138c55b4029813e00a228ec5f70e31134628f852116850cbe5c484e3170908166548205065202942688375065e1b1c31784fb04da209403d801f03360d241a5838b2cca05d428e965d0eb22f946618b671d5604943a146c78d8e1d6467547d18eb22d9a363cbd90d8e14843e88c4f1a0e2b3470a95268fa31ba434895cb11fa59ec3e88ac109b6335a3e8c4d509c23362363c19b16ca0cc434888fd0fa259ec5af84d716b10cbe2688205074e2094268820503360f54052832f0d8e31544bc818116ba31746238ac5197202c462fc39713ad317626a86c696bb13545ae4c5592f22e9626a8bda865f134410280a5065e2e92624cacd2b962b125d2c82717c51f465b295cb16b90cbe1948827065e2b32268c20509a21d9c3ac8cd312f203dc66484d5199503de194890b0fa2163c31880f689a308144bc80a50aae06841028329066233442688cf309c2597466e82438d8a39f2102c205048602945d28be1064a1cc462488e3043131265658c4d03362d8c0588bab819211cc4504ba58ec6090e052820517b2090c1928acd04320cbe471819b189e0324239832e96e31d7467a42438336295441f86d715be090c5b18acb08523132121c24316e22e2e26c8ce096e32c3437ccc49085311cc37c424396e22d7a102c243040a) (q (ReplayFast.packedGroup 6 0x1ef43d88521074a22fc6428837175d083e0b180a7153a01dc0cd820f05c60b4c58642e385521bc455e8acb150a25d456242d380ee0b4c35b8cd90d560c04af38ae485a72af441b8aca841f01dc14382d3161a083c16ac7c911c50b4e3788ae514962c42107c20f09ba2a32107d64d268e1ef43df87b10fda22fc9e189fb15c9058e0b18077014e213491185390732156c18f819b11c658e410782d317c22f7426c8bda85a72d7414d88bf16710a6e3da87990521083e03b8399063e066c471884d2446156c1078b5b0df20e642ad8b8b19cd083e10788d304eb11cc46d420f84f21ef43d88add039b0e940b3d3d918fd058e9118b0d014e0e642ad8b1109b22c2a053c167014e040658987631621029e231816700ee029c47d82e302021adc15486ab115a579c16a8301039223d2080c167014e0b8c47d853911d60e5408081890f821f840b1851f1491058e171825d003d040606888ea814f01dc1d380a7015f09ac236834318d1029e03b83a7014e0a140b3964d07aa0cac0b188ad015e2b345638abd15520db43de82d3060a06d43f286ab28e60a6a057d3470f821f843de87b101a20e6c0b0825d15de22a45568a870e4a07e446b96712b7a2194107823f015e09d431586290c2607340804163954a2a5c54a8a9315060db40b1428586ee1db20b3c077050e029c0b3828524461b44456828f065e1adc31c826b063a4d34202831f287623d41798d3706762934224c0b110a10cee51e81b523ae12d4918432f80ee029c0b38285051e0b0491188ad149e11cc064832f2c96134462642c19682295c40f8a44851f0ddc48c4285851e059c0538077050a1adc154862d0d560b0445642d584e60e5c16a42c1858211cc06482d32c9628ca160c2d314750a1603b828f0a7a059c05382c1067622b4a7d86270892223c1428e970f7a1ec45b6952b09a31d8c627444984f20e6c06387c10fc250fc526433b850e32bc197888f1d5620dc3de87b116d90cbe1d28a4c858301dc1d38fd901b20a3c0b3801f04da238c1f38301029e0b0444781252bce1aac23980c9113612e432191268583137412e8d60851f059c03b80a716820e9c14788e3148a207c52b86b70c7209ac9d388f506864da2147c16700ee029c5a08287051e1adca8c82a90a0e13f44308c2a851f290c1d380d91fb2295c40f89ed04da29120b3c46302cd06b626a8bc682cf01dc2bc83a702ce18e413583b108d9059e03b832b02ce01dc47180d907aa22b405381ad188a11cc064828f2c962d5a147c287024a3aac3de87b12a562d1c182912f2246344c0df41ad8a7209e43de839b02c2238c0d683a51a061c94ade827316ed06b612e8c6082cf01dc1ea80a709a201dc47180d9074e3f640b38b31177a2f4c5f1952701621ed43d987d70fce32e439981a882cf0a1c50f836d0196059c40f8b3b166a28b42bb81cb1e0234020b3c2c11781058e0af8d00814f066c03bc16315ea163c0b18167014e0a7406093270bc21b3c0d883c700ee23c400f8957018606b448b873d2c960cba053c95700ee06b406093270aae12bc14783990a5a3ccc3c880bf014d0a3e03b84af12ae36640d6c89d0dfa1bd414e8cc715ea13545b3881f1709059e0d6922302ce058c2c783991b3106b60b181ad15322b840b38afb0b1e20dc147829c85d725d457b428f8aae068449784e315ed06b60d68163051e0a741548cc6851f059c0b18c091b0e20dc5dc41ad835a0a740b181670b1e1bc450141ad82c612bc2c78557122e2f9460481a1022a041c05588da82cf058c2c7889d0dea2f920b1c76902c62c440b3858f113a1bf44ab855b04aa187414e85f702c6030431393270d5606b429b8ae4835b11bc760416782ce058c0d6416782c6163c44e855b053a2b940d78a9c82c71da436182eb12ae339c175858f00ee059caa780c312e61dbc361876907321b0491183cd0182189c1c7833b12ae508c30e80c1264e178403b855512e60a1c1c288a708e6509c0d585b10b7e1b94a1881631c420a3c2248dac82cf0bac06093270bc2163c03b89570d861da40b3829d003e1b3c47881b101860f1c360858316c61dc462645838d86163c17580770ed2059c14e80c1264e178436781b1078e1b04478801f0186189c1c7833b88e64f0c07587950f2e1f6c3d8943f117e2d420b3c2eb0182189c99385e10d56163c03b89570d861da425786e30cc2229c23987870a6e32fa053c5e10aaa059c4b9872b0a5a0cec2c88cfb0c7e029c63942eb8d861da43d1829d003e0aa49118a150b0632fc62682eb17c1160e3d1829d05520364361858f050e032c23985570de206842a8897315d2537ca9785830ff226423d1c7690d86163c2ab88cd0da20e643d1890909361fd2484c4d519e11e8e2c788cd0aae08e406580d908e6068436889730a620e1ca6f80dd0f461fe632087f8917322e451b48cd8d862ee436181af17651b0e2c7889d053a156c37e86bd0d864c9c06080770d56189c3c38473196e14de4848eb50a6d1e1e23980cb0a6e318440f8b768a6f14dc181878718051b0e2c7889d053a156c37a86bd0d8632dc0d78ba48d87163c35e80d9113a0a742ad86fd06c2155c2398a19034208d436185f117f223344ec4a1981960c0c0d78c03100e1e64a2e80ed01562d740418ccb29be4584326914e8f0f24243c3880093d31eec40089e386c2) (ReplayFast.packedGroup 6 0x59e03b879d02ce01dc517807701ae22b405f81970aae10a42af8759165e0bcc4e887af0f76164423d858f194916461d188c7068255bc1a1832b04d623fc4c986bf0d920ad47d3458f816209ac870455f915a035c1d188c7068255bc0cb8077162a3224a9587af0f76359474b8c288853065c03b842888eb1f0c214ca71123610a448f416782ce1d645cf80d704d60bcc3ac89d108ea065c463834306561ebc3dd855f0bf6264c9eb82b52956030c04e8c2688eb1d644e887af0f7601dc10e84748abf1ebc3dd84db043a30720b3c0771742035c03b8b150abe059a2c1c46f1ec60cba2afc4db191211cc4638343065609ac6d885fb13264f5c15a94ab0186592a0b3c07709ba379a06bc167003e01dc2af876101ae1e44296857989aa375206bc55f01ae01dc0e6c7610399157e0b3801f01ae157c3c8852d1731157e06b821b80ee1e720b3c16704361d8403b8cea89a30c0c601421b81ae331c0b3c07702ce086c1cec7611911086e06b8c6b02cf086c268816700ee0e743b0855f15d2537c11a868d0c3217c42bc8191185115e61b489d9060614dc6b2455f89a2035c03b8579073a086c1b489de873b086c268816701ae01dc2af94df046a18642f8839d032230221cecae90d1a05844ce87bd1b160e7429b8d448abf134406b80770abe15e60c8893e8abf006c06b80771b1514ee26a829c89a314ec3b080d718d614ec3b080d709a22e0a29dc077191201dc5d084d1903e086a0e6cd8b03131d9c6f4416780ee057406bc28701ae059c0c4885b003e24dc03b84d516e233c20c4c19b09a2035c0cb95cb02ce02fc1bd821b00ee0a1cae8869b188a33ac5ad8ce117b202c429d839f117e06d442881050f5e427c3dd815303123fa407181cc89a301dc0b38a54839b0f0c00390c10c9e07d4864416781ae0dec143816704da216c668834b078a007c195807709aa37443ae8dd482cf066c05f84d10bca035c1bd82872ba2086c0cb832b039a059c5ae855f145a2cd418290c082cf086c4ce87bd039a134406b95cb00ee059c0b087f716920e745bb4167933a1ef43d8952b02cd073626880d7032e1794ae5821b118207345ae8b390abf0dac45f87b50fae31745e241cdacda26743de87b1039a24aa268c19b017e035c1bd82872ba2086c03b84d1032e157c5ae8a5d217d134610d80d706f60a1cae8855f032e13422afc0770abd13461e184d08abf294c4ce87bd0f6201dc29088bf0fee1d749e144d1817e01dc5ae8a5d21820c4c612421994a60e94642875d0fed035e0cd807701ae08640cb89f509a2007c27d8583060a20bc67544d180ee035c2688219065622ac10d8287017e15e40da95270162157c3d988ad0fce23042c18cb9060a19bc59e90c08b0733043ac8cc28abf01dc06b8579036a086c4558219050e549c05887b50f661e643eb87e709b627cc2fd967b0cde528452f90c903ea157c07740d7832e01dc10d858301ae09b400f84fb0656066c2c7869703960c1493981d92a023bf405d925a8b1f163c3ac825d1ac5163e12e80771ac9035e0cd821b0b1e035c45680bf00ee160c19588c101d2164434b8b5d03960c14867459180ee05844ce87bd0fee1d641ce8d628b1f01dc53980770fee1d6464340d7ac5a01dc1b481f90b1e2fcc5ae80d72a4d163e1d28a2e8b0701dc48d899d0f7a1ec42c18a712a56066c3e1458380ee0ddc136801f004609744ed457998a21d646274555aa4e4f646484539aa4e4f6464944d18fa22d9223ac1971235086e10d819700ee27ba19dc84f1655086e179872900ee0a1c2ab84752b1613440b282352a460e1ca6f94e50b0e15ec2c285f1067614dc1da84d5053a0a7c6659653043657e229bc32309c70a8c39044d1a7a211d60cd8a9d158611d417995cb09a22c3446084e315161c9c1cd816106d6280457287b71615138e03b8b1489a311d417995cb09aa2c2a23ac077072f272c58a433b95ee1d8458e432f88ea1d6444f42f380ee2c543ac8b1285c72c6c3ac8b1c85a70344566429b8a5e1e22148d333117d083e8bd84b322e1058e0da8ab2814f0dac14381b3227a5a246824077814e065c03b40a780ee029c3988163041e0f54ae586bd0dfa2d3cb1c829b153a2d7459d88bf0f6a0a443cc847311e603aa148c7b50f322e945ae8290853714e414d82d311a611cc47988db09ee0e5c65d42d3acda0b4c171952b0f5e1eec7558cb685c7311cb058c4285a709e4a4981cc85372c3414d8a8504ba2a1a14dc29b1892582c55e429b84ba2b92107c07703360b4c59c828700ee029c0b182d505a6083c5ae8c7b05c622fc14d87b50f661f5c3f382f317c20aa461942f38dfe138c17982a90de22f6a179cccf17910a6e03b8163041e0a1c05382d505a62d7463d829b117d0b8e16984dd18490b4e03b819b014e058c10782f305a60a1c03b82d505c60cbc1548b5a865f234c62f8b7885c70bcc169828700ee0b5417187af0f760cbc1548e97196d0cbe74b8d5c85e70b4c03b82f309ba2d8c5be86b710a63362179c28700ee0b5429084dd265e22fc3d787bb1d563582169c07703360a1c03b82d305ab01ec16a42d38a7a09e43e087e10f7a1ec41cd80c700ee0b4c171847305e653ec3788627287e2d2a179c8d311b50b8e29088bf2a564f6446986f118fd0b4e169847305c64f0c46d42e3906e2dda169c53d04f2))) (q (ReplayFast.packedGroup 6 0x136c6dd407b80f603f600f815c81af01ec03b871d013d02be03d80a5803e062203dc07b003e029407b829d12f2209c26a8be50ece374a052c07b003e01dc05286f5113a0a7426a8d24814b01dc04f87671a59027e00f80771a2101ee04f80a500f61e4429686b8814b029404f80af055220fc35c40a5813e007c03b8205014a26743de87d5015e20fc31780d70226537c083860f01562f543b492271909035e4ce87bd0f62007c4d1876917a902be00f80771799029604f80a5003e1b5c41f8b5e814b007c03b8ad30ed22b6a04fc9e5003f007c06b8325064e02bc06b8077180a029404f892281af065c057807717d102be00f80af064a0c9c00f80af180a066c1928077040a18bc1bd809f01ae0864310826d078a0d2c11980ab04e9035e04f8396815f007c05789370336040403b801f06f602bc463820518a626743de87b12a562da2057c09f00ee34bc3ae8d2a803f027c03b801f015e30140528a5b185102be0cd80d7013e02bc0908b550eb22d4a057c01f015e0dd403b8325274e1b1c04f80fd02ea18bc27d826d03020bcc47f85fb00ee0814063839b0a7a542c176927a830309b407e84fb003e01dc1ba8325274e1b1c04f8583065e23fcb3d868711f1048600f80fd015e027c03b8375064a4e9c10283b70d8e05d446a899d0f7a1ec43fb8759172903f606b80af00ee007c1ba8325274e08144ce87bf0fda1f043f087bd11021ec4063839b0d8e18bc29e809f14e209b441e83c50dc2276c0cd8349069604943e18521148e072c61a82770d66383206bc0af00ee007c1ba8325274e0814363862f013e0e940cd87c302ea135409040af803e027c48f82a70c5e0dd403b86c702ea086a00fc09f003e065c03b8b74803f027c03b8a31065602bc22984fb04da007c4ad84db0f8a23fc2fd950b144102be04f8077015e066c34a40af813e01dc057952b0f5e1eec058821d1756350a057c07714d9027e0cd8167015e027c03b80d70dae20fc4138adf17fa18bc10281bf1241035e057816700ee035c07e8bbf0dfa073207ec0d7015e027c03b80fd0dfa1af41ea86f50ab608141098c5681fb035c057807701fa007c62940fd89ba1f7c42d8c5a81af059c03b8be9013e01dc23980fd01ae08141548d2681af031c06b40fd815e027c03b847301fa081413589e10186035eb258b68815f027c0b383a700ee035c1ea8285115a02bc1538979040a06040e481ad0427267406387c10f7e1f843f684d518c6049448041c980ee0814456809f02ce06fe0df881f167506fe1d2966c815f035c1d3828500ee314c03b80d70d32081404f8167015e207c59940af80ee035c34c820507aa22b404f80af074a18d2057c0d707aa22b404f83a700ee1abc07e80af040903f61d28b6881af027c0b3807701ae0dd41928c05026a238c10282c101b22674063839b0f821e6423989d701da2934055899d0f821f841cd80c703f208fc0e481e903da0d34327916281af027c0b3807714ea334c06b80fd11c60a3c316826d029e081406c80c72242007c09284dd1ac103f603b8a3481af01dc0b38cd3016254ac3d787b50f761e644ce8205055222b475580d71a161d8c68640d7863a030c23980ea813f027c0b381bf161a01dc06b86fd104e1bd407e8aaa81af027c0df80d71619073614782d4837f01dc36b8ad481af027c06b84af0aae2c7a080c07715a9035e03b883f15a9027e0808167074e0a141db807701ae2aac4bc809e82cf01dc4ab80a481af04041ea88ad01ae03f607e84d5153d03f603b80fd0f821f8426a846315ae2b9c153820501a2147a07ec0771d56059c56882a701f9059e03b94dd01fb4d1c10240d780ee25e456a407781ae03f40df853500ee059c0e6839d18d5073603b80fd02ce06fc0e6819113de084c148876114fe275c614429180ee03f40b381bf039a06444f782131b1630241cf89d68427548c055821318ea3602109cccb053e14ea0e6c16705c61d845c182e30ec2084cb1c807702ce26c40e680d72a561ebc3dd80b117ca087460483af2712030c14842e380ee2e840e6807702ce06fc1098d8b2a561ec440184d10af20a7468385fb120a3592109c07702ce07340df80fd29ee1a3c4c38aa70c1e0a741098761170602c4a9587b50fae06a2109cd8b174254ac10987b109b60cd44018a3f09a20c044968d58839b01dc0b389ee837f059c03b815c830b3a5c5378d4e82cf035c07e85c7033602fc1bd82872ba2231c1358167030a01dc528418580ee1124529416780ee03f406b837b118e0e5a07ec0fd00ee0622090cba70eb22ea207ec1cd01ae09ac1d18167050e066c463832b01fa0d041af8343032e10a4456956f05c611d49e3934d023e01d409088ff0bf61b242048a6082434d34a1d8287037e01dc0908bf308922f1c2708bc2824314f4061962500ee0a1c9e3934d023e06fc3ee815b024206143de87b10a7221a45c08305245914e603b85550eb214e223ac9eb1f5a3c744d242e3ac4a01dc52c82e314d20414139830526da34140da8ab88853059c03b84d51baa1d646e942f3895e136c26a8a070eb236ea10dc4d505c5073603b81cd003e066c0cb8474839b059c03b84d51049059e03b8167031307343ce41678336059c3b080770311059e0b3821b01fb035c4ad830106ee09a400f8077032e231c011891b13b620dc41780fd1c19) (q (ReplayFast.packedGroup 6 0x60600f95c882ff007c06b8d7e8267560c91180b2821b02d405b40d7803e37043af8dc4816f09bc95640b5803e15bc6cd83131a2902a600f8d7f18fa21ac68f40a5803e35fc68f83111b8101d60cd80748103007c4ea8d7e80eb00c4462817f070606740c8808101ae07ec052848704d2263411780b702ee507c03c806d00ea108405440a581ae020413481910062231405a8383269a4f1ca0f82910149035e040819101b102d609e8079099d02a623d89f68103007c0ce94e51382020401888c502fe0e0c2a886c50152035c0a38133016a05f427f84c912164ea2054c01f006223140bf80a90d8a1544395808129ca06440ce8165027a133c10a898900e6086c1e587510fde1c641c58301127211ec0b081cd01d3275460c40ad803e5652054c6c50aa204fc4b1886f00fe035a040c17f070600c446280a903f602b436680e904d2121c4c680a5045e02dc0bb80810266541a040c26906920202074c1fb001a0fec047842104d2121c11740ad82fe072401888c5042e02a40fd8383042a2624086817d050202b41a4826913d502a60c88031118a05fc1c18165048603a40c0813f029a051c09983b5016a05f428080a90582131c0e785f7133d0b060c0817f0393053c73e4181803e00c4462817f03225394121819d03021aac36681c927160b4c9e081cd05810b4e00f8ccd181a09c46cf41c9803e2b2459382711541060600f8031118a0e0c0bf819129ca090c074819d042a2624086817d05024e2c0c08161003e0724160d5a51875072600f88230391060600f8af903022c92088c5fb0d4d0436088810d015103a609e808f01d2210a121c031118a05fc2a886c5042e035c0a7824281af133410a8989090a035a14dcebd017105fe0ce817e84ef24f461e42198e061c1c954417fa9ca02cc0bf8191070600c446281650c12154491182690c72254cb018f52830f007c452417f803e061ca7281910062231405992232b0605849e0817f039b07241b38f1a8393007c69d8d71137a300a0c4c01f19fa1d9467f417f803e05fc61c4187803e2be459194e50eca2c92018c19b003e06dc0ce80310322007c0db819d154204040c4837f15d604942a18af91efe07340e4960f2836061a0e6c01f036e0674018801f039a067457c818102022e440c441cd839206dc0ce8218839306dc1988189803e06240db819d039208620c4c01f036e067410282870312073213ac27704e906de0ce818d0336007c08081b702c20b043ad82d305360b5473c801f12ae308a16ac01f07220b5435b938b0d56579ca8d8c6485ab007c16a429b803e05840db875b05820a6c0808191172230ec16ac1af1ae50b4e00f8161036e1d6c160829b02022bac5938b9112ae546435b8ab51542141c355812510161fac3f28cb90cde19e4a238b168583007c14d8161036e04040c8875b05825374b02883118750b0600f94dd164d0a9e00f8a6f17fd0a6e00f81611e4606da148d4bf129106de00f8291053606dc592801f072606444188c38836f007c14881b70322308c00f82a71abd0a6e0c8801f0522303414d8d49054f007c9c5882e8537007c6ce81b7836e2ba4a6f82350d1a18642f885368523007c0db810105220a6c70594d1003e537445c8d708537040400f86bd1bc50a4600f8d9d0d7a367a0dbc1b702c20a3e3af8175803e377a051c53102ca2ba4a6f952f014605d20dbc191003e0a440db828f1c12367c61d8c9f06225814a8d428f803e0a3c160801f2b0604041538f7f1846007c1c387f50d6e2ba4a6f85870af61aac352860f2bce0a6c63280ab10d90a3e00f828f187236747038c9d07220c44a8d41b7803e04041c181fb036e382c574862111310b066b88c39106e381a153c01f1a92366c41b8c0c836f0e0c0808165036d0a4600f8aa1164a2c8c593828f106e2baa147c3870a6220b4080c19d020109de3ad87651a8109d66a1875f1a7d0406080818d047f007c018821b803e2c3a10cc01f1169084eac58205803e00c20e6c83f162d072645d81bf803e22da0d6c01f0efd063600f8d288313062400f803109b22c8a0c4c01f09b234e2080c191020105d6a0181b0820306740808121803e308a080c101072220c40ce801f02ea040409081818eb62c9a0bac10102ea067400f81af08c62baa0bac19d003e0404090817502ff1d9461b4175824204040ba801f06da1d9467e8cdd02b905d600f88a282cf206c19d4113803e044a0b0c01f1b0904860ce801f19ca0674090415d871e3c547b94121803e04041c78121164a057461c41218202048400f8c23071e05764f48f728243007c0808287154205840908b270e4e1d7c59194e500962ad40ae8aeb024a1acc1818d5482bb007c55a83b7064609bc4354121803e53940ae855b0241057600f8ab516460c4420e4121835e2baa089c1b518c904060cd801f033a361207ec0c915cd035e0c6800f015102be09b9452814b0e0c05a935a813f2a940658be280f7032416940778196266200fc07b015e1d840528077013e1a44194892d003e23f414e883f09aa0402057c09f014a01dc348883f003e0ca447e892d13060a7204fc07b01f901de04f876100f601dc69740a5814a01ee03d8167015e007c06b807700f6059c5f440af82ce01ec69180ae81af209c5d940af82ce01ec00f8c0880f705fc00f8557015e035c5c4807a8203) (ReplayFast.packedGroup 6 0x105483646c399f210bc20d930e8d831b0481581f524ad1b060f881ef20d91af63fd92e88d7312cc25a92148d674a2c0f381648d370cfca4842bba4de0aec34ac5b90d291a66a59807d2a590d5e18d956483fb0d5c0fe458f871a4ff2091c123028e257a2b6c52b13150cf63c5833d0f9a01f48c98ee08a7b5a2c213841b25611306ae2841b085e4b021aac4c1129a1462171d62313590ace0cc8a9284ef0cc40da8382842713741828382837f09ac16041878736031c4228f728087010c13b40b581622e82016c355005a0aca00fc1bf003e02d41028267030d008601081a0837f163c0df858f0426163c10282e284270c2c102856c803f14f4109801e8a7b14f410280b48d2f16cc2dc865a8d2b01441f84487890e2594161469184fe0ca43bd4687814219ce3ad81ce8cdb1d940ba42378bd608da211c70f055d078621181e08c6b2644200456f884a1ffc9b884e8878f11fc29587290a9622c41e38a770a3218141e486670b16055c2f18572803f007c2b7462f803e20aa315c01f0fe512c600f84b08c53007cab34613803e4e2a304c01f2c0917d600f95e08bcb007cadf4591803e55ea2c7c01f2b05160e00f8b928af3007c7af42af803e0aba2b6c01f15d515ae00f8c4a8abf007c5ef4557803e33fa2aac01f1c0d14f600f8af88a77007c3b544e9803e13a2275c01f09d513be00f84ee89cf007c27344f1803e13c229cc01f1bd514c600f8cbc8a43007c5bd451f803e342227dc01f1abd138600f8d4889bb007c6b744db803e35c226ac01f1b69131600f8dce890b007c6b34475803e363a239c01f19dd115e00f8df088a7007c6f94449803e37d2214c01f1bfd108600f8c18883b007c59f4413803e2ffa1e5c01f17d90ebe00f8c36874b007c6bf43a3803e366a1cec01f18b10e5e00f8d30870f007c68a4383803e34e21bfc01f1a750dd600f8d3c869b007c64e433b803e2f2a19cc01f19050cd600f8c8c8663007c64d432f803e2e1a193c01f17690c9600f8b9a863b007c5b742f3803e2e8a176c01f17610b8e00f8b228583007c67242a9803e2d8214fc01f19f9090e00f8c38842f007c6e141dd803e30ea0e7c01f1bc5073600f8e0a8353007c7044191803e37120c2c01f1b55060600f8b0682ff007c66d417d803e31f2099c1150266079c8fe84b525c505de0f881eb2451059694e926b03c64bb2099d285096a479a08acf0d248101b60368f6e821b2a3c3b28a8c820f1a8c33640f5820e1d7c07a41079b8e1d6c6e440f58eca372a074c0bb0ad902f615a88d904c102de396872f017102be15180ae815b0cfc89c40a98d1e526ca7b40a382b21c8a040c19d009600c446280811962007c6c2801f0dda1f8a050c01f1bc1020600f819d161e007c0ce8d85003e00c44628075009606740c88081014605944c7847b1efe028439585510d8a0f2c4da87190e4213fc287830102b2073449c80e88143007c7bf80a08147007c0408191033a012c03a8031118a2c3c00f8d850bf6028c362951d1372242c10b939104de2442051c01f2c0a2414050c0a1014628fc40087bb015229bcad240a3803e1d2a050c01f015a1d6c19c4081803e03d40508191033a00c4462804b00ea2ba414f94df113a1c5c0ac8ccb08f6183c04089d50156581463e886d1a3d028601888c5009617d411a404380862fac3398bf0808719d45114037806e010a025c19d0041010e70792ed0df64ca201bc66f0dde383c38392ee804300dc059802100622314911832c806f007c0108301032201d401888c51996537c055860f05da05840c096050772200c3ea81770ebe34f40d48c9e8043007c0108031118a04cc01080370166007c03a8031118a0aa40218457105602da01bc0210166007c03a8031118a0aa401b845710560432021c5510e560594351852f022a11fc71a84970b7a0f240ee40378aa21cac0b286a30a5e045423f8e35126a0f8c24b83c913223f7c0be4021816a2ba4a6f85b700622314025814d02a6041c01082c1205a38d2010c01f0096054c08380ab029a010c57494df0c1e19bc03a83870a62064401888c502ca0bb405e80a1014609bc0b081812c0a0ee440088030f761f540108177006e06c4514817e806f00dc1d4817f8ebe02a20bbc01f193606a469c40a9803e0612051c031118a2ba4a6f85b7009605340a9810705da0b8c1c38531014610d421f84cf0cca1962051c0310501012e57494df0b6e00c446280a302fe051c083902d1c6a54bc2fe8ae900622314a6f8107205a38d4a9782ed02fe012c3268176809701d40258031118a02a40e7841282ff537c30c8ae90b6e0e1c2988031118a05940ad8115108e54bc35280dd090608542b5847b0bfa05de4ea817e8147537c30c83870062231412186490be6162c07a844702ee056c051810682ef00c446294df048617cc29883870c32037431e8991109619240bb958b20864a9c07290da8487537c30c838700622314121864d218e113c2c580f4848701d402582428147131405142ed8aa224bc05142c1aa5e1a9433082c085c717cc21d8441099e38d4aa486d30d490b56071914e85a7007c63881b51a290b0693284ce85034aa49518425050106160c28c3a8523007c6714021803e1f943ea8ad900422ad2140c01f25524a8c8d287ff091e4dfa121d22d208607cc954422f857a2fda0e7c13d2751))))) (q (q (q (ReplayFast.packedGroup 6 0x6fc0cb887b0522073c00d833884c71cc41208207154e04d413183231439098e1208731040e098c34683230e45098e2f187310482081c553813504c6196c1428683045a02e41548721064209bc1c287910a0a0ab464a82df05b23caa156cced1e050aa63668ced11250a1609a865b0e62090410388a70e3259fc151863304dd098e3988241040e186433e82a31521090614286410c32187412081350b52533431382a911be4ef41f482ad058e08b429585650a9e03640ce8262858f1b0c29585650a9e1aa42d494db15d201bc38c8723053a0a8c0a781551aa22774473854518290ab61428241055a1ce405142ad848214ac33295da85530a1415487f10d1e1a0c2f081b085530a1430e8241026a16a4226844f021219f4006868327ae269cb1b42859e1208b45908241026a196ca66826e848304d429585650a9e16a4a6685fb0be218f432288df277a08d47848b2126f61c5c116871106820cfc93182f729920a7406c826302a605341204263817e14f40eb8b0084830b1c6058d5a826b18fca6f873104c6081ca66847900ca09c4295937b068a53dc120868d07d208b441086430c8e04d49de93950bc6152c44e863b2a7e12f4488426384821a34116863f29be53dc321864704c6533423c806507d209c409a88c1277909c63b78c78826b04d42e1426384821a34323863f29be573c41086430646241429b860b19a21c6c14e87a3017e438c86d90b303d612d4866800921bd090631f87311e12081c109c323125a084a116c68d11d9084e784847a83ef06745c7418786ca0edc0c28dad1b5e3354063875f1b621534a668c7903f207dc6a89223004e0a74313818683ef0e4418582cb1d9507665c78c15129635441b28cd5268e1eec400858e83072e3ca6d894b1aa206640c18a81194e2f5c0a88cc509a206bc401829d0f620f1c9ec8cd683070664a6d81511296354444e86f5053a060c6878c072c1636020c1d4db1a3606640a8894b1aa20c0c60188030f624f640c18a9b160606bc091829c8307252c6a883031806200c3d893d910021eec1ca819902a2057c0ec81af018e060c14e41d9982e53545e141838306098a0e5c68d1e1106ce1f696a707d504d620784192569008e1bd8022814f0c4c1bf40758436066c1bb826d0046081c398819700ea081429381b3039607641d381350c5a0f9c23683010f920364656855f07860a7c7ec8273106e128425c88ad014e16c433541d983660ddc13680230eee05d446382c083970ddc13680230a62231c316877709b906ce1bb826d004613ec1bb826d004606cc2c181970eee08e4103807506e608142fa81cb28d2076405d822d03ee0d2c14281a90706084c12041cb83960ddc13680230366065c3bb8239040a0ab41e583af060a0cac93941b3874e0ddc13680230472065c7ec84fb0472036413689ec80eb0ddc1368023032e086c10281b300ea0c9c29083a70c5a03647ec89ed055106ce3a2837704da008c1038197040a01d43bb841d0a420bb419588c7050a0aa41a4834b12ba1ef43f2888103660bcc3e886ab04e106ce18e836d04da19e439b860f223a06cc64b47d18e4252b463b47cd8eae081a3bbc2070eae073a397d3d9110a1cda393c0c9052101e603c810885070a0c69589970722374433c804b1b722eda141c19f0c5d041e09f86d30506519408345c78dc60e921b5c7310165081e050821b040a044c1c2862100ea081c136885b0b8e065c66883cf03ee0d2c14283c502aa1c9c397836b03191cbe29082a9110e1072393c5f50e4e148418e82a905da072c1ca82731e4e1bcc3bb4727878613ec0e5872723310f0e298829f0e5e32b2147c28f070e0d9418e428f86c20dac197420784360284102811300ea13ec0b08325031a0e345d68a790989044e1028113040e02040c680bf0f460ce44289455292a59bcaf8420786720814089819b0f4602fc1bd95d110a20632089c2050a3e044c13792f3040a06343d1833902c20c940e7859110da2eb430784c529ee0a3a089c2050a3e1ca41bd826b037e5744a9d819707860ef408981d903b6005c00c85870b0a081a089c7a3017e044c85e81cb09f5044e14880c70226072c867908d03de07c418696291fd6435c10985fb0fb9147e0cd80808227044c28f47c98192032c2af47c5853a00c40d047c3815a096a3dbcc31056a274a3d1c77106710a36102878682bf057c1b080b105191e7679d8d528f1309a49c74787810206823bfcc0124c908462bf821086270c4c2aa42ff87520bfa3bdc20501011dc610d80b1064902d605a8b148edf2c040588b8e8edb323c0da8d328ed711e42fd84450e424f5c53545e18bf611e42f185e1142624a23b4c75d11c11d9e6c487638eae362a3b0cc6b01622e0a3aec94f00a259f23acc759236e10948e147598832103c8dd47518be217dc05b46e58dca0e923a5c5251b4d1cf687190a321ba15be247856e8e5f25d4239472d82e2149426243a3870e0cbc270847512ea0e8a0b8c36502e21c9e0c6810509891c76023947c8e074d141f5804702b51bf637e92d508564b5a37ec425083e4baa37cc85d100a21fa372c2170dc71d6c0c846d78a121592368c6d1200e451c0f291368da31b4480081e71ffd1b460f98d348d9f1b3c94a81e524ad1b3e0f981ed2441180e01386028d8f001cb2c95d920751b0e361842d0856) (ReplayFast.packedGroup 6 0x215402a90a7215e42ac2cf85c50bdd0156277883526f2015474290fc80ab13bc41c88550ade4404720873d0c9a43fa009c731015e081ca66819d017e00740a781550656015c0cc86e9053a01546a882710026013c60a8125217642dc157909c802702bc398820729b6015c0ce80550306533429588df29ee004c05485770c9a120448988f680ab1cc405782070a56007419594cd033a02fc02a815900ae045446f94f700261934a5b84c0822b14ac394804f13aa10c42b084010b0e161409a4055868a55649bd404f87d2588c0e5401d80ae1cc405782070a560664a6694db0036067c0ce81c10bee17c4a4a80bf02c6084c2378def0c92193c08a83e91e124dec1e781d50cde1a0c388875308a202e4027801d0406015410a401d81b208b400e92b7257249d491791510416145200ec4270a8e08d4465801d01f611a211acce1196e331c6548a1b16b5084e0b18731015e081c0ce94cd017e07042f885f7033e015c295819929b6006c2d4856511be0a7428483e903aa192c19b86ab042608b426b82a88427438420f90dc83ab14ac109416383aa07042f885f70e6202bc103819d033e015ca66852b003602fc13882030aca14240b1864b04273c249bd8683068625c20b1c731015e081c02b819f038207540ce94cd017e09c410188df053a060c6a8852b0332006c19b83dd0e7e0d7c0b187af06323052101c0570be21cc4057820708020a74324864f1e121c4486f84b321d5075639880af040e015c0ce94db03825334a4a85a90c9202fc327811504e20f3c71b41c18e6202bc103819d033e015c0cc94cd29b6006ca7f93d70e461c8434680bf07d209040ea814d04060a744bf8619009e070402a4203895e244c689821283ab1cc405782070e421c8c346824100ae53fc10183e90ac20674a66846f27ae067c0cc94db0dd2098c14e94b7122607540ad8083046a193453042358e62081c29594cd26f60d7c1358759046a0a12154c1731a4a2b9c51b8af6846b135c11a81251ab50a161168a9d01de1e5c3cc87b1100e26dc26b8bfb09a22faa135cd5104e2058c3d787b50f761e6475580ef153507560a9953508620752131c0570e6202bc103852b29b6006c4bf86c90c324dec1a1860d0a1e132c93289aa848325cc1b84235846a480c207920a846b0abc20c9200845b2d7454e42038e6202bc10387230e424f5c0cc94cd29b616a435489130406344c0a68213aa3e1b2a101c731015e081c391868d299a536c0e080570e6202bc10387230d1a53fc1f487210b5252dc9eb86a91226067c14e94db03aa1bf443d8a0503e2078c94a840d251d07566a88133060a0c2468740578e6202bc103852b299a006c23c85fb117a16a4328861d0c320754a7f87230e42287402b876a83ab067c2d4829d0332536c0ac814f089e53bc0ea83f10d1e269a0eac44d00123edc9a685e703aa080c25b908920fa11748054203a042407422e8ffc83ab07541018213096e07cc9154213a3d6447c22e91ee84074a7c25b91ec83ab07b40ea84b703ca49b20eac1e523c106167fd84b71fcd05ce5cb80b118fd04de09b842f084e46ea09bd013084a403a09ac403002e00641ec41158e6202bc103852b003619242f8864f26f60cfc1d840af822a186430e8537015e14ac08a86490be206c4571849481f71d1c58a40af815e0c8408a861d0c320a8ca4595ce815f02bc18b8080815f068418b81150c420c8c30c861d075604dc05789af03620754a77826f01f50456191801b022a188c11687910a023af405c85f109c5045608a81350d1a061429b4135803606141098650822b006c0c28651026a04542ce873b068628aa08ac01b022a1404306820329be14ac10d84ff009e16142be81850ca202fca7b831702e607043d18323032e03643e49091211607c484b41158036013c2c281850ca2537ca7b831726f654141a1860d0a1e04540b9c47b02e606840a98137091619fa0b9c47b02e608d40d081371a3108d6b048905271905ce225966303420c8c09b871c822b006c9bd9505030a194409a94df29ee0c5c2ad84790229058e5c7874b02e504562be83e906861834284804f03820c8c1378343067e0d0439086cd2d1e0a7408a824d23a60bd208ac0bf04ca3c640c78241046a09c458a843102a61d6408a839f07262a6208aca8b15aa041457b8bad061e058c08a4241817e08d41388b5d07ea03248b5842522e508d611a90c5220607c48774235896a42ec85a81f121610616116813529be006c2fb864f0be202e411a826f030a236429586d70c1908d62fb85f1045a02e409a801b2a0a59fc13583bd0642140438882f706a21832116c683092a13fc39d418584de0ea4101860d0a021cec9bd87170e220d0443e4135a9be0c5c00d95cf0cae194c2fd8135292a03ec00d86530be217dc2958f0926f61a0c38b871106820cfc1a180b905f20bdc130804f23a504d6a66847a80371cc412082070ab60c5c00d85f10c8a08d4ae781350a6a3344305863a826b525407dc0bf0f46063485f832305a60c3c86d401b8e620904103801b0c3a186429b401b84c61cc41208207062e04d439494df120a0c8c39187210d1a08b4a5b82a3030a182c361801b00ea0e143c884fd03420eac07d94230fb9006e09a82410e62081c18b82630cb60c8c391868d120a1c84a5b855b045a0614361826f27f6)) (q (ReplayFast.packedGroup 6 0xc8425784b523ae3c6490d81a503d219c4916865d2789105e1f9808307ae112c70b923b082e1ba438884b12479105e1f9808307ae112c70b923b0b62111c0198649246e16941af8489082248f420ac661047e1a92208c6f30961103e0a691d6881b040c456440b8b9e175c91c814b24350fde22e923887eb099c19cc3b70ebe1d9419c81cf0142081c9118399053a13642624339833253343b28b13184e06744e7875f1bd22a046748a6f0f762004640426786722ac413388010f761d7c6448a81188a0fd41c78ef284cf0ce43af8c89150231141c782670772067453e42678eca321c3af8c8906160c44630826718a50fd60cc8bc4873f1d3c25a86bc80df0e7c037436988f216a2136c11703f3067c10d41bf8e42224c1568a0b139906d604583171195045e0cf82050a3e06fc065826d033e0ce4102818d06d206d40fc87a3064a045c3e987d90f761f6c99b88972046529c27d81cf098a065c1cc922302423dcc45641bf833e06fa0b5c7230e4205ac32c41dd83ba1f341d743e7a6220b5498043df824a4fcc61643dba85e4fb21ecc269015a1e221eac6330c6e0ad4256851c82d7198465a416982d605a433f43d1808e06ca1e7c0271e650f1e27f8989294618421e1d183096a47021dfc04701120faa1dec3bd05be0b5498143bda5f6083498a40898a5202221d8d25705aa493a1d5c20d26110e9eb0f848b06590e9685984b521bd07262a581c929750e7e25a84b324310e5695a82d525810e1617692b086ff29bc20e431386260be429c4379a4ee0b5493a43778eca13721b9d2dd05aa4b9a1b8c40b0bdd0db620584e886c3102c277435f88160f7a1acc40b07b50d2e2059408867b102c2734337881613c2190c40b07ed0096213802486331094012408b8116009218bc47100490c4e2728024860b10b401242f989be009217bc4d700490bce20d802485db106401242e3882e009216fc41500490b66208802485ab103c01242d3885e0092165c42b0049060635c8180858f09a43db41fd86b207f2154d2f105c5078601981e0850b544c30142718a2e0de209bc52d026d09ae21b833c836f0a1c0db410184720402131d66b12d500b61a3802c84af15b411f42458b2e08fa120d4db047d08d605b8902842f085c3af87651bd1085e6f3875b1bc9084ea059673024507de2d98cf6839314a4477847f2cfa179c25293a9001a532a0a8c29d02a222b207bc0250a7a498c260409f80f6027a027c1f717ce15440e485650c861b14390814f01ee1bb40fb86c50e3215440e485652a3a2f9c4a58191099e013c8ef89450c8e16fc7ee41c983ee2f9c2a886c509fe2624264807d0392464a106c41f004907de1e881f6840711ac27a846683ef0f540d080f707aa02020ecc5230a4e0bca0ead46508fe27fa0e5d37b077e1cea0e0c29d2a0a22b20c8c6bf12c9061e25a84b323ed01be990920f099e12dc14e806f1159060e8fa84b72591060690584b7263505fe29f802482fb095c17791de82f717ac03f845e82e34a9c16a904282db05ec05f40b5816a322209ac13516d102f68b080bd2ae242420b3c47f0cf614620b1c1bd11222a8a09bc6891db5048e4ea844f0049040e1fa802481af059c58640c7818e2cb4594875f15f9031e0638b2b0eb62bea063c7570eca2bfa05ec0e301c23fba057c44d0d860092052c9af0179015e2188025804a35ec057819f032e1084315818100ae031c0da80a5171e02c41b788170f5e1ed43dd87d713920832063c19f042e008c10340af833e015c31581b5030202945c780b106de065c21081bf077a045c0fc80c70fa61eec122895d032102960cd8025033a0e9202bc07502f9009602b81f7160202bc6d680250eca36ba012c025015e36c402b816d014a1cc4a6686a9030e09c403280c1182902be06b80af00ae02940cc81d881eb186c3188656814b029406bc0251b6102965408056804b1d6c052874501ea029402b9693014a2c24374839314de1eec40089e3004a3482057c19d00ad0296009875f1b59015e0c08205076e02043158181171e015c05280af042e004c1038dad07320b3c26a40af814a2e3c0c080570c563a843b287b11b5a200c2688d51015e0e3ca6e817e815f060402b862b171e3a843d8880309a235443b28dad0a4e1c9405280b1147e040ca6e81f902fd02961db80af0dc9015e02b8217014a02be00980d6814b015c10b817d171e02bc1db862b06c2060410280130f22029428d852d020b21dc0b840af871e0e440bf89570841015e1db873100ae0e341c9838f072235440c8817f0f3a108202bcb8f0eca36b40be80571aa20edc23185c680af18ac3b28dad06c206041db830300ae0a743718b9102fe05741dc842110024c9c3f486ab10b9015e315899b09aa1d946d683b70dda171a02ac6ff0e121bcc994404f80261a9a012c62b0eb636b4a6d8dae803b13fc571401b8a961ff2009c731015e081c2958057003a004c2f8871528a23c2439f8649036200942b24013803a0cac02b8731015e081ca6694db033a05640aa80bf002612bc091804f003604dc02a8115020a2ddc5b4849116921ee45c14105820a04d65828ad4822b05cc585405580aa43f42138ff480ab15bc2178ff080371cc4057820700ae004c091804f0b52006c25794cd033a02fc00e81550dd209c402a40a983623c2202ac4ef1072) (q (ReplayFast.packedGroup 6 0x16c816805880b7016c182820d2089016e82480252565016602c82bd00910166255962280670164324803305e6016416a904522fe00bc00a81a3209a08c42d3805b0e2a1c5c82990510966174c32f8643209e18043a386b480b70bcc16a904522fe3fb41058643209e0cc48bf8fed0b660fb49e1800f001a11840ca80d5200500ce02c802f208e0094958917f21be00cc38a8649046217fc198819d278500ce017864925920094958917f002a068c11892c30bfe169c0198717258e197c3998643258a173430087470d76225429d4033a592190c19892c502ae1d1c651402f806600ba02cc05920920bcc95f405985be0c14823404983ae086a017c159005e51442ed804905e61bcc9644049805e51442ed86f320a500be01785b310e6012417990510dde414a024d2c70dde4b22019c6e90bba52cca289265005f00bc01286ff257500be37f9050802b01a481280050dd2005416982f3004a48d491894b3245d005600284f3000a4e5c034902500be005491a800503c201a48128433245e00bc91d8e17091a204c9d5836c805f005491a843708660014374802f00662714354836907b900ce2d885db130214a41ee953706d20aac4a3402f802a48d42ed86610b6202e40349025086648bc019800503c21ba420a848906da20d49bc835f0b4a48dc11f8619128d005600285ed2bdd00160349025002a48b400281f5246900a63b98360800b00549168069204a00148eb805b005e48f48f184b1059248c402c8361086610dc419883b245e001c043878f006607a44bd812b2b36486c8c580f101ca038c03f90bf225a0124014405980d24094017923d096248c400a922d272a391a017c015245a01a481281e9243600bc1798025246248bcb4094b2805f01a48128015245a07a490d85db12763c140178059086651fcac4922f05e200cc20c923b0b62198446c885f09120aba02cc06900be4092017c069204a1c4491d841904b248ba00ac069204a00541698025246a48bc2d98873000a475c8f1923d00d2409400a82d3246a0094917806b2462177418280070c8652cc3249451247248dc91d86350026173430085a30e66197c3a38a7b0d6900560aa918b00d24094017806b24620054219922f091e0aba00ac06900d648c400291d7002a103c8f1401580d240940aa918b00d648c400291d706c220cc043954b057e32ca002c069204a017c0349025019a48bc0128079246a10dc003807d0066001485f80e5002a0c84acd401580d2409402c912d00f248d402e921b00fa4f2c78c923d029648e4066922f004a10dc0038005217e039410d817b27ba03ea002c069204a0334917802500f248d421b800700660cf41ac8337106a4de49dd8e1706be48ec2d292370316177403e8069204a00cc012893b1e0a566c002805900ba44b490d817d002a3dac9e5918b027e0ba4129879f04362c341ae8287036e067c39c822b07110cf60349025019a48bc012878d27560d6419b418b81c6062a190c78d27560d84257952c819b01e491a8069204a0334034902500f248d412cc43300bf017c91840cd85e62124918407980d240942f68fdd03ea3c64916923d0ad212c4918406b80d2017c8124069882e033421a9231088248d42e4807900d2475c12c922d0e1e0d84419940700d5096620f8069882e033421a9231088201e40348424819b105c0668259087657ba12cc0cd246209642e985d7247a486c43c939684b3105c20e9231245e01e4003814d23ae38a440e93ab067901ae03c841d000e105c190845b08b201ac8969239243609649d94359891e109a19ec41b091e0db2066d22f00f2105c06690bf067a48c41ac83f7085a20721fbc41d000e38a48eb845b0317062c8964359883a48bc19e92310816001a19ec417087648d40a981592316108c91640cda45e105c03c8039019a123c20d40cd819a0cf2157c337019b4dc41ac4079855e10742578099000e105c1fb9231087610d403c9235245e48e438784230b8a03348c590bf002a475c44991e2883b105c2218439087e48d4918922f02b248b4211918b083a105c221923502b248b4387843f245e10e491885c90846462c0a491d706c201a4210442da7560d8220ec4b50292475a20bc41724620bb491a82d514c648ba20bd2650bba17ac91a921b03d60abe0ac922c83c357bc17c81e108760fdc91841e183c248f48f186fb085a475a0f0c2f9055e409402f92310866078491742af85f248d437b82af2479103e3d28fdc855f57bc20791d7096a48c491a8417086a48bc157841b82a6462a20bd1d7096a48c425780091fb9103e0a6841d20490fde25a840e83c3009421b80070bb612bc202912d01c6078491b863d07ed017e179841b00be12d420e91d680bf017c212841b082e107678c921b03d210b220bc417245e10f420e83f3033e10ac14e442d829e48b2215c01d0c21109e0a3918a883f053c8eb441d882e48bc02f841f245a1094386843d06c21074003441f8836105c917805f084a10f438a8007083e122420e836c884b48d4af785c906c210862ac8320883f001c34b841524761bfc1b0841d9066501c190840b8816116c896441b882248f220cc48d1c2e4dc419b441787e6020c1eb844708f20fcc04183d70896105c40685fb07e6020c1eb844b280e4ee491e85db088e017c3218649247248dc2e785a50c02) (ReplayFast.packedGroup 6 0x3643e4915a832b488c027851f064a06b41d181950eca266c26e40eb832e086c0c380ea832b1d9422b4105832e08fc040815f0c26065c11f808102be081c192810508ea13846de8386820b065c11f808102be081c4ab81d9051e0c942bc810483271acc9234187832a08fc0c94183830e060a0c9c19301010e16822904705b2412a1bfc19d047e147a14dc3e7041a0b7c97c41898536062417692f886c7379419c8d8886bb4b54012905886430c849814077944e1d5c03b435980ee1d94493433d867a419c16a9072867b0bcc01292fa866f4a8c16a92a4865f454416a9152864f0c9c82f82f325e90c9e01282d520d50c86012907a863b050c63542ff99ee12742bd88cf002e4ea2178cd810a4a2e0a174d1e1203e07948f642c985920bb4169906e859f152ca3f89bb0c210b2683f82f326310a7e14f9063063241fa14fc02505a64c120d0c1a120de0b5483141a1804a0bcc97c418985364c120a1c2671909012e0a1804b0d9a04fc4c4414389fe14a429781430341012e91181cf09fa13fc931804b027e132c26686d30286068429593a1275a58240ad8189018e022c164829f041a41ec003901109221bfc3b642c984120a7c106907b000e4044248829709d90a7e807902920ce0a5c37f8d2a8287154c0a141cf847e14a427f813f09fa13342b1831b0e06073c09184cb053e4e541ad429f86361b344b4827b067e28e20e7c23f027e0f1a0c4c4fd09fe586c2da8ac10991057e10d80eba5e615740ba831701d608240e740eb864a058410d823f0aba007c075839d195a02c4065879b06c503ae10d855d003e0c940b0836501d60ee41c7829f0ad60624167839908e503ae1928161043615744008803100e1eec3d8879914de4f640758331066a1d941cc834c81d7086c0b083250162057c07595b50abd0abe0608f62855709b4011429b86320b5498c4291816213da13bc2f30bfd09ae633952684b30bcc16a904484a70e5418c83848227004c089422b818211ea0c6c7a3017e045c0cb87c9135105d610d80a7047e0c940ba82070c2649840b0818d09f6134440088030f761ec453788bf0242094c160875b04561be20bac0a702ea118c105c0130d0e05820bac0a7047e086c314818d0416081c0b08325014205d40e782cf07321312105c66d02c1073e0b083f502e9029e13681cf040e086c03a831f040a02fc3d190db0046044c05341cf84da086c060873100ea081405f87a30226073c10590e92942005413b86f30cb6251c875420b84da01d43d18731040a044c0e7873321c9073e102873129de555c00a82770d421bfc8744113818217ec195967b0cb601c40b5899319bd030623c823f018209b403a81130bf6066c195967b017e1e8c86d94a121c607c400a4113818211e403a826d0436073c0118112839f030423c807504da08fc0cd81970f4602fc0e790e90c5e15dc00a86ff04ed073e23c821b0f4602fc11f80c104da11bca5080150e4e0a44847878501b2073c31c8d4b0d6d030623c820b08f208fc14780c10602058411e825907720e441c9812112ae073a12cc479018208f41928161047e086c40088030f761ec4537872d0242094c40b820701420c8c1cc862884a702ac3d1895104b2028211ec161047e0a3c10d846f04a60b0411e8771019620041fa87bb02ea4d1c00983230242028427d875b122a08ae3d481ce818311e40b0847901821dc411f818d064a0fd40ba80130142068411582c104b3255c339422b802602841c7875b175a073c63784c4818311e40b08479047e0634187822b017e436c23c81a10c8e030434380130c5108ae23c846f0456094e0b0823f0436094c3cc80eb01960b02129c807047b063443f82c0845711e411f821b08de07ec134822b01d61e543cb87990f761ec4403823d114202840b0869d0e5908f6197831d06fe278c4ab8393064d08ae13481fb08f20824061871f02c20fd40e781750eb6004c050420b8ef6086a0fac2c30535078624b9612836f31b425b84b32411062e0c584b7096644920c7cf1908ed062e8ba84b5225105f63c5864304bd0476391933b03ee253a07dd085063241a2078d06506324202066c8e503f61f0a059c45510ad01fe7f882d51fe501f6389832c80f701ec8b5831922e501ee16a82ed22d901e609e968680d7424c18c909680bf017488182d521f90176176831921f5016601888c480931a2c12b4033948218c4013402f806600bcb39403f891e00fc2d3806a805f12bc019804900b2177401780152752003402e963d00be411401f85ad00f24034247806b89d601ac41a407980be17749d4800d2c7a41142d6803f272a40d4424901700321e2c03d905300f2414438b82ab023e537c351407ba06a400c38a8643209e097c11e8ce680f3123416685d50e8221c4035d37907c1017e2ee93a9001a58f49ca805e80bb00bc0198059009201749ca80150b26017e01281e524e901762ee939510921e2c02e87150986164c02f814304d6063caa486df0776253c09b80b280bf1e2c7138e250bba4ea400b939500be215c294847a80bf400c1e9825f02c5017681a90172006575482988ef059a017c38b94f7023a081c121864326c201ea024c0590066016c2d9805d02f2012202fc3af09ba034417f829e80bb59cc019404980b60124255926280930124950865680b300cc2ee86492ce6)))) (q (q (ReplayFast.packedGroup 6 0x15c0c4c64f01ed01de0cf819906fe488c010898f027e06240aa960904ae074c06c80c700ee085c6c3407780ee459a0c4c00d0332488c0258021069e263c09f835702b60624709864f005d062600683eb033e12bc02b83ff0152031c045810580f24054833856f210502ce60880798dfe00fa025c13f00f202cc2a5819d0956006c21585650db6528c0e793a900960034b0481b3024502ce03c80eb020901e69118021069e263c09f83a1063e067c03c847f04da0f149248cf5272a219c27e84a3094e1a5c67b407980f20c7c1d0823f055609b4317924920a24b2c9ca82e3258d01e618f8749047e0aac136862f258e0b7c965405d860a0b7c106905c807f25f4141804280470c1410690668043263c01f80eb00460c6c18f8020804700fc4c7805d0436020408b823f00461a8a02ec03f01d6263c09f805d272a133ca5d86d30db613f403c8c1306f6126a02ec03f027e250417d86d30db60174a5d84fd1826263c03cc13f297613f4369847f047e0b849d081b50949017609f82fb0db61b4c1a98941131e1d240ad811b093e01e4394827110ad00fe4c7813f0a9600fc02e946529761b4c36d939527520034035815b023625040e68079aba64e84365406b88fe0554044405d807e263c09f805d06364f8ca97945100d6133c0d5805680d71a8c295952f27c6152c9ca806b099a345c241893126f501ae9d480170a561ca406e83450165017601f898f027e056c0ce884700ba015c9ca82fb0db64ea4b0482b10d95017602e806b0c9210aa035d395275a177417d96090da607644e2405d8a9601749ca93ad05f658249be89c480bb16c426784cb0da6271427f81ca807f152c4c7813f078e15940ac8749099e5a1c369806b007e261432481ca807f01ac09f81590e92133c36d86d32d0e06742a583c70aca054c0cc898f095e1c0c0ec81b1039a5334352818906820cfc05f85bf05ea3eec9ab803f035e08b403c94f8807f01741d890f3215643f4386803e80d704fc2a581590e92132c28985110a1e133c3699687033a054c0cc898f138a0784351827b287a0cfc1be835b017e4d5c08082531412077c11a806a83bf2d749e180c929f107661c081cc837b0c6c0a989f105720cfc0ef835a836b054c02b415195ce2b443978aee820304040fc8af48203054456a81010eb61d7c101410182a22b5410d8b15036a252c1d68b11048a04020dacb15041606d20a8c15104162a2a0a8c1f915ea06f40a88b0b0ebe13644ba8b15161a488c5724151837a07e457a876516261d7c58a815107322b920decb11037a004c58941bd962206f458a81f905b906f610d894b033a06d65728a8b02a306d454e8031043605443548b1282a307e457a8365036a086c5408ac3153a0e6c3b28b11009e07640a8416b80e205aa0bfc1f9155e2adc0de81f902fe2c3455b821b0a562abc2a581990aca2a4c3af80311575082e0ce821a82ff05fc0fc8aae82ff2adc0bf81bd8eca2ae20dac199043505fe0bf8aab156e20fc26c8ab282ff2adc10d831102fe2ab435882732bca0aca0bfcab70eca1d7c26c8ab915760e645594079819208ac03c8031016a05fc57a875f035e1d6c5894079819202fc11580c100ca01e432781b480f3030403c877f0ca655d41194079845605fc01880c10c9a08d410583f3020606f4586858900f2518a105c1590416518c03990ef220607ac869420b82b2082ca0594a324ca152c2c3857b0e42158c0a694650396031a11ad3951836011c119c1bd0417017488141bd88c2440416c9108836b1dfc61090e6835f533400993c282ff067c1154143843602c41bf8324806300c4540822a81a30d640de40318062067406841018eca2c4a068c0d1018206bc080829d05ee0be46638d871b021abc4bc8d4504ba3442068c1af02020a74060810301a203242a180310a9a11bc53787c10f7e1e0c3c0817f08ca189c27c874d004e1aac25d8125036a32da080d223009e03440608547020229bc3dd8801036a339c65b830b05120ce40a141cd8a56304a080c1af198e030408040d1835e00c42a681cd0c4e1d3401386ab15ea2b0c54580d115ca0d9448a42039626090458841cd88de06bc06081cc83b3150c1ef41cd95ea2b0c068934710ca1f0455887830406040c586804f06722c420d7c19f006103460688ac28063086c102851f0182086c23783251ada01d40648031269615ac080c547036900c610d80c9018200c423782070732488c1a685570852151c1cd810105220c920d6c37709c106a62af80eb0a61057e1be942d0466194c1a885f102bd06560fd895504b503ae07581970c52065c10540f98e3a03e20afce830469028608b8022810308fc0408325014e0584050837508924f645d6830f0f660ccc3f38ca126da06a400981cc8143058411f8081051e0c941c980a10026007c1dc88030f621cb2050c75b0141041611f8786814f0414018819500b2029a082c195020a1f12018c0310e620654456821b020a0c4c17b8c1f08ae01642318325090a08fc75583970f7a06bc3d884751d4201d419a4031840e118c1158207006206540af8453115a13642aa415f84361a040d6815f0c82008c0b0415f8cb6537c08b815e835b191431e94df0046057a018c207032a0edc0af8031053906560ca9223040d065611f8731032a013c2a8951904da1a8c31781050436) (q (ReplayFast.packedGroup 6 0x2cc05480430cee19d40b9810f1bf5023615c8f9d011a02ce01f80a8811b023433a80a8811b023405986771ba501ae035803f0cee19d46e9407181ea0534038812d0469043608a810d12fa054450d8b18822b2bec54482eb15c102360468d7506223532046c30706063682038c0f502a6078410580b704e20974048823f029a07e400d8071011a02e431281150cd23e74090837d2c2104860908228811b03d405b823f0b7602349118f9d0451023630f837f03f2064c07a815303c2082c05b8271029a006c13985bb05720e240cd81890a06097411f860f011a27f44fc81410cfe0804a4e822884e716dc9c042718e4616dc0b5420b88fe082a12ec0f5029a066c2998188847f03d40a6823f003501ae03582cb075508fe07a814d0bce08d20f0c0f50336011c2dc818f833a062207ac0f5031e050cb11418f81ea02dc0cd81e10c9610cc0a1801d04561324937813d027e063c00a41e181ea02dc0a1801d0d2a49bc0ad813f047e1b2a07ac1230c9603d42fd805a83530d74106830520a903d60fc8193024618f42d7837f031a03d40d4861b138e012a0d4c1230c9607e413840f58246050c31e864b0b5e07e40c9837f018e055c4e380f50daa4e040d485fc822b04fc369801a816f06340c9837f033605640a781f904ba096408a80b70b5e192c0e9801b046a4e04a5981e1058609c40d4c0bf04e606a48744273a7862c4c3b28af484e302fc0eb80d903e7073402541e184b6012a0d4d0dd1fda1bfc20c40b782b2053c12e8259024616e405b80af022a07e40aa818d03260dfc0cd81f3063651fc13880bf2aae18945a695590cfa181430381e1035258541f8934d04ca09bc038427183360b0c1be848304b609fc266954903520aea0f9c159029e097412c81230b7202dc08a81f903260dfc0cd832d020e0b0c05c80bf0712181caac82db003504560ac814f04ba09640fc8155031a0dfc0cd82a1037a0c8c19481910bf6121c14594ef28fe048c05f9267269a16e433e8271017e304436386d108ba07cc58981350cf204520f9d1091fee07cc86542718d8e1b4407080e303cf3fd47f481e71fd509760ac825d0286588c091425d829e16bc439801a84b7066cb13417382e64f0c33b813484b3285c86340e5a13245e4072900884af1bfc384917c84ab066c24b416584aa0b7c0b24255a5aa0b549704245848a0b7c10692b0848b4afc16a92b28487179cb0b8036835f36446c6830d0042351a00fc1af003d09069be801e847f0b3c00f423d87a2007a11dd687003d08d6215801e806700cc00f423386d2007a117c3db003d01be037801e8457184400f40898112007a10dc3bf003d047608e801e84174cd400f417b82f6007a0e4c1c9003d081e620801e803b007400f41b38366007a102c769003d006e00d801e840736dc00f41f98b52007a0efc829003d055e0ab801e83bb234400f41d99e12007a0e9c541003d073e4d3801e839b2a0400f41bd8476007a0dac90d003d06b6354801e80cb019400f41a9acfa007a0cfd4cd003d0676a17801e8337152c00f41998a52007a0cbc54d003d064e0cf801e831b066400f41898aca007a0c3c563003d05de2b0801e82eb14ac00f4165841a4b4a0b0c2d3063241120a1c4ab003d045e2ee822e8227007c294895882131bac00f406d80da507a053c0730211015e22580568143029c12c92b0802b00540508e42814f096401290468143078c0f7903480eb0cdc0f18378803f086c1bf822b02ea01d40508161003e045c18b80211286103495f4075822605dc0b08205003e045c103873100ea0f2c20983af060e19d40a180a70c72226c9f78d4b0a0e13f4102801f022e2184956414382ee01d408981dc80eb081c08980750286179477987bd0f620dfc19287771d420cc20a1c01f0456081c398811302c201d408b8639113653ec32b8f33207a1892089c1430192007c115817700ea081408b8113062e45549ab808b2091050e0bb8075040a007c08b81650676066c0898325062e050c04580f882ef065c00f4165840e0afc050816482c30dfc00f807503190286050801e80eb01d400f4121a97e384c32d40eb81821c1200fc205003d020616992c0803f0584040801f0f0e03ac103873106d6354c3b281ad264e0b041c186ab0df102060b08121040e0204339412181d60a32040c0810d5e013c0408121030e255c12a83cd0d2617dc3918159047a02ba090c013009e22b4103836702ee081430983b910021eec1538eab024105de0bb8391071e0e340d4895729ba104a0bbc60901d616420b2c24301d6136a097c6850cf9043e097809c820b0c5c40740f9a89e205a059d2dd25da15bc8da40a9832605dc0b2407780d24b340f892ac80d74c8c18c93028097085c3b38d868047008c190402180ee012c23d8021027e23bcb43875d294601ac9ca894f021e1da203bc13f131e0084025822b00ee05643a484cf0db6054c0de819f24460d3c1e880a90166085c4cb40b3827e05643a48021131e0dcc3868d87061e09d203bc0770096158c0cf819906fe00844c7813f033a03e40aa81b50312488c25780b3275215ec36d8d1729a6031c04583e9020902ce02b926f2c463c2405941b585ca202207cc54b027e056c0da81cd0c22015c287851101f107369ca8977275106d60258189a75e06220cec07700960c6c4b493a92c86) (ReplayFast.packedGroup 6 0x176c327801d021217640ab85f10bbe010414e8159029a0bec0db831701ad010613685db0c9e0074084829d0bb2055c2f882f90966010483590710e8e0c5c5954041860a4c4c3a3808b165500f601e82d525ad00f61f982d9022900d601a92e280770ea4098835b023d00e605c82b518a900d618c92d2800300040a9823d029a0004015843f046900ae0238073086a024a014c5470209001e0218650800714040c44001829a05640a9818d095e01a4000802128fe000c00391ab23f24a0c01482cd29464b7a014c067244a48fc0d180f300e6024c02090ed0056088c3d387ab0eea1f3c04b915f298a4a8411c803525b5001e001806900e60004049804100560084a3f922502a605340c684af000e00a490f91db2186069403380f3058a04ac3d387ab0eea1f3c04b9131298a4a8411c9253006b17440e8402980020084034800328fe07c40f1812d251d001e8c781e32339000e0348001004251fc91281530632000c00380292342078c8ca4029800201a40a980210006001c1058159032612bc247802929461c82014c1af062a0c246b44007825a01a2001c069025a000418c820d00d20084a3f8153041605340ac92eb25123dec7be91af23fa061c038848f10ae1c8497786f3059a35a2000c06900e605340ac815306fe0634257843b012210e40218001000600f48d691b1000e446401480bf050208248d7859f043e4634113881110b24e1c8d9888b233500a685280e10201000e00080690872010c21d815902a60634257800322be001e14095a30ca1000e000815900d210ec96b843900864b642cd8153235605348fc80f3095e01843848361005220e415f885528fe0dc42e59282800301a421c804302d210ec0a6815306fe06342578003000e000490180f3006a4a3c16280670e1a00a201ac4af02a60534034843b0872010c0018007031a0dfc0b48001240603cc1fc807308ee0afc0a0867f012a00d48b687c700c21e9c01487072612011492781a300761dd201ac4390876052c11b865480030fe403984af0e1e0d8441a88332776021c0f8803524a2481407981eb252211dc02282bf2616088c14a84910002042a01ac59b095e1c3c1b081f110722154419808706e207ac2ba85c50072487c8f4929324ea03ccad1914300c204a40678299006a434410f80be807301cc2578477057e00e43e39207111647ca01cc03922a2052c95c4039846e28248b74007a37646f4387859b03d60d848ce883910aa0dc42e291a7141246fa001c0690872010c0b4809108760fe40398153029a0dfc0c684af007a02c4387859f06c220d49bc81eb03e2000c01c835f280a28340038045233d00e6257870f06c220e442a81eb106a1f2c01c859f06e215c42e28617041202fc85790a11116428a001c4af06c220d49bc859f2392468c8cb918724ba11dc02290ad057e4744036848d22360d7c0308003005102c6257814d0876024421c8043007a054c0589195044e204c9d581068163054c257814d0876024421c8043007a471c8e680b1239e46140b480730b7e02da058c96d0e0e02c205bd1cd0b4a0fe425788af23420b1403380b7020f1c341b040b7906a20cc9bc8087294a0d2a01ec48f0ade00f41b6883526f24eec1af85990b5a1694909810724d101a603480b701821112083c819050e071207ec3910192151c49240b7829a01a411584ff0336110c0c44069829a08ac241850f09fe133c0a9820b02b206340c9819b0042134c07e85db0312193c32180b70bee07d4a42807500d102de11584ff0336133c0c485db03fe17f401885b1183e303cb4a40b3816e0b2c05940b7816e0b7c10692f6816f02dc97f40fd829a08ac27f819b0312054c09d802109a6133c1058159031a064c9ab807b04a6054432386c91f3a03f4083810d08c24c1a0a8c0fd020e0bb494792d724060b14607870d01922bb2083c10725ed03f616a848f0632482c9718c1f01fa0b1494a413b82760b5418c91c2827746ec17691b68243066c0c4411585da4b4a086c2ed020f4b4c0f5928c80e3143c03840f58e1a485a05bc2d5261d02ce176831925e902c69b88360804702342ee85fd004605640a98d968047008401189fd0162053c00d40b19b2e051c00d40238b6216cc0118021011a51fc2da85dd033607340c680b103525954380939902c60af432284a08163066c2da85b10b660554b0a93990c8a016a046c0b1011a365c0a78234811b02c40a18043033607e40468189003a08d428084c9029e27143338acf13290236058808d028602cc05b85db0bf902de0cd80b6816707e40cd85f303fe053c0a68447016602de00e84c88167271493782b88163051c11a408d827e08d2038c19b29460892021c10101ea01c405b864b00861c8c0fc814d033619bc0c4801b046a179c243851b010606340c9860f06fe02345cf8c271b12321c1b280b1019224ca046c04f011a02a609d80b50eb61d82046cb8300d71d6c5d0404380e203d40a6801b1166054c0f0820b03f202dc0c982730572010c6958d2d0eca3442021c0f502a601c445980b703f20784105814d003609cc15c81930c1e0dfc021810d2446031a021c37f03f2064c07a815300e222cc05b81e10416053400d8273057208d42f3819b0312141428185010c96020c0c684af00d60234083922302820b0c33f816d071209bc3d6824b0186))) (q (ReplayFast.packedGroup 6 0x6ec9d780bb0c86193c08b878b009600c44b7822d01a2423a027c0230326001c1bf93af1092010c00d802100a1008e021801b000e00841bf804f000201749d688490326008c028d609065a056a027c0010245010e105811b033211fc251801b000e00840cd804303aa251c33085db0de21b7a021c19908fe128c105801b000e00840cd804f0086000439486f1004a14640a3888d0429013e105823b0292015a021c20b0236006c0cc847f09462dac0038021033649949d48025002e04f44e18251287200be4678856803704040098007003600040c98147005e212402181990e1611fc0da8947094d010e0cd95c70bee001c014800301ed00be0a7872127be3c6402b91350d95006e000801b005200ba00dc01b02b6066c009800703321c2ca32847f023a52ec08c93950226251c365402f8036064c0c6815b033606441bf804f000e0084381802f0bee000c02d80f70c864eb4a3f80bb2c1205f402183b502bd010e9968014800717c43278003016100be390872300ae5a04a2d86ca803705540de8029031a006a014c0070086588c324864d00d9006e003832b0652066c0c8800b00521c542f885f70036085405880b90c863af469b802e8053001c0aa81bd00420cac194830103360644027806706fe004c045805100524e5423b96a900ad01466c489bf00a22d0c5dd8b7f0a92279a028cd2d175a374a014c0670e6a0144014838b04c6014c3b080f91705014e13482a900e20e12014c0671b1600a40558761006e03b43ca87970f761ec404e89b6806f030c01b8926805303e40148b3680a326fc3ad83b9100e1e6407680ef01861de405580b5006f0b1c13480cc800f066c0608233000e04041bf8043031a00040a78259028608d400d83fb006e17ec075844f03221c4c431865124de568c01dcc110da21b1c1e080e101c61ccc04f82c7017e079a01bc007029e030411a81210a02064c0a1800104b206340218101046600ec02581cd2446096c06c892723be00dc02985f900a1014e060812324de1b4201dc233032607cc01d404d8eb61d9461f403b8002001c0a78101032603040aa8143031a010c01d80c1046a006c06081210a02307c06c81f901a201340298123024e01e612b8c2480a703040fc85f900a2012a026c0c10cb6445c21989c50922123c95d403b800e0404060830103f20dfc1c88a6f0f7620044e783b8806f030432d86570bf21682003c0c1000e000401b844707f600ec5ac85f90bf606340fc8043032601340e6812101b21404028810101a205c489f81e9200501460e6864504de3af44e3404d8182001c2fd81f90326012a01dc0c10326001c2fd81f92446012a01bc0070bf203042fd81430002063421983f124de0234006804d0e3a04fc5ac81f90d464d3450880790202039407180e11ff1001e000818d0182066c0578123000e056c09f84bf006e00ec02989bb0d9500de06080af098e12fc09181f9033616f42e083e3125a00dc15c803f1376304201dc19b0182063a003c0c10002048c01d801d000d00ee2d5892c800f051c0cd84cd00020304091814300a2431c1f8857d0256488c01d80070c76093c06080430cb5001e06080068077488c021837f007611f2095c0010182048c0a1926f13fa073436c86ca824f16f406089cd035619849c0897303f21b7208ac6ff0e12442a031c115015e0024091840703261ba41bf8055053a598c156804d0bc6585ca978157033e0c6c0938129016a018c1104129a1b23fec0f6910c824f1ab40934115815e048c203819324de1ba401b96630b7a16ac156871d0ace090c2f1952f031a067c0ef86590702070c689850d14ce09ba086c22d00c9012602482408217120433082068147011c2c493f907da1a4c0514109918640aa083c81504d209941c489b2820b406418c901e804b041416980251f25041671c83191c5903ce80f908520b60b9c37040b7856e0ae41be9484812705d44c2400b816e0bcc05b809300160c1498840d7846217fc0bf40b78016024c83782df20f1002e04982c90126068404980b7001645fc0c991350c9e09dc118831c819f02d4031c75f0ec1002e8bf80b70126002c17991048017002c0fb80b701261c4438a86e905e64714972931d052a0dfc8bf864f226a498c11880ce801702dc179809301ae014c0319263033206d40e084b7241a002c3c99297029e07a497240d7816e0bcc049806324c606640da81c1096e483492c81e503de4a5c92192e4819f4f0c3858134816f024c164864f2099024e04983d7053e024c05b864f004a413205bc20d004a41e2058c645007207d41374093812602dc058800b010e4c1418293010c9e4ada043c8e90336021c0d9800f001a4ea430a857b07d2125c10240b79f8e3e642d985948163024c831907f0b66177416b83ec81270b4c0499062812f16f472283ed001e0034474861504a902562f394b7010e4ea400681b2812717b489a93950781021e17f9344810322b40ba81c080e701cc83a82ed210901ce17982d3263501c69ca8194807b00f41798080807b411c176904a806b00f401a406d82c24ad4012904a80d3498c1f4858907d615ec16b80ae80cf0c5c080405d80ba0c9a030c193053901062ed826d0c9e0074084829d008201840db931705e6053483e40618082176c10682df060a4bf45319074808b09a40b1404184da) (q (ReplayFast.packedGroup 6 0x4d5c05040178006000402c800b0c92190c3279673004606340128017039a097c1ec85df278617f403f8211029a060a012c0d902c60cba011c0010006002cb39864f0106028200bd5ab017e07ec0dc8c8b1449002e00080590016005ca058403296e0774a4780bb0046064c17c802501160402012c1851b0e007c10b40238002005c474940b053a09b403640178002018400b800b000201640c6802305f2094c074935700be01ec02293c28047008c00b800b0002011c89a83ed0b7a08440a6815302b2015404d806f05720e7c1498d2a80470634011800b0006094c3238197004e09b4018801702b2303c01a4023800600c40cb818d002e002c0008047226a0fb42de814d02a605640118647079e055a011c2b913ba105c03b8219052e2fba00bc001002e0a74136803c802f040c080800300ae44d40058001011600a4360905720da00f43238177029e0a1400b86ab00ae44d41088cf707d2042c36e85e90052241c17684b505e603ca005c0010016008c3908723296e015c89a884702b63c6436540238016000400988ad06560ca4191802300ae21d420194b703ba1004a47800d0af607140c6802b096e03ec0458025024a55f2015c10505a60ba2012cae115de1d6c578402386460ca4195800b0002004c456913511d2008c38c802b07da15ec3a181cd03b60092015c719226a00340428025804a00a63678108804b0bb425a82f3029e407a011c8e900fa16f41f6818d1a2606041768181002f01cc16984b72035002e0ac87230016011ca65400b80060004a05818d03264f5c390805901d24d5c03d800b002e193402f802307b23eec012810101962f62012c013013e00c43bc875b006e2afa011c22d0192040200bc0012816094a005c64704a5000e000800b002e028c0ac800301660bf439040038016005c0ac80a300024cac0b285f702a605340098193053a008c325829b0006163403381b707861c441518967077a02dc39982951b120c2468640038c9617dc2f880b10a12000a011c00b002e028c000932b0489005e00580170002064cb39805d031a007402c806927f207dc89a82030e16081c9a6850d0d0a1c5c38880670e3a344c50880218bee17c43a8801328d60bbc1ea88d9020e098200bc001004202ba005c001002e05640059673004323a4091400b802e056402e80af0016065c0c4819924c5002e00b8159015e01740008193053a498c033800a802f064c0338023002e52cc015800110ea100c200948f001a15ec0ad83ef023612640898a04802f000414e8023031a005c01080ae802f00049fc94a9001e003438e85db0bbe17640208d1319e6034c00b820e80470634000829d042602cc02e8165029a054c0db85db0bfa16c40498d9709520ef401f8315132d00860a9801d0435006e3ad8926802f0be40b1400b82aa053c0db8007821609f2000c37f0016001c00b8001039a008c0c983eb001a588c931858904de03dc8c986528003002c00380171c8a498c000802107d2006c4fe8054802f000400d802903260404012802d019e005a016c729009500960148143031a002c00391350036066c39586f100620434ac69399004a26440438349067e0b8411d814f2cd1005e0038029017e050c23f80010016006c010819b00ca0094017946503aa053c07a40018036005c01493c3000100a60cc814308fe002c0039135003600840cd81fd0052081c10281470af6132ca3282512752025405d8345111100a60cd847f033207f40a19135108e16f40448179001e22241a283470792025c0b383550391000600b8143031a006c05f8065004a00a40008031184900060058007108e11fc00d8021033600040178251029e00b2000c0070016000489a819b008500a60058007108e000423f9135003600840cd8581005200bc021d4650ae607540a793950d9500be4238089001e55242c285e70bb6115424b8e6505da39b2014c00b00361bc41708990804b064c23f81990016001c00d80210336081c102949b03ee051c2bf857b0ca6519436f81cd04dd005e0058007226a006c2c492631c8a4d14978962303b2005c01193c3004a00a41d99615007d00a6011939b00ca01a2012cff905a6442a011d62325e244d4154869b2736191c03440178016001c722962303b20fa42bd83eb001a498c2c491350036008400b93c3121e0634204803f1821005e003800b07d215ec1f5800d2752001c010800b07d2006c4fe8e452c4607642bd92f10b12066c0ff8139029e590c01f91111ff21044883400b800e002c00b800100ae4e5401181750326067c021801b005201b439d937b0482191ca97833f06860af4132826e802f006c021804d2c2e002c01180070002061c02b802500da4ea43238017027a013c395825b132200bc34f404f8086006c02680070046002c000806d0c8e064c0108e8b018e022c07880fb0de61d1c6f3404d8002001c005802300da006c1368647004a015c010818d030e013446e90050bce215c9d4801708aa163436f81cd006225bc0688078809b11bc0ab8055018e022c6c380fd009a30f2005c00100461924021801b0336013c0c3800b130a1cec0e586630cc21322005c04f0086006c0cd800b0b6227144d0869e8017001c00d80230c92013c005833d0e661bfc6f2404f800e008c1bf93af0176177432786490036064c0c6804f0482) (ReplayFast.packedGroup 6 0xc00285fb01820004003844f1126576a003c003000a17ec009818d02020dfc0608001001205641918329054251fc89e80070afe15ec2de85b9080a00ea003c00b00060304002800902b20a841f88007039e03ac09782ae801700140048329000605642fd8013018200047db83e50b0e27340884007800a0024194913d000603040ac82a1064651fc0a780070bf6004c0c68193002a04041bf8001045e0fc40e7807d0d0a003413482b500161942006c0d9001a1b42005d47f017e557c20286d10d8e038c07081848013000c00285fb0026064c1bf80c1000224b439093d70b7a05ac00482a1110605a4117819d0312142c007800b1f760924489949d04d24f941c4400fa7ca5222005c0050006030449685bd0bf60024441822f05420534041816b0e4219bc9eb8007031a064c00a81010002002c06c8099001a0a94099400d80361de2005c007000600142fd8013031a064c080837f0182000413482b50ca2183caaf86e711b20ea413280c30152002c5a2875b166d002e0358b8d0ec2043a004c005000617ec496872106fe000400484350bce4f7c9c6815b003203143654007800e000c00285fb0026064c1bf80c1000236241c8800d001e1eec40089e300162dca007c101032600140098d8914de001a006c193020200140098d89000e0d9453780070722000c00285fb0026030400087bb1002278c2c783b91a5a358c180897926a614dc49685850559002e4bc83290015001e0c680050026309a002c18d0006030400281ad000e309c0038003018200140d68de5000e000c00280c1035a0dfc5cf800d000e00140cb80030182062428d81ad039a0054080819319d2150c135836304cd00360038003000a03040d681931b11001e0028193000e361c001819703a600540c984d91b01001e3b2837f173a0d9c00a80070a86000c002819703a607340808dd119ce1df413c815d190a1ef43dd83010f62200478593d901fe34ac1be858f1ac232ac0194007831a001c3b28c24800f06340c98c08800b064c0c680051812001c0028003032604041bf80c1001a1d8c0078d89033e00743b08c6b043a0dbc3de87b10faa1f94a93816f05e203fc41f82071a2219bc667400f8326362a006c19306fe00145c14007800a064c6c340058202085c0cf837f14fa06340078011000e001418083b910021eec5378c24800f0dfc00f4005800a020c080800f031a3094064810f1bcd001600b80030326040410b819f001e03040ef8509031a0dfc00080af0bf217cc00680bf278600840a38007004a001406c81c68043000c00a837f033e02fc0608447015e0e940ad864b0b560762008c39114c9003610b8003002e03040578447001a17cc02485f9001e067c0c6810106fe02fc1f8934d0e3a02f478c8011061e2fba008c0150202085c0cf800f06fe4f0c05f80c9213612cc84a400d800617e40cf8175031a064c080837f0182000405f83f1002200349a6871d03ae0514325826f0752076406d81ca802f085c00b80030182077c000817b004252cc24986ca8043000c060821703be14240cf819302020dfc000802102462104a9685f9141e1a640248019001a59840eb815b0c9609bc08f81370071008600180c1042e077c0bd8193002a04040cf800f0a120dfc53e801d031a0004041808f0122054c0a6843b014e224c32c82fb04de26fc05f93c30042030c3d687a11191008607387950f321eec4038ed5181e0ee200bc19f02ea000c06095f3169a090402494771081003e0018217033e00843af80c103be14240c6837f0002003c9a6943b016a005c2028023062a17e4002858d004e1bfc37990f707ba43e2013c1590eaa069c0e74017833e000c0c6934d06fe50ec06085f3123a03d41268159139a1bcc094400f8006085c0cf80210ebe03040ef8509003a064c1bf8017004602fc05a87ad01ea05640aa814f024602bc00783a707fa2582011c003042e067c010875f0182077c28480011f6e3c0c01185bd000a1a241f84023800603040008f031f6e067c1bf81d92c6e02fc05a81cf01e9005e0018217033e008406081df0a1205d400085f90be600142c6801700461b841ee80dd075207641a1863d0c960982011c0030182077c28485f90be6001401180258b1a069c9c983410b15008e0c68015020213640648c1e802f05d400a8001002e192c32281d926f60f7419f834304ca00240c5814f0de61c348b440178dfe1bcc00b915a80431d7c0c681010326000451380d904de1bfc38486f322b6455c00bc3dd22b900560008060801f000c06081230002018c0938114801706fc4964005836200e2001c0030002002c3248081002e000c005800527f2003c931818d001a035432786492c4244d48bf801114c607dc000967300b2008c4bc8193004a05141688323002a3c64010402582b61c540c140238206035a00bc003001600149fc800f031a003406a864f22fe298c00096730206037c8a9400585f20004001800b2ce6193c02c800501d20282002c003002e008c00585f1000259cc32786430c92001405080ad0462054c0ac824702be0df4348400581420564b41948500ea0012011c00b0bee17c40c68003000259cc32786430046097c050814d02b23e741d480a4802f06340008003001659cc32780170047)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40065 : (runProg 6 (evenMask 217) (s40065,get4 s40065 0) p40065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h24 h38 h39 h44 h64 h72 h76 h80 h102 h103 h108 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40065 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,Z6735,(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),(R (R Z4555 u38 38) u102 102),Z7353,(R u93 Z1082 93)⟩,⟨(R Z1812 u103 103),Z5255,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2682 49),Z5856,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z139,Z3874,Z6870,Z139⟩,⟨(R u93 Z1292 93),Z4732,(R Z7576 u24 24),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),(R (R Z5475 u38 38) u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2972,Z6113,Z2972,Z2972⟩⟩,⟨⟨Z465,Z4187,Z6997,Z465⟩,⟨Z1413,(R (R (R Z4859 u38 38) u72 72) u102 102),Z7743,Z1413⟩,⟨(R u109 Z2315 109),Z5580,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3065 64),Z6349,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z741,Z4402,(R Z7176 u24 24),Z741⟩,⟨(R u93 Z1533 93),Z5137,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R (R Z5718 u38 38) u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3333,Z6516,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,Z6775,(R u65 Z29 65)⟩,⟨Z1134,(R (R Z4596 u38 38) u102 102),Z7492,Z1134⟩,⟨Z1830,(R (R Z5279 u38 38) u102 102),Z1830,Z1830⟩,⟨(R u120 Z2775 120),Z5978,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3995 u72 72),Z6904,(R u65 Z226 65)⟩,⟨Z1337,(R Z4779 u72 72),Z7625,Z1337⟩,⟨Z2182,Z5506,Z2182,Z2182⟩,⟨Z2994,Z6146,Z2994,Z2994⟩⟩,⟨⟨Z512,(R (R Z4219 u38 38) u102 102),(R Z7056 u24 24),Z512⟩,⟨Z1446,(R Z4893 u72 72),Z7794,Z1446⟩,⟨(R u45 Z2333 45),Z5615,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6390,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4443,Z7221,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1580 93),(R (R Z5164 u38 38) u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),Z5750,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3417,Z6562,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,Z6815,(R u65 Z62 65)⟩,⟨(R Z1170 u24 24),Z4650,Z7513,(R Z1170 u24 24)⟩,⟨Z1860,Z5312,Z1860,Z1860⟩,⟨(R u120 Z2870 120),Z6014,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4024 u72 72),Z6948,(R (R Z299 u72 72) u102 102)⟩,⟨Z1362,(R Z4816 u72 72),(R Z7654 u24 24),Z1362⟩,⟨Z2231,Z5530,Z2231,Z2231⟩,⟨Z3029,Z6194,Z3029,Z3029⟩⟩,⟨⟨Z554,Z4314,Z7096,Z554⟩,⟨(R u93 Z1485 93),Z5070,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),Z5651,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3208 u128 128),Z6432,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z931 u84 84),Z4490,Z7257,(R Z931 u84 84)⟩,⟨(R u80 Z1646 80),Z5210,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2558 113),Z5780,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3464,Z6620,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,Z6842,(R u1 Z99 1)⟩,⟨Z1198,Z4690,Z7541,Z1198⟩,⟨(R u39 Z1996 39),(R (R Z5445 u38 38) u102 102),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2921 113),Z6060,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z357,Z4134,(R Z6974 u24 24),Z357⟩,⟨Z1393,(R Z4838 u72 72),Z7697,Z1393⟩,⟨(R u44 Z2253 44),(R (R Z5552 u38 38) u102 102),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3048,(R Z6246 u24 24),Z3048,Z3048⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4360,Z7120,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),Z5110,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2470 80),(R (R Z5677 u38 38) u102 102),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 Z3274 64),(R Z6476 u24 24),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z988,Z4527,Z7314,Z988⟩,⟨(R Z1737 u38 38),Z5232,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2612 113),(R (R Z5809 u38 38) u102 102),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3540,Z6692,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3618,Z6745,(R u1 Z16 1)⟩,⟨Z1095,Z4565,Z7362,Z1095⟩,⟨(R Z1817 u103 103),(R (R Z5259 u38 38) u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2719 113),Z5867,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z154,Z3880,Z6879,Z154⟩,⟨Z1309,(R Z4757 u72 72),Z7582,Z1309⟩,⟨Z2136,(R (R Z5480 u38 38) u102 102),Z2136,Z2136⟩,⟨Z2978,Z6118,Z2978,Z2978⟩⟩,⟨⟨(R Z481 u12 12),Z4198,Z7023,(R Z481 u12 12)⟩,⟨(R u20 Z1418 20),(R Z4866 u72 72),Z7756,(R u20 Z1418 20)⟩,⟨(R u109 Z2319 109),Z5593,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6357,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4415,Z7202,(R Z748 u16 16)⟩,⟨Z1552,Z5145,Z1552,Z1552⟩,⟨(R u113 Z2513 113),(R (R Z5723 u38 38) u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3351,Z6528,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,Z6796,(R u65 Z34 65)⟩,⟨Z1140,(R (R Z4603 u38 38) u102 102),Z7498,Z1140⟩,⟨Z1834,(R (R Z5284 u38 38) u102 102),Z1834,Z1834⟩,⟨(R u39 Z2803 39),Z5986,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z244,(R Z4001 u72 72),Z6909,Z244⟩,⟨Z1348,(R Z4799 u72 72),(R Z7637 u24 24),Z1348⟩,⟨(R Z2186 u108 108),(R (R Z5512 u38 38) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2998,Z6156,Z2998,Z2998⟩⟩,⟨⟨(R Z534 u12 12),Z4232,Z7066,(R Z534 u12 12)⟩,⟨(R u76 Z1455 76),(R Z4901 u72 72),Z7840,(R u76 Z1455 76)⟩,⟨(R u109 Z2356 109),(R (R Z5620 u38 38) u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6404 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4452,(R Z7229 u24 24),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),Z5177,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),(R (R Z5755 u38 38) u102 102),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3427,Z6579,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R Z6821 u24 24),(R u65 Z66 65)⟩,⟨Z1175,Z4662,Z7520,Z1175⟩,⟨Z1867,Z5425,Z1867,Z1867⟩,⟨(R u120 Z2878 120),Z6022,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4030 u72 72),Z6953,(R u39 Z309 39)⟩,⟨Z1370,(R Z4821 u72 72),(R Z7658 u24 24),Z1370⟩,⟨(R Z2236 u108 108),Z5535,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3033,Z6204,Z3033,Z3033⟩⟩,⟨⟨(R u76 Z593 76),Z4326,Z7102,(R u76 Z593 76)⟩,⟨(R u93 Z1489 93),(R (R Z5093 u38 38) u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),Z5658,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3237,Z6440,Z3237,Z3237⟩⟩,⟨⟨Z936,Z4496,Z7267,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5216,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),Z5787,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3498,Z6658,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3843,Z6846,(R u1 Z103 1)⟩,⟨(R u120 Z1231 120),Z4703,Z7552,(R u120 Z1231 120)⟩,⟨(R u39 Z2001 39),Z5452,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2934 113),Z6070,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4146,(R Z6979 u24 24),(R Z375 u16 16)⟩,⟨Z1400,(R Z4843 u72 72),Z7703,Z1400⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R Z5557 u38 38) u102 102),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3052,Z6254,Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4367,Z7126,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5118 u38 38) u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2491 49),Z5690,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 Z3283 64),(R Z6484 u24 24),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u20 Z997 20),Z4534,Z7322,(R u20 Z997 20)⟩,⟨(R Z1759 u102 102),(R (R Z5238 u38 38) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2616 113),(R (R Z5816 u38 38) u102 102),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3572,Z6717,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z6756,(R u65 Z21 65)⟩,⟨(R Z1118 u24 24),Z4578,Z7375,(R Z1118 u24 24)⟩,⟨Z1821,Z5266,Z1821,Z1821⟩,⟨Z2743,Z5956,Z2743,Z2743⟩⟩,⟨⟨(R u76 Z182 76),Z3886,Z6890,(R u76 Z182 76)⟩,⟨Z1321,(R Z4767 u72 72),Z7592,Z1321⟩,⟨(R u44 Z2152 44),Z5492,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2985,(R Z6124 u24 24),Z2985,Z2985⟩⟩,⟨⟨(R u76 Z496 76),Z4206,Z7034,(R u76 Z496 76)⟩,⟨Z1426,(R (R (R Z4873 u38 38) u72 72) u102 102),Z7771,Z1426⟩,⟨(R u109 Z2323 109),(R (R Z5599 u38 38) u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3080,Z6366,Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4420,Z7206,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1556 29),Z5151,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),Z5735,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3361,Z6540,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,Z6801,(R u1 Z38 1)⟩,⟨Z1144,(R (R Z4612 u38 38) u102 102),(R Z7503 u24 24),Z1144⟩,⟨Z1845,Z5298,Z1845,Z1845⟩,⟨(R u120 Z2815 120),Z5994,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z261,(R Z4006 u72 72),Z6918,Z261⟩,⟨Z1353,(R (R (R Z4804 u38 38) u72 72) u102 102),(R Z7643 u24 24),Z1353⟩,⟨(R u44 Z2193 44),Z5519,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3009,Z6172,Z3009,Z3009⟩⟩,⟨⟨(R u76 Z541 76),Z4243,Z7085,(R u76 Z541 76)⟩,⟨(R u29 Z1470 29),Z5059,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2365 109),Z5633,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3158,Z6412,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4463,Z7243,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),Z5184,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2550 113),(R (R Z5760 u38 38) u102 102),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3452,Z6588,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R Z6826 u24 24),(R u65 Z70 65)⟩,⟨Z1184,Z4667,Z7526,Z1184⟩,⟨Z1871,Z5430,Z1871,Z1871⟩,⟨(R (R u120 Z2887 120) u128 128),Z6034,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4042 u72 72),Z6961,(R u39 Z320 39)⟩,⟨Z1382,(R Z4826 u72 72),(R Z7683 u24 24),Z1382⟩,⟨(R Z2240 u108 108),Z5540,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3038,Z6216,Z3038,Z3038⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4336 u38 38) u102 102),(R Z7108 u24 24),(R u76 Z599 76)⟩,⟨(R u93 Z1493 93),Z5099,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),(R (R Z5663 u38 38) u102 102),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3260 u128 128),(R Z6456 u24 24),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z962,Z4510,Z7284,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5221,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z5799 u38 38) u102 102),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3506,Z6666,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3852,Z6852,(R u65 Z117 65)⟩,⟨Z1254,Z4722,Z7564,Z1254⟩,⟨(R u39 Z2037 39),Z5459,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2947,Z6082,Z2947,Z2947⟩⟩,⟨⟨Z406,(R (R Z4155 u38 38) u102 102),Z6984,Z406⟩,⟨Z1404,(R Z4848 u72 72),Z7725,Z1404⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5569,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u64 Z3057 64),Z6272,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4378,Z7137,(R Z694 u16 16)⟩,⟨(R u29 Z1509 29),Z5124,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2495 49),Z5700,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3318,Z6496,Z3318,Z3318⟩⟩,⟨⟨(R u20 Z1004 20),Z4544,(R Z7332 u24 24),(R u20 Z1004 20)⟩,⟨(R Z1763 u102 102),Z5245,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 Z2659 120),Z5844,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3582,Z6721,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,Z6769,(R u65 Z25 65)⟩,⟨Z1127,Z4588,Z7395,Z1127⟩,⟨(R u44 Z1826 44),Z5272,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u120 Z2762 120),Z5964,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3982 u72 72),Z6898,(R u1 Z201 1)⟩,⟨Z1328,(R Z4773 u72 72),Z7606,Z1328⟩,⟨Z2171,Z5498,Z2171,Z2171⟩,⟨Z2989,Z6132,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z500 76),Z4211,Z7042,(R u76 Z500 76)⟩,⟨Z1440,(R Z4886 u72 72),Z7782,Z1440⟩,⟨(R u109 Z2328 109),Z5606,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6372,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4434 u38 38) u102 102),(R Z7215 u24 24),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1566 29),(R (R Z5159 u38 38) u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,Z5740,Z2522,Z2522⟩,⟨Z3395,Z6552,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3730,Z6809,(R u1 Z42 1)⟩,⟨Z1148,(R (R Z4618 u38 38) u102 102),(R Z7508 u24 24),Z1148⟩,⟨Z1851,Z5305,Z1851,Z1851⟩,⟨(R u120 Z2822 120),Z6006,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4015 u38 38) u72 72) u102 102),Z6924,(R Z294 u72 72)⟩,⟨Z1357,(R Z4811 u72 72),(R Z7648 u24 24),Z1357⟩,⟨Z2209,Z5525,Z2209,Z2209⟩,⟨Z3023,(R Z6186 u24 24),Z3023,Z3023⟩⟩,⟨⟨(R u76 Z545 76),Z4248,Z7091,(R u76 Z545 76)⟩,⟨(R u29 Z1477 29),(R (R Z5064 u38 38) u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5644,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3202,Z6420,Z3202,Z3202⟩⟩,⟨⟨Z926,Z4471,Z7249,Z926⟩,⟨(R (R Z1627 u16 16) u24 24),Z5191,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2554 113),Z5772,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3458,Z6608,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,Z6831,(R u1 Z89 1)⟩,⟨Z1193,Z4683,Z7534,Z1193⟩,⟨(R u39 Z1983 39),Z5438,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u120 Z2891 120) u128 128),Z6052,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4048 u72 72),Z6969,(R (R Z350 u72 72) u103 103)⟩,⟨Z1389,(R Z4833 u72 72),Z7692,Z1389⟩,⟨(R u44 Z2245 44),Z5545,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3044,Z6226,Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4347,(R Z7113 u24 24),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1497 93),Z5105,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 Z2440 44),Z5671,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u64 Z3267 64),(R Z6464 u24 24),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4518 u38 38) u102 102),Z7309,(R Z983 u84 84)⟩,⟨(R Z1733 u38 38),(R (R Z5226 u38 38) u102 102),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2602 113),(R (R Z5804 u38 38) u102 102),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3533,Z6678,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3857,Z6858,(R u65 Z127 65)⟩,⟨(R u29 Z1267 29),Z4728,(R Z7570 u24 24),(R u29 Z1267 29)⟩,⟨(R u120 Z2073 120),(R (R Z5464 u38 38) u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2965,Z6094,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),Z4172,Z6990,(R u65 Z441 65)⟩,⟨Z1409,(R Z4854 u72 72),Z7736,Z1409⟩,⟨(R u45 Z2306 45),Z5574,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3061,Z6282,Z3061,Z3061⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4386 u38 38) u102 102),Z7149,(R u80 Z711 80)⟩,⟨(R u93 Z1529 93),Z5132,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),Z5707,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3324,Z6504,Z3324,Z3324⟩⟩,⟨⟨(R u29 Z1044 29),Z4551,Z7343,(R u29 Z1044 29)⟩,⟨Z1799,(R (R Z5249 u38 38) u102 102),Z1799,Z1799⟩,⟨(R u120 Z2666 120),Z5851,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3594,Z6728,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R Z6736 u24 24),(R u1 Z5 1)⟩,⟨(R u93 Z1083 93),(R (R Z4556 u38 38) u102 102),Z7356,(R u93 Z1083 93)⟩,⟨(R Z1813 u103 103),Z5256,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2708 113),Z5860,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z141,Z3875,Z6871,Z141⟩,⟨(R u93 Z1293 93),(R Z4751 u72 72),Z7578,(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),(R (R Z5476 u38 38) u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2973,Z6114,Z2973,Z2973⟩⟩,⟨⟨Z476,Z4188,Z7003,Z476⟩,⟨Z1414,(R Z4861 u72 72),Z7745,Z1414⟩,⟨(R u109 Z2316 109),Z5584,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 Z3066 44),Z6350,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z745 u16 16),Z4404,Z7180,(R Z745 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5139 u38 38) u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),(R (R Z5719 u38 38) u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3335,Z6518,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,Z6793,(R u65 Z30 65)⟩,⟨Z1135,(R (R Z4598 u38 38) u102 102),Z7493,Z1135⟩,⟨Z1831,(R (R Z5280 u38 38) u102 102),Z1831,Z1831⟩,⟨Z2778,Z5980,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z227 65),(R Z3996 u72 72),(R Z6905 u24 24),(R u65 Z227 65)⟩,⟨Z1342,(R Z4781 u72 72),(R Z7633 u24 24),Z1342⟩,⟨(R Z2183 u108 108),Z5507,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2995,Z6148,Z2995,Z2995⟩⟩,⟨⟨Z524,Z4227,Z7057,Z524⟩,⟨(R u76 Z1449 76),(R Z4895 u72 72),Z7805,(R u76 Z1449 76)⟩,⟨(R u45 Z2335 45),Z5616,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6394,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4444,Z7222,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),Z5173,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),Z5751,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3418,Z6564,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R Z6818 u24 24),(R u65 Z63 65)⟩,⟨(R Z1171 u24 24),Z4651,Z7514,(R Z1171 u24 24)⟩,⟨Z1863,Z5419,Z1863,Z1863⟩,⟨(R u120 Z2872 120),Z6016,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z300,(R Z4026 u72 72),Z6949,Z300⟩,⟨Z1366,(R (R (R Z4817 u38 38) u72 72) u102 102),(R Z7655 u24 24),Z1366⟩,⟨Z2232,Z5531,Z2232,Z2232⟩,⟨Z3030,Z6196,Z3030,Z3030⟩⟩,⟨⟨Z557,Z4316,Z7097,Z557⟩,⟨(R u93 Z1486 93),Z5071,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z5652,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3209,Z6434,Z3209,Z3209⟩⟩,⟨⟨(R Z932 u84 84),Z4491,Z7259,(R Z932 u84 84)⟩,⟨(R u80 Z1649 80),Z5212,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2575,Z5781,Z2575,Z2575⟩,⟨Z3465,Z6624,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3824,Z6843,(R u1 Z100 1)⟩,⟨Z1199,Z4692,Z7542,Z1199⟩,⟨(R u39 Z1998 39),Z5447,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2927 113),Z6062,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z360,Z4136,(R Z6976 u24 24),Z360⟩,⟨Z1394,(R Z4839 u72 72),Z7699,Z1394⟩,⟨(R u44 Z2254 44),(R (R Z5553 u38 38) u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3049,(R Z6248 u24 24),Z3049,Z3049⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4362,Z7122,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1502 29),Z5112,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2476 80),(R (R Z5678 u38 38) u102 102),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 Z3276 64),(R Z6478 u24 24),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u20 Z991 20),Z4530,Z7318,(R u20 Z991 20)⟩,⟨Z1752,Z5233,Z1752,Z1752⟩,⟨(R u113 Z2613 113),(R (R Z5810 u38 38) u102 102),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3542,Z6696,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z6746,(R u1 Z18 1)⟩,⟨Z1114,Z4567,Z7364,Z1114⟩,⟨Z1818,Z5261,Z1818,Z1818⟩,⟨(R u113 Z2720 113),Z5868,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u20 Z160 20),Z3881,Z6887,(R u20 Z160 20)⟩,⟨Z1310,(R (R (R Z4759 u38 38) u72 72) u102 102),Z7585,Z1310⟩,⟨(R u44 Z2140 44),Z5488,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2979,Z6119,Z2979,Z2979⟩⟩,⟨⟨(R Z483 u12 12),Z4199,Z7024,(R Z483 u12 12)⟩,⟨Z1420,(R (R (R Z4869 u38 38) u72 72) u102 102),Z7760,Z1420⟩,⟨(R u109 Z2320 109),Z5595,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3070 64),Z6358,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4416,(R Z7203 u24 24),(R u80 Z755 80)⟩,⟨Z1553,Z5146,Z1553,Z1553⟩,⟨(R u113 Z2514 113),(R (R Z5724 u38 38) u102 102),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3352,Z6534,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z6797,Z35⟩,⟨Z1141,(R (R Z4604 u38 38) u102 102),Z7499,Z1141⟩,⟨(R u44 Z1835 44),Z5292,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u39 Z2806 39),Z5988,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z247,(R Z4002 u72 72),Z6911,Z247⟩,⟨Z1349,(R Z4800 u72 72),(R Z7638 u24 24),Z1349⟩,⟨Z2187,Z5514,Z2187,Z2187⟩,⟨Z2999,Z6158,Z2999,Z2999⟩⟩,⟨⟨(R Z536 u12 12),Z4234,Z7082,(R Z536 u12 12)⟩,⟨(R u76 Z1458 76),(R Z4902 u72 72),Z7844,(R u76 Z1458 76)⟩,⟨(R u109 Z2358 109),(R (R Z5622 u38 38) u102 102),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6406,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4458,Z7238,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),Z5178,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),(R (R Z5756 u38 38) u102 102),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3428,Z6580,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R Z6823 u24 24),(R u65 Z67 65)⟩,⟨Z1179,Z4663,Z7522,Z1179⟩,⟨(R Z1868 u108 108),Z5426,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2879 120),Z6024,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4032 u72 72),Z6955,(R u39 Z310 39)⟩,⟨Z1374,(R Z4823 u72 72),(R Z7664 u24 24),Z1374⟩,⟨(R Z2237 u108 108),Z5536,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3034,Z6210,Z3034,Z3034⟩⟩,⟨⟨(R u76 Z594 76),Z4330,Z7103,(R u76 Z594 76)⟩,⟨(R u93 Z1490 93),Z5095,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),Z5660,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3255,(R Z6450 u24 24),Z3255,Z3255⟩⟩,⟨⟨(R u20 Z941 20),Z4502,Z7269,(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5217,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),Z5788,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3500,Z6660,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,Z6848,(R u1 Z104 1)⟩,⟨(R u120 Z1236 120),Z4704,Z7554,(R u120 Z1236 120)⟩,⟨(R u39 Z2002 39),(R (R Z5455 u38 38) u102 102),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2939 113),Z6072,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4150,(R Z6980 u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1401,(R Z4844 u72 72),Z7706,Z1401⟩,⟨(R u44 (R Z2265 u12 12) 44),(R (R Z5558 u38 38) u102 102),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u64 Z3053 64),Z6256,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4368,Z7128,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),Z5120,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2492 49),Z5693,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 (R Z3285 u56 56) 64),(R Z6486 u24 24),(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨(R u20 Z998 20),Z4535,Z7324,(R u20 Z998 20)⟩,⟨(R Z1760 u102 102),Z5240,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2617 113),Z5838,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3574,Z6718,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,Z6758,(R u65 Z22 65)⟩,⟨(R Z1119 u24 24),Z4584,Z7383,(R Z1119 u24 24)⟩,⟨Z1822,Z5267,Z1822,Z1822⟩,⟨Z2752,Z5958,Z2752,Z2752⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3887,Z6891,(R (R Z190 u72 72) u84 84)⟩,⟨Z1322,(R Z4769 u72 72),Z7593,Z1322⟩,⟨Z2156,Z5493,Z2156,Z2156⟩,⟨Z2986,Z6126,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z497 76),Z4207,Z7039,(R u76 Z497 76)⟩,⟨(R u20 Z1428 20),(R (R (R Z4874 u38 38) u72 72) u102 102),Z7772,(R u20 Z1428 20)⟩,⟨(R u109 Z2324 109),Z5601,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3082,Z6367,Z3082,Z3082⟩⟩,⟨⟨(R u80 Z806 80),Z4422,Z7207,(R u80 Z806 80)⟩,⟨(R u29 Z1557 29),Z5152,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2518 113),Z5736,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3373,Z6546,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,Z6803,(R u1 Z39 1)⟩,⟨Z1145,(R (R Z4614 u38 38) u102 102),(R Z7504 u24 24),Z1145⟩,⟨Z1847,Z5300,Z1847,Z1847⟩,⟨(R u120 Z2817 120),Z5996,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4010 u72 72),(R Z6920 u24 24),(R Z270 u38 38)⟩,⟨Z1354,(R Z4806 u72 72),(R Z7644 u24 24),Z1354⟩,⟨(R u44 Z2197 44),Z5520,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3018,Z6178,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z542 76),Z4244,Z7086,(R u76 Z542 76)⟩,⟨(R u29 Z1473 29),Z5060,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2381 u102 102),Z5635,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u64 Z3169 64),Z6414,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z883,Z4466,Z7244,Z883⟩,⟨(R u93 Z1595 93),Z5185,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2551 113),Z5768,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3454,Z6592,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R Z6827 u24 24),(R u65 Z71 65)⟩,⟨Z1186,Z4668,Z7527,Z1186⟩,⟨(R u109 Z1917 109),(R (R Z5434 u38 38) u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R u120 Z2888 120) u128 128),Z6036,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4043 u72 72),Z6962,(R Z347 u72 72)⟩,⟨Z1383,(R Z4827 u72 72),Z7688,Z1383⟩,⟨Z2241,Z5541,Z2241,Z2241⟩,⟨Z3041,Z6220,Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4342,(R Z7109 u24 24),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1494 93),Z5100,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z5666,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3261 u128 128),(R Z6458 u24 24),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z979,Z4511,Z7285,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5223,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),(R (R Z5800 u38 38) u102 102),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3527,Z6668,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,Z6853,(R u65 Z118 65)⟩,⟨(R u29 Z1255 29),Z4723,(R Z7567 u24 24),(R u29 Z1255 29)⟩,⟨(R u39 Z2039 39),Z5461,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2958,Z6088,Z2958,Z2958⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4156 u38 38) u102 102),Z6986,(R u1 Z408 1)⟩,⟨Z1406,(R Z4849 u72 72),Z7730,Z1406⟩,⟨(R u45 Z2300 45),Z5570,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6274,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4379,Z7139,(R Z695 u16 16)⟩,⟨(R u29 Z1510 29),Z5125,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2496 49),Z5701,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3319,Z6498,Z3319,Z3319⟩⟩,⟨⟨(R u20 Z1005 20),Z4546,(R Z7333 u24 24),(R u20 Z1005 20)⟩,⟨Z1765,Z5246,Z1765,Z1765⟩,⟨(R u120 Z2660 120),Z5845,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3589,Z6722,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,Z6770,(R u65 Z26 65)⟩,⟨Z1131,(R (R Z4593 u38 38) u102 102),(R Z7489 u24 24),Z1131⟩,⟨(R u44 Z1827 44),Z5274,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u120 Z2764 120),Z5966,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z207 1),(R Z3984 u72 72),Z6899,(R u1 Z207 1)⟩,⟨Z1329,(R Z4774 u72 72),Z7618,Z1329⟩,⟨Z2179,Z5500,Z2179,Z2179⟩,⟨Z2990,Z6134,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z501 76),Z4215,Z7048,(R u76 Z501 76)⟩,⟨(R u76 Z1442 76),(R Z4887 u72 72),Z7785,(R u76 Z1442 76)⟩,⟨Z2329,(R (R Z5608 u38 38) u102 102),Z2329,Z2329⟩,⟨(R Z3100 u128 128),Z6378,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4435 u38 38) u102 102),Z7216,(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1567 29),(R (R Z5160 u38 38) u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),Z5744,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3397,Z6556,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3732,Z6810,(R u1 Z43 1)⟩,⟨Z1160,(R (R Z4619 u38 38) u102 102),(R Z7509 u24 24),Z1160⟩,⟨Z1854,Z5306,Z1854,Z1854⟩,⟨(R Z2839 u103 103),Z6008,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z4016 u38 38) u72 72) u102 102),Z6926,(R (R Z295 u72 72) u102 102)⟩,⟨Z1358,(R Z4812 u72 72),(R Z7649 u24 24),Z1358⟩,⟨Z2215,Z5526,Z2215,Z2215⟩,⟨Z3024,(R Z6188 u24 24),Z3024,Z3024⟩⟩,⟨⟨(R u76 Z546 76),Z4250,Z7092,(R u76 Z546 76)⟩,⟨(R u29 Z1479 29),Z5066,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2385 45),Z5645,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3205 u128 128),Z6426,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z927,(R (R Z4478 u38 38) u102 102),Z7251,Z927⟩,⟨(R u80 Z1638 80),Z5192,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2555 113),Z5773,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3460,Z6610,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,Z6833,(R u1 Z90 1)⟩,⟨Z1195,Z4686,Z7535,Z1195⟩,⟨(R u39 Z1984 39),Z5440,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R u120 Z2892 120) u128 128),(R Z6054 u24 24),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4122,(R Z6971 u24 24),(R (R Z351 u72 72) u103 103)⟩,⟨Z1390,(R Z4835 u72 72),Z7693,Z1390⟩,⟨(R u44 Z2247 44),Z5546,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3045,Z6238,Z3045,Z3045⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4350,(R Z7115 u24 24),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1498 93),(R (R Z5106 u38 38) u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u64 (R u44 Z2441 44) 64),(R (R Z5673 u38 38) u102 102),(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨(R u64 Z3268 64),(R Z6470 u24 24),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4519 u38 38) u102 102),Z7310,(R Z984 u84 84)⟩,⟨(R Z1734 u38 38),Z5228,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2603 113),(R (R Z5805 u38 38) u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3536,Z6680,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,Z6860,(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),Z4729,(R Z7572 u24 24),(R u93 Z1281 93)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5467,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z2967,Z6096,Z2967,Z2967⟩⟩,⟨⟨(R u65 Z446 65),Z4178,Z6992,(R u65 Z446 65)⟩,⟨Z1410,(R Z4856 u72 72),Z7738,Z1410⟩,⟨(R u45 Z2312 45),Z5575,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u44 Z3062 44),Z6284,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u80 Z712 80),Z4394,Z7150,(R u80 Z712 80)⟩,⟨(R u93 Z1530 93),Z5133,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),(R (R Z5708 u38 38) u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3325,Z6510,Z3325,Z3325⟩⟩,⟨⟨(R u93 Z1070 93),Z4552,Z7344,(R u93 Z1070 93)⟩,⟨Z1800,Z5251,Z1800,Z1800⟩,⟨(R u120 Z2671 120),Z5852,(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3595,Z6729,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3616,Z6737,(R u1 Z9 1)⟩,⟨(R u93 Z1088 93),Z4563,Z7357,(R u93 Z1088 93)⟩,⟨(R Z1814 u103 103),Z5257,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2713 113),Z5861,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u20 Z147 20),Z3878,Z6872,(R u20 Z147 20)⟩,⟨Z1304,(R Z4754 u72 72),Z7579,Z1304⟩,⟨(R u109 Z2122 109),(R (R Z5478 u38 38) u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2975,Z6115,Z2975,Z2975⟩⟩,⟨⟨Z478,Z4194,Z7004,Z478⟩,⟨(R u20 Z1415 20),(R Z4862 u72 72),Z7754,(R u20 Z1415 20)⟩,⟨(R u109 Z2317 109),Z5585,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3067,(R Z6354 u24 24),Z3067,Z3067⟩⟩,⟨⟨(R Z746 u16 16),Z4410,Z7182,(R Z746 u16 16)⟩,⟨(R u93 Z1535 93),Z5141,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),(R (R Z5720 u38 38) u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3337,Z6520,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,(R Z6794 u24 24),(R u65 Z31 65)⟩,⟨Z1137,(R (R Z4599 u38 38) u102 102),Z7495,Z1137⟩,⟨(R u44 Z1832 44),(R (R Z5282 u38 38) u102 102),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2785 u102 102),(R Z5982 u24 24),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3998 u72 72),Z6906,(R u65 Z232 65)⟩,⟨Z1344,(R Z4782 u72 72),(R Z7634 u24 24),Z1344⟩,⟨(R Z2184 u108 108),Z5508,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2996,Z6150,Z2996,Z2996⟩⟩,⟨⟨Z531,Z4229,Z7059,Z531⟩,⟨(R u76 Z1451 76),(R Z4896 u72 72),Z7810,(R u76 Z1451 76)⟩,⟨(R u45 Z2336 45),(R (R Z5618 u38 38) u102 102),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6402 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4447,(R Z7227 u24 24),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),Z5175,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2528 49),Z5752,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3422,Z6572,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R Z6819 u24 24),(R u65 Z64 65)⟩,⟨(R Z1172 u24 24),Z4652,Z7516,(R Z1172 u24 24)⟩,⟨(R Z1865 u108 108),(R (R Z5422 u38 38) u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2873 120),Z6018,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z302,(R Z4027 u72 72),Z6950,Z302⟩,⟨Z1368,(R Z4819 u72 72),(R Z7656 u24 24),Z1368⟩,⟨Z2233,Z5532,Z2233,Z2233⟩,⟨Z3031,Z6198,Z3031,Z3031⟩⟩,⟨⟨Z564,Z4318,Z7099,Z564⟩,⟨(R u93 Z1487 93),Z5072,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z5654 u38 38) u102 102),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3211,Z6436,Z3211,Z3211⟩⟩,⟨⟨(R Z933 u84 84),Z4492,Z7260,(R Z933 u84 84)⟩,⟨(R Z1654 u128 128),(R (R Z5213 u38 38) u102 102),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2576 49),Z5782,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3467,Z6654,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3825,Z6844,(R u1 Z101 1)⟩,⟨Z1200,Z4698,Z7543,Z1200⟩,⟨(R u39 Z1999 39),Z5449,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2928 113),Z6066,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z366,Z4138,(R Z6977 u24 24),Z366⟩,⟨Z1395,(R (R (R Z4840 u38 38) u72 72) u102 102),Z7700,Z1395⟩,⟨(R u44 Z2256 44),(R (R Z5554 u38 38) u102 102),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3050,Z6250,Z3050,Z3050⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4363,Z7123,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),Z5113,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z5679 u38 38) u102 102),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 Z3277 64),(R Z6480 u24 24),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u20 Z992 20),Z4531,(R Z7320 u24 24),(R u20 Z992 20)⟩,⟨Z1753,Z5234,Z1753,Z1753⟩,⟨(R u113 Z2614 113),(R (R Z5814 u38 38) u102 102),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3564,Z6704,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z6752 u24 24),(R u65 Z19 65)⟩,⟨(R Z1116 u24 24),Z4568,Z7365,(R Z1116 u24 24)⟩,⟨Z1819,Z5263,Z1819,Z1819⟩,⟨Z2731,Z5872,Z2731,Z2731⟩⟩,⟨⟨(R Z163 u12 12),Z3884,Z6888,(R Z163 u12 12)⟩,⟨Z1315,(R Z4765 u72 72),Z7588,Z1315⟩,⟨(R u44 Z2150 44),Z5489,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2983,Z6120,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z486 76),Z4200,Z7025,(R u76 Z486 76)⟩,⟨(R u20 Z1422 20),(R (R (R Z4870 u38 38) u72 72) u102 102),Z7761,(R u20 Z1422 20)⟩,⟨(R u109 Z2321 109),Z5596,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6359,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4418,Z7204,(R u80 Z758 80)⟩,⟨(R u29 Z1554 29),Z5147,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z5732,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3355,Z6535,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,Z6798,(R u1 Z36 1)⟩,⟨Z1142,(R (R Z4610 u38 38) u102 102),(R Z7501 u24 24),Z1142⟩,⟨(R u44 Z1836 44),Z5295,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u39 Z2807 39),Z5990,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z249,(R Z4003 u72 72),Z6912,Z249⟩,⟨Z1351,(R Z4801 u72 72),(R Z7640 u24 24),Z1351⟩,⟨(R Z2188 u108 108),Z5516,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3005,Z6160,Z3005,Z3005⟩⟩,⟨⟨(R Z537 u12 12),Z4236,(R Z7083 u24 24),(R Z537 u12 12)⟩,⟨(R Z1461 u84 84),(R Z4903 u72 72),Z7846,(R Z1461 u84 84)⟩,⟨(R u109 Z2361 109),(R (R Z5623 u38 38) u102 102),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6408,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4460,Z7240,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),Z5180,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2532 49),(R (R Z5758 u38 38) u102 102),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3430,Z6582,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,(R Z6824 u24 24),(R u65 Z68 65)⟩,⟨Z1180,Z4664,Z7523,Z1180⟩,⟨(R Z1869 u108 108),Z5428,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2882 120),Z6030,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z314,(R Z4038 u72 72),(R Z6959 u24 24),Z314⟩,⟨Z1380,(R Z4824 u72 72),(R Z7675 u24 24),Z1380⟩,⟨(R Z2238 u108 108),Z5537,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3035,Z6212,Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4332,Z7105,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1491 93),Z5096,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),Z5661,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3258 u128 128),(R Z6452 u24 24),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u20 Z942 20),Z4506,Z7278,(R u20 Z942 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5219,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z5796 u38 38) u102 102),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3503,Z6662,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,Z6850,(R u65 Z115 65)⟩,⟨(R u120 Z1242 120),Z4706,Z7555,(R u120 Z1242 120)⟩,⟨(R u39 Z2003 39),Z5457,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2942,Z6078,Z2942,Z2942⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4152,Z6982,(R (R Z378 u16 16) u24 24)⟩,⟨Z1402,(R Z4846 u72 72),Z7720,Z1402⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5566,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3054,Z6264,Z3054,Z3054⟩⟩,⟨⟨Z671,Z4370,Z7131,Z671⟩,⟨(R u29 Z1507 29),Z5121,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2493 49),Z5695,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u64 (R Z3286 u56 56) 64),(R Z6488 u24 24),(R u64 (R Z3286 u56 56) 64),(R u64 (R Z3286 u56 56) 64)⟩⟩,⟨⟨(R u20 Z999 20),Z4536,Z7326,(R u20 Z999 20)⟩,⟨(R Z1761 u102 102),Z5242,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2628,Z5840,Z2628,Z2628⟩,⟨Z3575,(R Z6719 u24 24),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,Z6761,(R u65 Z23 65)⟩,⟨(R Z1121 u24 24),Z4586,Z7386,(R Z1121 u24 24)⟩,⟨(R u44 Z1823 44),(R (R Z5268 u38 38) u102 102),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2755 u38 38) u56 56),Z5960,(R (R Z2755 u38 38) u56 56),(R (R Z2755 u38 38) u56 56)⟩⟩,⟨⟨Z194,Z3888,Z6892,Z194⟩,⟨Z1323,(R Z4770 u72 72),Z7599,Z1323⟩,⟨Z2161,Z5494,Z2161,Z2161⟩,⟨Z2987,Z6128,Z2987,Z2987⟩⟩,⟨⟨(R u76 Z498 76),Z4208,Z7040,(R u76 Z498 76)⟩,⟨(R u20 Z1431 20),(R (R (R Z4875 u38 38) u72 72) u102 102),Z7773,(R u20 Z1431 20)⟩,⟨(R u109 Z2325 109),Z5603,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3087,Z6368,Z3087,Z3087⟩⟩,⟨⟨(R u80 Z807 80),Z4426,Z7209,(R u80 Z807 80)⟩,⟨(R u29 Z1564 29),Z5156,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z5737,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3392,Z6548,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3726,(R Z6806 u24 24),(R u1 Z40 1)⟩,⟨Z1146,(R (R Z4615 u38 38) u102 102),(R Z7506 u24 24),Z1146⟩,⟨Z1848,Z5302,Z1848,Z1848⟩,⟨(R u120 Z2818 120),Z5998,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z281,(R Z4012 u72 72),Z6921,Z281⟩,⟨Z1355,(R Z4808 u72 72),(R Z7646 u24 24),Z1355⟩,⟨(R u44 Z2198 44),Z5521,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3020,Z6182,Z3020,Z3020⟩⟩,⟨⟨(R u76 Z543 76),Z4246,Z7087,(R u76 Z543 76)⟩,⟨(R u29 Z1474 29),Z5061,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,Z5638,Z2382,Z2382⟩,⟨(R u64 Z3173 64),Z6415,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u20 Z894 20),Z4467,Z7245,(R u20 Z894 20)⟩,⟨Z1604,Z5186,Z1604,Z1604⟩,⟨(R u113 Z2552 113),Z5769,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3455,Z6596,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z87,Z3799,Z6829,Z87⟩,⟨Z1187,Z4670,Z7531,Z1187⟩,⟨(R (R Z1920 u102 102) u103 103),Z5436,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u120 Z2889 120),Z6046,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4046 u72 72),Z6963,(R (R Z348 u72 72) u103 103)⟩,⟨Z1386,(R (R (R Z4829 u38 38) u72 72) u102 102),Z7689,Z1386⟩,⟨(R u44 Z2243 44),(R (R Z5542 u38 38) u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3042,Z6222,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4343,(R Z7110 u24 24),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1495 93),Z5101,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),Z5667,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3263,(R Z6460 u24 24),Z3263,Z3263⟩⟩,⟨⟨Z980,Z4514,Z7307,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5224,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),(R (R Z5801 u38 38) u102 102),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3528,Z6674,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3855,Z6854,(R u65 Z125 65)⟩,⟨(R u29 Z1261 29),Z4724,(R Z7568 u24 24),(R u29 Z1261 29)⟩,⟨Z2048,Z5462,Z2048,Z2048⟩,⟨Z2959,Z6090,Z2959,Z2959⟩⟩,⟨⟨(R u65 Z434 65),Z4165,Z6988,(R u65 Z434 65)⟩,⟨Z1407,(R (R (R Z4850 u38 38) u72 72) u102 102),Z7733,Z1407⟩,⟨(R u45 Z2303 45),Z5571,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3059 64),Z6276,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z696,Z4383,Z7143,Z696⟩,⟨(R u93 Z1527 93),Z5126,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2498 49),Z5705,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3320,Z6500,Z3320,Z3320⟩⟩,⟨⟨(R u20 Z1009 20),Z4547,(R Z7334 u24 24),(R u20 Z1009 20)⟩,⟨(R u39 Z1770 39),Z5247,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2662,Z5846,Z2662,Z2662⟩,⟨Z3591,Z6725,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3647,Z6771,(R u65 Z27 65)⟩,⟨Z1132,(R (R Z4594 u38 38) u102 102),Z7490,Z1132⟩,⟨Z1828,Z5275,Z1828,Z1828⟩,⟨(R u120 Z2771 120),Z5968,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z218,(R Z3990 u72 72),Z6901,Z218⟩,⟨Z1330,(R (R (R Z4775 u38 38) u72 72) u102 102),Z7620,Z1330⟩,⟨Z2180,Z5501,Z2180,Z2180⟩,⟨Z2991,Z6136,Z2991,Z2991⟩⟩,⟨⟨Z504,Z4216,Z7054,Z504⟩,⟨Z1443,(R Z4888 u72 72),Z7788,Z1443⟩,⟨(R u45 Z2330 45),Z5610,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6382,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4436 u38 38) u102 102),Z7217,(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1568 29),(R (R Z5162 u38 38) u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),Z5745,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,Z6558,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,Z6812,(R u1 Z44 1)⟩,⟨Z1167,(R (R Z4620 u38 38) u102 102),(R Z7510 u24 24),Z1167⟩,⟨Z1856,Z5310,Z1856,Z1856⟩,⟨(R u120 Z2867 120),Z6010,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4022 u72 72),Z6946,(R (R Z296 u72 72) u102 102)⟩,⟨Z1359,(R Z4814 u72 72),(R Z7650 u24 24),Z1359⟩,⟨Z2229,Z5527,Z2229,Z2229⟩,⟨Z3026,Z6190,Z3026,Z3026⟩⟩,⟨⟨(R u76 Z547 76),Z4251,Z7093,(R u76 Z547 76)⟩,⟨(R u29 Z1483 29),Z5067,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2386 45),Z5646,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3206 u128 128),Z6428,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z928,Z4486,Z7252,Z928⟩,⟨(R u80 Z1640 80),Z5208,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2556 113),Z5776,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3462,Z6612,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,Z6839,(R u1 Z91 1)⟩,⟨Z1196,Z4687,Z7537,Z1196⟩,⟨(R u39 Z1987 39),Z5441,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2893,(R Z6056 u24 24),Z2893,Z2893⟩⟩,⟨⟨(R Z352 u103 103),Z4124,(R Z6972 u24 24),(R Z352 u103 103)⟩,⟨Z1391,(R Z4836 u72 72),Z7694,Z1391⟩,⟨(R u44 Z2248 44),Z5549,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3046,Z6242,Z3046,Z3046⟩⟩,⟨⟨Z618,Z4352,(R Z7116 u24 24),Z618⟩,⟨(R u93 Z1499 93),Z5108,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u44 Z2446 44),(R (R Z5674 u38 38) u102 102),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u64 Z3270 64),(R Z6472 u24 24),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4520 u38 38) u102 102),Z7311,(R Z985 u84 84)⟩,⟨(R Z1735 u38 38),Z5229,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2604 113),(R (R Z5806 u38 38) u102 102),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3538,Z6682,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,Z6861,(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),Z4730,(R Z7573 u24 24),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),Z5468,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2969,Z6102,Z2969,Z2969⟩⟩,⟨⟨Z455,Z4180,Z6995,Z455⟩,⟨Z1411,(R Z4857 u72 72),Z7739,Z1411⟩,⟨(R u109 Z2313 109),Z5578,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3063 64),Z6286,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z722,Z4395,Z7160,Z722⟩,⟨(R u93 Z1531 93),Z5135,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z5710,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3326,Z6512,Z3326,Z3326⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4553 u38 38) u102 102),Z7347,(R u93 Z1076 93)⟩,⟨Z1801,Z5252,Z1801,Z1801⟩,⟨(R Z2678 u84 84),Z5854,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3596,Z6732,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3617,Z6742,(R u1 Z15 1)⟩,⟨Z1091,Z4564,Z7358,Z1091⟩,⟨Z1815,Z5258,Z1815,Z1815⟩,⟨(R u113 Z2714 113),Z5866,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u20 Z153 20),Z3879,Z6876,(R u20 Z153 20)⟩,⟨Z1307,(R Z4756 u72 72),Z7580,Z1307⟩,⟨Z2133,(R (R Z5479 u38 38) u102 102),Z2133,Z2133⟩,⟨Z2976,Z6116,Z2976,Z2976⟩⟩,⟨⟨(R Z480 u12 12),Z4196,Z7006,(R Z480 u12 12)⟩,⟨Z1417,(R Z4863 u72 72),Z7755,Z1417⟩,⟨(R u109 Z2318 109),Z5586,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u44 Z3068 44),(R Z6356 u24 24),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R Z747 u16 16),Z4414,Z7183,(R Z747 u16 16)⟩,⟨(R u93 Z1536 93),Z5143,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2512 113),(R (R Z5722 u38 38) u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3341,Z6524,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,Z6795,(R u65 Z32 65)⟩,⟨Z1138,(R (R Z4602 u38 38) u102 102),Z7496,Z1138⟩,⟨(R u44 Z1833 44),(R (R Z5283 u38 38) u102 102),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2787,(R Z5984 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z233 65),(R Z4000 u72 72),Z6907,(R u65 Z233 65)⟩,⟨Z1347,(R Z4783 u72 72),(R Z7635 u24 24),Z1347⟩,⟨(R Z2185 u108 108),Z5511,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2997,Z6154,Z2997,Z2997⟩⟩,⟨⟨(R Z533 u12 12),Z4231,Z7060,(R Z533 u12 12)⟩,⟨Z1452,(R Z4897 u72 72),Z7835,Z1452⟩,⟨(R u45 Z2339 45),(R (R Z5619 u38 38) u102 102),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6403 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4450,(R Z7228 u24 24),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1583 93),Z5176,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2529 49),(R (R Z5754 u38 38) u102 102),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3424,Z6578,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R Z6820 u24 24),(R u65 Z65 65)⟩,⟨(R Z1173 u24 24),Z4654,Z7519,(R Z1173 u24 24)⟩,⟨(R Z1866 u108 108),Z5424,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2876 120),Z6020,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z308,(R Z4028 u72 72),Z6951,Z308⟩,⟨Z1369,(R Z4820 u72 72),(R Z7657 u24 24),Z1369⟩,⟨Z2235,(R (R Z5533 u38 38) u102 102),Z2235,Z2235⟩,⟨Z3032,Z6200,Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4322,Z7101,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1488 93),Z5088,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5656,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R u64 Z3216 64),Z6438,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z934,Z4494,Z7266,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5215,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),Z5786,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3495,Z6656,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,Z6845,(R u1 Z102 1)⟩,⟨Z1229,Z4702,Z7544,Z1229⟩,⟨(R u39 Z2000 39),Z5451,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u113 Z2933 113),Z6068,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4142,(R Z6978 u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1396,(R Z4842 u72 72),Z7702,Z1396⟩,⟨(R u44 Z2263 44),(R (R Z5556 u38 38) u102 102),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3051,Z6252,Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4366,Z7125,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1504 29),Z5114,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),Z5688,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3280 64),(R Z6482 u24 24),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u20 Z993 20),Z4533,Z7321,(R u20 Z993 20)⟩,⟨Z1754,Z5236,Z1754,Z1754⟩,⟨(R u113 Z2615 113),(R (R Z5815 u38 38) u102 102),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3566,Z6715,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z6754,(R u65 Z20 65)⟩,⟨(R Z1117 u24 24),Z4572,Z7367,(R Z1117 u24 24)⟩,⟨(R u44 Z1820 44),Z5265,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2734,Z5954,Z2734,Z2734⟩⟩,⟨⟨(R u76 Z176 76),Z3885,(R Z6889 u24 24),(R u76 Z176 76)⟩,⟨Z1316,(R Z4766 u72 72),Z7591,Z1316⟩,⟨(R u44 Z2151 44),Z5491,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2984,(R Z6122 u24 24),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z488 76),Z4202,Z7029,(R u76 Z488 76)⟩,⟨(R u20 Z1424 20),(R (R (R Z4871 u38 38) u72 72) u102 102),Z7770,(R u20 Z1424 20)⟩,⟨(R u109 Z2322 109),Z5598,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u44 Z3072 44),Z6362,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z776,Z4419,Z7205,Z776⟩,⟨(R u29 Z1555 29),(R (R Z5148 u38 38) u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z5733,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3359,Z6536,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,Z6800,(R u1 Z37 1)⟩,⟨Z1143,(R (R Z4611 u38 38) u102 102),(R Z7502 u24 24),Z1143⟩,⟨(R u44 Z1838 44),Z5296,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2809 u56 56),Z5992,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z255,(R Z4004 u72 72),Z6913,Z255⟩,⟨Z1352,(R Z4802 u72 72),(R Z7641 u24 24),Z1352⟩,⟨Z2189,Z5518,Z2189,Z2189⟩,⟨Z3006,Z6170,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z539 76),Z4242,Z7084,(R u76 Z539 76)⟩,⟨(R u29 Z1469 29),Z5058,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2362 109),(R (R Z5624 u38 38) u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6410,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4462,Z7242,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),Z5182,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),(R (R Z5759 u38 38) u102 102),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3451,Z6584,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R Z6825 u24 24),(R u65 Z69 65)⟩,⟨Z1181,Z4666,Z7525,Z1181⟩,⟨(R Z1870 u108 108),Z5429,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2885 120),Z6032,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u39 Z315 39),(R Z4040 u72 72),Z6960,(R u39 Z315 39)⟩,⟨Z1381,(R Z4825 u72 72),(R Z7680 u24 24),Z1381⟩,⟨(R Z2239 u108 108),Z5539,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3037,Z6214,Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4334 u38 38) u102 102),(R Z7107 u24 24),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1492 93),Z5097,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),Z5662,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3259 u128 128),(R Z6454 u24 24),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z953,Z4507,Z7280,Z953⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5220,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z5797 u38 38) u102 102),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3505,Z6664,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3850,Z6851,(R u65 Z116 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4708,Z7559,(R (R Z1248 u72 72) u84 84)⟩,⟨Z2030,Z5458,Z2030,Z2030⟩,⟨Z2946,Z6080,Z2946,Z2946⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4154 u38 38) u102 102),Z6983,(R (R Z379 u16 16) u24 24)⟩,⟨Z1403,(R Z4847 u72 72),Z7721,Z1403⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5567,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u44 Z3055 44),Z6270,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R Z692 u16 16),Z4375,Z7133,(R Z692 u16 16)⟩,⟨(R u29 Z1508 29),Z5122,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2494 49),Z5699,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3317,Z6494,Z3317,Z3317⟩⟩,⟨⟨(R u20 Z1003 20),Z4542,Z7328,(R u20 Z1003 20)⟩,⟨Z1762,Z5244,Z1762,Z1762⟩,⟨(R Z2649 u56 56),Z5841,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3577,Z6720,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R Z6767 u24 24),(R u65 Z24 65)⟩,⟨Z1122,Z4587,Z7390,Z1122⟩,⟨Z1825,Z5270,Z1825,Z1825⟩,⟨(R (R Z2757 u38 38) u56 56),Z5962,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3978 u72 72),Z6895,(R u1 Z195 1)⟩,⟨Z1327,(R Z4772 u72 72),Z7600,Z1327⟩,⟨Z2170,Z5496,Z2170,Z2170⟩,⟨Z2988,Z6130,Z2988,Z2988⟩⟩,⟨⟨(R u76 Z499 76),Z4210,(R Z7041 u24 24),(R u76 Z499 76)⟩,⟨(R Z1436 u12 12),(R Z4884 u72 72),Z7774,(R Z1436 u12 12)⟩,⟨(R u109 Z2326 109),Z5605,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3093,Z6370,Z3093,Z3093⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4432,Z7210,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1565 29),(R (R Z5158 u38 38) u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),Z5738,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3393,Z6550,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,Z6807,(R u1 Z41 1)⟩,⟨Z1147,(R (R Z4616 u38 38) u102 102),(R Z7507 u24 24),Z1147⟩,⟨Z1850,Z5304,Z1850,Z1850⟩,⟨(R u120 Z2820 120),Z6000,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z290,(R (R (R Z4014 u38 38) u72 72) u102 102),Z6922,Z290⟩,⟨Z1356,(R Z4810 u72 72),(R Z7647 u24 24),Z1356⟩,⟨(R u44 Z2199 44),(R (R Z5523 u38 38) u102 102),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3022,Z6184,Z3022,Z3022⟩⟩,⟨⟨(R u76 Z544 76),Z4247,Z7089,(R u76 Z544 76)⟩,⟨(R u29 Z1476 29),Z5062,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2383 45),Z5640,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3183,Z6416,Z3183,Z3183⟩⟩,⟨⟨Z908,Z4470,Z7248,Z908⟩,⟨Z1606,Z5190,Z1606,Z1606⟩,⟨(R u113 Z2553 113),Z5771,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3456,Z6606,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3811,Z6830,Z88⟩,⟨Z1191,Z4671,Z7533,Z1191⟩,⟨(R u39 Z1980 39),Z5437,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R (R u120 Z2890 120) u128 128),Z6048,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4047 u72 72),Z6965,(R (R Z349 u72 72) u103 103)⟩,⟨Z1388,(R Z4831 u72 72),Z7691,Z1388⟩,⟨(R u44 Z2244 44),Z5544,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3043,Z6224,Z3043,Z3043⟩⟩,⟨⟨(R u76 Z605 76),Z4345,(R Z7112 u24 24),(R u76 Z605 76)⟩,⟨(R u93 Z1496 93),Z5103,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,Z5669,Z2435,Z2435⟩,⟨(R u64 Z3265 64),(R Z6462 u24 24),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z982,Z4516,(R Z7308 u24 24),Z982⟩,⟨Z1712,Z5225,Z1712,Z1712⟩,⟨(R u49 Z2591 49),(R (R Z5802 u38 38) u102 102),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3531,Z6676,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3856,Z6857,(R u65 Z126 65)⟩,⟨(R u29 Z1266 29),Z4726,(R Z7569 u24 24),(R u29 Z1266 29)⟩,⟨(R (R Z2056 u38 38) u56 56),Z5463,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨Z2962,Z6092,Z2962,Z2962⟩⟩,⟨⟨(R u65 Z440 65),Z4170,Z6989,(R u65 Z440 65)⟩,⟨Z1408,(R Z4852 u72 72),Z7735,Z1408⟩,⟨(R u45 Z2304 45),Z5572,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u44 Z3060 44),Z6280,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u80 Z708 80),Z4384,Z7146,(R u80 Z708 80)⟩,⟨(R u93 Z1528 93),(R (R Z5129 u38 38) u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2500 49),Z5706,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3323,Z6502,Z3323,Z3323⟩⟩,⟨⟨Z1042,Z4550,(R Z7341 u24 24),Z1042⟩,⟨Z1789,Z5248,Z1789,Z1789⟩,⟨(R u120 Z2665 120),Z5850,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3593,Z6727,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,Z6773,(R u65 Z28 65)⟩,⟨Z1133,(R (R Z4595 u38 38) u102 102),Z7491,Z1133⟩,⟨(R u44 Z1829 44),(R (R Z5278 u38 38) u102 102),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u120 Z2773 120),Z5974,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3994 u72 72),Z6903,(R u65 Z221 65)⟩,⟨Z1335,(R Z4777 u72 72),Z7621,Z1335⟩,⟨Z2181,Z5502,Z2181,Z2181⟩,⟨Z2993,Z6138,Z2993,Z2993⟩⟩,⟨⟨Z510,(R (R Z4218 u38 38) u102 102),Z7055,Z510⟩,⟨(R u76 Z1445 76),(R Z4891 u72 72),Z7789,(R u76 Z1445 76)⟩,⟨(R u45 Z2332 45),Z5612,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3102 u108 108),Z6386,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4442,Z7219,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1569 29),(R (R Z5163 u38 38) u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2525 49),Z5746,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3413,Z6560,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,Z6813,(R u1 Z45 1)⟩,⟨(R Z1169 u24 24),Z4649,Z7512,(R Z1169 u24 24)⟩,⟨Z1857,Z5311,Z1857,Z1857⟩,⟨(R u120 Z2869 120),Z6012,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4023 u72 72),(R Z6947 u24 24),(R (R Z297 u72 72) u102 102)⟩,⟨Z1360,(R Z4815 u72 72),(R Z7652 u24 24),Z1360⟩,⟨Z2230,Z5529,Z2230,Z2230⟩,⟨Z3028,Z6192,Z3028,Z3028⟩⟩,⟨⟨(R u76 Z548 76),Z4252,(R Z7095 u24 24),(R u76 Z548 76)⟩,⟨(R u93 Z1484 93),Z5068,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5650,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R Z3207 u128 128),Z6430,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z930 u84 84),Z4487,Z7253,(R Z930 u84 84)⟩,⟨(R u80 Z1644 80),Z5209,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2557 113),Z5777,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3463,Z6616,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3820,Z6840,(R u1 Z92 1)⟩,⟨Z1197,Z4689,Z7540,Z1197⟩,⟨(R u39 Z1993 39),Z5442,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u49 Z2895 49),Z6058,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z354,Z4130,(R Z6973 u24 24),Z354⟩,⟨Z1392,(R Z4837 u72 72),Z7695,Z1392⟩,⟨(R u44 Z2250 44),Z5550,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3047,Z6244,Z3047,Z3047⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4358,Z7118,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z5109,Z1500,Z1500⟩,⟨(R u64 (R u44 Z2452 44) 64),(R (R Z5675 u38 38) u102 102),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨(R u64 Z3271 64),(R Z6474 u24 24),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z986 u84 84),Z4526,Z7312,(R Z986 u84 84)⟩,⟨Z1736,Z5230,Z1736,Z1736⟩,⟨(R u113 Z2605 113),(R (R Z5808 u38 38) u102 102),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3539,Z6684,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,Z6869,(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),Z4731,(R Z7575 u24 24),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),(R (R Z5474 u38 38) u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2970,Z6108,Z2970,Z2970⟩⟩,⟨⟨Z459,Z4186,Z6996,Z459⟩,⟨Z1412,(R Z4858 u72 72),Z7742,Z1412⟩,⟨(R u109 Z2314 109),Z5579,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6288,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨Z724,Z4400,Z7165,Z724⟩,⟨(R u93 Z1532 93),Z5136,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),Z5712,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3327,Z6514,Z3327,Z3327⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4554 u38 38) u102 102),Z7351,(R u93 Z1077 93)⟩,⟨Z1811,Z5253,Z1811,Z1811⟩,⟨Z2681,Z5855,Z2681,Z2681⟩,⟨Z3613,Z6734,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40065 ok40065)
