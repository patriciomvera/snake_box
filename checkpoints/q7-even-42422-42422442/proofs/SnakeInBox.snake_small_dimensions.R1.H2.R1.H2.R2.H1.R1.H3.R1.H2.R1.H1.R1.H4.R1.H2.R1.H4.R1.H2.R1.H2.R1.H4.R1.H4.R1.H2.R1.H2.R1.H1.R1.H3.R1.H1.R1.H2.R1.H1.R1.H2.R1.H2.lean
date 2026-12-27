import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s34006 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 7895990176750040891422) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115557171377) (lf 747682759824424974) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925227) (lf 96766955749396) (lf 1925227) (lf 1925227))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 117659958689846) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 1130531060959739942) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722695761) (lf 108862791794726) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86321931657363) (lf 8855220865286147522584) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025301) (lf 9372026947921477763116) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510272537) (lf 6493884492663606050824) (lf 6510272537) (lf 6510272537)) (node (lf 17114783927) (lf 7305793455477668479024) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715094462613) (lf 7895981168451274506268) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548467) (lf 9371864829330008408128) (lf 1548467) (lf 1548467)) (node (lf 942187) (lf 9396289548) (lf 942187) (lf 942187)) (lf 3408145))) (node (node (node (lf 2483134469) (lf 3277145) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 9371765731446508404766) (lf 1417261) (lf 1417261)) (node (lf 15369543813) (lf 1130500273425743892) (lf 15369543813) (lf 15369543813)) (node (lf 7584194605) (lf 6789194534027151147028) (lf 7584194605) (lf 7584194605))) (node (node (lf 112711552966797) (lf 6420169582758764707864) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703087) (lf 1966192) (lf 7583703087) (lf 7583703087)) (node (lf 16175079633) (lf 1130537658700693552) (lf 16175079633) (lf 16175079633)) (node (lf 132507057856689) (lf 108863999754296) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6641530511650192507012) (lf 7822284261949826400280) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424767508503) (lf 9371810776238875213870) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826971) (lf 6124994647185017716744) (lf 1826971) (lf 1826971)) (node (lf 135256306679992) (lf 9003074054247129382960) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1269899) (lf 100066027552796) (lf 1269899) (lf 1269899)) (node (lf 4362575925) (lf 116561923440716) (lf 4362575925) (lf 4362575925)) (node (lf 7852564549) (lf 8707908114877520871436) (lf 7852564549) (lf 7852564549)) (lf 3408159))) (node (node (node (lf 1006706695) (lf 3260771) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577771) (lf 7896161313535881281566) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027382921) (lf 11811553307) (lf 14027382921) (lf 14027382921)) (node (lf 1080994218401956012) (lf 130851950936086) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 95668115988618) (lf 86871619387416) (lf 95668115988618) (lf 95668115988618)) (node (lf 3691421747) (lf 8855220876281263800364) (lf 3691421747) (lf 3691421747)) (node (lf 7852433429) (lf 1130534361507938372) (lf 7852433429) (lf 7852433429)) (node (lf 16577880275) (lf 135253889826896) (lf 16577880275) (lf 16577880275))) (node (node (lf 118207768879251) (lf 9371900836136794882072) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 105565196386356) (lf 135801968320663) (lf 135801968320663)) (node (lf 761885) (lf 6789194527430081380360) (lf 761885) (lf 761885)) (node (lf 14093889002892771967038) (lf 1071986462277091436) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 10551960982613777399830) (lf 7896161312436369653788) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 864795044384964764) (lf 1130480481410842632) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7047274567) (lf 90169483231246) (lf 7047274567) (lf 7047274567)) (lf 3375405))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060967) (lf 100067235512366) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 16509747227) (lf 1679437) (lf 1679437)) (node (lf 1144046262788374758) (lf 828744803398647830) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1543675923) (lf 6420241640352802766872) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 105564659515436) (lf 31339638464533) (lf 31339638464533)) (node (lf 7986667591) (lf 1130534363923857512) (lf 7986667591) (lf 7986667591)) (node (lf 134705544077493) (lf 8560172045895129923620) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7896026205551489900690) (lf 95667980976156) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107974297) (lf 7822284278442500816950) (lf 101717107974297) (lf 101717107974297)) (node (lf 17114603743) (lf 6493929530858903093260) (lf 17114603743) (lf 17114603743)) (lf 8657838145)) (node (node (lf 99517413499013) (lf 6420241643651337650206) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 137997837139976) (lf 12819292335) (lf 12819292335)) (node (lf 16577781927) (lf 747675612059320334) (lf 16577781927) (lf 16577781927)) (lf 3277113)))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1138821) (lf 1138821)) (node (lf 126456052375686) (lf 7084360459103108497438) (lf 126456052375686) (lf 126456052375686)) (node (lf 106115624304816) (lf 891797947900542990) (lf 106115624304816) (lf 106115624304816)) (node (lf 7449960523) (lf 129752305074196) (lf 7449960523) (lf 7449960523))) (node (node (lf 1946263557) (lf 3473789) (lf 1946263557) (lf 1946263557)) (node (lf 7010555477762724118670) (lf 1572928) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707800064226900869260) (lf 1130538757541249062) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 70926084153393) (lf 130853024677926) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 117108525670547) (lf 98966247473176) (lf 117108525670547) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 98967723868206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 189122443132952) (lf 5534662808028219293704) (lf 189122443132952) (lf 189122443132952)) (node (lf 140204310421719) (lf 882802292578353200) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 84122707067016) (lf 6715398554930970476572) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564851) (lf 131954281152576) (lf 1564851) (lf 1564851)) (node (lf 1990885) (lf 8707610877302113878028) (lf 1990885) (lf 1990885)) (lf 3195157))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 7896071241543333707806) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630279) (lf 936833944576983060) (lf 1630279) (lf 1630279)) (node (lf 7315497005) (lf 828743703887020052) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828892453707914) (lf 7526974227183351070744) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7583834161) (lf 131955623329876) (lf 7583834161) (lf 7583834161)) (node (lf 5839151123) (lf 936849887965347896) (lf 5839151123) (lf 5839151123)) (node (lf 1085498367919587504) (lf 12349079608) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7822230220957683957892) (lf 9371810764144247308312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855638) (lf 9371864819434403758126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056395) (lf 7674521149379438624776) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 8707800052675719594040) (lf 2056435) (lf 2056435))) (node (node (lf 10478164998020038606860) (lf 7822284264148849655836) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074925) (lf 9371900864724097204300) (lf 4094074925) (lf 4094074925)) (node (lf 16443580645) (lf 81373390077966) (lf 16443580645) (lf 16443580645)) (lf 3522847))) (node (node (node (lf 1543626759) (lf 3228009) (lf 1543626759) (lf 1543626759)) (node (lf 103915728511117) (lf 9371909846634584522782) (lf 103915728511117) (lf 103915728511117)) (node (lf 15637979273) (lf 13154607172) (lf 15637979273) (lf 15637979273)) (node (lf 69826572574827) (lf 6789140491931134230550) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288457229) (lf 9371657641756916432920) (lf 3288457229) (lf 3288457229)) (node (lf 12148170899) (lf 7527082324569524437036) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319253) (lf 936857584546742342) (lf 134704470319253) (lf 134704470319253)) (node (lf 2007157) (lf 15570305128) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834823) (lf 6346391615862070296604) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076626847213796245654) (lf 7822338320538517733428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804045) (lf 9002803816279254106120) (lf 14832804045) (lf 14832804045)) (lf 1148555360443678910)) (node (node (lf 122606218043535) (lf 9372026939125384740892) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592287) (lf 10402988040) (lf 4362592287) (lf 4362592287)) (node (lf 7449927719) (lf 107761669537806) (lf 7449927719) (lf 7449927719)) (lf 3359023))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 123156980039726) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 2056320) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712696983726) (lf 101166076067876) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161191059) (lf 7527046284777389129752) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 9371810775139363586092) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 1130537662727225452) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260727) (lf 7305703377987562766374) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1253401) (lf 112160655638556) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 7822338321638029361206) (lf 12416639129) (lf 12416639129)) (node (lf 17114587295) (lf 8707538819708075819020) (lf 17114587295) (lf 17114587295)) (lf 3260675)) (node (node (lf 98967590576260) (lf 7527046288075924013086) (lf 98967590576260) (lf 98967590576260)) (node (lf 17114325167) (lf 1130494775330652172) (lf 17114325167) (lf 17114325167)) (node (lf 1621357445551800420) (lf 8781442890692871716878) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3506491)))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 1204363) (lf 1204363)) (node (lf 7181033515) (lf 8855247890182446678046) (lf 7181033515) (lf 7181033515)) (node (lf 1459221260487196741) (lf 1130534357884059662) (lf 1459221260487196741) (lf 1459221260487196741)) (node (lf 16040943787) (lf 9933160468) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167751181) (lf 3383707) (lf 5167751181) (lf 5167751181)) (node (lf 8781505959783715618958) (lf 139650862661696) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 891809493645049904) (lf 1712209) (lf 1712209)) (node (lf 111225898279994892218925104) (lf 108863462883376) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 117108525703317) (lf 7527091320773662916632) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 100067235512366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 6789041405042750504968) (lf 1827037) (lf 1827037)) (node (lf 9372058511608756486326) (lf 9076689893756261417008) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 101165338624136) (lf 8855220867485170778140) (lf 101165338624136) (lf 101165338624136)) (node (lf 1466539) (lf 8855392024062220468288) (lf 1466539) (lf 1466539)) (node (lf 133056612319460) (lf 8707655913298387664908) (lf 133056612319460) (lf 133056612319460)) (lf 3277079))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 7822338308443889827870) (lf 59926672416781) (lf 59926672416781)) (node (lf 1468229559387742214) (lf 1130538756333289492) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 130307900154029) (lf 91269531746326) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080497675) (lf 8855139800492854706200) (lf 2080497675) (lf 2080497675)) (node (lf 132504104607919) (lf 139652339056726) (lf 132504104607919) (lf 132504104607919)) (node (lf 16309215443) (lf 1130534360702631992) (lf 16309215443) (lf 16309215443)) (node (lf 1085497268139327664) (lf 13154385988) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 47830836387863) (lf 8855355973274968883224) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091751) (lf 131953073193006) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321749) (lf 107761266884616) (lf 6510321749) (lf 6510321749)) (node (lf 1711438234930479164) (lf 8781695123058330501190) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 846763051944411276) (lf 112160655638556) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499757) (lf 131955757547606) (lf 499757) (lf 499757)) (node (lf 15906676901) (lf 82472901722126) (lf 15906676901) (lf 15906676901)) (lf 3326245))) (node (node (node (lf 4764917767) (lf 3178861) (lf 4764917767) (lf 4764917767)) (node (lf 8707709976289488486564) (lf 98967589650476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044949476048404616) (lf 13959913552) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 13503521126143666995246) (lf 7305658333195195957270) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5436219407) (lf 100065759117336) (lf 5436219407) (lf 5436219407)) (node (lf 1089971177462849682) (lf 9371756731943835041836) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 990909030104334484) (lf 1130534361642156102) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7852564533) (lf 135256305746036) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171532435) (lf 7084261378811794538524) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558581) (lf 117659824472116) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 5460875833932270125068) (lf 1826911) (lf 1826911)) (lf 8658083953)) (node (node (lf 999903581552459918) (lf 100066161770526) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341879) (lf 1130504670667014152) (lf 8523341879) (lf 8523341879)) (node (lf 16040927463) (lf 129751902421006) (lf 16040927463) (lf 16040927463)) (lf 3195187))) (node (node (node (lf 10268778629) (lf 3277173) (lf 10268778629) (lf 10268778629)) (node (lf 97318524510351) (lf 105565196386356) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947084) (lf 792724804284579878) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856946257) (lf 127554355527716) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7748434236364146507923) (lf 8855211858086892765208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025331) (lf 9371864818334892130348) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116066455) (lf 130850474541083) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798732086116386390102) (lf 9002803832771928522790) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 31337759301641) (lf 139648446742556) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526425) (lf 123157516910646) (lf 12953526425) (lf 12953526425)) (node (lf 12987084341976450695248) (lf 96766418878476) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3482023)) (node (node (lf 1026919682631049348) (lf 8264916051025648255006) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 70922862534705) (lf 1130531059214909452) (lf 70922862534705) (lf 70922862534705)) (node (lf 197919610052708) (lf 1071934785230585870) (lf 197919610052708) (lf 197919610052708)) (lf 3408193)))) (node (node (node (node (lf 1409359877) (lf 3293515) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 100066161770526) (lf 15772000427) (lf 15772000427)) (node (lf 14295867589) (lf 16845537300) (lf 14295867589) (lf 14295867589)) (node (lf 7315742797) (lf 8707601874500905631764) (lf 7315742797) (lf 7315742797))) (node (node (lf 112711552835723) (lf 3539327) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288719405) (lf 139651667968076) (lf 3288719405) (lf 3288719405)) (node (lf 7584096337) (lf 1130533260654116912) (lf 7584096337) (lf 7584096337)) (node (lf 132507192074449) (lf 130853695766576) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99516339626117) (lf 8855256894083166552088) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772796951) (lf 7527136368864564609070) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810587) (lf 6493920521460625080328) (lf 1810587) (lf 1810587)) (node (lf 16443580601) (lf 936845488106897456) (lf 16443580601) (lf 16443580601))) (node (node (lf 221195) (lf 98966515908636) (lf 221195) (lf 221195)) (node (lf 2056363) (lf 9371909865326282195008) (lf 2056363) (lf 2056363)) (node (lf 7047258149) (lf 8707745985290935238668) (lf 7047258149) (lf 7047258149)) (lf 3473693))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 116558836432926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027382981) (lf 1130537656955863062) (lf 14027382981) (lf 14027382981)) (node (lf 130307497500845) (lf 108861718052886) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911367) (lf 6420178589958019465240) (lf 96217938911367) (lf 96217938911367)) (node (lf 1080969475564880044) (lf 6715398563727063498796) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7852433491) (lf 1130512371275055172) (lf 7852433491) (lf 7852433491)) (node (lf 7718199347) (lf 135253218738246) (lf 7718199347) (lf 7718199347))) (node (node (lf 47832447049751) (lf 131951596797976) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669463) (lf 7527091336166825705524) (lf 135802102669463) (lf 135802102669463)) (node (lf 761941) (lf 134149546344456) (lf 761941) (lf 761941)) (node (lf 2089087) (lf 1062963869859545168) (lf 2089087) (lf 2089087))) (node (node (lf 8117414155484147122316) (lf 116558702215196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 9371909876321398472788) (lf 12953559197) (lf 12953559197)) (node (lf 9003074085041038983332) (lf 8707538820807587446798) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309863))) (node (node (node (lf 11208302727) (lf 3162479) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488437388) (lf 1409068) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1486246156249423882) (lf 15838961772) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 132507192058031) (lf 8560081966206000955414) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5436219401) (lf 116558433779736) (lf 5436219401) (lf 5436219401)) (node (lf 64325255864371) (lf 7822239236948668891180) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653250196) (lf 1071971070926241872) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443662517) (lf 8707655926492527198244) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782210711) (lf 7895918118056491204636) (lf 118209782210711) (lf 118209782210711)) (node (lf 1405154423445291032) (lf 9371900851529957670964) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 8523604055) (lf 81373255860236) (lf 8523604055) (lf 8523604055)) (lf 70927023743041)) (node (node (lf 1315106070263595045) (lf 116558836432926) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 12953575607) (lf 1130533257969762312) (lf 12953575607) (lf 12953575607)) (node (lf 16577847527) (lf 9530507278) (lf 16577847527) (lf 16577847527)) (lf 3408183))) (node (node (node (lf 9597722763) (lf 3277175) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221927) (lf 105565330604086) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724033677) (lf 1130511269750145062) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913457) (lf 135250937036836) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801155093) (lf 7084333434206809341976) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 7896161321232462676012) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108003719927611542) (lf 138005219115126) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577880279) (lf 7231952435987167510576) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677893641) (lf 7084324429206577840156) (lf 1677893641) (lf 1677893641)) (node (lf 516139) (lf 8855401025763917086774) (lf 516139) (lf 516139)) (node (lf 123709958095056) (lf 129751768203276) (lf 123709958095056) (lf 123709958095056)) (lf 3211529)) (node (node (lf 1324087980348203014) (lf 6715398556030482104350) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 11806492703664705601584) (lf 698139315632504846) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16175145189) (lf 6789077440436839301140) (lf 16175145189) (lf 16175145189)) (lf 3522881))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 155655) (lf 155655)) (node (lf 100067236438150) (lf 8264925058224903012382) (lf 100067236438150) (lf 100067236438150)) (node (lf 869299194305118384) (lf 792718756098211854) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449976939) (lf 101165002326036) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 131953610063926) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629901) (lf 1130533259983028262) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722695729) (lf 114360350015526) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 99516071190675) (lf 9371729699350954491928) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 6715425586424339398702) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510256153) (lf 6789032397843495747592) (lf 6510256153) (lf 6510256153)) (node (lf 16577781975) (lf 8560172052492199690288) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094462601) (lf 8855211860285916020764) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548459) (lf 116561118134336) (lf 1548459) (lf 1548459)) (node (lf 1594336947366314084) (lf 8707601870102859120652) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3457297))) (node (node (node (lf 4630618117) (lf 3293529) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 7527136360068471586846) (lf 26941055131661) (lf 26941055131661)) (node (lf 125908377247941) (lf 1130504671472320532) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129722466349) (lf 7305703368091958116372) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 774704907278172292) (lf 6641530511643681980440) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362477613) (lf 2080894) (lf 4362477613) (lf 4362477613)) (node (lf 131956429430988) (lf 1130538758212337712) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057660081) (lf 114361557975096) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7822122132367603810436) (lf 7896071238244798824472) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 30239992635415) (lf 112161863598126) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728715) (lf 6493929528659879837704) (lf 1728715) (lf 1728715)) (node (lf 16510681272) (lf 1071953476928258096) (lf 16510681272) (lf 16510681272))) (node (node (lf 10478020865789331144716) (lf 7822239228152575868956) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575917) (lf 131955086458956) (lf 4362575917) (lf 4362575917)) (node (lf 7852564517) (lf 9003074034455920082956) (lf 7852564517) (lf 7852564517)) (lf 3440927))) (node (node (node (lf 1543577607) (lf 3309923) (lf 1543577607) (lf 1543577607)) (node (lf 103915728511141) (lf 8855392005370522796062) (lf 103915728511141) (lf 103915728511141)) (node (lf 15637995657) (lf 11812429872) (lf 15637995657) (lf 15637995657)) (node (lf 1067481769849749676) (lf 135249997512726) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95668115988614) (lf 7822131139562495524888) (lf 95668115988614) (lf 95668115988614)) (node (lf 3557187603) (lf 9371729710346070769708) (lf 3557187603) (lf 3557187603)) (node (lf 64327135043605) (lf 1130537660042870852) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 13959692368) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421443301511) (lf 8855401009271242670104) (lf 87421443301511) (lf 87421443301511)) (node (lf 7010591510958326464662) (lf 7822284277342989189172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 7305703361494888349704) (lf 15101305045) (lf 15101305045)) (lf 14093884494345342271550)) (node (node (lf 10551960982613777399822) (lf 8855392004271011168284) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 1130481580922486792) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 91268994875406) (lf 7047274535) (lf 7047274535)) (lf 3391789))) (node (node (node (lf 11208417415) (lf 3309935) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060943) (lf 105564793733166) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162635) (lf 16510050422) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080995317913796782) (lf 8707800033984021921814) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3422740499) (lf 6641602569237720039448) (lf 3422740499) (lf 3422740499)) (node (lf 64325255864357) (lf 7822284272944942678060) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839052823) (lf 1130537662458789992) (lf 5839052823) (lf 5839052823)) (node (lf 1103514964915290292) (lf 9076680879959936892964) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7896026202252887867526) (lf 98966515908636) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639157) (lf 7896071254737473241142) (lf 12416639157) (lf 12416639157)) (node (lf 15101321375) (lf 6789077436038792790028) (lf 15101321375) (lf 15101321375)) (lf 70926084087873)) (node (node (lf 125906229502117) (lf 6641602572536254922782) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 698136016963354636) (lf 12819292319) (lf 12819292319)) (node (lf 15503777959) (lf 7305703364793423233038) (lf 15503777959) (lf 15503777959)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652230) (lf 98966650126366) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 106115624272048) (lf 1130512367651176462) (lf 106115624272048) (lf 106115624272048)) (node (lf 16040960235) (lf 130851816718356) (lf 16040960235) (lf 16040960235))) (node (node (lf 3020005381) (lf 3506557) (lf 3020005381) (lf 3020005381)) (node (lf 8781505959783715651750) (lf 116561118134336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132620) (lf 1130504673351368752) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454063665) (lf 135251071254566) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136283283) (lf 8855247886883911794712) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 7822230230848925761582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 189122443116568) (lf 78074452492296) (lf 189122443116568) (lf 189122443116568)) (node (lf 135805995245751) (lf 8560181059691454447664) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 101165338640532) (lf 7084333436405832597532) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564843) (lf 139650862661696) (lf 1564843) (lf 1564843)) (node (lf 1925351) (lf 747674512547692556) (lf 1925351) (lf 1925351)) (lf 3277077))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 8855301933377975222302) (lf 59926403964941) (lf 59926403964941)) (node (lf 179227241136199) (lf 1130533258775068692) (lf 179227241136199) (lf 179227241136199)) (node (lf 110016382146554406048989228) (lf 7674728321559367811092) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7527046286980775231620) (lf 85772107743256) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124835161333678124) (lf 139652204838996) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430150867) (lf 1130517868027969592) (lf 14430150867) (lf 14430150867)) (node (lf 8892402629997261095088) (lf 108864805060676) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7822230220957885309060) (lf 112160387203096) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730988573316399126) (lf 116559910174766) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1663131) (lf 675614719486377992) (lf 1663131) (lf 1663131)) (node (lf 2056427) (lf 936849886153408568) (lf 2056427) (lf 2056427))) (node (node (lf 85837127663780156267462668) (lf 7896071240443822080028) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074909) (lf 9372026965513663807564) (lf 4094074909) (lf 4094074909)) (node (lf 15638241445) (lf 6789068429939049660430) (lf 15638241445) (lf 15638241445)) (lf 3178789))) (node (node (node (lf 2617368583) (lf 3260777) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577741) (lf 8855446048566051340318) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638077577) (lf 16845930564) (lf 15638077577) (lf 15638077577)) (node (lf 69826572574767) (lf 7231862349700968775702) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5435940877) (lf 94568200896536) (lf 5435940877) (lf 5435940877)) (node (lf 16308936883) (lf 98967589650476) (lf 16308936883) (lf 16308936883)) (node (lf 121510330671253) (lf 1130531063107223622) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852679253) (lf 135255768875116) (lf 7852679253) (lf 7852679253))) (node (node (lf 118207768879239) (lf 6420178592157042720796) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651826838) (lf 8855355988668131672116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 7305739390291907379208) (lf 14832803997) (lf 14832803997)) (lf 1148555360443547838)) (node (node (lf 855771350710796430) (lf 94568603549726) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523358271) (lf 16845438984) (lf 8523358271) (lf 8523358271)) (node (lf 7986798663) (lf 108861181181966) (lf 7986798663) (lf 7986798663)) (lf 3457327))) (node (node (node (lf 1677795335) (lf 3482023) (lf 1677795335) (lf 1677795335)) (node (lf 91276186993368266130636814) (lf 131953073193006) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162573) (lf 792723704772952100) (lf 59928820162573) (lf 59928820162573)) (node (lf 1974385) (lf 107763145932836) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 94568200896536) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 112161729380396) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116164807) (lf 138004548026476) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975162455) (lf 7674638259462424887334) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 13745439023113) (lf 1277980) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703129) (lf 7896125297933001785398) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843297) (lf 8781325796003048243212) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 125356406571173) (lf 94568603549726) (lf 125356406571173) (lf 125356406571173)) (node (lf 17114325151) (lf 1130500272888872972) (lf 17114325151) (lf 17114325151)) (node (lf 1621357445551800420) (lf 792711608333107214) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3522875)))) (node (node (node (node (lf 80273610948740) (lf 3342663) (lf 80273610948740) (lf 80273610948740)) (node (lf 10994736874783114616842) (lf 9371756724247253647390) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1459212463857246212) (lf 1130537656418992142) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 9224444023324234301610) (lf 6789140490831622602772) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217805837) (lf 3408255) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 1671244) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 1130512369932877872) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 114361021104176) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516071190661) (lf 100065759117336) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 7822239238048180518958) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810643) (lf 8781289765007005958152) (lf 1810643) (lf 1810643)) (node (lf 16577896681) (lf 891809491833110576) (lf 16577896681) (lf 16577896681))) (node (node (lf 237595) (lf 9371729701549977747484) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 9371900858127027437632) (lf 1466523) (lf 1466523)) (node (lf 7315726437) (lf 7231952416195958210572) (lf 7315726437) (lf 7315726437)) (lf 3326231))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (node (lf 59927477723173) (lf 7896125284738862252062) (lf 59927477723173) (lf 59927477723173)) (node (lf 15503909063) (lf 10403102742) (lf 15503909063) (lf 15503909063)) (node (lf 132507057823949) (lf 96767089967126) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3154370575) (lf 9371648634557661675544) (lf 3154370575) (lf 3154370575)) (node (lf 132504104607917) (lf 139653010145376) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 1130537659237564472) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 127556637229126) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447000599) (lf 9371864807339775852568) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091735) (lf 139649654702126) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321741) (lf 114358336749576) (lf 6510321741) (lf 6510321741)) (node (lf 1711438234930348092) (lf 1044943973791891526) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 990878240020267148) (lf 7822338307344378200092) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499741) (lf 139652339056726) (lf 499741) (lf 499741)) (node (lf 16443547845) (lf 6493929531958414721038) (lf 16443547845) (lf 16443547845)) (lf 3162407))) (node (node (node (lf 4765048839) (lf 3195245) (lf 4765048839) (lf 4765048839)) (node (lf 8707655931444491223180) (lf 100067101294636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 127556637982856) (lf 16846028880) (lf 127556637982856) (lf 127556637982856)) (node (lf 140203907735787) (lf 6789194535126662774806) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3288440841) (lf 105563317338136) (lf 3288440841) (lf 3288440841)) (node (lf 1482805) (lf 7084369473998944649260) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364884) (lf 1130537660177088582) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852433461) (lf 16375611508) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782145171) (lf 7526983236581629083676) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772813337) (lf 131953475846196) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338135) (lf 5534662810227242549260) (lf 6510338135) (lf 6510338135)) (lf 8658083937)) (node (node (lf 8191210140077751713934) (lf 105563719991326) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 1130511267736879112) (lf 4228243487) (lf 4228243487)) (node (lf 16577798375) (lf 130851414065166) (lf 16577798375) (lf 16577798375)) (lf 3277107))) (node (node (node (lf 83572078723204) (lf 3211639) (lf 83572078723204) (lf 83572078723204)) (node (lf 131403519221931) (lf 1474612) (lf 131403519221931) (lf 131403519221931)) (node (lf 112713566560397) (lf 1130500274633703462) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946225) (lf 129753378816036) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220629) (lf 9371720692151699734552) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 116559775957036) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951430) (lf 138004682244206) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13798732086116386390070) (lf 792724802472640550) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1677910025) (lf 6420241642551826022428) (lf 1677910025) (lf 1677910025)) (node (lf 864792845495992472) (lf 131953610063926) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709958095056) (lf 107761535320076) (lf 123709958095056) (lf 123709958095056)) (lf 3514795)) (node (node (lf 1368103) (lf 8855211861385427648542) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 1130533258238197772) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16175145191) (lf 82473304375316) (lf 16175145191) (lf 16175145191)) (lf 3440961)))) (node (node (node (node (lf 2483101701) (lf 3457357) (lf 2483101701) (lf 2483101701)) (node (lf 11745452171) (lf 7822239229252087496734) (lf 11745452171) (lf 11745452171)) (node (lf 15369609413) (lf 1130494775867523092) (lf 15369609413) (lf 15369609413)) (node (lf 7315742765) (lf 9002749779680795328532) (lf 7315742765) (lf 7315742765))) (node (node (lf 95118293049477) (lf 5829873772398985314328) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695688749) (lf 1736788) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101206733) (lf 1071953475719790619) (lf 15101206733) (lf 15101206733)) (node (lf 132507192074417) (lf 134152230699056) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117108525670533) (lf 9371765728147973521432) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638441930791) (lf 105564793733166) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827027) (lf 7674512142180183867400) (lf 1827027) (lf 1827027)) (node (lf 16510779624) (lf 8707908134668730171440) (lf 16510779624) (lf 16510779624))) (node (node (lf 1286299) (lf 8855247889082935050268) (lf 1286299) (lf 1286299)) (node (lf 2056347) (lf 8855446067257749012544) (lf 2056347) (lf 2056347)) (node (lf 7852630117) (lf 8560181039900245147660) (lf 7852630117) (lf 7852630117)) (lf 3490077))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307651596) (lf 117658348077086) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15637995717) (lf 11007123492) (lf 15637995717) (lf 15637995717)) (node (lf 1080994218402152652) (lf 114359276273686) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 783713206178758790) (lf 6715326495137909162008) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131954281685166) (lf 7527055302971760164908) (lf 131954281685166) (lf 131954281685166)) (node (lf 5704933397) (lf 936856485035114564) (lf 5704933397) (lf 5704933397)) (node (lf 16577896691) (lf 13288603718) (lf 16577896691) (lf 16577896691))) (node (node (lf 84023517546404981246148614) (lf 139648178307096) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 100067638165556) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820701) (lf 135249057988616) (lf 6241820701) (lf 6241820701)) (node (lf 70927023792239) (lf 1071971069114302544) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1302559) (lf 117658213859356) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 9372026969911710318676) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 8781325797102559870990) (lf 1892455) (lf 1892455)) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3211631) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 116559775957036) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 16846258284) (lf 15772262603) (lf 15772262603)) (node (lf 140203907735727) (lf 9076590800270807924758) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1225023082331226124) (lf 117657945423896) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 29140480991253) (lf 8855256905078282829868) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 1107999867945271376) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 7231952429390097743908) (lf 16443547861) (lf 16443547861))) (node (node (lf 118209782145159) (lf 8855148809891132719132) (lf 118209782145159) (lf 118209782145159)) (node (lf 1405158271937331224) (lf 9372026952319524274228) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6376054815) (lf 7674512144379207122956) (lf 6376054815) (lf 6376054815)) (lf 70927023611969)) (node (node (lf 1315106069726666756) (lf 123155906297886) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12953575599) (lf 1130534357481406472) (lf 12953575599) (lf 12953575599)) (node (lf 16040911047) (lf 738668412804562958) (lf 16040911047) (lf 16040911047)) (lf 3424567))) (node (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155279) (lf 112162400469046) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 891803996086911014) (lf 130306155323533) (lf 130306155323533)) (node (lf 70926084202545) (lf 11006902308) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 46732801187861) (lf 7527055291976643887128) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 8855392013067104190508) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553853078) (lf 5239505895649074839560) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880247) (lf 7305739412282139934768) (lf 16577880247) (lf 16577880247))) (node (node (lf 3825410069) (lf 7527046286976412385308) (lf 3825410069) (lf 3825410069)) (node (lf 417835) (lf 112163071557696) (lf 417835) (lf 417835)) (node (lf 15101313232) (lf 130851279847436) (lf 15101313232) (lf 15101313232)) (lf 3260681)) (node (node (lf 1324114368627269638) (lf 7527055295275178770462) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 11806492703664705568816) (lf 698140415144149006) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16175145189) (lf 7674521155976508391444) (lf 16175145189) (lf 16175145189)) (lf 3547567))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3293509) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 126456052433063) (lf 8855220868584682405918) (lf 126456052433063) (lf 126456052433063)) (node (lf 869299194305118384) (lf 882790748645785614) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315742795) (lf 107762072190996) (lf 7315742795) (lf 7315742795))) (node (node (lf 1946263563) (lf 3416479) (lf 1946263563) (lf 1946263563)) (node (lf 131404458746023) (lf 139650191573046) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132676) (lf 1130534359494672422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722499121) (lf 127554489745446) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117108257235091) (lf 7084360455804573614104) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460757) (lf 7084360467899201519662) (lf 134702859460757) (lf 134702859460757)) (node (lf 189122443133012) (lf 8707493781512778776584) (lf 189122443133012) (lf 189122443133012)) (node (lf 16577781943) (lf 8707746005082144538672) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094446217) (lf 9371720694350722990108) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548443) (lf 117660629778496) (lf 1548443) (lf 1548443)) (node (lf 1892581) (lf 8781388846397831544844) (lf 1892581) (lf 1892581)) (lf 3490065))) (node (node (node (lf 2483200005) (lf 3342681) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416811) (lf 105563719991326) (lf 59926672416811) (lf 59926672416811)) (node (lf 117111747289221) (lf 1130511268542185492) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693645) (lf 7674638249566820237332) (lf 7315693645) (lf 7315693645))) (node (node (lf 918820095354028164) (lf 6715317487938654404632) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 62126769446957) (lf 117661971955796) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 1130511270958104632) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 130854232637496) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7822230220957885309074) (lf 8265006119719660945432) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424633258007) (lf 7822338317239982850094) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056403) (lf 6789077433839769534472) (lf 2056403) (lf 2056403)) (node (lf 16376463544) (lf 7674728341350577111096) (lf 16376463544) (lf 16376463544))) (node (node (lf 10478164980977407000588) (lf 7527136358968959959068) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575901) (lf 139651667968076) (lf 4362575901) (lf 4362575901)) (node (lf 6778560549) (lf 1062926486464200716) (lf 6778560549) (lf 6778560549)) (lf 3473695))) (node (node (node (lf 2617319431) (lf 3178857) (lf 2617319431) (lf 2617319431)) (node (lf 97318390243469) (lf 9371900839435329765406) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638077637) (lf 16845766704) (lf 15638077637) (lf 15638077637)) (node (lf 1080994217999302828) (lf 10067378198) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 783713206178758790) (lf 7895918115857467949080) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11289920813158069854226) (lf 6715425585324827770924) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 102762974726246480931749908) (lf 1130538759554515012) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16309182643) (lf 130857453863016) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985504407) (lf 9371909843336049639448) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925158) (lf 8855301945472603127860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305037) (lf 8560081958509419560968) (lf 15101305037) (lf 15101305037)) (lf 140204310388927)) (node (node (lf 86441664369572064459407374) (lf 9371900838335818137628) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 1130484879457419272) (lf 4362592311) (lf 4362592311)) (node (lf 7986864231) (lf 96766553096206) (lf 7986864231) (lf 7986864231)) (lf 3457325))) (node (node (node (lf 13355901063) (lf 3375473) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 1425454) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710789) (lf 16846340214) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144046262788374702) (lf 91270471270436) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10134659219) (lf 6715389545532692463640) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 7896071249239915102252) (lf 64325255864341) (lf 64325255864341)) (node (lf 7986667543) (lf 1130538761970434152) (lf 7986667543) (lf 7986667543)) (node (lf 2023543) (lf 9076843009546522525732) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900678) (lf 100066027552796) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719513) (lf 9371810780636921724982) (lf 106115288719513) (lf 106115288719513)) (node (lf 17114587351) (lf 7305586270103599759372) (lf 17114587351) (lf 17114587351)) (lf 3187075)) (node (node (lf 125905692565637) (lf 6715389548831227346974) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325175) (lf 1130484879725854732) (lf 17114325175) (lf 17114325175)) (node (lf 9076870068535266164902) (lf 7674638246268285353998) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391803)))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 7822230222052832739358) (lf 1400875) (lf 1400875)) (node (lf 106115490054320) (lf 936833944174329870) (lf 106115490054320) (lf 106115490054320)) (node (lf 15906726059) (lf 134150351650836) (lf 15906726059) (lf 15906726059))) (node (node (lf 3020136461) (lf 3539325) (lf 3020136461) (lf 3020136461)) (node (lf 8781442908838841073806) (lf 123158187999296) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 882802294390292528) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 111225898279995991998988336) (lf 11141120038) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 86321931657349) (lf 9371756720948718764056) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 9371756733043346669614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778315) (lf 6124958618387998687240) (lf 778315) (lf 778315)) (node (lf 140204310323415) (lf 8707755012281399296048) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 828746454143238280) (lf 95667980976156) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564827) (lf 7896161332227578953792) (lf 1564827) (lf 1564827)) (node (lf 1990887) (lf 7305703363693911605260) (lf 1990887) (lf 1990887)) (lf 3162391))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 9371810767442782191646) (lf 26941055082509) (lf 26941055082509)) (node (lf 179226167271430) (lf 1130534358286712852) (lf 179226167271430) (lf 179226167271430)) (node (lf 132507057873101) (lf 8707800032884510294036) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918828892453707908) (lf 7822122132363240767512) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 106114751783085) (lf 123159664394326) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309199059) (lf 1130531062167699512) (lf 16309199059) (lf 16309199059)) (node (lf 1085498367919390896) (lf 134153572876356) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1237015) (lf 7822338305145354944536) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 117659421818926) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956932425629850) (lf 96766150443016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8658002029) (lf 1062950675720011832) (lf 8658002029) (lf 8658002029))) (node (node (lf 103914386137229) (lf 8855301932278463594524) (lf 103914386137229) (lf 103914386137229)) (node (lf 499765) (lf 131955623329876) (lf 499765) (lf 499765)) (node (lf 16443613413) (lf 8781316789903305113614) (lf 16443613413) (lf 16443613413)) (lf 3195173))) (node (node (node (lf 4764852231) (lf 3309929) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 9372026940224896368670) (lf 130303739076749) (lf 130303739076749)) (node (lf 127557309087940) (lf 13288824902) (lf 127557309087940) (lf 127557309087940)) (node (lf 69826438324271) (lf 8560027923010472411158) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3288457225) (lf 95667712540696) (lf 3288457225) (lf 3288457225)) (node (lf 12282388627) (lf 7822230229749414133804) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 1130533262130511942) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679221) (lf 135255903092846) (lf 7852679221) (lf 7852679221))) (node (node (lf 118209782161559) (lf 6641539521041959993372) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 9371864822732938641460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 7674674271766769500168) (lf 14832738461) (lf 14832738461)) (lf 1148555359906676926)) (node (node (lf 999886538786652302) (lf 95668115193886) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309039) (lf 1130494775062216712) (lf 4228309039) (lf 4228309039)) (node (lf 7986798631) (lf 114358739402766) (lf 7986798631) (lf 7986798631)) (lf 3506479))) (node (node (node (lf 1188963496369373188) (lf 3195253) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 91277957943850287122169870) (lf 139649654702126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 882795697320525860) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 108862657576996) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161207443) (lf 7822194189957278826520) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 7822338316140471222316) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 1130537662861443182) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975162423) (lf 8707655927592038826022) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 31337759301653) (lf 116558702215196) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526453) (lf 8855355989767643299894) (lf 12953526453) (lf 12953526453)) (node (lf 6510338129) (lf 9076473701182937939980) (lf 6510338129) (lf 6510338129)) (lf 3293443)) (node (node (lf 125355869642884) (lf 7822194193255813709854) (lf 125355869642884) (lf 125355869642884)) (node (lf 1581121) (lf 1130511268005314572) (lf 1581121) (lf 1581121)) (node (lf 197919140266084) (lf 9076689875064563744782) (lf 197919140266084) (lf 197919140266084)) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 7084369466302363254814) (lf 11745468587) (lf 11745468587)) (node (lf 1459221259950268420) (lf 1130485979774369812) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 1941613) (lf 7231862348601457147924) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049483) (lf 3441023) (lf 95118293049483) (lf 95118293049483)) (node (lf 1450033) (lf 116561923440716) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 936845489918836784) (lf 6510223437) (lf 6510223437)) (node (lf 132507192107217) (lf 127555160834096) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108257235077) (lf 7822239225953552613400) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 8855256906177794457646) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 5534689829625983565832) (lf 1810635) (lf 1810635)) (node (lf 16577896633) (lf 8781587024572645507120) (lf 16577896633) (lf 16577896633))) (node (node (lf 253979) (lf 6715425576528734748700) (lf 253979) (lf 253979)) (node (lf 2056371) (lf 8265105220901695832128) (lf 2056371) (lf 2056371)) (node (lf 7852597349) (lf 7674674273965792755724) (lf 7852597349) (lf 7852597349)) (lf 3375389))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 8855355976573503766558) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430036103) (lf 16845553686) (lf 14430036103) (lf 14430036103)) (node (lf 132507057823917) (lf 101165136543766) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 25840603750407) (lf 86871619387416) (lf 25840603750407) (lf 25840603750407)) (node (lf 105564995961004) (lf 139654083887216) (lf 105564995961004) (lf 105564995961004)) (node (lf 1089988771796639890) (lf 1130538758749208632) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7852679219) (lf 129755660517446) (lf 7852679219) (lf 7852679219))) (node (node (lf 47830836371475) (lf 116558433779736) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107859607) (lf 9371900848231422787630) (lf 101717107859607) (lf 101717107859607)) (node (lf 794717) (lf 129751499767816) (lf 794717) (lf 794717)) (node (lf 1711438234393477180) (lf 1071965571556163654) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 990895282651873428) (lf 8855355975473992138780) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559221) (lf 131956428636256) (lf 12953559221) (lf 12953559221)) (node (lf 16443547813) (lf 6789077437138304417806) (lf 16443547813) (lf 16443547813)) (lf 3211559))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488486540) (lf 105564659515436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 127557309087880) (lf 15570526312) (lf 127557309087880) (lf 127557309087880)) (node (lf 132507192090799) (lf 7231916392896497319958) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5435924489) (lf 112160387203096) (lf 5435924489) (lf 5435924489)) (node (lf 31339638579237) (lf 7527091331768779194412) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098995421161226388) (lf 138001997889606) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724904574675183108148) (lf 16509829238) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615985488007) (lf 86871887822876) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558553) (lf 139650057355316) (lf 35737953558553) (lf 35737953558553)) (node (lf 8523620447) (lf 78074720927756) (lf 8523620447) (lf 8523620447)) (lf 8658083905)) (node (node (lf 1351717) (lf 112160789856286) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 1130512367248523272) (lf 8523341871) (lf 8523341871)) (node (lf 15638257863) (lf 134149948997646) (lf 15638257863) (lf 15638257863)) (lf 3391797))) (node (node (node (lf 1006739467) (lf 3228023) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 116560312827956) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510062301381) (lf 1130504672680280102) (lf 121510062301381) (lf 121510062301381)) (node (lf 70926084202601) (lf 130852890460196) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 29139004497941) (lf 6641611576436974796824) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573477) (lf 131952938975276) (lf 134702322573477) (lf 134702322573477)) (node (lf 999917328870719638) (lf 1130538762775740532) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13798700558169410289718) (lf 8560181054193896308774) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 3825410071) (lf 6641602571436743295004) (lf 3825410071) (lf 3825410071)) (node (lf 516157) (lf 139650191573046) (lf 516157) (lf 516157)) (node (lf 123709958095056) (lf 114358605185036) (lf 123709958095056) (lf 123709958095056)) (lf 3547567)) (node (node (lf 30239724199943) (lf 9371720695450234617886) (lf 30239724199943) (lf 30239724199943)) (node (lf 96718788228421268288241712) (lf 1130534357749841932) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16175145191) (lf 6051207677487115059220) (lf 16175145191) (lf 16175145191)) (lf 3473729)))) (node (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 7896026205547059920926) (lf 15772016811) (lf 15772016811)) (node (lf 13758931077) (lf 792714901499109396) (lf 13758931077) (lf 13758931077)) (node (lf 7584194661) (lf 9076536755975767752724) (lf 7584194661) (lf 7584194661))) (node (node (lf 112710479093893) (lf 85772107743256) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477615) (lf 1753174) (lf 4362477615) (lf 4362477615)) (node (lf 16174948557) (lf 1071953478740197424) (lf 16174948557) (lf 16174948557)) (node (lf 132507191877809) (lf 135251742343216) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117110136348821) (lf 7527136356769936703512) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772698647) (lf 7822284274044454305838) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827019) (lf 666607520231620616) (lf 1827019) (lf 1827019)) (node (lf 135256306679992) (lf 9003056039848619868208) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1302683) (lf 7084369465202851627036) (lf 1302683) (lf 1302683)) (node (lf 9224227824150015983770) (lf 9371954901322555981888) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315693637) (lf 8707754992490189996044) (lf 7315693637) (lf 7315693637)) (lf 3522845))) (node (node (node (lf 13221798021) (lf 3195235) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 131951999451166) (lf 97318390292645) (lf 97318390292645)) (node (lf 13356277897) (lf 11141341222) (lf 13356277897) (lf 13356277897)) (node (lf 1080994218402152620) (lf 127553416003606) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 86871016292486) (lf 7084261376612771282968) (lf 86871016292486) (lf 86871016292486)) (node (lf 131954281685164) (lf 95669054717996) (lf 131954281685164) (lf 131954281685164)) (node (lf 7852433477) (lf 1130531062973005892) (lf 7852433477) (lf 7852433477)) (node (lf 16443662547) (lf 129756331606096) (lf 16443662547) (lf 16443662547))) (node (node (lf 87421443301523) (lf 8265096191712208519192) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968418967) (lf 8855256909476329340980) (lf 135801968418967) (lf 135801968418967)) (node (lf 761933) (lf 9127854088) (lf 761933) (lf 761933)) (node (lf 14093889002893308969054) (lf 1062977063999078504) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 10551816850382935736334) (lf 131951865233436) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12685058205) (lf 9372026971011221946454) (lf 12685058205) (lf 12685058205)) (node (lf 7449944167) (lf 9002686725987477143566) (lf 7449944167) (lf 7449944167)) (lf 3244331))) (node (node (node (lf 10134610055) (lf 3244399) (lf 10134610055) (lf 10134610055)) (node (lf 26941189349391) (lf 131952938975276) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980235) (lf 16846274670) (lf 13758980235) (lf 13758980235)) (node (lf 140203773485231) (lf 7305739397988488773654) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1225023082331226120) (lf 123155503644696) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 64324987412517) (lf 9371765739143089799212) (lf 64324987412517) (lf 64324987412517)) (node (lf 7986667603) (lf 114359612211280) (lf 7986667603) (lf 7986667603)) (node (lf 16443547829) (lf 8560118002699601379364) (lf 16443547829) (lf 16443547829))) (node (node (lf 6715326495144419672198) (lf 9371657643955939688476) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1405158271937314840) (lf 7527136373262611120182) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 8523603999) (lf 8707529812508821061644) (lf 8523603999) (lf 8523603999)) (lf 8657969249)) (node (node (lf 1315106070263537668) (lf 131951999451166) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12953575583) (lf 1130537656016338952) (lf 12953575583) (lf 12953575583)) (node (lf 16040911015) (lf 6494001589552452780046) (lf 16040911015) (lf 16040911015)) (lf 3178809))) (node (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 131404458762415) (lf 1490998) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306960629957) (lf 1130512369261789222) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856716849) (lf 96768163708966) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980732527781374738436) (lf 95667712540696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 9371900847131911159852) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510272597) (lf 5534653800828964536328) (lf 6510272597) (lf 6510272597)) (node (lf 17114783975) (lf 7674674293757002055728) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410057) (lf 94568469331996) (lf 3825410057) (lf 3825410057)) (node (lf 11584834534455200006170) (lf 7822338327135587500096) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101296848) (lf 134149814779916) (lf 15101296848) (lf 15101296848)) (lf 3293449)) (node (node (lf 1324114369164140550) (lf 95668115193886) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 11806492703664571351088) (lf 10403037198) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1908965) (lf 675621316556144660) (lf 1908965) (lf 1908965)) (lf 3178821))))) (node (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 126455515504774) (lf 9371729702649489375262) (lf 126455515504774) (lf 126455515504774)) (node (lf 106115624304824) (lf 1130511268139532302) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315742763) (lf 114359142055956) (lf 7315742763) (lf 7315742763))) (node (node (lf 42333143932939) (lf 3441021) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403384938639) (lf 112163071557696) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 1130537658029604902) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 70926084153425) (lf 129753513033766) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 99516339626131) (lf 7527082313574408159256) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 7527082325669036064814) (lf 134702322458773) (lf 134702322458773)) (node (lf 189121772027928) (lf 9076428662987640897544) (lf 189121772027928) (lf 189121772027928)) (node (lf 16577650871) (lf 8781532981377116962864) (lf 16577650871) (lf 16577650871))) (node (node (lf 828746454143238280) (lf 6641611578635998052380) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056381) (lf 123158187999296) (lf 2056381) (lf 2056381)) (node (lf 1925349) (lf 6494001588452941152268) (lf 1925349) (lf 1925349)) (lf 3522833))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 7822284265248361283614) (lf 24741897609229) (lf 24741897609229)) (node (lf 1026937276964839556) (lf 1130512368053829652) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7315693613) (lf 8707655917696434176020) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828891447050372) (lf 7084252369413516525592) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7583703085) (lf 123159530176596) (lf 7583703085) (lf 7583703085)) (node (lf 5839167571) (lf 1130512370469748792) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587536) (lf 135252279214136) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7822230218758660702340) (lf 8855301930079440338968) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424633159703) (lf 8855355985369596788782) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728667) (lf 7305586267904576503816) (lf 1728667) (lf 1728667)) (node (lf 2089211) (lf 8707746009480191049784) (lf 2089211) (lf 2089211))) (node (node (lf 10478164998020038606868) (lf 105563585773596) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 532541) (lf 8855392030659290234956) (lf 532541) (lf 532541)) (node (lf 15906709733) (lf 5534689832924518449166) (lf 15906709733) (lf 15906709733)) (lf 3490079))) (node (node (node (lf 4764803079) (lf 3211625) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577765) (lf 8855401012569777553438) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027366537) (lf 16845832248) (lf 14027366537) (lf 14027366537)) (node (lf 1957999) (lf 6125057705276382412822) (lf 1957999) (lf 1957999))) (node (node (lf 1006739465) (lf 8855148807692109463576) (lf 1006739465) (lf 1006739465)) (node (lf 12282405043) (lf 7084360466799689891884) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 138001863671876) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 135255500439656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171548823) (lf 9372026936926361485336) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651925142) (lf 112162266251316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 8707655911099364409352) (lf 15101304989) (lf 15101304989)) (lf 1148555360443678942)) (node (node (lf 105014031999119) (lf 8855401011470265925660) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592303) (lf 1130485978969063432) (lf 4362592303) (lf 4362592303)) (node (lf 7449927751) (lf 101164599672846) (lf 7449927751) (lf 7449927751)) (lf 3506477))) (node (node (node (lf 13356032135) (lf 3408241) (lf 13356032135) (lf 13356032135)) (node (lf 61027123585063) (lf 116559910174766) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928820162629) (lf 1269888) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144046262788341934) (lf 96768029491236) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013707411) (lf 7084324427007554584600) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 8855301941074556616748) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003799) (lf 1130534364192292972) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975260759) (lf 9003074047650059616292) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7896026205551422750854) (lf 105563585773596) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 112162400469046) (lf 12953526455) (lf 12953526455)) (node (lf 14967038111) (lf 8559964867118130970636) (lf 14967038111) (lf 14967038111)) (lf 3227907)) (node (node (lf 125906229436549) (lf 7084324430306089467934) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819226783) (lf 10403020812) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 8560081961807954444302) (lf 1908841) (lf 1908841)) (lf 3473723)))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 7896017198347805163550) (lf 3154485291) (lf 3154485291)) (node (lf 1613893) (lf 1071941932995690510) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 135249863294996) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167620109) (lf 3359103) (lf 5167620109) (lf 5167620109)) (node (lf 8781505959783715651726) (lf 131954281152576) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898083468) (lf 1130511270421233712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 111225898279995991730552880) (lf 107763951239216) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 99516339658901) (lf 7084369463003828371480) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 7527091332868290822190) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765570287955020955674) (lf 6493893499862860808200) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 140204310192311) (lf 8781541988576371720240) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 101165338640520) (lf 7822203199355556839452) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056383) (lf 8265096213702441074752) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 8560081960708442816524) (lf 1990891) (lf 1990891)) (lf 3211543))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 112160789856286) (lf 59926672416805) (lf 59926672416805)) (node (lf 179227241013254) (lf 1130537656821645332) (lf 179227241013254) (lf 179227241013254)) (node (lf 132507057873069) (lf 90170020102166) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171471) (lf 7895909108658213191704) (lf 1171471) (lf 1171471)) (node (lf 132503030849709) (lf 131955757547606) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 1130533261190987832) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367650955440) (lf 135253084520516) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 30238650343447) (lf 7896125281440327368728) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 123156980039726) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 101164197019656) (lf 1810525) (lf 1810525)) (node (lf 1711438234930479196) (lf 1071957874974769208) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 121506572181645) (lf 9371810766343270563868) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094009373) (lf 139652204838996) (lf 4094009373) (lf 4094009373)) (node (lf 15906676933) (lf 666610818766503950) (lf 15906676933) (lf 15906676933)) (lf 3309861))) (node (node (node (lf 2617434119) (lf 3342697) (lf 2617434119) (lf 2617434119)) (node (lf 6936768500368374268044) (lf 95669054717996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114362498449544) (lf 16845946950) (lf 114362498449544) (lf 114362498449544)) (node (lf 69826438291503) (lf 9076536757075279380502) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5435940873) (lf 98966247473176) (lf 5435940873) (lf 5435940873)) (node (lf 16308953267) (lf 8855247897879028072492) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364932) (lf 1071965573368102982) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852564565) (lf 15972958318) (lf 7852564565) (lf 7852564565))) (node (node (lf 100615985488019) (lf 6715326497336932417564) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515577) (lf 116560312827956) (lf 1515577) (lf 1515577)) (node (lf 1008927826794610844) (lf 828737106817253384) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 9408965512754617893054)) (node (node (lf 999903581552459926) (lf 98966650126366) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309023) (lf 1130500272620437512) (lf 4228309023) (lf 4228309023)) (node (lf 6912794663) (lf 127552879132686) (lf 6912794663) (lf 6912794663)) (lf 3244337))) (node (node (node (lf 10268778631) (lf 3228021) (lf 10268778631) (lf 10268778631)) (node (lf 97318524510375) (lf 100067638165556) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344237589254090412032012) (lf 891802896575283236) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 70926084202605) (lf 114360215797796) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14161436819) (lf 7895981166252251250712) (lf 14161436819) (lf 14161436819)) (node (lf 101716973740181) (lf 8855355984270085161004) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068487) (lf 1130538762373087342) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975031351) (lf 8781442903887011250214) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1677910037) (lf 131951865233436) (lf 1677910037) (lf 1677910037)) (node (lf 12416622745) (lf 116560447045686) (lf 12416622745) (lf 12416622745)) (node (lf 8657838161) (lf 90169349013516) (lf 8657838161) (lf 8657838161)) (lf 3350935)) (node (node (lf 125356406513796) (lf 7895981169550786134046) (lf 125356406513796) (lf 125356406513796)) (node (lf 35738222010417) (lf 1130512367516958732) (lf 35738222010417) (lf 35738222010417)) (node (lf 197919610052710) (lf 8781587005880947834894) (lf 197919610052710) (lf 197919610052710)) (lf 3375425)))) (node (node (node (node (lf 872488965) (lf 3244363) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 7527091324072197799966) (lf 11611234443) (lf 11611234443)) (node (lf 1459221260487139332) (lf 10403086356) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7584194667) (lf 8560027921910960783380) (lf 7584194667) (lf 7584194667))) (node (node (lf 112710479093899) (lf 3506559) (lf 112710479093899) (lf 112710479093899)) (node (lf 35737416622125) (lf 131955086458956) (lf 35737416622125) (lf 35737416622125)) (node (lf 7583965261) (lf 1130531061630828592) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107185) (lf 129754184122416) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136316053) (lf 7896026202248525037592) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772796967) (lf 9371765740242601426990) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056413) (lf 81372987424776) (lf 2056413) (lf 2056413)) (node (lf 16577798329) (lf 9002947953457562779696) (lf 16577798329) (lf 16577798329))) (node (node (lf 221203) (lf 7527082315773431414812) (lf 221203) (lf 221203)) (node (lf 1400987) (lf 8855401031261475225664) (lf 1400987) (lf 1400987)) (node (lf 7047258181) (lf 8707691942095406694412) (lf 7047258181) (lf 7047258181)) (lf 3391773))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 90671650296583557193433100) (lf 9371864810638310735902) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 126458200121478) (lf 1130511268676403222) (lf 126458200121478) (lf 126458200121478)) (node (lf 132507057627309) (lf 107762206408726) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96217938911371) (lf 6346391613663047041048) (lf 96217938911371) (lf 96217938911371)) (node (lf 131953275027628) (lf 6641611587432091074604) (lf 131953275027628) (lf 131953275027628)) (node (lf 1744981) (lf 891820488761327684) (lf 1744981) (lf 1744981)) (node (lf 7986896947) (lf 130855172161606) (lf 7986896947) (lf 7986896947))) (node (node (lf 47830836371463) (lf 117657945423896) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802102669479) (lf 9372026949020989390894) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321693) (lf 130851011411976) (lf 6510321693) (lf 6510321693)) (node (lf 1711431637323710524) (lf 1044949471350030416) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 990895282651873420) (lf 9371864809538799108124) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559213) (lf 139654083887216) (lf 12953559213) (lf 12953559213)) (node (lf 15369543845) (lf 7305586271203111387150) (lf 15369543845) (lf 15369543845)) (lf 3260711))) (node (node (node (lf 10134560903) (lf 3260781) (lf 10134560903) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 112161729380396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 127557309071496) (lf 16846225512) (lf 127557309071496) (lf 127557309071496)) (node (lf 140203907735783) (lf 7305703369191469744150) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5436219405) (lf 1245208) (lf 5436219405) (lf 5436219405)) (node (lf 31339638579221) (lf 100067101294636) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002017000365523092) (lf 1130531063778312272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662549) (lf 7305658340891777351716) (lf 16443662549) (lf 16443662549))) (node (node (lf 118208171532423) (lf 7822131141761518780444) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953542169) (lf 8855392017465150701620) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338079) (lf 5534689831825006821388) (lf 6510338079) (lf 6510338079)) (lf 70927023743073)) (node (node (lf 29140078338053) (lf 1294366) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523341855) (lf 1130531058946473992) (lf 8523341855) (lf 8523341855)) (node (lf 15638257831) (lf 135249460641806) (lf 15638257831) (lf 15638257831)) (lf 3424565))) (node (node (node (lf 2885804043) (lf 3252619) (lf 2885804043) (lf 2885804043)) (node (lf 97318524477583) (lf 131953475846196) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323589) (lf 882796796832153638) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913489) (lf 134151425392676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190542357) (lf 6715398552731947221016) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573461) (lf 139649520484396) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951382) (lf 138005084897396) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114783987) (lf 8781587019075087368230) (lf 17114783987) (lf 17114783987))) (node (node (lf 31337759285257) (lf 6715389547731715719196) (lf 31337759285257) (lf 31337759285257)) (node (lf 499755) (lf 8855392018564662329398) (lf 499755) (lf 499755)) (node (lf 15101313244) (lf 127552744914956) (lf 15101313244) (lf 15101313244)) (lf 3178761)) (node (node (lf 56628540203047) (lf 6641611579735509680158) (lf 56628540203047) (lf 56628540203047)) (node (lf 11806492703664705601592) (lf 1130537656284774412) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908967) (lf 6493929535256949604372) (lf 1908967) (lf 1908967)) (lf 3506497)))) (node (node (node (node (lf 1409392645) (lf 3211609) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981860438154) (lf 8855256897381701435422) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14295801989) (lf 792718756500865044) (lf 14295801989) (lf 14295801989)) (node (lf 7584194637) (lf 7305658332095684329492) (lf 7584194637) (lf 7584194637))) (node (node (lf 112711552835717) (lf 6346382606463792283672) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446959) (lf 1835104) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353741) (lf 1130534360165761072) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 11812208688) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117110136283269) (lf 105563317338136) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424767508519) (lf 8855301942174068244526) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056415) (lf 82472499068936) (lf 2056415) (lf 2056415)) (node (lf 16510779576) (lf 9076843016143592292400) (lf 16510779576) (lf 16510779576))) (node (node (lf 1269907) (lf 7527091322972686172188) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 9372026958916594040896) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 9076689873965052117004) (lf 7315693605) (lf 7315693605)) (lf 3359007))) (node (node (node (lf 1105927) (lf 3228003) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 139648580960286) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638077639) (lf 16845684774) (lf 15638077639) (lf 15638077639)) (node (lf 8855504637150434525356) (lf 129752439291926) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95667109314694) (lf 7526983234382605828120) (lf 95667109314694) (lf 95667109314694)) (node (lf 1466419) (lf 7822203208151649861676) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 1130533261996294212) (lf 5704818709) (lf 5704818709)) (node (lf 16443662515) (lf 130855843250256) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615582834835) (lf 8855392002071987912728) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 7527136372163099492404) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241755165) (lf 7305658325498614562824) (lf 6241755165) (lf 6241755165)) (node (lf 14093889002893308837950) (lf 1071984263253835880) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 10551960965571011592206) (lf 139648446742556) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12684992669) (lf 9372026976508780085344) (lf 12684992669) (lf 12684992669)) (node (lf 7986815079) (lf 9076473702282449567758) (lf 7986815079) (lf 7986815079)) (lf 3309867))) (node (node (node (lf 11208351879) (lf 3260783) (lf 11208351879) (lf 11208351879)) (node (lf 26941189316623) (lf 139649520484396) (lf 26941189316623) (lf 26941189316623)) (node (lf 128656552321162) (lf 16846323828) (lf 128656552321162) (lf 128656552321162)) (node (lf 140203773452463) (lf 7674674279463350894614) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1225023082331209736) (lf 139648178307096) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 64324987412501) (lf 7527136367765052981292) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839151127) (lf 1130533264412213352) (lf 5839151127) (lf 5839151127)) (node (lf 16443416757) (lf 9076626836764408348708) (lf 16443416757) (lf 16443416757))) (node (node (lf 7895918115861830975622) (lf 94568469331996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719541) (lf 105565330604086) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321431) (lf 82472767504396) (lf 15101321431) (lf 15101321431)) (lf 8657969217)) (node (node (lf 10773348927599370608644) (lf 139648580960286) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 17114341567) (lf 1130538755527983112) (lf 17114341567) (lf 17114341567)) (node (lf 16577781959) (lf 7674593210272011567118) (lf 16577781959) (lf 16577781959)) (lf 3211577))) (node (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 116560447045686) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793800333) (lf 936839992360697894) (lf 121509793800333) (lf 121509793800333)) (node (lf 70926084186217) (lf 107763280150566) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 83418980840614172431630340) (lf 7822203197156533583896) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 9371909854331165917228) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167513) (lf 76974940848136) (lf 5839167513) (lf 5839167513)) (node (lf 17114783959) (lf 8560118009296671146032) (lf 17114783959) (lf 17114783959))) (node (node (lf 84122774184073) (lf 7822194192156302082076) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564861) (lf 8855355995265201438784) (lf 1564861) (lf 1564861)) (node (lf 843877) (lf 135249326424076) (lf 843877) (lf 843877)) (lf 3326217)) (node (node (lf 100617059360903) (lf 7822203200455068467230) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115691389105) (lf 738675560569667598) (lf 106115691389105) (lf 106115691389105)) (node (lf 1974505) (lf 90169885884436) (lf 1974505) (lf 1974505)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p34006 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40ee1e383f4a07314d439750378f5640d643e88088d7b1ca435e50338b2e105235ec6bd0a5940c61708599004a07723eec5970bd91ece1ac87b310fa1f72817c21500fa02ea816c0e5024540ae0e783eb07ce1992056c56907d61d32054c0a9001202b2814c49501b53dee1f18f7aa04f152420c8486a04b1c9c2b2870f0e95408e0ca83cf025e0702810c5ff093a1ac2410c3c71041407e1d886290e6940761d385350aa63fbe2b883f91f7f20d441b87f6839f06740e74fb98ac22e727d1c215055a0a3a5dfc53d0c3e3db25cec72707be1d325cdcbbf173a1d445cd4bbf8ebe1d545df4e91832613040d3412b85621aa2092c125001604aa743c02f1d0b16d4206c2ff03dd102e206837f08153a0e307845e818701940614e818e4e1bdc3a5851b0d8d39fe2b887411c633d8c41744f1855a3e8a061c4f11fb901ae1f4874e807f19e42de85ee8007010c0228047008201ac06980031b9638e47488e81007e09dc0618202986716640ed40c38186051446b400381a6010c0228041007e000c6198db11c6238cc13b85e3018610dc7eb856707c6073a001c0d301aa0114020803f000639fc7498dcd1d063a1c7df4e7f8006034c0358045008200fc7428e871cfe00fc2f190111fae3efc1a08dcf1ba6375c34e85bf0cc610e43058dc91f723742743ce871b8609fc7444e8784f209dc6e94e859b8a39f474c82871f7d000e06980d5008a010401f80031d26373474182770f63178c1034003808a010401f80030f623a1474390111f7e373a742c43f1d093a1e13b843f1b9d1ec6001806b008a01047438e7f007e1ec47dfcfd70bc6030c0ac84369d0f000c069806b008a01047df8e871fdd3f4e19a82089f7f09dc3d8c4391b921ec47e98fbf1b8211b46d48dd1203700e480cc2471d3716c40f6400381a601ac022803f1cfa178c21f84371d2a136c21c85bd1d1e1ec47e98ff70006399c23684bd1c023a5c74d80390b62405e18381eea02b0f943a450138d3a1992808c5d7040d3fde0008ff6a01f0b3c1ce500d8dbe1c82805c2c706893ff601d812690430e9c1fc47df9ffe1f7a3b5c76b1042141a7f8c0e502c51d3e393874e8fc321843f04e7f9d0e10e473f4e87807e10fc7428e871d12176c21b84f11ffa16fc7454fef88723fba743c03f087e3a142de8ffd086e16142c585df1d163fc4230846d0f623a1c73286a3048e18fa7fec43f1d0a165c26d84f11d163fc4230846d0bda3ff47435009807a004a803c4ab0a5911f62d7847d084d401680185ec90b321f442c4c119822303c29650039ffe211a402c82d100903f635282ba800712fc001800101f9400640f8fff90fe1eb27fec84b0d461dac25188210ad614227fdc0e707393fe601c8307024d1ec62de859700023f4c2f68091109e076c3b7c76f0f6102060d080809f7f12fc7df427584ea09bc1ce4fbf8002165c2de8fbe9fef165c7dfc5ed0f133edc20b40fd8a0e3efc40f887f011e1e2407e4fb988da3ee27fac84b1f8f2184410479f9f8e1e7a601c5db0bc60a2a3d4cfb518051dd63d485710eea20e27f2cfe50f3d3fce323828e9fe316fc7dc4fef9b923a3c13b8e7e9fdb17841044feb81ca05727f4c49b0ae93d4e2a38f529fcf0efc0da4fe5912220ba7f1c11b0212004a7f0c105022a004a0dac54b03693f7e2a484d09fbb177c21b4fdb9f9215c27ecc5e3086d3f160cd8fc49faf178c1054fd58956135a7e9c5bd1f713f0e0cd8fc28f1721843c5485590ee21527e8c87f0ffd3f3e2f182089f9b215443b88009f971e5c41847c3910a1f0a7e4c88310613f1e44888809f8b15347e1c3b9036d3f06402882d0f5d3efe00084131f7b141c7ddc7ff10fe207a7aac54d1ea91d2639387489f7300042cb84150bda3ede3ff887f108d3ed60ce81a101793d6e2c18f5b10a13ece7d48fb18c1618f2432c8650d193ebe3eb887b110d3eb610a828a9f5716342c786609f5316142c386609f4f3d3c445488f810618547ce4865911e22444324869823e109426c47718ee221a27c7c3af1f1d3e967b188809f470edc201434d869a3e861c882929f3f02740db4f9d842a09527cdc7b310fa1ff27c0c3c51f013e667c383f69f2f1dc43c180da8f771fc43cbc8850f2d1e167c383f48ee71dcc3c247658eca1eec10941d1817207423eac8850fa9219e43386909f2b0aa41fc4f9381e61b242694f918c4208ea7c7c5410c421cd27c6c2c71f1708541dd839c9f13064c2a081a69f0f220c3f84f85877a043c1fe4f83836e06cc1de81269f030b041944f7f8a821cca7bec11703213dee0ce8145039d199e43e87b28ccb19942c586668183030400680c29ef322641fa87f98eea1fe241dc7651076160a7bbc149031d1f2e43587ca9eeb09b443287c991221f227b9c0e500253dc60ce81d09edf12ac2694f6d8d1a1cd4433c867110722144414f6b832a0aa41e483f903863da63f78f6791221e7a7b2c8970f4f20dc3d34f639122223a7b0c08304a93d7e1da84029ebb0eec1284f5b90fa20ea7acc3f91eaf223c44887ee9eab066c0508f53877e06da7a8c3c7074a064c14b83f9011a1fdc0d48f4f8ee61e6a7a6c193011a06a47a5c0db0f031e5c4428780836b066c08881b487fb066c0da43fb87fa0dd41fd4f49832614dc1d281a69e8f06542ab83c903813d161aa83c507f53d0e30983970a59) (ReplayFast.packedGroup 6 0x6540e041bf832a06fa0e8c3e703a11e763fd879c8f0f1fec3c347e9906e1fa23f6c83710691dfe3f6877e8fa720b43e9476d905a1db2411c82d104520464168810903721ac40d478390d61e0a3ebc87b0fad1f9e44287e68f7f22143df450f9122143a3dec8610f792066430887888b321dc22c476990ee1da2162c87f05891f9643e87e48b07210c2c148179082160a40ac83f0b05143e413850e8fd320ac28747e79052143a22cc81708b11f9640a84588fa7206422c437d8fd20df23e8c7e706f91efe3f2837c858b1f4416247bd8fa60b12109c7bf04251da63de8212800b1da400247678ece00123b6c76d0009453e2c7863ca1ff066c87f50f5809a43d286ac05321a941663949058a0ef167c83b504f80a6413a278c3db09e13d4e0cd8f5281e3067c07846c78e521b1a3a3c7270e8d1d2e393874a8e9b1c9c3a641b1833606c20d9c19b036506e60cd81b88c271cac30941cd833a07320e9c19d03a5072e0ce81ca9eff0ecc7bf4fed80c63fb27e9c0631fa543de02f90f6a04b0f9481240ad8e4e02b27ebc0671fad45361c8838b0689452e25584f2a29304f400951478b8644bc0fe50c585ee0e7212cc0e52189094e129838304b145163838720a28713ec7dd850a8f6f016c21b47918cda17a2277c04f09de1e443db5141804e449a857c5bf225e42ba89fc60b0c75431e863842e9f1b0f847c6479b8f360df441b87e8a27b0b4c093513b80b2439a821c03f04c2410a89cc2610cf2411289bc163002202fa89ac56500d544ce2ec860b0b2144c601387dd1f6e449a829d053225f41042f6512d80e6002405f4fed86823fb2895c33722531784102432d8412081c19682748c8b1534322481d910a2072893c5972161213e02285ed109e4482306c7bb07e5132e0338fd8898f132c26342fb8b860bea120c60d048144962e0842ea247170485d506780c60d048335121803205e4036511f89c610c288ec6890bdd446e19a8fcea23301ec296511780c210da88ac5970b7a19e42f551138b2a4212873c5e121cd213e427877ea2231a0c2f5510fa08e01b2277c0e102de04ea275c4ef09d5216e301883d8ca2160c42d887f107944362a484d290bf21e4430885e9cff155473f510b8b8a442630190ed8dea21ce876887290a721fc42947b3863e1ecc829485d90ee21722bcc5610af11f8e44887e306f9441e1ef8408a20b138c23f51038efe1fb4409842ca203163c331447f8b9e11fc18e90d4a1c71c1c1a444d9805a01ca26ac4d50a261362412c05321c51e4e07084bf0276141c3c987ed104911fe23f8430a1ff152c0d950fd8b0e198a87dc3d906860e04201478d804e12fc070841702761ff443e878c85f70c740fe42ef85f60bbc1ce50e38b9611fc829481f808e438c03647ff8ffe12fc43f881f0a1543e6301862aa1ef09dc80850c384b602fa274c32709d2435423fd0c3102111ce23f84730a5913ae275852ca1eb171c217427190fe1ffc27d424184e2090403e821ea1e705340c750f18dee1642877c0470b9543b643f883d0b0543ae4088651105a218a874c04520a7173482950e7866e0822872c01d082d438e3bf87ed1026413a870c60b0cc53fc60c08ff0a1bf1a4c2e88662a1bb1e5c3d050db843a0e72823d0470ffd43660d68128a1af007427d50d58b9e07f27e9c5d71fa5434e12f81faa1a3204486181fa8b97172c2708430a19f09e480850cd87d615a40e750cb909a17b2864c5c3063a1edc82090bc8493092411f839ca18f3f4440550c58602049a861c82d0f71430628e8484a17f092c24080a6a17b164c2f650bb8efe1fb4409842ea17317b485bd035108942d613081fa89f7168425e841689f313e428d84faa16712ac27b50b1897e105a857c3270f6d13a62e584e9086142b68428047215721343bec06d069720b43be434986920e241a550a9805641ba853c74b0cd14296005800702b9428e003815e8f6f170c02781fc8f231edc189c8610f210c3e1898381061d42860ca855507ae1cfc7b281c0a13f150c84ec55f0ae93f3e0338fcea137051c2b384f6a13304442a584d2a12f0e9c1d88ac6a12b1d843aa8ab2a12700ac039800d014d05960be81791c0505860b2800f02c140563809014a12300d40f4508fa11e380c0ba8df2a11f05ec0b78e34a11b0394090508b894215ea322c011012e3e0a320c6450b0e1902844c53d0122407c314823b210f22243e2c86b0f8942162e085eca107083c13650818b6e07c2263c4c70a5941fe03c80a284170f8c1f3820aa0fb0f841a1507b81ca057a427c7ed109d41e683085f0a0ef008411a81daa0eb0394093507380f202fa838c079017541be03c80a6a0db0e74835c6c305a141a628f839ca0c7042483150678bc2082a7d1c3db1f4515f62a18545084d15ee2be85110af51fae1be87fb0fd5225619488950fb721ec3ed50658b66109c2a584cd07f9418e2a583fca0c3211481a842e836f066c0db505f8ac615d282ec0790149416e0d0819b0149416625686c690db21fc436505780f202f282ac2170025414e18f81fca0a30f6c201504f8b9e10ba826c053086121c64308870a0970b1c1ce50498bba1642683c0d701b2341a3d6c7ad208f21fc3bc47cf90ee1f3a822c5eb208707ec820c66710892026404887d0eed40fe0078011017940f610a82888d83164439486c10a59)) (q (ReplayFast.packedGroup 6 0x475e35f82d0a1b300cc86c51d58b6e00f48c15017807216d480b51d38b3246ba741c5b7007a109a03dc07b1d0547461a59194843f184410f51cf803a01b28e6c5bd0bd9472e07282fd024d472613b9072a1970d2c86551c784d2441283cc5bd0cee41e28e2c5a52161470e2d2841503b61184110906ea38300f48c250b58b9242d28dfc5ab05fa07ba8ddc2e3237546f62d28414a377168c0ee51398b4a44e28dcc45b0c251f7e163834686b31f7c1ac4331897e461a196c6a5057909d68dc832d0b0a07bc0f682ed047a09d41ce8331040546e612182f903d146de11e839c81fb09ec1ff80fca36b1a2c2f551b39cd210528d8c05500f23d0a8d7c021045a076a8d6c02705c207728d5c5b503dd46a60ee90030bdd469e014919703b9447e88f8846a34b0b1c1f08346a347144427b51a187763e728cfc14101e1467601780592309466e2d581eca3333ffc70951979ffe211c8425195909a17ba8c9c51b0ae9464601485a521620b848c7c8070ede07728c6c05700e5462e36f84d4a31305fc03951878b4a076c7e08416a30b175c2d591838412081c0f78f8d03d946062db81eea2db16dc0f65161848a07b23b5cedd09c61dac407515f80ae060c039515b805e07a28a8d0310b32401289ec05900e5447e7ff81dca23b043c1de854d07f9434601485990bd6211c7e88fff082a076c2308221215142be014841703ba12dc89e50418b864102247c045224112262448515091d3f663338f4321aa00448b64f9f8b9e014c13090528f27009c3c94f438b9e014c33390c303f53b9e31b86aa9dcb0a1c7a14ee3a1a24222770c3e3068d3b7e2e090609dbb014488f4327864e370276dc365080539d63e287d09ce30b1c1844e6b8bc2081a40cc8191095399610e85909c373edc2f74e13908e17a26ffc6df0dba109a207c4cd084d0c9e73284291c26103c22683271cde01648af911d1e9a20d473a816921ea203c70d8fc71bfe05fc8ab85090bfe12645d84e139c2639ac2248e709c2739940268e6f08520c9c02c85e70b8211342178031101e40d47e3884515023b6c89d911d00e639cc73c848102d206142708e130a0d3b6e2e0804d085e40d44228a81101e3f1c018805922be44740398e730902092c05481690b5e109c08884b70316141c7f684e11cf139de2c5863a9ccb39947364e699f6e17a2732c32700b23f62726c3dd0811392e36f84ce9c5f146c2684d8580b601ca282c4672065104e2858fbb08250c9e73283270a0a392a3c9c4bf08251416737904f101e3f1c7268d85088644740158835001e015c71791570f261424282817502de12dc25e8e691bfe049c1808e769c3b092c8494d85a09e203c7e38d849c37203c7e3880b1fa2009c25f850b092a104a6c2c1691c3605fc71784e31b09386e3c9850b0a1212f425f84e11c361c4c70e4e4d889239aa725c327088639b270cc3e50739172e2e584e122b538567d58710864f0c9c7324e13896e109c2d785b31c3213047734df58b2a17a26c2c7930a110c9e1938e709503164c34085e8864f0c9c7378e6d209e40d442285ef0d0e39ea193ce65064e37023ffc32f02c50bee02782fa8f2715bc73d45f18ffe4502193c43d1cde17c4193805b106a39ac738804b00b6170c3ee8847108a3f44333908903f609a46c284ef8bb610da193c43d00b6060c0c2804b1fba13bc7708ee51c9a458470b83270f2513be2e184ef0b2e44c48a38df5064e3872277ce4b1dc6385419384e509dd17c621e8a8100b63f7470985f106923e7c76d8edf1dba165c8574f9fa2a205d44684e1380b6384c7cf8a9f22e3235c8b5c5011539384e8b588d69503016c7ee804b087a2a0476f8ee51dc6170c8b8913122a205fc70e4a81887a384c2f88349064e13945404e138b9a012c21e817f1c260c7c73591711ce145fe2a184d0a2fb150c2965041a2221a2c820517b8ffa45e681a904ea2ef17042178597217145d61f585691ee145ce4229084a2e3165c8a3516f9fa2211c3ee516d862a058a8b5cdff02f639a28b4c10b01e1459e2ca85eca113008c84451658b42105a8b1c133086145862728ee4a2bf0344733515d87720ff28adc80f1f8e1422709cedb1c2644c476e4e4f859203c23c4c4bf0f11392616680f09c8f1344291848690c301647a645f19c9a39247258e4f1c8e165c02588608bdf17c42bf85eea2b3158c0e651579cda138c71751558ad2074a8a9c45d01010d361f0834ca2a30c7418f8e4ea27311a420a511d9b82032c6b750d19f6e4342820d04121a11e268688597004e1e22888c04b04be44162e181faa1a3165c2f5422384460b5c3df508988d240ca35dc7250d761c8a80ec04d2039414e868904ea08716542f8501da09e173c12f90d09f3f039483d81631f230f8c7c1c5631ee13e062a381b29e9b09e47a1c5dd040d3a463c5800491232174328478d82de1e32442c5371d211e4e0b7879290ff1d8480e487d83363e0a43dc3af1e9921e62e1913890ef164c888486b8b86410a434c5c3223921862e190528f6701143d9484380a64412420c3b1211120fe3958f42906f0ec47c84835805601ca416c05500e520ae02290d289d3014c27448298a9221a20d3c193034d06f60ca81bc838706540e148278a9a3e7a0d4c193035106ae0c981aa8347064c0d141a5832606923fdc3511f0107160ca81c48383) (ReplayFast.packedGroup 6 0x2a41108cce98df316429585210a32149c06680d918de33246088cd9265e4c7a667cc33206e10ba664c5c118b2066c33c8cc92666416c0548015006e00d41108c6d0b324b7a664c5c1008e418488a4c6f98b2066c6678cc908f64c7c98980a9002a00d465b822118de44548018c32a66f4ccc82d5335849a39ba999c47b090232ea998c015003a006c6468c6b09020934055532f800e3ed2996c461206520ae2e7882aa657182c2ed86950cc54ca63ae8fdb0e694c861b1836f02c1490e01a9320a2570e5c1c6912b2486439a993c03d203107ae12381eaa64b21c436a5323829a062a990c5b1049a07b298fc47b20b54c761b48208a63700bc80c53198bb2198a98ac58b0c79411e8239120a5eb1ff412d9314899b133497a531782f242b298ac66703f54c4e01b847920b54c461cb83850336068405280a9006a0942987c19f0342019c009440d881a07bc17e84d2a61b15740e152dd8b2617aa8fac54107661cd28d7cf6907ed1ec603387b0a24f1fc41f94e918f8a1fd2628d0e709ed305e74880fe97fb05cc27191f497cf2f8c6218be70192034c5fe805517912f8e5f18c51088e305a624c0290b4a4c348d74c1797c64b740168015261e310c9888be71892305c89391d2a62300bc61d530f98aa31442258be2a61b3f0420a5199a3a616648cc530b86d205343838346a1bf182c86f4c5198a2310c06b8be6a5c70e5c1c692e2a6133ed4144530787e215bc54653058b4e0e4c293860b0b221c6438b86c6a5c70a2c971469f8d3e1902981c28f040d4c061b1830ca58f00e496352ff89b64bda97ec5d10cc14bee1a5884d0fb92f8e5e48c4301a62f8a97cc03b21194bde0238430a5eb0c1c09452f38c164122978c5970b32323401e8c6aa5df16fc2f652ed83c2093a975c04725d305f40364c7b98f641da973cfb517f1449e3d78805224d31ee3d7834b23d5031660480c518f54b960d0819d018b0a1c06252e38342067406252e187920fda96fd19918654b760cf81a100252f8e0d0819d019a02f45f151d58bc6019c8ea4093812606a2316c62d0c66164296dc5af0b5a133a96cc7610a6a3e6439a52d78ace1c1c0ac84f68fe71f6c3f952d58e56183c29652d38a9601fc03c852d070e06da968c5372439462e08f918aa59f127420e8456a59b05440ab8012a59715540c985370fcd4b2625584d0a58f0c1c95452c587c6159c0ac81cea587154c2aa8b98a58314dc95852bf87c605140e552bd8ace051c0e652bb8ace051c0e752b98a6e4ac47e585708f0f1e1c41c52b78bea10cc22652b5813a06e2959c5230a3a13da958c3af011a06a2957c5550aae28b2956c10f061d4aae2c786e2a55316d40f852a787d24a9637f82918aca1d2a146c29107160a32951c11121fd49ee1de927aa537196c94d52a18222134294fc14b031d4a762b0929b87d21d3294cc5471f094a5e7ab873ea52b0f7c94152938f9209aa948c20f05322102201c3df08054a3e25980f0a51b0f6c15b528b87b64a261b89268a50f0a5491552858a2613da3a1c55d07ae1bbc3a15283876a0dac203528180be080a93fc3d70aba1d0293ec3df080d49ee08781b0a46703cc91952798a7a1cd28efc20f23bd49de19a80631fd51d0e09c87431eca07127f9c0af1fe51f063f187c1047149d61ed927386da101a938c063040549be380874a8f9b1e9c3e6526d8772488a935c543241149a61dc8406a4cf0f6c1588408a4cb083c14d823aa4c718a429e8736a03f14f480f4faf8da63eba930c65b202941f60ff907ca4bf1db42c1525d8c6a18bc2c8525b8d923dfa92cc3cb0e7d3b6e1ec8edaa4af0eb43698732a4ab0acc88352538c961d02928c2c70619493e7c38734a49b045c26952498a8e4922925c5610aed49267a983fd006602540808012a48f0b047d7c3ad1f5e1cca922c7db0f4508162ee8204a487017c1475241895e03c291fc371080548f61ef83b724770dc420352398766150430a8734a46f043c1865211876e0ab49085235895613d2919c6c9061948c6159922aa45f045c186522d80be004a432c64b10c948062c49200a4570dc4205522985fa00e40f7486590ca1d0270ac5d91c29489e1ec8367080548962b18f7aa4470f641b38406a4430f5c39f921f9eca070a90ec0f5034d3ebe7d782e8a43712ac2675219810606aa90bc561240d485608e83fca42718a457a521187b61022907c54722b94836377873ea4170b043f152098abe15da903c5430aed4816444881b08e1480e12782190c7548062c7863a9ebf0f641af8f5ea3ff00e40f451fd86ce102a8fdc12d23f31b941a34da58c5236920f5c5ab03d53f0e2a38fc2a3ef151c0db502987b20d942034e51812202cc14c81c3205234fe3c187a49a43394469f805300a2348269fce511a7e013c6934e51808601140238e50a3eb01142e7806d101210c28d7c5a5235d47ce0bf907aa3e316ac8ddc02f03d90c6e8dd82e306b109b618d826c9ee701747b951ef8b9e07ea8f6c0e705a147ae001806c8fa3170c022910503fa0b041e6826d84da1f2c3e851e98ac21d2a887d10f09f5459600c9121208e449a261c4c322c93b9602f8ee4a3cf0d2c42691e58b8617b28f1c25b202547862e187dca3bf1f8c3e0823aa203163488051dd803242c28edc03503d91eb63d681dca37f00e48df50af8b4a42ba8ecc5671ee1))) (q (q (ReplayFast.packedGroup 6 0x48da8f5c3ab2439472600b91eaa38f01148e35139804244e28c3c029230d42c601390b08fff03ac3ff50bf806e42fa869c04b21a5024e1d780929f8315747e04fb587a23ed2636c3b318d9471602f91c8a37b00a48de51ad80a647ba8c7c53924ad130e01384c2a2db060493b515580ae47ca8a3c3b124c544ce2a59214a2570f747c145c78ce6171c13186030ca1209e0cd882683a306740e85105877206d20f8c5b103e1307e17b8c1e881f16cc20750f1807a45b2840c03d2101431e1ef8b9d22661d2a857c3dd257541e629984930ae1024e29f8092a0c3158c2bb505b87fa06dc03c8fe2a06f046c0dc5003858e04749804fc187ae1cfa7dfc3b30a821e5c44181a724663dfa7dac55924193e7e37d87050c593e6e2b083e50e9539be29d92b099bb15747b38f6303820c8439f4c598a7e316266dc11d0dbe134a66cc3bf2491333e0978f4699930f8c163814506c232ee3808346996f196c0564ca9838634fc06e4c1780ea007c60b4c9d8ab604c40e0487b854e21ea64ace310e7d32462b483eb0e953236288851b18ff1b7c9264c779f7e15c2638c14507c60d0a637c28b051e01e49164c6d8a8206a2635c6ff0e3d316604781a898ab0fa432d8748989b1bf48784c4387d615a4056874b0cae43c261ec3eb22a907c601a824d03e130ee00e8597215a17042cb9085003a211c4228fd1206a105c27f92f68417178c21b85670416073a614c01b0b3242b260fc0e723ad30460229104981f165c73490d6981b3f447ff90ae881f00ec20747918b261e42604c05701ca05fc0b14c05833e06840624bf98c162f262ed86608f53014c83c477d863a451a193c59710f10a1e2b78aac815702ac5e4828717c6067482b828717c6303462c8c0920b612043be81a10336028c1108461263e2fe422887a8850f303462c85210a4e016c02c805500ae13d45f3828720b6302424083270342066c051822120b6118462c8c090efa3014228c5a508a12ffe2d2802917fd3036003802b17c530260cd81a1049a028a602ccb718ee40746024451805211423becc6b191a00a43be4c0184c62cc25ffc4c305ce463a5fcccbb01a230123d4ce6f01a22ffa198c0290b4a076a055c33118b202ac143d31f17cd02ae14380ab18990a1e19881a1033e004c6218061180102ae5f380ab003630ec9218c5881570cc462c8be7263e02ac5f38c43050e30040ce869380be415a143c397071a067414580c1180102ae5f38c4318b202ac2d3860b0d2618ec31e847b049a1ea462c847b0ba21a4c305866304b62fe41438c0181b230325fccc5908f6118402380d918fe4ccc8f78f9b23791ea606c8e6e8efb31640cd81a1014a028c2308221049a31ac2d28451882a3f040ed43319886001c0558397071a0cc42eb8451265e4c0a218c43102ee1d363be87ae88a302ac0038be30f523162198c331000e2f8c62c80ab0b4e1d3400392e3019a3002198c331000e2f8c62c80ab0b4e1d340f9800725c603346048f9f181d0cc60038be301560cc421f8033006e11445fc80d918512fe60228035002a44843bc8fd101b2471473747a98b4e1d3630586930c76027c31e445181b232ea198c0ab087e30f405585d5000e2f8c01a8033006e3164290838d0a32149c26880d9197630a419884bf260a44ac3a68cd919b6337439d8aaa886316948d64331997630a473791911951031601a8012815731545f38c590336068406284510662005400e801b266610c4055843926690cc622880c517ce0cc43d48bf9183e1ea498792e5006e30425fccbe7018a114419887a917f24c3c01b8c6c97f32f9c062845106621ea40cf81a118da402421c8e6f19b2325463f859917f131b67da8c11991a033460247a998b24ccc003905a866311440628be718b20cc40038061263e3042198c33108a203143d48c1f98da307c7da8c0c983f31641cb838d183d31b662c8397071a325460fd30926551ea6198859708a22f9c3d48c71192a0114636803322ca307a636d31f18b11ea67da80cd18021ea45fcc04510f10cc622880c517ce019c987803318860334973833100ce03343d485bd0cf21e22198d30f006a00cc03392e517f20cc4608cc95181b0334606433198b2066c23d80a904420cc4020916486630cc45ff4bf9983e03345fc47a98a56148428c85271f6a3042228c451000e036406787a888a311445f38c6d18b2066c0d080d90146333c7e0900298db416c5f3445197ce316406c8cc88863490c63640c597ce01a42288c6f018a005400e843117f7124422a4431a66e3162062cc590336068406280d9014a4c7c0518431044209344038c9d1cdd10c623090332665031662c8007006610c46488461018a3f4481980d9266510c601a8033000e08840628fff186630ea062c0c5033e06743bc880b00da03340b48c4d0b8210c426d8fb502be2fe40b58bfa818b06840ce8047008a01040624c91833602a2637cc6f1921400e230848120663232667cc59044209346198c6a9993066c0d0933098df011c62c819b03424cc462c819b034231bc05280a308c21204110824d191a40cc6358807193b1dbc6194c6f8b82066c01a8c6b199200dc64692f10b821184863841488a32f9c0348c5918de324464e804708a20054667445183360684052931f09021142667c5c118b2066c01a92f118d641e464a847b1993) (ReplayFast.packedGroup 6 0xf5c7b38f6323f549be1f2926ea8cb0c242da830ca8c70ec411d90870e6d4bbe16392eea8c304747b7545f8a7a187c39b437d8f4e0df2a2ec30b0b624db2a2dc3cb07f14e767b18fc0a4bf4e7411d41f787961d541fc41f583ee07d492f5459841e08daa2bc5ff0e49515634d8724a8a73e1c1fc54519f0e3dfaa02c2c72809513e23391bca89b0f747b851478762451c843924c82b3159c0ac81d2a8973d3c44b539fa73e4b629e2d3c5068d5126292851709a11e063dd83f681bf1e0406f54438a76510aa0ac83500565052a23c8551091511629d83a5288703dc0d3544180aa0164144543f829241f299bd337151950261dd81e1281150f61ee8406a877003410141a5811e0692a1cc51d012a0202a1bc3b318b150d61d98f888d8f12c437c86d90d8d4f661eb855d27b249faa19ce8d063e3aa27b2c3d71ec950c61638342a83f020ca0f542f82de3472a16c1cf00ba3dc2a15c3bb0232026c0d8542980e620d401681b0a84f22047b18fb4a84b146c0e74e7d9cfa37141348e98a0e30984766502fa05e41c412a53c58bc24f12a09c3d30ea2504a05dc05500e6002405d518da14a4632a11c55b07ae3ed409c93d8a8430f4ca0942f385e60e72896c0552259507e7a78c6ca83b0b1c3808344a837015c0b14f65842a0a247d680af0c8e3d94986541980b239aa9c6c5692719505e02c8208a82b003405254138c964d147b2cf6524fd4f261f493c8a8231c04648540f89821ccaa06c5592429502e1f38f8aa46f18d491b54098136093aa03c707280b05641a35403825e0ca2989c54b262550062ae9022a7ff001c10153fda2523f5c101806309f14fbe16393c11f1a1ca49f753fb878a0d541fb53f181e64fc29fcc2c901ca0c229fbc0cf1d854fd61d38732a7e71b947e053f18106068a9f7c2c71f1a0f8439592569e57128c79553ed8dbe045c18753eb8bb21c429f4c5ff08a94f9e9c48c588c1b0f143068c5884d7023c7a541f383e602bc13553e5874a31629f1c51309e94f8602a805d03114f7e9808898a7bb3f3c27c53db829610d427c53d99eca07028fdcfc123f607029ebc5130a4612329eac79705464f4e3f883f8a77f0f2c9df4ff3a4fe3fcc98653d198ce31a47c64f2588da3c929e7c3e90ad202b413f8f70a79b3e9c63653cb8cbe19742c853c98cbe197497253c787120c229bfc2af26fd4f1602f8206a78714bc7c242198e5608641ce53c18776078c36e830a837b06547b387c9037a1f8a9a2c55d26894efe440888d19ba4c029dec5ff0e4145260a19148a7771b9438f53618c42083c11c40a181424d829dcd3891f113e5e0f186dd061d1f1e7cb87a48ee7036c3b987c6a76f0ad435653b581820ad46e253b3827a49029d8cf6903814ebe2559098a75b150439a53ab87a6070a9d4c8830e694e9e0cf82c91f154e962a083b3273e069a195c26b06f60caa9b2c5fd26c94dc605c9370a7470784089830ea56b046495a53a181660f4c97b539f9f4e3dfa9cec7c50f314d7e364935ea7371274773539983c241729cbc6dd0b21310e056865318854e563648732a7273dc403c933ea7230eec31a81e304ad4e3e2b48f7aa5270f1c410820f25261fba9c6c39d1ee201f499f4fcd9f9a18aa9c5c1070232004a9c4c7bb07f14e1e7b483f8a70b10642445383a1e213529c0cf6903854dfe62a86fd0cb640541f4821526a54df61e383c9140543f62c290fca6f7020c63653798bba4dde0318206a26f32443809136a6eb106c3db537387220e0c1855371816e004a9b7c10300251b1e16586c6a6db0c2c186936b807207b2740c2cb0db23a029b4cfed052544d637f9134a6cf0b2400953658dba1c72972cf8b05961642191c54908324b9426741bd84d60c8c0de53638762150496c8fa70e694d862a681b8a6bf045c93b51338a9a0ef4899882707fa0744322935d820e004a9a9c28b26a60a3a9adc21b05254d6601b8456a6a30ff49a881b6a6af39941ce5355806a466a873c05f21cd4d4e02f8208a6a300cc053534f836e0ff4019906ea69b1eec1fd4841854621029a5c5ff0d4d4d2606a8d70a68f0b2c1ce53458166070a9a1c39d043216429a0d1af20454cfe0e78f71267b017405f51b79ed20fca176c3bb05da46da99dc037084d44de2b483eb1922073c7b886ff00ba44da99cc01102c54cde14e8a68a66b128c76147b788ae1edc226533385723a7a998c41909094cbe648931901594c7e176839c90e315a41f5874e902f1b544388816a62704740dc4bb58ebe2ed2984c29d1041416e2a5905aa49b18a49265305843246e2981c3c51f314c063fc83f6a5ef156c0e152f18cba46e2420c3a7203e210444683790ff20fe2977c3e30739184e10c8612a2c300d48b052e9877a44ca973c1390ab60702433c61f092e219c93c52e58a46121293cc61f24f14b8e08b84d4a5b3150495852d3a1e207b40178456a4ef106426a52639f1e15047d392b0a4af164492982010689494e37d87050b214936048823a9dc30b1c7705249877a0ff291bc3bb055e078c10a82508cab195432c85909ca30f4c72852338b864b72916c19b25a548861d392d8a43b01149744c7b804231ea8d3c5a5234d46d62e091b48c8b002432250038dbe400a90ac3d524a5336e2a58cda8417019c10547918b7a1e42906c59525dd10be023842ea3e7157491051ef877a)) (q (ReplayFast.packedGroup 6 0xb248b451bb8b6246ea8cfc2c9233d56361e483f8ab1743c426b534387764d0a792cf251e514dbe019936eab131e5c0495293852e4a4a99dc5af2675561e06680c919fd35d6ac395891aea031c69955898196033c67f4fe59fca0702ac3cdcd1aaa0354685531f812202344a942f985f24c7a70cc727058e3862ac2d56913a5560eac18d7501a634caac1c0d701b233faac0c39107060c429a4ce93269234b2a18c05d00be50c2abfc2a3139555d60478978949f293caba557da6ce0e72abdc26304be3a22abcc7ed0ae155de7c383faaaeb298c14c8a54aae7017402a818ca8a70e9ca2993f4aae3274c14e89ccaadf220c80f556d8aae0f242b88fe5038555ae24a89d4aad3273414b89caaacf0a744664a4f85460a7452755659a8205e47105563853a0a8c4705339801a4ce2ab0c00f000e04a2aafc55b02720712a5bc6d7296d54167f08190a75b0ecc3cb888318da4eb40419504aa8f551ca8d555da42a3e9493c555b9f4a1cd2174c6c905d14aae2d692ab0c7555660a481ff0691555e84891ff0361555608881b8a8070f3ca015553874e219a218c01d086155462a581b6aa9f0ee493e506d80ba057a10fc21f20d955360089548aa97026c08681b0aa930faca0892a502c554f619e953c8fe70f143f9554799220ee4a1e83eb0ad2073c19c942d22ea02b40cd87272a7a0e7410f824903624a947f8546d80aa51b405e4dc59ae234b40638dc4a8df0024a3755458306073aaa1c009000e02f2aa0d4b9283554fe0178072a79f4f3c15d4bb5976a2e1aa9ec0eb20d554ee9e7922aaa730b04922c3cf248954de15b951aaa53153408695289ef33de47da5535874e0d448c795339f0e40ea9e2c6df245d0b5e01581868357064c9e282d7035502861df80a0a9bf1854a6f54d5876e0f6c15694d4a06f152c1df809b206d54c604780df18b154be82b9474a68b0f549a2552d8ace42ca946c3e129ad1cc69468406844f0ea411382e305aa1cc2a95c2691de554a604e81b2aa4f05140c55525874e1cd2a8fc6f92a3d548e37c84b109e5548637c870324b9547e381862c8d83177c36054038f461f6ca01551d841e0ea43df551b87723932a01c2c106a6500a39bc3ad0e6d0ba607982e8a6c3083c1d887c30f7e0b549b055198e0e1c7a9a6c357269a47aa8dbc351236d545e88685232a25545603f95128fe70d443f955138a92106424655118cea3a52a87c24f0c1654362d8863aaa17004400780beaa131bfc8595507876e488a194c3530651541630a8252a4170f3490554c587665312a81c0330241540604f824ea9ff1b1425982d0a8030f5ca0054fd859e0d12a46c3cb291953eea788740a9f3004400580a4a9c700440524ff39ece3d8c7f953e7874a4f9a7c4cf891efe03cca7154f7875a49e2a7ac53b1f4e463aa78c3b329e153ce1ab878123d553c6449889926031fec98054ef8e0e1c8a91fc3dd247d13262648124a9db00ac05254eb82662252a74c2cd068d539e2ea85909ceb0e041a3415987c6056216bc2e105ae39d411b53c587524f1216dc2db046d53967b492e6a9c71b247b747fb87661fea141c27f0571087e141821ea78b1e543cc87e30f8a0dec16a8236a1f7051487d489587a21bbc44a8fb48e631fac446873098e34afc0a293c518e153860ff8288a9bf08547ce8251006a53762d581eea0b30b3c36b9058a9b709bc8a654d9805e07baa6bcf671ec647ec1c88ff2a9ab085444788930f423fcaa69c707029a438c3d884f8a9a319c439a5385893a4e12a67d07d0a46409a3fdc79711063e241728f7e8fe71fcc3fd54cd8db61b5c9e547f38fe60fcaa65c6db0e4914ee1d5853b01f6069aa64c3c507ed223e1d985410f2e220c4474ff387ae3fcaa63c02d02415316a1b8fa724f14b9e1e792e6911f31b44478734a987174c38854c181d60b428c0c03d2301491609c855b065249140e054bf85624142a5ec7d70f4552ee02a80bea973002c0078072a96f1b6c2c854b584aa094401a91aaa96700d40198308a73b4e743f74d7b8cde35eaa58c3a3047108ee1d1823aa95f001c09154ada05a521aa55c30d00720c2a349c28f0d260a2aa54c00d000e029aa53c55d07ae070266ec3d719b94c361eb930ca8530f9ca1454a58a92123429184d6a94700c4244549f877a527aa14d4290172015c0e554a1a3f61fbaa4fc10f23b649ea41ec6ed107950061fb8f69280152762ec935b0025526e5ee872d17b1526610d809722a5525e2d585a9061d525632380af0519518e3109462a92712ac83ec4191fbd05560aa907ca9230834440548f8b5a18f20f3c11903ce0c3aa46d3df0e81522e1d882a70c4220dca44d0870e61487e93f83d70aba487aa43c30928ca07b2a42c5b10c79512ea258740a9070b1c36e86d924ad436e39590daa90312aca3fc5490832133a106cf63041a191c93f420d879e06547b38f63261a0c9405787e3041a0a3aa3ec155029e004aa3dd47500c60a22a3cc5491edd0c961e8855d1f820c940e053478e524d1aa3bc033006a0c3aa3ac28f051251ce2ee8208a00f1524803547187d64e4aa37c007017d51b60048072843f01f410f546b906a00ac00680a2a56b15341de92b4a8d312cc296546787460fe29aed2e9077a066c2a6911d104e19149ae9248a80f0f8ca0354618dbe152ca3051dba8ca476c18451fb8aba) (q (ReplayFast.packedGroup 6 0xa2cb208c8904c229b4155875519f107961cc8729070e147c1c785250f62178c7e780672b6e49740f2843704aa31bc0a984f6ac830e641c7828b187e1c9c1308c1114da1cec2208be0ab2f1cacacb4fcd9f9a3052a86c72b07320e3c39386610cca177414450938e5654327fbc5d10b2130eeb368ba298731cac2d882470c8530de674924317ed30961229092982b008cb264be59856490c5f247ddacee1704612901718961f748988845206a3b7460a8c3718623fb48278c1a986f1704b2d4c25acee1704b3584292c8230e466185ed108a40d476e8c3718761304612968108a530ee66185250a2e133c1c3839508a600bcb408c2522be5a0c6524c39acee30ec2e08ff7097a12fc5ee8c2f2d021f7461c8845206a3b727fbd6770b823fdc8bb5683861a0b9453a544985fe5124371568180ae05fca9f476b82ea1daa84ac31509b63022546d095151924f6393893cacff011c00c817700d924f64a0875312790bf601782fd030a59f6a5c81269523211c3c84a8d95221d4c546567b8cce2114b17431f99021b941c78395195a0d1418f8a82acf33a1c3915677acd6315ab3ad64b18b559ce39587290b2159c66769017185959be615901719d133de66390d719ed59ae2d5872b0e5259aab36c5f30b2159ae2fb8590acd314a428b848724861212b33c26114d5335ea738cd6accb14a428b93272c2e122a448c6b3102d21d637a8603112221d2992c8570d664c92b31c6030cda18aab30c73b17c1526ea4d8be0a9cf16aca73565f8d3a1982138cca10bde09c4423565d8e561c9c335866d0cc2327aadbc72b0e5256dab2dc4e1085557c629a95f0a90b1caca42863b049a11845e08023206559663458677193d595e18381f0a39700e48e556559c36435ab29c8470bdd43962cb90e4aca3165c39482ff0b6a1b8c25b84171f6e479266bcc970872036466b54e78e561ca4a73564f806a0914837564b8d46592a662c72b0a520e6c28f8517198a1b0465c51e38b2642b2657c01700322f92266c03d099932ae2dd87270cd6592c657866d0d0232c465590bd108a199c8f181faac9b11b420a564b8e56592a5e4c72b0e4e2f22b25c247290959263aa9296ac8f1c0c279564582f6141ab21c72b0e5216dc2c850438b3612f4233841090ef1cac39488770b2216ec2ed87dd007e3302641cce7222a32fa43bc5b10b6a21dc2e18c83190e1a0c821487790ee459c67456418b2e1654661563f89363a0ab1ec053208958ee11781daac73012c12f9044ac6f013489256358eb64962b19c36d297d58c6249861f265158be2cb9084ac5b0ee40d8562b85fa4242822c5c3208958a61db82b30811589e3258e7eac4b0f242ab8feeac470ec43109328a7931c9c9e456218fe222163cb8883110a3dfab0fc3df0e9558762b183dd039d077e01285a303bd586e1dd8f8b0432198a68ec17d02f63472b0cca4f1d3d1be637c8590ac2f09148785355848a4d52b0ac4db209b173c82656138ebe58463a88b8a9a930b8c6a4560f910647d29dcc3a7277158369c48f48a52f0f2c2ac929703ed582e2a29208aaf31554abc9258ac13148c28a84ceac0f2bec3148ba6ac0b50f420583b7056d580e2af9234992b155464a56018a92133a8a1c4bd228552be00794aeabff1d7454f55fd876a56ac20355fb8a86133c28d85769edf150c7b755f986e2515aafbc009000e01c4a8255f5a86a43740e054eb858253aaaf9c2a528cd57c62aa83a7079615c4417883110723d8c44187f924b21ccc1fb86e50d920d3c390522f858e0d8491755ef87ce15a48ba95ed839e04f49b855eb874e0a94310924f28cd57a61a883f4abcf0fa43a455e58756069aaf1c3d7038957863fc83faa1f70d9487d541d86c650720d2c53f03494a862a592a0a5d7006c975464583361912aafc3cf2abd577e1dc943ca76704149d952f1843a4bc2801c3bd20054b462a19060872f0eac9684385872e02ac30a838504a942ee02990ba9fb301747ec51c38052470a994c535265157761de938b26ce0c42ae4c3a52b91576e38384f2abb32a4453c942313a52c5e1e583c7078a2c5aaebc3b10e6557561d781a8aba7045c36f938327d957462aa855713bd573e9df901eab9b28547da8a2ca7530e9c9d453ed86de4fb2ae5c09315a557263c081a8a33f040c8cf55c78aaa155c2a98a48ab8b16cc21355c39f4e407aae0c3c9193956fe031907aab7b1e5c6368083077609541c88fbe9ec33efc63683911ec14eae05993aaab7750dc4c255b9801a001c0514fe59fca15c2adbc5e30b2156d62ab87950f2e3d9c41881c301a215c2ac3d1fb110137166e295871a16034c6aa533b89024ceaad9cfed09e556c62998531152956be36e81e30b7156b62aa8feeaaf355e444b4c95992a15c2ad5c38906fe0c2aad4c0110016029aad3c0e902454e661dd825127320952ad2c41b0b21568e1e58e7eab4351dc82e5051876a4142acfc07d07390b2600582c90216521a989c3bd262545a62579168a5df0674977559da7160ff2acdc3a503515666299853116f955feabf89d283ef0e9c0fb55978b62190a8cfc4b3233d262e4c58979053a25ca4c5c2a30532262a2d4c5a90b560c2aacac9af011e2e025c6d595124214045c655958a0613f449155838796514a9a4d5832691564e1de936727160c32ac8c3a725c1563e0478948a2d3) (ReplayFast.packedGroup 6 0x176c7718bf485fb1cac3948cbf198216c42ed8590855700542489669055632fc9218c3917da035c64742ab8b7a005433b85970bd2211c7e8908922820aac61b901717c90aae2de80150cee165c2f488471fa24224248966909f6000462d92430b6230e4adb8beb064e2fa2138c1e9002a1244b348cdf248630e45f880d7192d07a60f4827118ae312c155805b2b6e16d47e785e3086e451428f852522363142155cc5d002a119c3408593187e1ca439585db0b2216d42e182ab069e1c92155c7290e56176c2c885b52366009c7348411096e12f461782fd190509c60f48615002a1244b34872b0e522f5c5ed8bd30d02176c23385910b6a2f741388a81108e3f44821427197ae170c5e680671e9a1ac454b41e9802a07a45eb8bd30b7a09c45e782ab17822f1484442ab802a2f4c8b085b517922f72138c01503d22f4c23386710c8e18542489669052a1aac54b41e9802a19c43238615092259a4017827103d20a543558877052a164c02d86710c8e0e641c3838f0a2e0aac19b828f180e1ec4b1c8c78866f01e482e8073002604041fe42ab852a18541cc838704aa2fb4235823115dd07a66258015092259a43c885b5055609c42de8337002a2f242928517099e119c2c9802f0ce21244b34839510a63f4487c9089228208845fb8c2f03d2309417e91ef01512f266399042978b3f4419b42ab8ce2191c30a84910a2e149464786ab1942119c155479184e200bc00a86710c8e1854248966903da1e441228c8f0d5621de2338ba28f2300bc0f682210b26005443b8bed08d61e44a23966290ef00bc0f682210b7a164c00a84672cc6214c19bc847150109c601780150ce2180c30a8cbd0b3a119c1388c97066e07b48b082211f9a2fc219bc5b519c6005465e84670ce2191c30a84912cd2145c29284cf097a1a9c5d34271997a191c00a84912cd2145c29282950d5609c42da8ce30557133c25e8ba684e300542489669052a191c1c795b725a632047d68261164d005600a87dd04e259ac6654271a9ce315c00acc53002a1f743958387071e1c9c2c9887704e232e46608bc90882176c5e2866b17a619a466384a104b62a345488405066e31e2138c87718a609c4155466180ae4622155c7dd189e1cac394872708822f6c2ed85910cc216d42508be117ba145c39385250555302e3a98aaa84e309c403485e708a509c643b8c53002a164c1388c5d0e561c9c2ed86690cc2096c3358337187e2a46022904484e321dc629801504e22f14548867f19e52a463958729152216d480b8591185a16ec3c44bc58e561c9c2ed965e95235954676427190ee314c00a872b0e522a442dd85910b6a09c434196531fa22f142f74271803a59741384a91802a2a447e8884721792a4600a859315221a0c2f58bc5909a0d2c00e90d72282320c90e8c0b18bd2a463958729193e176c86b85910b6a328243bcc53002a164c33685bd10ee31f44248bc51826323c5e78c8b003a2a442f58fd1109a0d2c6079141243a302c6504c1398a621dc5e2884918fa16f400a866d18362a447e88c45002a164c3ee8c830bd6211442686670696304c66185b52b6e33148748c789827164c60a801d206611840be9141243a473c0208c0b17ee593c6094c0b8b6a405c6054c83994a32cc8a09017184531166298877178a1b242f38724983700542c98e1317a600542c986151fa230545e091610b6a526a5e2c84918fa16f400a866d0b26320c42388451fa2199c6228ce7066e306c5e98bdd182a130c5e08cd51789306e6738fd1002a164c64491c718f2321c60a84c317d2306c66ac2452c55322600a8fd119ce32242c98c8719aa33ae12d8c1099cf1ca42da9017289133566618c13182a01848398bf699133f44364872d19ed320e96e801498fb00543ee844119721e444238fd12282309c80b8cd30e5a3352639cfd115210cde28f85250bc63f3c033911b066e13dc21b487798a6005433685e70c2a21dc5504c0bab6e306a43bc2950c8e1aa2424c7dd189d00563ee8015197233349218bef00462124665964b192631cc668887717aa16c401781ef070e0e3c3939115108e3f4481980c908c2302c849805500e633542508a8d06d61012639d24317de008c4248ccb0b2e592c6498695212611848198fd1108e03246058ee523ca31f243bd24317de592c0698c929093592c649924317de112c0698bd48f9f4bf46684015a9ce005466f92432c962fc464b80d308822f5a00ac72b0e52145c3938525002a176c2c886610b6216d465f8ce919d61284155c4cf097a2aac3a98aa6802b59d400a41e5a2de13ea00ac84903ca0aac64c87cf1f6e0052155c2ab19ce490c8dd8bf501a62f6a155c5bd0cf244544238fd1002a0aac00e844117b10aae00a82ab03da16d427d8ce8855700bc15540159d36565c00a932c909332fc6608c8f0b6256dc63c886b008a11045e941e583ca1f3c64185b12b6e21da3e7c597239a327a0f2d4e70e5614a41cd851f0a2e079464c92430b622facadb86c1004631cc38d96510e4507964238fd103ca339c9218bf50046450427d967083cb211c7e885970b7a19e40f28441055616c4849948508c2007420a42ab97b24504607966e83cb19e42de872b0a521ca41cd851f0a2e07942ef86c124ba16d46748441181e2f620f2c67910921f3c422866704420e641c7872703ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4c47224c498a6e0e94b124c478a6a31161d39624987f0f7c9444c3b878a21fa61cc76127e930861f48c20986f56244184c358a22135a618c3eb254930be9e38404985b00548c14c2b87c605143ef4c278dbe4b8a246c48d0d46121a612c2bd29ad308e86e853a9843196c1474c0f876a303a60dc3eb2575306616383e5197530561f5933e8f0b0eb43c2918e98271eec0d34c0f858e0d7c1864c07874e4fea1a1c2c706be0f641a14c0187ba49ca5fdc12d0dca13e25fbceb1097e38425fac3b506da49f25f9c83117e3220c8c74bef87ca50725f6c4950ae12fae3728be98aaa58d25f2c55f09e52f86371872497bf157c27a4bdd87ba47625edc36b20a12f661ed903c97af158c5eac5470aed167e2cf963a97a708bc1984bd187ce4aea5e7c51107f92f361db92549797155c1e78fe49793570c0494bc7855e46825e2c3b52c652f0e14f8820978314342b8446f903611ba558c3b508112abe1e583f694eb1b2407993a492c7020c9e691f4927b12f425f93a490db00ac9ac47898b7e1e222c0c84710a621b431585810da921de07c80f512d921ae53a896301ee233a3eec0430fb92126333903522c607f2400c5990bd51f7600d817100d91f3e1dc92668f230ec431085350e691cbe2348c488d83167460a45d39b9a15bc6ec45d18ba238e42728eb88ba3138c2708e428aeb15d470284bd1c1915d626084bf1d5914a62a185748a4b45eca2744e98b3246d2193c029082d07a601e8015261e475200ac1e918a60054193843909d10c9e00a9181064e11dc36f8e8289d317442e9852909d200548c0832705fe405c36481e92c8616ec8788399070e147c39385250dbe3a0c23c849d04aa0a54b2382d315361cbc3c88aad155e14d428187510d811e4627f84fd03222372397cab109fa2aca360c5550ae2560c418835d11061f84397884b2179174e00a844518ad14a600a9181064e0bfc2e88529088a32b22e8c447002914a600a9181064e0bfc2948439194d14a61939017002a460417f8c2317a200640bc80470a5232d487788130efe01b2294c047064e405c00a918105fe308cb2185d90bc232c463a848f10d647446558c8a89d300548c083270dbe58fa193c01523020c9c2db92290a2e1494269963f088e1114741847908ee315c21c8bcb195e13a46748cd3185e164c98b44e986de306463484c102f224f2193c015088a1c9218fc4db1fb107a600a831f03d20c9c2f39181081b1b7c392433787663e648fa431f83d20c7c00a85b70a2e14947438336872b0d8c80641e9892200547419665064e179c87881e92cb24e6c55041e98a3e00542db831f087a1494b2185d909e612447419665064e179c0f490f1153610341ca901724521c82206c51f002a0c7c21e852509e612447419665064e179c0f490f1098259e42064395984e30846158395186110366698ce9194233d41cac6370d161f72193c31f002a112462b431f83d2005418f9617264e2f6406a8bf2863f0c7c0f48bd9179e490c06b8bc0863f07a406c80d51932490c5f541e989220054b2185b70c2a0c7c20685d103d22f5c3408395064e2f521cacbcf07320e3cadb85db179a1aac5ed828b2ccd0c9e00a90f10c2a0e641c3840d04aa16dcb21831f0ba207a45eb86810b260c9c03c85bb08520e545e685292c7a176412d8bdf09d24cf45e343958ba20c7c0f48bd70d02005430a840d0922590c2db872b0e521c9c82485e10d562f6c5ef9661176d0c9e5e78bd709221cac1cc8729071e2f0cb1c8bcd20921aac5ed828f180107a600a81e921e218541cc8387081a09542e88491072a1ac4a8641e98c2a10342e88491064e07a21cac015230200f41ca852500aa01e482b8073201245249b780f08ba30054206831f2c8616ec2f394e70ba2175c3e784490a532f545e78bdb179a180c13090eb209d103618f8491002a590c2db872b0e52585cb32840d089217445e08bdb08d619c461d440d8a5200548c084912cca3a0cb21803d070e0e542068455278a40343828703227a55046238c3518ae432461f4529802a1244b328e83230216dc39585290736147c28b86c0863f185424880152c8646042db872b0a520e6c28f851700d20c7c2e996650bea3a0c22a86c1881a1b0480645d389220054b2185d329ce176c35545d3802a590c2f9806917f50c7e0348491002a590c3c8831f19ae1f3c22a851f0a4a174c27980d91926328c3eec4e1155d1f3e3428671192e174464f431f80d2124400a918105a6590cb328e83081a0c7c33887cf08aa176c19347cf8ba2174c2eb8cef196232140be87b2863f005424896651d0610343c896430b6e17dc034872b0a520e6c28f851708aa56dc360831f19c91e463408aa0881b00542db803d0a2e14942064337a452134a193c6810ce233820f4c6ab154100560f480691092539c00a82fd8922115a155c6770bd109c633890f883d3005424896690fba1cac39481e90b56539c65c8271055633342338c3a855716ac00a84912cd21cac394966d212509c63ee81e929ce09c46498015092259a4335868521263332138c1e90fba539c5ea91f1044232e42d58015092259a43958727187245846668bef0b3a119c60a880110aa09c433586710f9d09c6395872921f23fdc66841e9909207a413882ab05fa316c00a84912cd21cac39492430b62424c2c8866b0b76) (ReplayFast.packedGroup 6 0x1842e8549582f205cc7078ce11c85521637d82cf068d4fc628e851b204e4fc483e54838bfa532a24fc49f0af551461578f9ca21f007488754498016001c0b1413b81c20c840b6813aa88f0ec43af82a52aee1cd2a19c3cb0aaa53eaa18d01506d21c043298657296e1c7aa0ec3a70f423d9c44187ef105e54941fc86850ae11df61d287ef0fe23d9c3cb8f4702de069a027c04f0ef94f561b193d4a37715248dd4cd38a9a334a5c6c3a11719475600a91d4998b00546624c01876a3002a05c19d281550061a994ea9ca3155c72851c1802a47028c2c015230932863ab8ca0a7f7011485a518986d246229f7c02d0cc11d3e1f4874e99470f64651521b8a86486a60cc3631831472e0c091ca83bf0b9c0ef53058aba578a8cec01523390e662d594d8870f0e1c1cc46318c624c123c8c75d0f21089e11a822683570ebc0d5536185364d82899c5e129390f3688e913286570f34195525787c2495a9eac3e129054f4e1de959ca79b1d54ac147f387421fca926c3b124990bb600a82eca78f0d8c9f74275802a09d217cc01505f14f161b793c4a7530da4a7753818aca3c8c3a540a1822202829b7c49915414d661e48cb0a68b0f7c952533da7264a8a998c4af09a14b8e14c92e29cfb4ea43f84dc387d20e72131d30d04c649fa64ccc991cfa374c1308dc2a36f0f248db92e698930e941e4855718920fe40659380a65b02cc6ec48658aaa219298bc3a52c194c3e2988570a5f30f2c97c52fd8756316297cc75b2b5909ae13593e4994b126465252e39bc202cc3e352df86d2534a96ec7531f694b4e3fc829507f547be36491eea50b4a142b946a384ae1a8c1274e73852a0fe26b8c3c91adf1d7caf54231a8663b52117ce731af208c46b7822f1ae108b61169186a4cf155c8114c398a6a30e292fd45107ed49561d287812889493e986949524fd47be0798f6ea3cf09a41318eeaa3bb15543a051d98a6a514a8e6c7512429471e29a87532bad37862ab93aa993b191c64e826304c237828ddc49d266135d63a086710ae10fd6444888d0f8a1fe411d837907e902f605e8d74a35f0dc41dc8730a343138475d4f87a31e3e1c6565189829a438a893c7bf224d460e1d594f2a2c71594a84514b893615ea1acc2e1206205ec1ac511f818e34f2877cdc1046a374274bc1751a3d39ce1188e73045a3a5a118c2350462399a194c2c1065143ae1a89538a1d3025404d80128e9f196c3a750c9a6e245d285ec5d5222d428e24c8af4a12702440478984a093126449c50479272124c495503d801a51d2804c49914791e1e06e87870ae13fde9b8828e801b003400380a49fcb46bc0e04fd9822e3dba7e6c2c706c20c3229fc53f011e57227dbc5390fcd3e6e1e4829d270e4eaa7ccc3e71f0522661e483a51126225c44c87970f4e1fe40d4930d01920fe27cac533092a589260ac569182933d61f38cf49f270a5c81d4f898772151c8fb8edb07f93dce7b8942d20b53c8e38687090b213b6eb0e8ce122553ab6046925f25813a6e1d3924f07f139ae1d2808d27aa5752734c75b195938e61b7818a9c271584b0f4c13874a304c5574e0d8f2e220c7c444d389a64be42674e058ac60742556c7551559380e15181f69bd73d9c7a34cf98aca1d1a67bc3cb074215043aa94f299eb158c7c18f73039d33ce2a3920899df1e5c44194351f261cca676c547249533a65478755156909b686a826d2359339e2b0866499cb01c4037801299c7165c02291e7239d338603c80331ee5337e7b8837f036d2ed65da8cd78ec233563ae8a8e8f1f162c1b182c70b1a161492b4489a1e246ec24443278e023e6a18cc5a5097e0c9a162cec11bae033c69d40e381c60c64162878f0275305ea1a8c1718d9334e20e809d090d33462af914a999b170c0228599003633340fe8cd100da0d4c88f91e499a316648654ccd8b8616648974c2f876a30ba665c24b20dd331e2b286ff0e8d331601c91849987411c8ee4cc19cd60d1c1014cbf8036010c0364c0d81ca05fc0168c0c997b1fe465dc3512991313e1aa9400980b188450f45cb808e172a025c269009641125d8c6830b3a00a411792de965b2ecc596864b17612f8e1e483a50a6e06a43cb95b527a52e361ab8c4e955b4c247b49344954f0aa424c8fee954b0f8410a82c71f1a4e9c0d083852966004ca1894e090ef0e441c1830882d738d4697816b1c0521ae43b886a91bb23745568aa70a022a92556c50309fe2ab246ec8d911ba13f446d4925971a24925cacc0517c52e3e00590a2924b2e3c5ca84ff124932e657e850311e532d62888f8499670d848d24cb18546519a612c3e1184932b61d08cac97f73d9c7b18f4717f658d2657c295051d32b61ab83f699570d8c8fd4ca78ac21d1a557c3a5155d32660578c98994b1d5cb13486585420f544324c9f8eae327a644c3d91911328e1af900a9943155490a4c9f87aa589a64ecdeb2a563c8a64cd57b1cf9325e0978bca992715545f64c8f8ea6407a645c3af288532261af87de990f0f5c64e4c858bfe1c8a398c73108151d261ef874898b70ee476d43998732316a641c015049d32063ad95a298fb0f4473f4c79845e114263ad55b24fd31ce23484671af1317e1e495f298bb0f1c1fc4c5b802a094262bc3af046206a2629c7c703852f661568bd898a30f241d28f94989f57047b492e09897)) (q (ReplayFast.packedGroup 6 0x3a2c6668e79202e490c7688ecb0b2a1a0c02796391c8633846eb403f9d723a9c01f8ecd1dca42ea101c04d1d3a0c5c00c85b724523a9c4248eb90b8201a42f382031c86115423c876b096e3a0a101c01919c242ea01fc5c1003205f401f8845109a40d41a58edd21ea472472182791bad01360268f4d1d99013618b8eb90b8201a42f380190076318c22a835d1d4e09d473c83ef1afe013472181731dba202465f404d803200ec072916d066a080c9b8804c87df006423c840f1da2444c6148845292a40d487a8dd686bb00640be8c291cf216dc8b0901b1afe3b2c00b91e2862f10e476090d31d3a033c6eb82770f6109e66708d7e81b3036474e42299d8208a416241c78b6e48a207ecec1045220aa026c0c71bad00660268e9d01fa3b1c7078c63038e34ec00c8eb904f23a9c17a83171cf200f474291d51da23a2c2ca884e862f03f4763804d1d3a006475c82f5038e34ec7078599062e213c7454317838e013474e80191d721ec421c827705890bd62e185bd1d163b340338f4c84f3006475c80fd1d8e071c69d804d1d3a383c17a8e79199a45441ac8e8b0b7a0c5476682791fad0bd607e8ec7038e34ec00c8eb91c1e318c8ea8e8b091e0d2c42685ef08723b04136c6871da9006670781c71a7603f4763804700323a9c891967e803303f47638e0f038e34ec0bc801904da39e401e8e851da21654856426d82f230a20e3c1c71cf210f475c80fd1d8e17042cc8e0f22a23a9c85c80fd1d8e1704018885c838f21e40268e9d26363b2c2db91611afe071c01881ef05a607b411080fd1d8e164c70785c1088e3b04340826d1d4e3a1c76884c10b0237d2136c6810b82164c630817b0bd2211c422884b10a6199c81a87e10c5643e4b1b86071d9a375c7728e8b21aa0d7418b83a704d9071e235886e809b03f4763859f0b8e3ae42e0804d09b6111c760868b085620448ca404d8b8e167c2408e790b6e00f40268dd701fa111c76088011d063b1c3458eb90b82383c0e38e430ba23b740b78811109a37d47688e870316236a0e3c1ef05a607b47aa8ec70d1601546318c6500e6457c0b48ea70bde212c3f0835d07de0fc41dd82950e421b6436482f5038e25bc06b85411efe3e9c0d441c7a73618dc32a902f017e071cacf480181fa3b1c2cf84471d821a2c2e38eb90b82120473c85b7007a20047438ed10b2a17a4422903510bb3b748af8e42901b413c7454801a01a07ba2e3c43d0b3f34ec07e8ec71c1e167c745848f06963b5442688688b3f01346eb8a9101fa3b1c33c91d11c1e036476084391d72011c8904481809a375c07e8ec71c1e00942cf8ecb0b8e211c7ff91d3186635fc1108037090241ba2e3c69f1d163b1c77285c68b3f1a7c7458ec7004a1a0c2cf8fff108e20042de8a90809b03f4763804d1cf216640668d3b087a111c75c8ec12c6e42dc8da45c79d9a16f433c8800809b16dc01e80fd1d8e318c0668d3b216a01640f48c2d1d7217740268ecd224a03244068d7f10ba490c2e38ecaa16b033469d80fd1d8e3a2c88887b9102210f4b1b8eb890df111c760485590aa21ba415c0cf1bad03f607e84491a75207e03482c481fb03f4034844505891ea66eb9355018e35fa07ece0f103e001c02a806100be34ec75c8e8b00321ea473c882b1d3a466ca6e949b01fa2024826482b81b21f4240fc43b103e3ae2176c0d51d8103f69aa8d7f18c6487475380d505da03f4760481f905639e42248d3b18c647047458e0f02f2006440f482b90561f425d8c7191d4d20ae4158e8b21ee3a7422480d91a752a467728ecc905708cc3e8c4451d811ea62248d3b003601740308e4317fa3ae2397d04f1d7108ce1148ec7089234ec00d804504661ddc06a806d050f52546bf423384523b1c21d91791d7108a634f8e9d050e35fc03c90bf1d961a041148d3b0b8616642f58845236221e2114c2871afe1a7c74e8079217e3b2c3408599015e318400d92331522211c422825b1ffe199c61981dd046608a43e887a91d7201848394287850e035469d4287806210f44168eb909221cbc753818309f2174476a857b050d1cbe2e1884322a2383c0bf8e428d3f1cbc757882b1a761a7c43cc43d1d711cbe3978bb11d811cbe43c8dd7105634ec34f8eb908861cbc7638d7f0b861a2c8684bb1905634ec34f84411d7121e634f8eb9105634ec06884411d8120ae41590b51d8d20ae8b98eaf0b4a011434f8eb90b862ec4415887901b23b2c12d8ecd26563b028b9c69f1d72434e21c901ca17703346eb50b58d3e3ae421f901d81b23b02415c5c31822199c8cc469f90561a7c69d901d1e87112c760469f81b23b0434f884981a635fa34fc01b1056111475785a510921eac3fe859f03b646f4765822108c21a7a424c5cf00a6199c85a81fb21a63b3412d8dd70d32199403c80c11e860174866482b9d8e20ac8e991790f5520ae7638d7f0b9e014c8b98d3b00364664333882b1822375c12d8079017e01747218849217601b28ccc01b0b321eac42281db054e17aa8b9c59922e6425633391b12222375a80ec5cf203a375c8cc8ec70b3246d484a8845236235fa8ccd01d1bae035c6bf802b23621eac3fe91c308923aba84ac68b23311ed62e78053181a1ed440581fd212a4132a65c5c12c5e44c44228e0f206a52ce9f78edd1c85527606a84311afe3384707549b80ba) (q (ReplayFast.packedGroup 6 0x169c1108fb081971a7c74e80171d5e1694022801d18c6319476884bd21ae443c8c387fd100e05a40b98221046a199c3b78e431afe0774072803305a6048409382b7035a06bc12d827d04e6133c0fc839d095a0c548f640519d9a01447658603002e3abc2ce80191d1617240278ea7008a007463080cb237e39e406c8ed1097a435c88791870ffa201c0b9866710761dbc0fd81fd0d6a0774133951d0fb20ca206cc04f1761032e00c8e8b002e3abc0288ecb0b3a383c0228cc280a33b340278ea700323a2c02280171d5e014473c91bf1c1e330c89085a10eee3b4433382ff27f607ac74e405180323a2c76685c9009e3a9c02280171d5e00746318c650d3e169474e8cc30d42383c0288ec101b235fc0638dd7087e090475c8bfd1c86060407e822103b61eac81a80ca81fb017415b82bd04b609ec20081fb073a1ee43ff88112c290366350824b00660cb423d82b720de0f6c9ad80a680a300647458045002e3abc2d28cc31c1e1a7c74e86a10b9203546bf824b00a24bd415b404f80323a2c00b8eaf003a013c3dc834b2439013e00c8e8b002e3abc00e804f01fa201a065c31f2099013e0278e7900323a2c02280171d5e007406c8eb9087e435c7608ed1045215fc2ce81fb1d96096c86f80cb1d9a0c1c9fd8e0f1d3a1e4c9aa84691afd08a600b8eaf082a42c423384691c1e3b2cb2b8d7e81b3006474580171d5e007406c881301fb1dfc90e40d980322032065c25b00323a2c0f590df20e23a72027c0191d16011400b8eaf0862383c02787790eee3f4481a80511d8210fc3974051802e3abc8de846100323a2c34f8e9d01aa513c6bf8ecb0066332c415404f80323a2c00b8eaf003a487200cc0cb1cf201440278d3b002e3abc00c8e0f087e3ae4023843117fe080c75340cb809e34ec63180cb1d3a034c0668d7f1bae00d402f91848197013c69d90f70f5101460278ec101b234ea027c04f1afe01446eb844b01963b02028c04f1afe43dc74e80d71e85013e00b8eaf18c6467473c85a500b240442eb941707c20c5400c8e0f0056013c87b8ee5050231bc22180731d7204fc721805101f9013e6eb804f0452110c75c42299c86012400b8eaf18c6467473c85a50bae505c18a80191c1e10a407ec5d10f19013e00b8eaf18c6467473c80191c1e3f4c8c88ea6809b218476640198032013469d844327de1742026c0fd18c601a40268e79009e3312026c2291c8603f47608233009a3a9a119c7dd01aa1de46bf8fd11ffe033c00b8eaf0066470c6eb42298032136c2eb8063045210dc75c422998c6018c6628e791fa63a9c00b8eaf01fa3b040348047293a0b1207ec0190bae005c757844b1a76007421f8eb90ba2011c7e980631d4e08240be831500da1ddc3bd90350fc20d6c76a83f11d3a43dc8678dd721ea3b3200cc01901fa08a42258d3a8453005c7578fd31c8608a44018fc70e323b440b984bd0a0d08a600b8eaf0e32435c76840fd802e3abc00c91bf1cf200a47e98e4301fa34ec2218eb900a210b44058fd109f6080e38c8ed081fb00648df8e791d82013600b8eaf00523f4c7218ed50e3215bc76881732285006600c8d3b009a3ae421f8ec101b30b1487b80d8809b006469d80471d4e005c757842d1016204c7e8877f21ae4bac76890171cf100669f78c63233a39e47538e4302ea112c2218ec11d72014400b8eaf085a202c4078fd11f8e46f424a8508802f005c69d801908923b1a00cc0171a76111c760804d1d7203f473c8019102221342748e9d0b3217041018e8b10c20aac76642038032204442680fd1cf216648f24019802e34ec0268eb90b8252cc00c41c7a10a3ae207ec01901fa405c76840fd809a3ae42e080171a7603f47218edd102221342238ec11bea2a043458ecb264e3a7207ec0171a76006401d8660809b005c21e8d3a802f006400b8ec7009a390c07e8dd719c235fc22282ec81fb005c07e8ec6809b006400b8ec7009a39e48df8ea702fa01a4096818f038e13e42e888da838f005c21d8ec6809b005c763804d08763ae207ec0cf0fa1013602384290036013472185d102e6440c036404d809a3a2c00c80171d8e01a42228ec1058a43dc6708d071d39013600b8ec70fa2033c1198dd6807f168c00d92eb05c61eb200bc019002e3a2c18b8eb90b8200fc2078ed1009a39e4614911302fa05cc4228ea71c8640d4031833525fe3fc2026c019007e005c74583171d7217042db820324523a0c0318ea7096e1dac721403f807e0134760404f80be0b12026c0171d16033c6eb805f009a036201fc01908f211dc6bf8ecb007e39e463d816902e6013c721403f88ea11e420d8419002e3a2c03480190076080c914800f00c6063c43e8122802f00642e18017007e1de43bb8fff206a071c20c80fd087211e423b8eb91afe3b2c76e90771c86472c73c40fd838e106c00b801901fa48a473c41c7807e0d2c4268019081e3b442ca91e4807f01140348019007e39e400d806d02d208a421c8eb902e6390c027840f1da23b7c889404f81ca00ec20c847908ea21f4816403f802e071c00c401780323a9c01f8ccd1d3a39e413a80171afe091484092c71da216540278e4319c2207c23c8e8325d202a213ac5c300321ddc1a58667109a0bec8b38e431da2039420792c71eaa133200bc017243900fe424801904ea0c5c01f42759d4e) (ReplayFast.packedGroup 6 0xe8c97c42598026048409380952aa1093601c94dc848b0efc0db424185823eba11ac215052508ce1c48fa0845b1fdc3f687ef1ec60f2c3ac85550a6a35d4021422989324ae2105d61319d1081608b8203a376148c83e41fd82de05ec72941fb82de05e469141f987424be20f8c6ff10e107ae2a3909c83cb408c7b48f4483b71fc4441879083930e848db41c78aaa013a07ec3a70ec214d424c86211ed9039e1ea8ca481b30f5429a8ca481a71d8462340cb892a4be2053c5571f35013e24c9622809b02346c040438a6a1d8474d402f9bb2447c6c040299f9e56ca013c20522521d1a00ec6af0c161ac200cc1e126cd005e19f833b073900060008d3b002e3ae402380d8802f009c74e80191d8e0bd400b8eaf00323b1c2cb912f00323b1c00b8eaf000234ec00e81e51da200a46eb8061005e01346bf91c902d205f40b981791d4e390c70780430602446c0728e8b182207f412d8315017e03047f88009039213b4093922d211901360138e9d000234ec00c8ec7238a41cc6758e8a805f005c757801925f63b1a014c0191d8e005c75780011a7600740f28ed10b2e00a487284b72196000469d80191d8e005c757804122ca383c06391cf1afe05a40be817300663a9c12c8e4280530064763801722de3aba013c0011a7640740138e8b000234ec00b8eaf003a00a40668dd700be006476388471fa240cc2308fff18c6319401786c117a635fc73c807920ae00d405f83e726e241740538281077e0e7407580e700972f3c0e7402f804e3a2c0008d3b002e3abc01480cd1bae017c00c8ec7108e3f4442290350b2e3b2c01786951d9a16f42178eb92162383c0698d7f20ae3384105402f804e3a2c0008d3b002e3abc00e8029019a375c02f80191d8e211c7e8903308c2165c8588e0f01a6128c6bf807920ae00cc67a80be8053006476380171d5e445476680291d961a0c2f740298032005c000845708a6009c74585dd00ce10dc34a932b17f20a141484027802e3abc00c8ec70b2e47940008d3b002e3abc00c8ec7008a21144268667069644448e780d3050e375a000c0191d8e005c75780271d1647840008ec108823ae400c8ec7004e3a2c2e1804b1d3a005c7578845009a42540118d7e80030004765804b1d3a009c745869f1cf200bc00c8ec70b86005c757868b1dc6013c8208d7f1d72375c03c81f1049a016c854907f09064f4a000c0191d8e009c74585c300963a7400b8eaf0b2e1a0c2f59639108e21146eb8fd100aa1b046bf91b100f23ae42208ec10a0a00048619044804f012c74e80191d8e005c7578c6300b2009c2dd85c11d721104760868b019600a4765846718f239e461685b51da2386c821402980323b1c0258e9d004e170475c84411d821a2c2de8ecd002e3abc30585ef108e3f447ff90891afe490c73c8029237a0cc427d846104423b442d68642804f012c74e80171d5e00647638597004e03f43458ec1088201340e340fd802e3abc00c8ec7004e165c2f5804d1d823b8c6bf88471fa2012c74e81e51da208a473c90d101a2375a026c0171d5e00647638597108e3f4420b84b7108a40d42208eb903ca42c476e8ed11c1e390c0bf8c0d01ca3fe473c402780323b1c00b8eaf004600a46bf8e7924863b2c013846703b5009e00b8eaf00323b1c2cb804b1d3a008c6bf80291cf2490c76586830bd6211c7e880271c1e405c76884bd0821012e00b8eaf00323b1c2cb804b1d9603f4760868108ce01342f591b31dc6211c01380291afe3f447078e79048a104496384bd1da1013600c8ec70b8616f40268e8a8097006476380171d5e076c98d8e7900963b344308e8b00323b1c2e180171d5e00a40f581e51da107ae34b860b002e3abc01480191d8e16b413680171d5e0064763859723663b8c2308d7f049618fa025c0171d5e4c6c73c802900323b1c2cb85bd03d646cc2f58461108e21147e88fff206a2164198822101fa3b047718d7f00564344a548dd721ea012c75c8e8b0bc6505c89e820707c20794858825b1da2383c32885ad030a303430085910d7e0d1a07ec0191d8e005c07e8eae83d7006476380171d5e19dc0edcec101fb1104a658eb8808701140218e8b2236390a06cc0191d8e005c8bb8eae8197005c757802b005a00bc6bf8e0f1cf212fc1164051859a4a3a027c0191d8e170c00b8eaf0b2e46d434588451dc642546bf401980323a2c0288e790d3e3a740278d3b0196383c06c8185002e3abc22584431d823ae4827880b0a4a3f4476591bd2272118470e8d7e81b3032c70780511cf2013c69d80191d16005c7578ea708863ae442187b51c85032e00c8e8b00a239e40278d3b002e3abc18c87fd206a110c3974051809e34ec2218eb900323a2c00b8eaf00a246fc74380d91c1d01460278d3b08863ae400c8e8b002e3abc753805109b613e4826880f1f8e032c9f78e0e819712fcb224051809e34ec22580510196383a06cced122f6130a065cea702f63b040658e9d1daa102c2bd93068197005c75784bf004e013c69d9355263631cc209856f1da9014675380191d16013c69d84431d72173c8f883990776005c7578c65202e3b4425e876b1c8630248aa914d25dd013e0278ea7002e3abc00c8e8b00a2383c0bc8045221e080a028c051009e3a9c00c8e8b002e3abc8df8e790d3e3a7434d87191da2032c25e8ecb230e)))) (q (q (ReplayFast.packedGroup 6 0x6b41fe4515812a020428a824498c302549e947758aae1dd46f04c5781823732624c00f000e049a623cc4d0cae1d2257cc50315f130de016967c977325142818bb8984b19543564c0d83fe0d32161c0eb0511065e0cb82c305f50cb69c291bb040656e41964bff989a579a16dc7c307420f1c10782db2a390c4e189800497fb1bdc9e546f5895e1bd25f1c36323492f6e1d08cbc913315043aa88991f812f4ea418c4c979f0e9c3fd92e08bc3085439383e90bc20e72148d4371f960a425e1c3e7042a0efc46d804b099a4dc48a494391ee1012e09e810100952f061d581a8977f31245f14bbd8b12453a5d8c00d20ad2a4630a93d690db21b482e480d901a2e5c3a88b9890b72fa43a086b30b8a216a540c4cd0a36040472445938b261942500d25d0d26514246dc3bf2a95222635988798c9e1934437cf5b21f120de843883690d30dc4aef485f856248aa42ec371297d21661568bda90ab1f4c2c1485386e213c2427c65b07d20abc10a8693178d212e29a85711f92407a424c7971ec1211e2ab8a3a908757e440ac6c9273d1da61928769102920ee9d5882ba1ba4b02121c6152a2508f611e82430739207e33188709037043c0c5427d811e09f2409c3550a7d20462cd8816901f1ca4807442b8a8e10aa406c7550ebe2ef23dbc21728f91e4e1e483c714011cde15987928d170edc345468d8d6643b2201c5390da61cda1bbc2b308050dd6325861f092e0a845df868d06ee0dd47ba46918532083c92645bd87ce067431b83bb042a0abc91b8bc7268e0e1c04f8655274e3fda2bcc545093615e213ecf4b18d908ee0b98e4483bb11342ef87b681fb106413e408b85461d8429a8d6f0b4603f43c8862106f20d5c44487c50ee208eca588691011616640ee85bd2009202e15486c088e318a404888891116206c3f68bc108e1200e1578215077e0f9c0ce9237268e502432a828f1fee02e405b8803274d20269b89498900f0a8c13348038a2e4f4a400c83110721fecaf047fda74e3e340b147e187d615a4a1690cd2536553499f47dd8a6a4d341d9855507964f3497c81f72c1a010c9f385030fde05ec2cd8f63291a09c49928be88fb30f2c73547d18562546a3e3c0832a251ee624882808d6f0eb4b1842dd9ec60a641ea820f0fc61d0439f82370d6e193c16e88168f6b0d549a046d5a1f2215436a439987321cca053c3a7014d1eb65f18c490192035cab6428b87b6196c15895e7220e102c1c18c2121ce0a2a3d4c88f10611d1e1af87468f2718dc810478d8d92471a3c0cc892b7e328a3bfcf6327e51dee1f395ed1f311de61f3814506d252141008347018b49740624777a806408a3b9c36f1f2d1b0e1e5829f1eb24852075c0eb0d851dbe14f83c71fdd1b0e03181628ce719cc64045e1842a0fa432d82af18aa3eb434986c30bc24974a28435d8d920d723b5c0c11bb10c961eb81951ece3d8c19287e28e8f0ed41638fbf0d2d176664285ff0d621aec35785d924b91cbe2a087951102315c8fa422d8aba0f5c1d083f90fde3d8c3a0873f0b8a4764021822d0df31b34368885a8deb042483e46c1845a07da35ecc3720f11a7e156836d20a11a5e3d088931f82529c372812d19111a2e159922680c3177c0304687825a458a341d3bb0e7d198636f94808c871b249de463f8bf61ac2305c6df181d018621b80c300c230f2303c36f0dbe515a300c7030df117ae1d281390ab63f922c0c14722c50cee1e3833a871f0f742b3858117b90c7e0a4809c835b06b408d838f19c2416c030831e83a7159c96681d28bd339f465645d78bfe1c8ca8f90208b933c8c9c08cf907d2176c33145c78d7a164204ec097013a004a208c1b506fe4aea0abc54b02ae4b347f184108b4b05d4ac845a38c42511a2d0c5570a6a0e9c3b083c90ae20fe406881c28b3f00dc8324285893a0a122cec35104f5165603c818927c200ac009438f8ace12ac2a5819b039a3dc466f92cd071e44622c9c85f0de9160667081ce8aff0fac38794048adf0acca8d4525828e043c71c4507a03e0a5ca994505896605440838e4e89f7195c66344e9822206d4a9484e889db0da49de44e9a5460e0404b93b32292004c1bf93e1039513361f393710395123e1b48c2489073f8c87f448187720f747b943f78eb60fda23dcc012a8d11de33f8eb488eb220c3cb943523de3dfa218cfe100261094268442f89ca3f02216c54520c110ae1df8f53012a0ff404d8cf4882f187c3af853d1d35105615493e68823107c96444018f2e4dea1f8c2c7280d0a0620c82810d920c8cb04861512c6409a1f7c29d20750e66364873506bb1854191435b8f2e50da19fc2a90a7a187c74d433b853a4f9a19ac75509ca4a5a198c5451fd10cb622e8fe0865312442bd431f8ace48d218ccb31016628f218bc6c92bad0c1e9b881d285f70f2c10783a3224d031610a8381059a0944062945084c73d9c7b1826285eb023c9d580b305421f1a176c75f17850b1613982ab9f964bf2148c53d0ea6324a0d1c78103450a1e1d99328850b10642a481112542080c72384af095a18b404b8ce50bea115a140c549274a3dfc079888b283e391a13ec5ff093a115a13dc3a726064fd213cc03329c6048a115c5550aae2912112c379045608949c481a8814f1d840534275878e0a747f742738a66324a136c091041e0a643b9924c84cf) (ReplayFast.packedGroup 6 0x85c0ad81530025392624c849516fd3186168858d04110fc61b183f0848b13e4721843518c20912723d0e90489390e28991a29c3b078c9b99390989f313c0094e1b879639a2707c45d1fc537d624c84951745375e38d83010e450bce00a82f29aff0aec1274d3b8bee17f42c8430787ce0c1a683ce6102e6353a675c499176d33161688218997f16143714cbda5aa18c265dc4ab296e180463bc4232c01313e82a915297f7192c5d1486790ce2d02506c3cb074e0fda43ac14d19651686440888b111a3d9c3f687f90b411da61398a2e8b270e8465d434d829632fa138c499169500e601c8f5504e20d345c5859325d224ec29a83c90aae2e945aa849518ee32b22c9c03904e20d345c585930aae3d540cd8535127621d44178f671bc2408c59993c716e9164e7aa83c90aae1da42c948758a0615c424a8ba88ed32ebc7c38b548b2714d4499890d0ed225021a6c27100723d541df834d0b26152c9749063206e0ff412c853507ae155c26d8a0d10ea10d45fd48758fde20bc7348273168d16962e283a71872549455386b310e9164e01c8271069a164c7aa819b197a14d42d28aad074e313c2818b69278e2c922d2cc93105e20e47b387f90b4a3d1a65ec53509b628322c9cf550b2531be1df8513096609141fe809b024d164e26d853507ae28342c98495168e3e1c5d045938a6a2ab41eb85572b4615c4417883110723d8c44187f91f8239a45a78b47067e164a506ca0d12552c162998b7a869b09c401c8f55077e2c142a592e920c640dc1fe82590a6a32f463789d9294e04b498680af07ae155c73f85710c8e20bc7b18fc1123e2c6c372812f09f22d7c033834c997b155c9d58c6f9ece20bc1398b7a960b09c401c8f55197a20bc7b38de1294e31bcacc8cbd105e3d8c93f8fc10b8a3d9ca5388311106136c5828b4098df09c401c819b18d2247c0978b5f1f1a2c6a582c3ad231e1ccc39a892116fa166c3668619025e43b2138c03904e214d46378f55160a2fce24a8ba4960b0efc0da85570ae220c44418b55231e2eba3b4c49517e509c601c87691eaa31bc1108b050a6a2ab426d8b3f168e09c4068822c84e34c348f987a10f4e220c44b8c392a4a49fc35986d10c0609c42e28f5a967f155cad187d70ae12c1629a84db141b125464995a30faf20bc418883911061fe47b18fc118725494ac886b30b3633748854769807231bc46d83bf036a3d5411087d71bc24c340578a0d042a14543b4870706d2556463d80128ed31f5c98680b11bc214d45bd83d7092a324c73f882f10623d8c4418fc10b8a2d041d6918f0e661cd45b086d10d9a18643b44a0d8a6a2c1458e8cc516311f5e3d08f67110620bc139874f96fa463c59f41ad892a24aa01cc74f007228fc0d6880b035a1d3c01c8a3f1eaa0efc3eb92e9116a28bc1e584950a66324c418883911061fe46568a1110f257c4a9282af29bd1f5e26d87d68b271714a928c39180e186436585928faf3d5445a87d70a0628c23ebcf55116a1f5c533819b192620e43fc887919d6283460393c7143533ae24a95a3192620bc7b18be90b8a20e43fc88311106301ca928d3b18712c2e36590ec90f320e43fc957103ed1f5e1e58cad0fee1fb428187d6835b1d3c51280399eaa15ac01c866b09324cd201cc039035a24ec065c503175d00e667581ad258a3d541df8b0b013650ac0d8803910f2032c67a8b52819714d406548799eaa0efc110887919ea2dcc1a883731d512c2e6838cea819735fc2818b0b01962d226bfc907019623d26bac3a725f1341e7aa81ad19964b146838d750fee1fb41398ba09aeb35d49848c07162535d698488fe9a0f3d5468385031255341e29a84952b46324c4178f6317d2171441c87f91062220c66584db1a0e0e9c3998735180e34ee36786cb0c3243b2683c8390ff2559c0fb487987420f2c2aa85351a76341c5b48b25125a0d442ce85e9291a1b4436688789a7733142818a011221341e1d083cb092a324c97c8839053a1fe465688fe99eb0854157824e99d706b4674c91f19bf140c5c14ccd871650b482a4ccb8ace0f9c7b881cf02a24dc265ec27316fa140c48e49d9892a2dea443c88310cf463c5c1474f8e9e3d54637888713b228b451b8a13074228b4154833f10ce0f142f393a9144127667aa83bf036a221c5338c6f0aaa27641e58aa70742282a533c5310a6628c24eccc6f077e06d47aa8ccb1411221e24c866b1eaa15ac5e18a8909460aec1548e928faf09cc518474f877e06d4637874f14ce085446d853513b228b45228a4d14260e9c8c786d3055e221c2ce87d714421c1c1f083692ab24c2c65e932293b331bc4e78555077e06d47aa85352ad627645f9cbf30ae1032e1d3829d0195299e96f957114cd332e29a8a27144633168c78fc91925299e4e989cd139e2744a9a89d88e9f31bc1df81b5258a4aec5e183c3151229cc29a874f14c2299c500c3510da609ea3a7c29d23b21b4c54d470d8956152463f4709855e08542b283e90cb61d3c384870d1401330e32d9134997b0afc65e4cbf8282004a65ec3bf01e60404175801303aa02541274ca58ea61d745264c89888e133a63dc1410202062a637d42b18dd31e682a839c98e7004c672929e98df043c8cf927b012a004c0a58e3898cb1d4c3ae894698c70f74a1683bf017e4e4c00482592c5906b61df854b048a)) (q (ReplayFast.packedGroup 6 0x2892186c2c70e0e0f841b188750fbe0c34a55902c8d470b1c1b18fbe8c631b742fc8724813f0dbc1dd825903c2027c08988771afd14fe852902c884f3a0c21380370d45131e3708c76834712ac2798065216500e60d184ab0a7e00e436f86c7098e202c43c9237055e19543b486372c0218c45e3859108f217cc3554769855e1b7c3ee83bb0a6a25ac3d68a3f0f521da243cc1a30a7e1b7ca4081a30a7e1b7c40587dd0072131c29a8c6f127a1eb443c8768927b1b7c3ee8535127a20e43fc8c4e8fbb1bfc2ff871a898f068c29f8039098e1f74665841f2315131e2b3819d0dbe12ac88685492c0220a463484c7197a39f23eecc31095608844b583a50fba167475a47dd8fde1fc47b1879727ca2e945918be9053a1b943ee909b125524f64d88c93137d202e0d1856b0b3e198429f446f8866591a0d1ceb91016317429f83bb0d8e2efc91b82af0346195423786310b2217cc9cd446f8f5214dc3d683a5145e125462c808f192615c43cc8a450a1a24f42374bbf9d7200e44058c5d0a6e1eb41d2853f177e4a9c63393c71cc20fe415489dc9cc30f2c1e28a20977f14dc3d687f10f2e220c7a48e611d3a290c1548a430d822efa730c7f10f2e3d24079853711061b1c3d6913514724f2ca2287731cc13ae64058c5d0a6e1eb41d28eb90b3a27f275ccc5d101614dc3d683a52c4228e20d1c6c7074a0eec37f92a519f213ec1c4838b0786194c2c881e30dba4e449e0831101060d3c07981a29d5f140c45c4889878a23da405cc5d0a7e00e4405888907ce08541dd819d268e48dc32a82af0b7a0a3c9cc8615199607844b18cf49113202c62e83a50a7e0fc46188b1711120fe414e8a64911330c41f88b171d5e1184335853704421fc43cb88831e923a743f888830fde3d8c5d78b2b27ea54942aa874117d2166c4444eaf874a3abc1fc829d1d6b2ccc1488b229d5f0e943f8879727ca58845d04ea785524be2405cc5d0a7e30c41f8880b074a14dc7538aa109320aa41fc92f9078a2dd2753c7f10f2e220c7a48e9d898230e2405cbaf10162eb2598c2a9053a2cc2432c49910c9398673089349d1720e43fc930898bb00e44b54c21893212544da4a75892a26c229fc0390a7e29d46108c5d144a269c2ab85371d161e5c4188571141a2762745d2fd2bca2dec079949298bb308453a853f0072269c5068b7b058a30c45c54c21807214fc53a8beb970653d44d34a758a7e2d022cec29d18b914fe01c853f092212542ce8a750a6e1eb45058a2f29ea283451c4a75933225544d883a10a6a16841cc8683a31e26e22cec96b0d06125424c849114ea12ac618859d050214dc1e59183125653c45f5909a8b3b12642488bf30b3a2eda53ad4f517422eb46188637175e0f2ca198cf729e2191c49a8be90c62051c37284f91c86426c9598433096256942424683874a14dc24a849909222d4c5a385ff186216745aa8b4f0aaa0f2cb1081f7052a035c773959b0c8e512a2cec6370ace067425583230832152465e92b7296d14fe01c86830a7e167429b87ad14ea1e5c9f28f490a7628bc0799493147129d63f888310b2615c450c8555204a28fa506d48114ea524a2cec9550aae0e847cd898d042a0f2429a80d32ada2a9c14a80af137a30842ff95f1154514fe3418a0d0a6e136c29f8555079639fc0fc8571053a20bc41888391ec6220c3fc8be90b26169229fc5371d1612ac96b8c3116ea0f142ce83510d9214fca408ba49d1730c4a7a8bae941b1a0c01c8535074230c44df8555079657c455385ff13791a0e01c89990a6e1eb4505868310623a2a341ce9d0a6e1eb450588831d1620bc7b193f50d9230c45aa8555079628343414e9d8a6e1eb450587f70fda3a2e2b8855518622d52743c5370f592efe4e28bbb148a0aa45df4e8581662c6a73ec45d259a32eea968703197539e6ab0818c90cf220c4334e698b1a161438186e30e35398626093f49c8f12543ba4dc3906220e43fc8bce98df14d463787ad146e0cec5034c6f9326029c4ae4c4fa6122582506c34f14191d2e522850311911c3e20f84528cdb3cdc3368f38889f067ca3442f7918e140c5214259989e026400941418e4e08546e14109877e004c874810d037101ae37f83bf27b617fc17b872302820604227403980720efc035854b206e458c0848111069a02540dc4109a2c61bfc2b284ab09e601942a59461206e0efc384810904b11c261df83fc8b3f128c6fa8ec2889f43a40d840bd81662caa035c0bd00721bfc1df856b27b60bdc0a090e9036205048748c1b0aca0efc086817f069a41547aa851501821c2403584a304fe4d2217bc6ff0aca390c27b84b31c8d02f67348f5500721bfc2b283bf048a1d2c05e81b107fa025404d851309e60194874815305ee3a0c2cf843b2bba0dcc39042f79d8612545fb8ba0817b159437f82451eaa039405e8ffd00761c3c2138feb0bfa10d402b8454817b159437f824501ca1c9c1df819b089e01940ae90e907ca1c3c17b81270886002405e470f86c61c3a227d3ef089d1d2e2b286ff048a3d541df856b094617fc8128cf90e961c6c39190a50d3a1a541c58e8504a1091627b824518dd33167308cc5214d39a6618803885ef115c0169055024e0bbc1ce82f70e4139862c6858f214d393e14e82a912013866154829d14091c3e1f2870f077e066ca158e190fbe) (q (ReplayFast.packedGroup 6 0x14cc2b8882f1ece038c667902514f9038e29984db016b0f242ab8571105e3d9c0e088390ff220c4441956d016a065406983a70e66564412e87eb0d6a0b64071429f972a28bc5ca89fd18ee2e5414f88c1198e13ec32985c91925327660389d098470f1c611429f853e28f41e38c9c853f0a7c51e4c9d8c3e010a649c503147132260968c1898f3155c29a8571105e3d9c63c88311106318c811901f15a531e648e902316b931de8128b7b172a31bc48f85330ae220bc7b38b5f20462892637c55714492ca6594884115851436425901f0c5214349024c63923a212c4734c57ab9626725cacb950ec22a4c5ca80391862315c55e8b330aaa212a62bc5331d1615c42aa869498470a5c3148042940323fc47a8a0111ed2f9e1dd85e497c30f1c14b9466930f26242c98986978f0e94a644b9596f630c45c585550ea6212c01c8ae0968703dc5a14b4592260d444844b1f87463e4a283c3a70a0d212629a8d748f13187c58042a795c20a641538b1e8e53192c5c4470b8a6a15c2381cb7b25222b8235fc6c7272d1a5657b8841174918be154829d05462b021c2c3ad212d0b3e1d981a8818b085406240ab81560b3c1c245e5910617921c3d281070d179691c8848870f0564a1d83868a9f41ac63c44b18e1653f2237cde71a8a031c6c740c583fe03145ca839c88bf02ac5f382cf8c2a4c42062c2cf04020312227c511218110ce289851109e90e1e0ac93ff03a5095646f889d05222352122c031005a13420f7d06709e906be24a8b4680a3054c0284151a14a00345e3401d8072484400e409f9162140c4e1401d8072054400e840a806b28fc0598b32803b12c401c83b702a2489c9a2836d06e24ff42ff81af013e10241c580350e0610cc38d84f90bca52d48c68695003900d65a286a904aa094433480350b0e07ba04fc4ab0bfe0edc9139345033a159c1ee801108de2d1404f40118022002ca8581d2835f12c40a880390e6e17fc1b8836d076e489c12293450ad639a43c4854f033a159c1ee81af070e1aa404f86690c1e113a0d7c62f0c6a548492e81af0e361ca435f852d073a085c22f409f870e1aa43348cc50b0e027a5a2c62f2a4252dc38d44b180724d145a2888509612f1ea71815c968b00e41db81511c9923360c8840f08a5054601c82b3268a0544442c75d1109054601c82b3268a054425848858ea62ad2358c0312b891a2e68e8b451a9d054601c83dd076e101c01c856707ba073c5ee836d215e0acc12293450d1622142b381cf02a215ac9c9946f0242524c2518df50d6234cc703817918c91a2e01c856707ba073c5ee868b110b51bc8af468b807242bc12282b30d151ac669e8d8101aa3b0a345c36d024a4d1434588cd18c91a2e69e8e1102f2235a2ecc1711a2d05960b28d1702f634ba2dad56502fa05ec68c44b1a6de12c22d8c5851ced052e0a5818c8adf22143d044b18a6a16d43ba8a64833f067c7fd4253a406094a122c039242200e42d882b324561a2c2b7934501821ac4a30836d0a6a17649fe8491096214d446682448d6300e42d882b30d62102a5a2c1791c511ac601c85b10ade030439b82b324561a2c9a293fd0f12152c81b86b1003a12445a28535048a1d4c55146018ea6277a122c601048a2732300c7750c02277a00ec5ff08aa10cc00e4b458a6a12c2358c4ab0bfe457c039805b09f2548438a8c890d611e269fe80c10bfe14d4734801d09222d144668bc7048a1e225e3c7750c021d2a5a2c535168918061ea8600803b1abc00e8668968b235424a84b0919b140c60547a991fa02cc46044b18b8e12c23c4ceaf13fd180664e8e7e8ba71aec5f045c78ea6237a2d8cf550b6200e42e9836d2bbe1a7c2b58df5094603042e345d39eaa16c401c856b1bea128c90885c70182542c2b390af18c5171e5ee8dcd0eba0c622dac9df139a327c4ee45b19eaa14562b5859e896323343ba88b4884f09542d8824e871b07fc0ad90e2848b155c2b8882f1ece408c58841af896253fc10c8590813f1804835821880d72dec5a092fd134d00e603587a9007201ee3a98b8a80d71ea404f8565253630c437080c100d612742e9406b813e13ec66386530b924a941c6838b06fe159494d8c3101821ea437086ff0ad62764035854f1b9a1a5434e869904aa094438d807b0b6a171a035c4fb198e4a941c6838b06fe1bfc6188565253606bc2fc806b0dba1c6a0d7c6530b921bfc2b287270b2212c406086e10cd614540008dcd08be1a5434e8699084e14b412a8dcf1b9206bc3c48da880d713ec66386530b924a941c5837f0aca4a6c61880c10dc21bfc812806b0c6a17e46e6869d048a094438d90a523551ea63b080388b9352dc3ee409f8072027c2d5c76118dd027e3d48565254e1bfc952837f07160e3404f84ab0a9232f427985ab0b91027e37f803918621ea47aa92a70ec22d1404f875d10152d163ae8b91178e2d1461189ac8b571b6c38d85a70b560aec12847a98072315c6fa856b094631bc61892a70f51315e01c875b0ec62edc01c87630ad6128c6fa8c31254e0c6462b4c6f8ea61d745cf4c5d8956392a62cc9af2b2a31b2627c56b26692f1e58f8de114552efe3b485708f5b0ecc3d6403980722a2249ec0c110f31b846ec480b9722140c49347ad910a224a3d4c0c10dc2373204fcc1b233e4f6c060809e8ed312645c446e19d0a) (ReplayFast.packedGroup 6 0x1fe44038e1b07e22942106c20d1bea1204106801d0c8215ac2518260841b12540358039041a120400e87d115c112060488470841b007424085330f8a0834ab7883111c615c2106c039003a08345e2801d0a6615542b888310f2e220ca1b897712ea31f41d686470e6a18542ff812a91c715541064481a58a01aa106caf7179226fa035c20d00d62302106c48100d624ec3a98495041a313a3ebc2a307463e52106c06b041a00743eb8929108223ca3ebc01d0a66136c24a83d70aae15c473f87d718c50836035803907b60ac45e291fd003a155c62b801d0aae00e405a88e311ca09cc1d6820d105d315e47980b5892a212a035c039254e02d4300806a816b00e495380b517ba01aa05ac0b5110a01aa3ccc56b0ea61e6205ac06b00720ac43e791fd07b62ac42ab8753150a02d44b84b9ba1ba4ac22d2c62913e509861308ebc80d701ac240d2a7007101ae0358df500d6313a130c61f15e901ae299806b04c2125464f426180d600744188883203e272a035c5330aae2fb42ab806b003a14cc01c825b09b620bc41888391ece3d8c44187f92046120424a8b9b18f22c1c1308be90b4a32025cdcb9b203e297a5cdc707294e04b45f18b9b203e2b82240c557105e3d9c811801d05620ee491384808cb33d8c7b394a7249e04b49ee4481892a3d8c7b3855704c2529c7e0924f025a1b949ee429f87c2412a130c84b15b901ae00e80a9090214cc2ab806b17d906ee048897680d700e400e81bb105e20e43fc88310f2e01ac62c88412b7501ae2ab8f6720463d8c00e83d71f82529c372806b074e0a7c97083f9069e0a5494682a312ed01aea53812d0aae408c00e8c5717c601aa0ddc5570a660ac45e281bb04c117d632c85f497bb1d8403d4b9b879232b45cd4833a03e2bca062c01501891f165708bc9134d1a361b1868c86070e943e2830325c21e540ba8dea8f8b3d241d2830302f64b82136c955179227aa0ddc8312b1206ea05acb55025e0f3c05a4261a68a26fc1ed850d12fa268464783b1292106ee41788311ece1e5c81191eb15a20984562403980724d140dd8b3300724d140dd826d17491e6e1078629075d1e66aff8b0084db06ec3cc879b03762fcc01c826d015e2f7451f479b803a297a3ccc1bb003a394457b43879ca2261216ed345147d09a60c9879b256106ee3a98269164614d4134892b04d200e44198269197a06ec5178555003a00e41c38503076226c40c992b1273e4d8c04687950f32166c30d87c505b932f600e8aea8a1b1c1c28641bb83762f1e060932c90674d145d2450d86ce3212134c49504d111c6299850c84d30074299803904d24d144198bc708e22b0a419c01d04d209cc4188883191e2af21c3c3b907ba159c1c3426984d200e49a2801d25222bda240cccf1b0109a629983d51cfe00e4139801d197a0f742b3826907720e1e240944d28de41bc60081cf20ea06c2134c3dd015220cc59f80af04d205641c38d8a999f0244ac74cc5a03e27d265ec5330eea4a444f5483390661e0c4188797167e036c14c943712f9327e2b88c778aaa28fa623d01f13e52f1e80f8ac284c30f641b39227070247ea12fc25f23ce37941308dde9737407c52848d9a03e23c2467c89d11b203ec46741ef83de13ca5cac9470a062eea2fac5f50d5d2cfe047809112f9097e78a8ef704be37ba587c7512ab91df63ad9578867f1d7c19f43f787960fda1bac75106e91b0e3ac86c28117126404545eb879e17aa317c76123b10c0e29b877c84c71d7c13142a78c5e0a9a179c30305e5206e1b5881a90cb162c62347578eae2192585c5ab17352c1e1e48e60960b007454e4aa580aa20d23c7c3e10f1d28061d98e0c93ef1d84af843f587460fd24e6c3a524bd21ae1e48fe48d9f0eccb1043af875e3ab235ac16910d51a361dd8aa4879b066c1e64625878e0f1458745c9878e0f2c1e48a0680732a4c24a803886270d545e34087810e331a05ac0f52be9024e0498ae0807300e43b080b48277140c5d640b5807202d403d40e38ea62e4a05ac039123e140c6638b830eba2e24043c4fb0ca6172201ccb9509b602d401c80e30a6a021c09d89cd0aae0f242b8882f106220e47b388830ff2408c6568a6d190255e42e2862506262c1a312c5352af232042e285570ae220bc7b390231062220c26d94610c4a2c94a9293f50c061b3c58546258a6a55e464085c50aae15c44178f67204620c444184db062754949fa86190c4a1a32131c61f2a4904ee4818b3f1171021e29a80870276155c1e48571105e20c441c8f670f2e1fe40e0829f12c104ee29a89fb140e252c1e58555109621248c1857113c20a544fb883110721fe45004087920622e41e4855711f6228429995790ae255b4417883110723d9c3cb87f903823d24acd8aaf01c2012409d801f010e0c4a071cb1b007314d40718b950d6a15542b8882f10721fe45f0803904c6212201cc03913d528061dd8aaf069e179235ac0b515450a7e1d28f4902da4b82071cb050eea2e5451240b598ee0a7c2ab80b50a6a15c44178f6701c6333c8128a6081c70f242ab85350ae220bc7b381c1025a20e43fc8831110623ec1d387332b2249e4364834f12021bfc8b184fb204a33e438e8a010ca617e43638590816b0a7c63b84db01c602d429a85570ae220bc7b38ccf204a2d9a05ac5350169038e63b829f0aae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c30a83ed16aa15543a088490c8e3ae2346c3ed212e16743f8879713324b0456543e583b60fb41f2868d05721d8414e8e9e8d1b0dbc2d1c63118850f960ed829d07da0f942d5933287cb1d841f283a7053a0f1c2d1868d0a4a0ef454e81b50a6a154c7f7849509fa2ea2346c29d078e0e9c2ce87f10f2e1f0c346898527ce2bc2346d2c10d2226da2d1c3e5223a168a321c9c5022e1b7c93b45a38a6a26fc7a88af68aff1bbcb2443e586de0a741d3875b078e14d42ce87ef1ec62fa4372864328a507c63b1933283b71a3433583ed03e223e424c81db11ea1b04481857f11c22c141f2888910fd15fe33583ed11f21b0448185351ade013c2d183c50aa60d3c47b857f1539076e0ed8b0505db0f1c24c887e83b723ac3b181db17c107c60f88501160907c60f8868d01161d8c55b82ed22d651842818abe85db2bbc4b98503157e28348b541f18d1a0aa429a83a709324be40458763078e0bb4a29887f0fea2a74582877115ee07c4323868f153a1bfc37880008f6f1b7ca3c468d91220e9c3b08535121a1a34485890107e2393c98483c7153a21fc3f88491092a220c49884fd073224fa346d4110d1a23d448183f1153a1f7c418883911061fe461c81f70d921edcab147df8aaa1d8429a82730ae213f447d849111fe4ba414088a08d1b0f1c3b0829d26121fbc3f88f631106242402186150c5e1b24a0883e3074e1d8429a83ed06c60fc43db8a9d0aa613f443f8491092a2ccc3a08be90c8e1b9475a87df0d1a402a599c941073224ca437c60310dd24364488501258a2a72448caa10fc222444898b171122243459985010ec214d454e8b05157239ac4c4850328c22c4a599c761053a4c2431780430fde3d8c7568b7491231f84757889111f920f62aa83c5074e1d8429a9221299209eca46859b0fde180c7b18be90d6620f2448c3c5074e1d8429a8355180e488413d87ef0b363d8c5998555291a2fa428185c50c062242757c3c51d5e3af449d8ec5053a18bc3648ec111953b1658286ef053a5922760c34f0ec22f843f78f6327762fa275ec3c5074e1d8429a83ed2442532430a87ef0fee3d8c3f6893b0aaa1d0496e85710c8e2c1475cc491276d3ad615a86aa9d5f0f143b0853506aa301c910827b0fde3d8c5518ead8b361d842aa874117d2140c327864d1121243659d8ead121a0d54484490d878a0e9c3b085352442532413d87ef1ec61d844868b051d5e2c22486cfb50a022432757c3c512122b2c2cd87610c362d542aa874117d2140c32788909d5b1f845a942e19c4e0b841728ed925523c8274ec3a907a6089a745cf9f0e391abe32d86ae886315242184e85a1c216147d84e61827e53a216ac3c9047315046b74227841e188411c82d5044e39823e0c3e123f508e63e082d9291208e2078c38101e1382669a81791c1139f66f981731a2d39de032815e9ceb440487e86e28de316fc35986f1241907ee0fd8df702e6346240cd44921191bc640c86f098e30da463842cd859a04149204aafa73a2aba734cea900021cec7524e618536477a726c4ab09a51f363e69082837b083c0de4b1f87462c7a3bfc3cb1ef119663bf865882270b1ca4f41038206044c009479f8f3e4b9a706c89b02722292703c0f3243137be1d983b1113d228e1d683b3114507860f080129bcf15645874b1fa4ca3a4458f4de58cb6315437e935299df0ecc6774ddf8706086c9a84dcd8dde43aa6c7c3a30eaa573a6c5d3df24b135fe6bf867b2a2135fe74c86891d89353e97389429243353c6c04905914e248407d890491f30a8472788f89aeb23cc5e488b29a9f0244047889e9a67247c3af893881c3038460b4d1d869e56420a0c19b077e050267cc6ff194d14f629e8262997b04cc0988a16995b14d4a92466386be1c04913901529b618443314b49ab5252a40af45dd8bba265c07c89b28bbb03d407b8b4887cb1c044388bef0bba0b1c0ce83e50e4e586a64fc883062d205e2aa87950f2e1e747b18831111a49fca6885708dd31ba4376881695ab023456a42f385e6086c0094c8fa02a2fbc9bc8c1899070ed491140938126269a1bbc3b706ed195e1ef8701202a488c1b38c8318aa195c1c093770689320e1ef870124460d9c73a4c79826604c450a472f858e0f94380836318aa1cba3dbc3bb033a0f8c1b182c724a252ac185821927820bcc92987b68cc74c6433185dd1945318e9738ad294a329446258a1498b3086c14f4c5787760854641940a989f52ac185919b0e391ede3db8ee097c712443564b0b90621e5c6364aef8f8a45aa1adc35b1061238e7b188e294a304cc72248e39f6a26823e8cfb516bd1cbe3918347068a1a362f99376864b154c5d9422587960e6c1d393bf064a08948fa439b8fde1cbca33438da78e0e6c34641e78a6a35ba0a9c70707c2066c1de83630f1e0b1c3638be3071a436c2c8815327aa51940f380130616086c17947c580722a4a3ccc557009d1a569588aee841b3f243c8406b91d24ae4454403980d600e46fa406b8ad601ac10680390d2a30c45854695a68a00e42b584a3003a083432087990c523af201cc0390d2a330c55146958ea6083624a8481003a23ac1068c3100d5083624a820c84c31294287420d84c2007434a820c84c308342998807041a01ac00e826104e620e43fc83a7003a0fdc1aa8a5284c31a5429982731072) (ReplayFast.packedGroup 6 0x1d2c1b683b5003a0b743a98b57080e0e24318936d0d921b7c329939f12a92d5ea308b568e974d14652801d0e962b0656089ea8eaf29344ae926313e91d2e00e94610e960bdc3ab8652958331dc80492b912a920de107829b106e1e4253bc64b147901ee03d8a9c8e072bbc497407b94ee2b04532809b00f61d8403d8bef0e0630562998e468e07007427d8702904327d45e4895c8e07561441087f10fee220c3f68273198901ee27d807b003a1c0a5f7cb7b0ec22dec5178557074e3e6a53bca77153915be1d9856e94ef29dc5a5c761151129de53b8b4b16b3029c5324a77958229945a58b5917de0dbc38684fb17062c141e985571716269c57087ad14ee1cfa5f7c91f0cc2337a5acd2b50a9a0ef45ac946119d12d2e04d8b4b0ec228925a5c09b1476026c5328b4b160a1edc0799461144a30543f887971e9225525a5c09b14ca28945f78b4a8ca722dc28189ec89f71b1c37f84fb198e194c35f85910bf21c6a60acbe113d52fbe95a854d077a2d5c5acd19f06de043c0dc8097013a0d34037818c96af28e428188c0969700744aa85371ea227aa599c5370a62255a560ccd715812ca6577894295832b0454e4b1795de2312586c56b05022492560c09b14ca2b045c48a3d0aae0f1c14e831903863d9c3f788209583299404d8b0d15812c566628a36961b2c3429a8ac2961b14d458283c71ade27aa581c49310952b0604d8ac114492b0e24c87749583007455dc55711c12ae6637804e956f126452146a38d461a5a53bc6e5102a1c7a342c3b506de043c944962d0712476a331c4990f0d148660c926f17de198c29080168cfb19f43428c7481c30dbc27d8c6b198e194c35f4049809203840d3487182f605d4afa478782722f2a1a1ccc1068505c60b887868a9f2b3c80f8b4a8363067446d83bf00963deca169471199a153c0d8839d10e247b42c48c432201240e2b58a768d8b14dc48142d18d8a0b42138c49504e12a46047808d159129deaff8a76933725d4027899a92e712645a9409b813629ca486c75316a9242e5c48ae11207126443d4901a6ce521a47fcb970bf713f45c844018bf64dd2143c53509320a1c2b88615106210049eb48e9ac6223a247dcc6d23ea020c54848f991da498c49f463f893a18fa47bd50b2a9123d60278ae091c329540278a8e914313f45c1489189fa2eb2444c92b203e23aa04dc09b18022a2242dc71d233656aa3abc6210ead215e1c787c4903f32844de438f8a9a45741c781b68fc73d54a9b47df8dbe198420c87d983ba1c6a3c5c549237610649c285231c0e135a07fc29901fd1dc628084fd12811d6e1dd864281db45a408580ed22191bc62aa89be8dab2eb46b78af28d23154c49b414f829e45a2347c9bb09fa26e231ac3a3052e516210bc21722a517963e289368b470ae41538e9e8b1f12644de4525874625f21f2c02b20fd0ebe2aa8af685db2bf496c89c480ff433409e9175183615a4393819d0a9a13a460a807f0a5a12d42c4858d0b1e1bdc621881e83b730c454e41cd8a6e1d6c3ec40ff841e0eba04dc1db01fe026c0e68b0509320aa417686c110fe2c341e2938f16050bb615482ec839b03fc0ed809b16120f1c29a8d6f1595026e1b781cd0432026c1d38535160a154c3b1866b07da126455393290ae21dbc1e286151062262415d95bc840b0f140f8c7630a6e0e9455341cd8cd60fb415381f081af3ed437788930efa1e5c06b959a830f0f2c3b08535109213f424a818681ff03fc0ed8b090ec2081410c836f01362c141f281cd14d50f9658b8a6d06de0f9414a852484330eec1b7819d07c60b1c61593c10432494a292c3bb14c225847da85e5112508161028ac10a6a1d844208b27223a264473583cb078a2cdc6648b14840b1d841b785a30a4a2a7431a8b29158644744c9936309fa18541028b348c6b0e9c29a836f07960f941518635157230ac3728be90efa224c248849509fa220c55d8399157d18d629a8fb50dde224c3be8883092a13f461c8abb26be2afa292c53507e2149458b8635158639ac4c9463587ca0a8c55e43e58aaa14d4a29804303ee166c3f78f6310b503fe1f28b0501fe18d2346c6fb20b118d61e3829d0c6a14d43b0887f28a6010c24884950d92185427e8b4b06462d5a31ac68d188618d43b0829d078e14d443f94530922125436484fd168e0c8c5a7468d8ec20a7411083c70a6a21fca29804309221254364861509fa061c5ac83231699190e1b786df278a48bc392871f0596530a0c3c3a70aa60fe4a298043030e1fba07fc76101fd08461b786df278a48bc38f8725059617cc38840ff853a076c1f2836f01360eec5828221078e05a410881cd0a6a21fca29804301fe124461086c90c2a13f419189c2839b15a41b78c430dba51c470e41879ec61a3204dc10f24f6492404d80950a2245240e694bb030d084614e83bb06de154c11083c702d214d4984887f28a6010c3f7849509fa3d8c34680ff0c8626da07fd3090fe21e5c29a83c7053a154c1d384fd28a6010c2cd887f092a1fdc3f78193262e3efcacd82bf011202143f182110c56214442b87e50f161fa425480fe8d1b166cb2487410dce1b521f2c3e516a61d841f69097053a0f1c0ed859d0fde1f24346868f07d615a40568c3122ea4e4c3238a9d015e4a8c27e908315991a3e1f690970b3a1fbc7b1829d078e)) (q (ReplayFast.packedGroup 6 0xb4c06c83b506da0b241e6937122ea0b4c06c802106da0f340e986df076a0b249b882f307ce5134266851d2672058c05180632a2651741c885d8829f008436f82d301b20f9c085836301da20a4266937103a64ce47b888890146146c28e821d098e18f4a89410b80421b7c16980d907ce0f3408582c7029e055426693710026086c1448fed0e3d042e01083cd0a921b7c16980d905860e0c4449371095e042c18742c385a6036401083cd03a61b7c1f382c9099a4dc486482c30596313a0e9c6df07ce06742b380ed18d24dc40e99006879b1b7c41442f3876a0f9c0ce82c702aa303c18594ab05e50bc6212811f28ee52920e8c6dd03a10956577825511e509b657787c504da22ba0b8caef0f8a05c212acaef109624ca0e8d3cb0159008601082d301b2074465b8aef035a0bc44018254863b085444442f185a603645e28aef2b62232c46f880711a501ae3e28a9d0aa62bbc03542b38ae220c444195d684ef2bbc42588d484b30f9ca2481ca83bf300c88b41d180422bbc2b58177a08e4cd20b8c6910e19032636c935680430b4c06c80c900420d8c0ef8171093a16f41f381d10ace1b1c6658f71006205dc95b862c82e30acc0b841df85a6036406481710bfe4b3c665402185a6036406485bd03be00841de942905a6036406485bd03be008495a879b093a37649fb8d3c804319ac12c946b0bfe12746c084891d9239ec2cc80212351096669e866b04b617fc24e8ec91d8617bc422866718223a3413b80cf1bb1077e0b885d7019107461f394b928d6550424e81cf099a144428e848682ef2a94a5140c981920b4c06c85690e4e45d486683cd03a202bc362863e819303241f881718ad62372075d0db27a903260b88c0105a6036407580c905661ff454e40eb98d20b4c06c83e7033a096c11082151f164e9c00e82f905de0bc473d8e111da6077c3d587af0cce20142618eb1083a4dc4266825900ca03ac75d91ad1d19032616980d918020f9c15e8e9f10b63dc40e58dd90ace4ce4a2480a3019236020b8cc010a0a05c47aa82bc82e3141414a8ea918d20b4c06c83e7033a14d44808215160a3e2c00e855302ee02bc05c82770d8a3a34722831d11a24dbc0b8417787ce072caa09449205a03ac69e8e111d1a0a4c0bb87b31c2a0002480c50518020af2282c2d301b231a44808e9f0a0a0ef495a94290f3634f40668dd892030f9c0ce821507763e2c9d38889016e02e49b880192a0122261f3947b0395141616980d90a0a216e057863e8a0b0f9c7b881cb0ace51ec1c185048ffb15ac492877109fa14041e581e6859716249b6839105964fac147479b877a02dc05c938b12011b161f3819d003a1ff22eccfb3052505b60b685d88c7f25ac55086c514b101ae0d680a9124201aa2fac49d0bea18b431f8c248e1b2bbc29a90470ae220c444188888a0b5124a5682c387220b0a0e9c45d03a5121e018848685670f9c28292b526e252640e940d98e1a03642e38bf50f350366386879b00f6026c5fa80d906da0ed426d840b2446101c159892d07121b7ca55936d10b616262c485850e2124b627e82ec81b3026c532807b0f361c3406c492992660a0445940d997ea03642a98de11ece14d441790490ae1036646380d9119122d641788311ece47ec3cb81c125ee22cc09b8135182d0bb617688c2861f562c1874521876a1c9c39785209077287c3c889e490430f1c14b8be1066a4ec23cdca650f36029c3868817813622d23cdc70d123d1dd6487942312511c36280807a8d2b0584528460189fa24d22f9c8bd25ce243a2b7c7610eba249a0f3c93f03ce23b2297c927009e239a1c3c911284624ca176c9152846250216ecaef127e41e4496426d8e062bbc5e488ee80f72a7401cc07b05ba026c5328039268a14bc60a801d0aae4eac3d087970ea6424c63683868073118401c826d003a4d14342875312ba27d414c879a84db0074136852f05da0a44410452f803a1184342803884db0074230803906d6553c13642eda522252216ec5f305ba01ec532809b05da14bc00e93450ade1a143a989b70aae20ec578456f8ea600d41b5911d003a15bc2ab83d303861e843cb92c114bd15be00e83d30aae4eac05987a50f961d4c30089848a5f4a0c1ef888485db14bc2f98a6505ba01ec04d801d2ba64a541768695003a26c42ab93ab0f421e5c960856f15d91a5600e868485db0074ae9911d003a0dac1e9869505da02cc8f986e519090bb62ab803503861e843cb856f05d91a562ab93ab0f42220c4df897d0f1a57e2297c5f305ba2994297870d0a6a00742ab93ab0eea2b0c3d08c210f2e1a52386c09b14ca0b742f9852f0e1a14d440b8a7707a6155c56183190ade070a53bcac31759205e2c787748a5f3e1488e852f1bea1dd22f9c5f305b91d2e40b81a68be701ec53285f314ca1d2c3e2801d14ee0db436f87b70c624dacafe4a77803a4d142ab93ab0f4a1f2c05987c507a60db43a98cb90c0317fc24e8c850c02191ca8f86a68e97026c39ecbc714c9180614c90828be74d1444287c50cc214d43ba8ac30276412216ec07b0136180416e45918be61a6c35091b90b21180651793450e96180488e870d166600741b589eb268a31dcafc85ff093a321436486e52a3e575c35388810c8e3d8c39e8a3e8e97447400e9345194a2b02329ca77147d0b7603d8a650136) (ReplayFast.packedGroup 6 0x451216ec1d30a02140c29a8021059204bc9338bcb0f4212443cb82d5050219844d542d593524b6457142c9944e198451441e58b8a1acc88441d3813e0b4c5e280d88277257495889f4813f008404f8aef027615bc0e981e51262231c47888d9179213f444088b1127e3d9c8018255a5ce2dca0f2c021013e04ec577856f03a6154c29a81e50a5e0f241d38d6f11d104ee04f864115de1f14010856b027624c446388f11286155c314904710963194290816116e6128c09c8e6282771d745fa813b25d2027c01081d30aa6079416980d907b60db457787712846095416391fb105e13f416e42558aa60e1c58188e483cb2bbc45f8b03116d04ee04f8aef17ea319409d893111622f24478413b8042027c5778bf518ca1f14ae3813b05f209542498932827722fc44d88c70d7a22da04fc13b19ae027c1de82d324ea036209dc13b1272079409d85572092588c4754259874e2a9a09dd16b013e079416980d928c2054c09d853504b21e6456b4259825e12645e541e5859200844608021013e0794974825900420b4c06c815313d61e4444687f9193a28920f2c02113ba0084460809f22d600849a2946113d6013c281822a813f0b4c06c809f19ae0ed493a409f80420b4c06c809f03ca0b5429a88c711e222c449383b107920e6c7b38f47025a0c344a38c191232353c09686ff22c6000449f86cf06424b82186c3c90736089418e891885ab079404f82d5061a0c3c28089c6861f0c0c2808b96861b008416a81e506190b560f2809f059225bc18185030cc22e42164c021147907960f28535013e008446082c9114e35c444f42c991d60b5448f41e5813e00840f28177059214d418783cd12f226041e4941d2b810c3e010817706060c3c2808ae4861f588c2488b0c859300840f28177061d079604f82c90aae14d40f28325079a25e44c283a707921ed4a0e8f47191225da1e6c791111a1fe462f89a6864b0c0c28183250cc22b8a192c5030f22222c7a7943501e61edc5c141e58592027c0f2895f0a6a0f5c6b789a683cb0b4c06c8303079a140c07987b703ca2b8c1f082c706c6561c3c8431d87c20b1c65542c9804219844aa89eb0f22222c51c8f4f1915027e1648939013e45aa186c501148d027e1648bf5013e140c3308bba813f0084164830d013e140c3a3831d15f62b6c2a48a010f42499a04fc661013d0c76010830d0e8e1984281853516ee2e6c933430d8a06198452142f980422fd4ae383b5009e23bc44f94230d462392164cbf5059223ac010879911810b2617c830d063a0b24192850115fd0c9636f850113020f340799276861b0be418e830d0a06198457e430d85a603641b683b5064a0b1c186869726da220c36486df0a0614d44bf83b30e650c963308324879b14d41d9874a864b14d4192850312fd0c962818ad9025e499c5e593d90f4219c4b07431d8f320be2186c707058e0db41da86dd0b52403418642f980420be4ae3830f861e14044f7430fac461244281850114820a044ac42f98042198464942f395de1f141c3870285e3008446042cb8eea248a164c50115f10b0e62f8ad6854b14045b14277938a508c4d141e58aae140c5c18303134625fc15281e484b3140c2808a4083c722fc80f88b683a72bbc3e28b17125e2ca44778557160506b61e483cf121d05de2a9884682e340fc836414f8a9a19149e9402185a60364010814f02e232dc2de8aef0b8d05c60a7802105a603640bb83e70d3e16ac39393a7033a08541dd934703a24f1c00e817104b243220bbc2d301b2053c34f802115de15ba0b8c3e7033a08541dd93470d3e16ac3938569015a4f249d3863903c617f425a95af08e6095a0aac2c7053e0054185414f8042053c5ee87e10ad62ed4010414f85a603640a783e7178a0ed41b6840504fe02b40aa414f829e008416980d918020af465b8bdc82ab2214010414f80420b4c06c83e7156215ac8ba8a8c82171e3c36e86d927aa03b6732862d0caa46e2010c56b05a6036401080ed029e2bbc08582af02ed042e3e2819d278e0eec10a86df07ce055405b80b902160be41278171206e57720b8d05d023e512401b81cf0a3630d2085c0b9016e042c81b959282170eec10a95a125da042a0aac19d278e0c720a7c2d301b203b40ce93c70776085401086df07ce09640a780b7017231a4abe414f8dbe0f9c7b8851b28fd042e1dd821507ce067418e80b701724dc4abe9169002a4fe2076c0ed0f8a2a742a98aef035a09dc46540ed8042053c16980d90dbe0f9c08580ed06c609640aa882d01f9055616980d907ce072c0a782d301b200841f386df021603b41b1825922be03f2076c6df07ce03b40b882c70f1e0554161801326e2072c7b8821b03a60b242278423081a164437d871e85931a8474541d38d4a1a749b4871c82e31b7c07683e704b2074c9b883e703960f9c36f8259267205c4878937301da004c0319455052505c699c83e704b2152497480a31ee21474246411d8a925804b0481710909042e085836300420b4c06c86df07ce047412c80ed26e109662a48425023e3f5426b94492849047616980d907ce072c16980d900421b7c085836304b20f9ca3d821b22be0b2408e93832b010b260518dc484b31524212811f1faa0962161c549084a047c17884d702e312b431641638aaa0c920a7c17100424ba40a782bd0042))) (q (q (ReplayFast.packedGroup 6 0xc142ab830d063a0fc41e7802106de0bca1f8ccc30d1d0f3e54e84fd072b013c4e1431d860a0c3418e8bc50643155c02789bc863b155c12d8021063a013c1ca89c306420f3627e8a9c872b155c02789ad1392074c5b9431d80420dbc12d866b072a2a7427e89c51352074c9ac89a3063a1fba1cac25b00420c8433589a71342074c4df430d860a155c95c8499061a2f141ca934511222a721cac305061a2f1429a855725724ac43ca9363273e166c30d8f631ece125424c8557032a33ac5d68fc1261a49fc36584b90b8a02c442a850e861b14d4958879d111a1e547b3855725723a1c1868769198649845af92e717090c367b18e8700420dbc3b4925b06190c7616387c0861b2e2c7e086e527790c1613189eb00420dbc1318305178a0c3418e81c792b6071c3ab430d860a2f14131926314790c1629a8263060a255401092b1061a1e5c27e87f1153a0c84512838785462c1ca334325960e0fe2190c70710e90c3651381cd14890c16182802106de14d4131831d26c6498c187830d145630141e28e6a863b255c27e82f315390c3e6618a9d09fa28e2186d26114790c16131802106de27b44a489e709fa0ecc54e82f313ea0f2c367957f07f10bce36386ff05e644d217cc85525950bce9b293ca85e353949ac42ed8546296216ec2a312bd0b56667931f13d10b2e09c886a859333bc418427b858e50fc08181a183423162136c2bd28e9074636c81d084c700841f392bb153a574c112c4fd153507b618290c483c73dc410d906881af035c2b8411d83da466c2c4872081af20e43fc88310f2e20bc7b180d714be4b74529410b97023ed45ae40d7a582035c96082a312cd035e4b2896712be25c41e8946680d7023c56a40218042027c03582d301b248442b7937f0b8d008603582d301b24f4401082d301b201ac582809f02164dfc06b92e91259038e97388d081af01ac08582d301b24dfc157866b0d3e0074582809f07760884010811d01ae078c07188a483c7027c035810b05a603649bf801d00420884582866b07761a7c157811d01ae508c07188b281af14d446488bb1136035c0c3410b85a60364035869f160a154c04f80210216411c29a8571105e20c47b388830be606b4973891104c624620d6c8bf04c6231a085c2d301b201ac34f8b050aa6027c0108f550a6a042c0d681e3121e198c49341e38a6a154c74382591161053ea0e92e6823b17cc453888f0f41042e46388bd1176081444d40e39d0e0b2a04fc501160a01ae035876101c6027c57782d301b22f1448f406b813e038c16980d9023a042c94d851b19b601aa085c11d01c62bbc0859003029e35d4499414f813e038c08e810b200609b40108aef029e06541b182c705a603641f085350f8a571c25b83d723f622d43ca88810ae237bc39a85ff072a1b948508fc123e604dc26f8135112e1fa42318c171151053e45f88b71792226a085c09f05a603645e280e315de0084085814f05e6078c479891b0f3e407a0f1c0e315de508c489414f83c62324a1388ba82171f1458b892f128a042c491411d81c62bbc30085e4821723bc6c7891681c7027c16980d90ad6038c5e2810b0b8e0fa46618e812536315428d86fd0c5a4bc462684c704f5042e04f82d301b22f1407180210ad6042c1f4865b19863a0494d8c550a361bf431692f1189a17e426386a70d5214d4492814f09220a54622410b813e038c230810b25d2047424e8928823b027c071810b00420b4c06c92e9044a1b7c24e841905020474457889b0f1e508c4524225813e038c01082d301b22f1408592e90d8e12ac26382c9127614d44608225123d0b2632a82c706c61e3c92b862d1cca46e2112c8ab12260894475410b82160a9401080e3029e027c16980d9178a15ac4928a9d09fa23b417683e1058e0d8ca508e02854b1dc45dc414f918613f4462410b813e0b4c06c814f0215074e701883d19ba1fba0a7c54d077a1b1c2ff849d036e053c21a844d08364cec32a86a68217074c07188df013e0b4c06c85ff02160b4c06c809f01c62f1448f83d71bde0b2444f88ed0d9e39cc15242c98a6a0b24456822512290b261eb82a5052a519c36788aa854b12742ff82d301b20a943558615195a196444042a58c8e49fc3d6889c83a70bc4071c09f05a603640e9850301c617fc24e87de81c72f142b580e30cb6331c13dc7611249038e3b080e283a7027c16980d90a02140c0e9827b25d20a942ab83c9074e1ed454e815316dd0a96281850100420b4c06c853505920c341d382a484f7074c2818501013e0b4c06c83a704f6155c18183c90f6a0b544d182f9138109ee281850100420b4c06c853505ba0c343308a4912b209ec3978a1c84f70f141aa8c0704f648843f886c90c2a1e5c3c5430d948a330c52042dd80421404281853505a6036415282c905ab198454e42c994360be452042a5879615541aa8c0704f64884a4687ef0b36180c7b186e924b1074e28181d3054a4ba45c142a58042074c28085030592027c16980d90a6a0a9416e82d5061a0c3c9308a0d17310c3e5b28cc316c50b56281812f24ce2f2c3d084910f2e0a0416a42dd935613ec4d742a583a61404281809f0a6a0084164855705a6036416e830d0dbe0a941f082c706c61e3c8fd882f0ae2124420c811c854b267450682a4861b15ac4928b6105f317fc085c3630216) (ReplayFast.packedGroup 6 0xf320acc20d04ee026c1d083ed1316098c1fc84fd0fde26ec4c6897d23121f240ac820f03e509de1e383cb1325098e1f6898b131a54d44d0420d97a20f320eac9af1f6a26720a9cfb51eae164a0a7c3510efd044e7da8b728193207c4c640598a6e26e2024c5350226032402482d300420dbc02c807b0aa6026c532958509fa053c0a993ed2626181c0ea8083029620dc5154153944e0f1ca29804f0d92515c521414f85a6016404d80490226032403d8a65004213f4ae98a271ea2255a089cbf50042574c169805900f613f40648049013629940108a4501ce290c34295f9102a255a064c04905a6008402c807b0136574c27e89ec8093008402493c3029e044c16980210092043c02c807b09b60324169807b14ca00841b7855302a60e8c7cd415389fa4e8456187a1193e08320a7c11305a6016403d80210092043c26d8a65029e032636f90030c0e03220a7c0a70839044e0108685009314d4169805914ca0f4c010836f00f6053c0a984fd0092574c4d482971ade514c4e186c928ad0126169805900f613f4532802106de154c1d995d307a605a40898f7f1f1e1b24024820da8ae2e420a9c021252a053c169805914ca0f4c03d855302a613f410683b1134e0a5cb12882118463a6ca298491138a0d744db420d85a6016403d84fd14ca00840b483b300920084ae98b8280932f843dd804882a7054c1da90290041054e0a782d300b201ec532802109fa574c08e8276829f01640a78c8f029e0b4c02c802100f6136c10684fd2ba6054a106c2c705a6008402c807b09b60ed49e284fd086a1d1c4bf414f85a60164010807b029e181c1e7414f841a0b4c02c8a6507a601ec01082632ba613f42a984db083a2b640a78afa84c74a54010420d85a6016403d80212ba6136c227843482a71074743897e82972f847488634823b20ac9d041139102222c7b38f4f0225012629a83c90aae0e6c0248dea82270704024cf670092070a064c55701921c2c54e882f10723d9c3fc92e716e60b0c54e92e716e6155c0278404819349dc6fa40598042574c13180c900420bcc2318113023a052c02c8a9d09fa286c151830f0afe291202cc1130296047413180c900420bcc29a8463021e0c3402c83870fe2220cab588071629052e13180c913950476089826301920084179853508c6043c08e814b153a154c0a984fd156e15c20a9c8311072220c3fc8cb1078a20ea0a5c26300420bcc08780c908c6044c08e83ed0a6a0dbc186848d1bea0e1c3f887f711061fb42b885551629047601089e513e612641e282a90d8221fc4fa830d13dd044e13180c900420bcc089868513ce04745148553016a4474511411d8192098c01082f30d0a279c6378059016a288a089c26301920084179853508c60dbc08783bd023a3e1461f962d223a144c28880830226476c0c88e39215200a411986470296054c10690090ae108362aa856d08e228da0a9c831110608346238a34829727944f989f5093231f208ec9e7157228aa064c2f300424f0c01082f301920d341c8802105e6118c1b7814b153a054c131829305e24ad42d093f50d920474956439185e60324010868508c6052c54e8259069b32d494d42f18aae13f405a8b6885274b9c7b387ef070d096612c84fd16c10966a1184fd17250166363836f233e043c1de805882970bcc0a9814b0042043c9ac87ef1ece3d1c0968e388297054c01082f30d0a0dbc8cf8557021e0ef412c854d0372027404b8ce50295096605a8b7a82a70fc401082f308c62b5c01082f3021e03248cf836f08c61a141868ae10d8e0ef40a98059a56a1534a4381b907120e4404b809d069a55cc0c68059052618c432a415394be054c1398a5682a720bc41c815325a619620a9ccdd14bd032601082f308c6054c0648a9d04b214d41e48d6f05e22dca12cc0c902a62a741e485570a6a13f412c8afa88c7043c1de819b058e0f840758fcc82a703241f6802105e60dbc0a9848d0a6a118a246d19f021e0ef495a854d290e06e415e849288c70e8c6fa82a32c49054e06483ed00420bcc087830d02a6467c1e4836f0aae0ef429a82bd08c619644178571096a37d2231c3a7154e2c02064c02105e64f0c2ab810f08c630fc1868a9d0192123427e804f17211236573866315a503261f4872706de043c1de819b058e1e3c7e694650191118e01082f304c64f0c1b78557091a2a7425c8113057a130c2ab882f10623d9c44192e708c64a3426044c389fa15c424c8b908983013c5b944b985e6098c010841d02270dbc087962d223a52a4ad4811302ce206a246c48d157512d695a854d290e06e4249c3890722025c04e834d28820632246c02105e6054c1b7810f077a3e14b16911d07b6206c289851123b606440968029072242a4149864727b237d45e58a8489131e245784487905e3d9c9738b5e890b02740dc44638f222e7a227c4fd28462b6221acafd09fa2bfa20ecae309fa2b9220dca4309fa291a206c67d0d8110166318ae4834f0ecc3cb8883281e069a18ec65b0d590c361b786c70dfe44d432f865d27961afca4b8720860b143c302862b0fca2142179c3050a6a0bcc4be8e87061a0c741f8ca9d079f13f4579431da68a2b82186c30d05a600840b4855707662bd424c8571105e20c47b38797110650d47bf84c115fa529c024930c861b3a1c5e28ae085e7)) (q (ReplayFast.packedGroup 6 0x51c859841101e204140ac849513b229d40e68aea82b314d437287070efa32541e88b5e829f0ae41538f18820b03c40268a9d00fe2fcc2088105075e065c4c2410581e2013454e807f17e610444df808d08e22e92078c07f009a2a742a4819d0ace051c25584f5216632ec395845b09d50156316832c809b053c082804d00aa056403f8111220a03c452a815314a5056603f91050092026c0d78ac9158e14cc3be86ef02b22b120a7c04d00aa041403f811101e206d41cf9105009206dc0b1849513b20bb40a78b6682c7012403f9105036e044407881990a6a2d7c9518111036a0dfc1c093b302c604b47da82c111262254441834f032242a47b8851b062e42620dbc1af16820666151884882c716540e5410580aa01fc0268111220a154c0248535020a2b440b18ae90ae203c441c8bdb15b90416026807f00aa4a8c0da8083073e44142a980490a6a2fcc5aa8b8b054615c47f7883110720de43e188830ff208dc1fd82e32bad015603f84e9009b041402a804d092a2baa0b1c49515e1013608280a9009a041453a805580aa058c0828553032e01240cc82c514ad06661488ac8832f14dc0248af115a2052e155857080ab058c082805512f62614299814b009225d44bc83a105ba4be20b1c553257201540b1853512e2052e1ee922b05620dc4a1e838118e20e7cafc86c902961cca0b1c1050aa614d405a89b7100e2692082c07f02c61ee40b18055020a14dc2a9857110620dc491582b11d521fec04d410582c614dc2a985711062220c3cb882f0326041403f854908c201543358049070a0b3c04291f50e6633bc2cd84a50609058e4be8105820a01fc02a84db06e2106424e85ff03ba3212082c049020a058c0cc81b70922065a0dbc9a700fe0ea424883cb19621fc44418535073106660828491137e065e140807e82c72d545a081cd133104160828553257214d440389a6828b12741cc41058aa64ae44b840d787520f2c133822307ed015628a807f09d20152064c4990a6e0e94753405582c603247bd851d0a360d9402a92be8193032429b80d700fe15242a9810510622c2c4418cef010647d42918242820b15c424c8b7280ab051403f85492bee063c082907f00aa544c96d863d0b16065a0b1c0c901ae154c0b181988357177c88b419996e608a456b40c98192035c4d08163828a01fc1b495f7020a168a064c37100fe035c02495f702c626840a28f7b257e041428e907f2a2618544df85350191065e15b820721f503264be83a90e6a22047b180c882c7026c4ca81450209035e06b83712c0a01fc06b83712bee0f7418a84db020a050c09e93711ee2146c0b186d7032e01fc1b895f7020a050c18a87230bee08241184197a2661c420b1d47f00fd035e2d1807f07ce035c0e781cb0a3602e405b8fe120f9035e024807f02c60f044b58537062a154c0cb84252bee060c38c82fd01ad058e0b185a2820b1334082818a832f0f9c0ce813d22924dc48eb81e282c701fc18a84db022a058c0cb84cd020a12bc886419787ce04f46049371221a146c7b8416380fe04540b184cd020a06220b1c07f022a0f9c18a8143027a45249b8821b04d9045608a842509a9052e471888081470e840a7407f8356028c0a58c1b00fe058c9c781d7153a154c23d81b716de06645c18351032d06de10281b683af06ac051814b183601fc0b1938f153a154c29a847b196e37d40db8b6f17060eb41e2884b154e2bea0dbcaed16d22df41518c3a8357058c0248b4e832f2e0c2838af282c7052c60d83cc80ff012c03f414b814621a40d581630296065c2aa80a303320f540db8a9d257a051c95d837f269e390c372873f1126220c4198ba0836f06ac0a58163032e15540cc83d5040a2bcc5c1829910fd066655f80b51649065e57e8ba925222cd20a5c0a30a9a058c04d81ab041a098c54e90af257a4aec96280af06fe0f0c5b78af317062cac0db82c106a20a64021862f01060bec0cb92930c36189c366814b0332075c0fa4263841a028c0b1809b035621a45798b83165614d41d48299079618bc0a786d52c921b245b786e509d908360d58bae82c706ac051804b02c6081624a8ba082c706ac051804b17a22a740248535175e2d3c1d68159040a058c2b84205905e20c47b188831f6a1cd45b4862915b105667bd814506d20564288810d05ae06ca078c3692a4d012ea94804b027a20248a4404b87ce13340e781010096146c07841ab879a42bc5e882b52c3105667bd81451501028e0d58a5b02b206ac10283eb0ad208340468b8306e2073c7b88d8100f2028c670802b032108360d5896c840b08140d58af3137214dc7a88b2a840b08140d581592a762b8c6188a9d0aa605640d58cb7072a08a4448420582b230c454e8553035605649c78cb7041a098c56c820515f5098e29b8e6b04520f145bb420d996e07ce1ca897e83570f346188159835642bc0f98159175e08345c141ab83e605641318277013609a45d78af30a6e023459583d5041e0a641b881ab1d5109a604d83ab0a6e2e4c58e8ae325860f5410792c104d21e5415f82c11ec62d8439f814507c60da48fc427784c607cc0ac8b8302c62bcc114885f1759098e0f98159175e08360e68af283e726e40acc15903e653d41068049215e2d02106c04909fa2d420f9c159154653d402481cd159505660ac89a7215e) (q (ReplayFast.packedGroup 6 0x10c0248371037a0ee461f81b724463aa4aab8e7b0a6a0ec45558b4f05c61ccc53f81c799ba22020dbc097036d06f604b8043009a28e40de8843137106f62ab81bb937208a45d64097812e14c4021804d06e23214afc86e50d9206ec9448c3f0f9e0f0cae883b10e6622047b38f630e7e277c6f08a6c8377025c02195f900920dc42ff85d30b5a161c2c286c9190a1b94298804d07621ccc440888b1ec63d3c27e8a9d268a06ec05492c1037a3f044df41bda63e36944a941bba68a17fc24e85d70d4e0ac433440978436155c02181bb06e2013c05a84fd153a31ec5d195291f8a025c63941bb837606f4a7a8321037506f62ab8049133608a45a941bb8376010c9a283cc837701240268043037653d40e341bb929a284411485550aa6284c9a28a0e833346bc02140778376267a021c04300ee2b82021c077008608dc4ec84808127154c2ab8a2880ef06f4130804315d614cc2ab8bed00920e9c1308557037a010c57581af045a19ac1e48195012620bc41888391ece220c3fc8f4703864b841fc812d069e0664088818d187232b436482d905ca0b8c30c84d50fd64204224807704ba1d9470b88450bdd08b629983c90aae08b2130c1d7037b06f43eb823780862a4a0dec8410379079627e8a4283c70f14af441bd8086078a058c4fd1741010e0218ae10162010c049804d03ca08dc142856500922e0c5128b41076249bc94d918f254a2d7c58d86e111020f0c14c81bc846f024c11b81e48487228454e423190e61bca0f2c043009a034663788e08163010c570809301a20a141218049009a024c02192af01a208c451285350ae2124429a81950cd611845c583d716822e0c8c786d311023d9c7b193ab0386529c7e0927f163602bc058812d0dca1714a4c92b303ca334c287807f09762d7c66e92468487024c0688237850a2a7402188a0846319ac9578461105e20c47b38f6311062e2c51293ab261a3f0493f80b10b8a079443382310f1a4eba118cf631ece529c7e08195153a139c29a87e683cb182432887d310c503460268043255e2384021c09301a20a141d381e50aae0f240218535045b2a9c57a41e58086075a0e9c53508190346026804303ca27ac02480d103a61e82068c5570a6a15c402483a70792070c06883f903a61fc210fd0a3261e2bca0f2c043009220c40e9c883159606668c78af28087086c1e485570746024c9ac82a31f361fbc3f88f671106074c29a804f01a6010c248861507323d1c096854d03322a742b286ff09ee4acc259848b27b602720ccd2e709fa2cac0cc8bac83a7086c1e482a30126012410f8a9d0c5e1b249d7822d05460f24021862707464d643f7862f0aae013c7b18f9b17d247740e981e4845b2ebc3698b54843f086c1e493590fe2220c1d182a3043e14d443f822389220e6210fc21b26b213f43f78f671e8e0a8c19a8bae843701344eb420d88f213420dbc04d1471052e32989fc82870f5c1e98b20827f04fc16640f1a31e268a06bc495029502e644987a1036d024e02680b9012602e402680d71d0e02a416a8d8081af012407889b1133225f41d082a31f29024e4ec8c6f134e14dc2b888310f2e024a05cc04d01ae31bc4d3820d0171035e10d8e8701ad04ee6618a9c81af086c29b813b01ae01340a189eb1cd60f14a188a18828714dc4f58a391ea213f40a189fc843704ec06b8049074e03c42ab8f9b133225f44c693590fde1fc47b388831e8e1a0ca188cc3134204e454e413b809a012409d8c6f134e2d04106cae125721244a7a8281170507361308cee8277013409d81cd1d0e27aa0e6c13b1d0e04ec02681cd147d04ee4be86f100920e8c07882a31f3626fc116899881af035c1068ae1009a31bc09d420d934e035e06b820d1d0e01344f590090a6e3d4495c89fd0aa6050a106c20d01e1035e02680d718de269c570813b84522e2206bc04d04363a1c29b8193009a01248048a0b18ee15c441888390f2e1fe409d8f492b36035c0eb421b92aa08364be858f0546034a103c2c106fa4b9a0a4c369029206320fac70100fd078e0268a2e83af01344f541cb9ece3d8c0dbc42f294d06be0248aca833349845b741638cb61abc18e85a717fd05661a882ca829f0f1c3c9902513f1050e9538a3a81e301344aa40b980922d0203fc3692ab20f847308012809b013403f80b901e204f61b8815881e303c428a40b9809a0fac2b4807f01724cf402480f1009a050c03f83c1017204f4a85814f1be9050e0268049078202e403f8143027a542c0a7c1631921050e07880b90ad6128c0a740b9809a01fc05c81112bde4a8c01b81988173013465b80f10ad6128c09e80b900fe02dc7f0804d028657bc0188199832e13520a1c0f1009a02b414180a92691024e0498b7a827b45d402640f1809a050c03f819d0e4e15a41f5942d219a04f407884ad0a460dc4a9d9483218e4e4ca89414380fe01342b483eb033216040a14199a546012c9c94197a99a02b20b1c3eb0e4e0674a18821f01590566a418c428287050c026815900920f0486683eb0e4e0674a9e938c828701340ac80610ad24a6c02483c1009a0fac2b4872700fe43340ce8143027a54f407890db073a148c10d8fe12292109426a8713291e544c015845282b332440264105822a57ba078c5490a5a1174218404d809a03c48578a9c81e301fc0268a9d0ace) (ReplayFast.packedGroup 6 0x44405083bf0a6a40dc0dc89d90ae202544178f6705ce4dfc0fa825514550b9e06c80930072276429a85711062220c16980c10dc236bc1d687330d920b9c26a91811bb50b0e06c80930cd60b0c1798f5511c10b0e06c80930566152c16980390086044405083bf0a6a40dc0dc89d9012a0b0c2b881411062220c0fa80ef21320eb49ca42f3838e1adc48e42c380721adc5118ac316310ace06c82c3003a0bcc1828cc305650c1601c804310150b0e06c856b05862492179cc6f11e90b8e06c82b285870b0c166c0391eaa010a161c0d9027a090a159c0c1007221e214dc99127ca2c9a145c2a905462bea10bc2a9054623c2108c039008622da09ec0390f8a007402140e380720b0a06cc13d01c60364a9d88d681b3038c1ef80d9076e0ab420440d9a68a05dc06c8207809e296206cc0d9154106fe01c92110085058e01c859e81c7038c09ed34522d5038e46b923d01c504aea8b81e481c7038c23d813d037e038c04d812b0072010c93188aa825700e402180491146036447888b10326083c06c92c10f2a482c15940e3a68a00e40218049023a04f40df820f01c60ec449b926d02562422071c0390086012448480d90072010c455811d027a0ecc9a28937037e083c071812b1d0a0d9c0b141bf8072010c4754163832a24e4310829b1d3a3cb2071c13d268a1d2480a86e501c504f601c804311f9038e01c804311560eac08e893701c604ac3d0837b041e1fec92288e482570f4c103891281c300e4070411d8072010c46040e18f521daa06cc0e101b21f82070c0d9268a00e454e828b0182376428087a881b300e45e6804280f74e8caf740398ec201ec01c8cd480f700e45ee807b0042181c01c80e10ec2090a03dc761007204f45a04039807222145fa8039027a240a01cc11d00420ed409e836b297e00e406c821100f613f4605411d81b204f448640d98256047494a87cf01b104ae09e812b05c62b2c39b82f282570c1409e8a0b05c604741dc83df027a085c0df8a6518aa196c158926102c652fc37b9353059a3994095863305e7071c48441bf85c604f472881bf038e241a0dfc11d0772088414c81bf0c8e2e7428882f30e921bdc182825b018202cc10b862d061a4b8c248934a861b18b487742e3987e047609e82e3179a008456582e3060a008409e9345153a0a2c5328a0b027a0472171cbf507be58a409e8acb027a0c14505813d05c629949a2811d15390b8e1ef82b110ba4984171411d823a2662182c13d05fb32dc04d42fbaaea2b7a17ac5530aaa251204ec5ff093a03f420c86f5089a016c04e90271c1e533a179d09123fe06e209ec753027a2a8a178c54b2aa904f62b595ff027a2a820dfcde101660f4c3e640db81b634fc0df42dd8cba53345e9871e8593015c0af4207832a081a112c499092a28d209ecb4b268a2a7416e82c9169604f411242ed892a2d9a171c3831bc90b26164865716950b265a5821707be0b8c32d82b10592441a171cb4b268a2a7417182ed02c2275c5a58bcd018229940598db10262383408e88ca85db2d2c1b889d716960ddc9a28a9d05c60bb455e8b11131a14d45cd92e685db4d140bb93ab0f420f4c0ca837714b20474a8e82c113410b8e5a58c3f268a45c216ec50111ad01de0e388d680d701ac03b42db8a02247a16ccc5524c21b9448f8b5f0eee289216bc2af1f590b462c2849d0801087684891ff036503ee07a80fa82c7498410e8162859f140445542cd8d321c5c3a442cb920a2d0c07a80f913510b261c1935280c30184648421d843a3792161c049121103ee07d8934857f0e8436142b3a8222462155cbad29ea2d4a14bc35114f90a4e502853d13f50a463948b8a850f2814b1889fa850b03cc36484d485073f84a82841f0e1e1c6426a427b906209b43cb83c50a762c4a13bc8390ff2164c4fc83c704db0eac4189301107109a63948b1a84bb1adc5bd41e38a6a0f242ab8195074255b4b12857104ba20c441c87bf11061fe49fa82d925c1074e1d385350aae1b040e98673265103c6418883911061fe40f180f084cf0d8413d42418a720902131c49705e909863aa943283c70e840f1423d8772215a11bc0150479050e1e481428073136c01c422d87720e3a10dc7611959085e2c2886480ab088402a409f82d2027a06cc2d301b101ee169807a81df03bc16840998132085a0e3c16915dd06f61578778835f0a5c16d40978ec61dba026c763154d010e02a80970086013488281bd038e086c4f58557035e08a624a835b0ae1086e02a81bd15d5071e29b853312f5069e24881a70ae106f60de81af012e10642ab8537038e075e3dc8570838f15240d3c8310f2e220c0d341bd835e14dc04b8549009a0154506841905022a74248849d0aa615c44f981b7850e0b220d7c0550086025c882897c80ab010c02a88430436015404b8557016a4ae20d3c8fb19dd02d624882811be901560218371012e086c2ab9105034e57e464286c90db61b5c37280b510ca015429a8a75056502d62ab8535016a575c4408f671ec637847e08993136e0ac42fa41a78086025c88283210435004e6728f770025025e0d3809715e5069e04b81b7035e010c0d383b906e230fc9118ea914be294c0e3918e834f06f40d741998332025c0db81a7037b53d44be41a78aae01244ba8acf0a6212642b881a7106106de0eb8097812e))))) (q (q (q (ReplayFast.packedGroup 6 0x21c5328093078e026c01c8097102e010c5828e19201221fa04bcb590127021c04d82e2810f026404b8087198645aa043c097013205a43f080a1012e00e429a80870a020c0c8c183c5029d021e04b85030a0202640498a9d010e26e2050c0990072025c0b480d90142330c65b92610d2a2a72050c0990072025c0b480d90fc224f204cc097013214040ed40998132025c01c80a10a6e0c0c280934d160a0842050c097038e028404c816901260b4c2808a9d226a03442a484ab22c6533426940d18a06078c4ab40a1812e036401c8501160a168a04cc0d9012e02648ba80af0a6a02842808b051215026606c80970a022c1406840978132025c3f08097127203a404b8099209245d4057853501de21ec0b18553160a23aa074c09701d103be04b80d9123d025e04c83eb0ad2024c01c8043003a2c142a980971886504465b8061075a03bc29a810501e2520caa281150ae212449f44115900209b414e83c514c103c601c84fd0a6a154c078857105a20812082c03900862c1427e85350aa60b4c4dc9483069e04143f887f711061fb42b88491073229d2082c3ef130d03c601c883904f61fe42ce40ef988600e4021809301b22c142a98535134e13f41148b830db603bc418857109220a044ec40ef8f2e579407984d508462a1a04bc03900862c142a9809901de0e8404b8537023a4e3c0788229020a065c05a8571106209b43cb8883078a57945e0873516da03cc0418114823b025c29b803900860e845828553012603c408280b50ae220c4400879711060a74af28bc105361ccc39a80f301061b2408ac6152a2d04161698039055503c604b803900862c142a98162816b00e405a4097812626f404b938f0072010c58285350742154c04986b7055212640268571078a03c4082899e812f00e40218b050a6a0e842a98093012e26442c78274812f00e40218b050a6a0e842a980930932013404b83c5271e2622077c0d901de0282082c197020903be1d685351712038401c8043160a154c08a85490f724ca40778570822b00e40218b050aa60972070c0390086228458240a181b2024c4d3409981320284049811501c2330c9bf9261153a068c08e4115812600e4021801d160a4dfc0bb81150a6a13f44aa812b147250c413b81d68257024c01c804326fe04544aa8535003a05dc58281b9286209dcab58570822b024c01c804326fe03046ec801d02ee2c141d0815909fa3a1c059898f28622622074c09311550266050803901322c14021821703ca047204cc0a10126154c04c9049035a14d401c85530ae2370c44e40998aa614d41d08093007203a40d890090ae220c441c879711061fe439987350b261b2430a80990452058caf28bc1146a03cc041812a813300e402184fd0aa6024c4ab895b129e1adc4a98115013207d20d8c5530a6a0e8404981b081d3154c29a83a10072079c80485711c32200407441e78aa614d41d081b180720f24743804d137906b644d8163118d068e2a983a10072056474388a482c714d401c8499055220042b8414192b6253c1e2804c81d3256c0d8894a814303640508039127a4dfc021891e814303640508039160a010c47388bd0f32249a050c0d9144a036404980a105c62e241d685350aa6036401c81a30ed215c4994882f106218547b392e7123e0eb429a803911061ccc36487970a92024c06c8043022a02640fa80e91339026604c80792a2903be41886150f2e03a66778bc10a461f1a050c56b0a6a154c01c8e49094603a4050857105e61adc1b48831134a1fec75140a18aa603a435b80a1144503a629a8039135a08a45bf40a18a6a154c01c86b709321e1c5ae4093812630c454e85010126028446b40a79fce010a049c0ef01d2024c0b180a7013a00e402181c70281029e01c8163008614d407780e901260e842ab81ad0b42029c39986c90fba2a740ac88fd24c2244a0b1c53501de03a404983a100723d549bf8b05038e154c0b1956b0ae220e43fc85930b3a27e4a1888b882c72c142a9803901d23d540e380ef26fe024c1d08159014e23f49bf9431162103be0748093074200e407781630a6a079c08e835704220fec3f888830e66140436494811539084615182a913e5079e01c80430126155c0d6821703cb412406941ad87420d5c5c6886b0d0e2a720b1c039008601da0a0c211108222fa077c0e901260e841698039003a0efc7aa9037153a071c2a98df50a6a15c4418883911061fe439986c902c606b42ce82f1050e025484c814103ea03ba0b1c53507420f240268aa081d30b4c01c81630aca1bfc00e813d00861534952837f104e0ff483a812701d213da0f1c535074200e42ab83c90b4201348c78bac82c72a74049803902c6010c27e8a3900722e3449a41638126058c54e8f5503734dfc2a983a1007214d427e82050ae220e43fc81b90b3a27fa0dcc03903c62caa0b1ca9d012613f40b181b9023a079404589ec837300e40218b8d0792079a0d8c3c70099058e7aa856b02c5024e0cd8727012615a40d8813d0372401c8b1845d02ad06e604980d9014233a20d8c0d901262a7405082da8347036445040a187d615a416987270072010c5e181b08127066c39382b30126159437f813d0956401c0d1845d1fc6120c2398fde8127036404982c301420b8c16c8b8881430b0c06c8093153a0acc2a580390086) (ReplayFast.packedGroup 6 0xb5c062869303fe08040048cf5084e30b2043c3cb010e277204dc03900863d5404d4015821e0d847388015053d026e07480110072010c5e180970136214c03d8039144657347188272813700e40218011055e2f0c10a83bf012e0f8405580ef02220bc409f809b21d103a6008803900862f0c07480970aa608541df819b00f608940df85711456288c41788310d6e187c7b18883141240e4ae683610d920552074c53314ce441451140b180f6029c008803900862f0c51f40a7859a14d40a780e9014e025c0a7803928460bb2053c0390086004407882af029e025c10a83e11fe620bc05380b081e3025c0a78039284603c407d81d316e503ee0a780390086066c00880fb01d24f1c13840e9812e154c01c80e881f7053c078801107c200e41eb80970aa6010c10a8087014e03ec24a84fd174d03ee0088039190255b40fc8647015e32ba078c097029e00e4a11855301e22dcc24c80e981d215c2078c14f012e0f5c01c85530022010c0558e490ae2325441786e51ece529c0968cb31682004401c8043029e0f5c0558e49012e154c2b8882f192a3d9ca5386e5025a32cc05c8883014e17ec35b874e81cf2d6c19f8b4c818b0abc10a83e1101e0b5c10080c524ba0942055c2ad18b5029e01c8043077e0bc404a81110a9604fc084806f0291026ea208148812f00e458280428023004453240598aaa01561e580868023025c04d82d300aa05a40e3805907ba029c05585010a062c1454e801101ce12ac83e94c701f9039e4dc8af303260e5c1d5850d041e1e549058b6e8157025c02c814f007201540e3809b045a2a74a00926d14f9029e0a7803900aa155404b809b014e02ac2818501160a034429a80e70ae202d44de40d1807206ec10f40ab905e20c47b18797072e207a053c09700aa01643f181c680b3053c01c8055038e025c04d80ab01a2016428080a70742386c3f8888301e103460558055038e027406840f18a6a0512068c0ab029e00e402a81c707aa155404b809b0a02140c5828b830bfe0e841ab849d0a6a52342f486470c2a3ad2055c0970136053c2aa803900aa140c05581c70a022a7458288e10742386c3f89481110614d49ca40ab975a0afc5c140a7970a28344d340598072140c1ea80591706460c4dc40598a06016202ac14f0aaa025c04d8039014e015405588ab0a6e0b1449594f5126a03c406888ea81e300e407f92b902c64e7a068c0e712721cdc49540ab829e00e402a80a7012e026c03d8043160a02ac918866501e211842a4853501ce26f405a80d081e300e42b58df509463afc3258bfb058a26f2055c03900862c1402a814f246214d4073889080ab029c0a783d50aaa025c04d82d30072015448f88ab053a045429b82c51cd64c5c49588eb01e603ec31b820280ab053c01c8555012e026c02a8043160a05dc1d086c3053a02ac3f887f711061fb413984fd0a6a03c442489b9044626c20bbc03900862c144d382c509fa2dec5c185490f72034209ec03916fa0b144d440a7814e235c4348096814f053c01c80970136029c166891f07420a7405587f1110604f449a85350e661cd442481638d9218542488322827b00e48c740a791ae04f454e814f0072025c04d80a7016220e43fc80ab048502c601c827301610566857823c829f01ec551413b95ee013c5db412b80f633aa08ec07b1555035e08e803900f604f4459893305ea035a08ec07b0a6e14cc4db411592720afc484410580f62e2a078c039053a4c24b2481870fe21b9c37584dd04c24b2c32680e2812f025c4eb40ef89fa289a053c039014d038e441879718da3dfc07191f4817300e405c40e9839620ba071c0850b36215206cc2cb134d03461d9853507aa00e42aa85711cfe3254418864f0c9a1b9c3cb888319de06a47bf84a5010a1b4417c40ab8742167204cc07b00722eec5ca819909fa2c12049c07b137d021e1d0804c80f701ec04382fd0072024c02483bb00f6026442782af0c6e02ac2f040998126008403d8a6505c60f1c14e862f0d920dbca2b409780721cf2049c08701260bf403d40938126025c03d813b010e1404484409780f600e4021937f0127021c04b407b8072024c04c8049004201ec06887270126026401c804907d24e9c01080a101b22c142a98b7301c6034c7aa8b89147a00e474381390b1e14d45e540e3905e3d9c97389dc81a3024c04c80390092008403d803901320124582855301a2126438540d3807237d438540d181d2024c04c802101a21c9c01c804907d24e9c0508b051062038c24c82a91876220c3cb803900420dbc393804907d24e9c05083bb0e72034c4a7821b18723efc7a486150c3a185c1c980f325e21dcc62692e5000216ec359823081c737d407140e98126026401080d10e4e00e402483e9274e028458285531eaa37d438580e39062220c1548c3b01a614f450b40d18126026401c80490042034403dc36f03a201ea068c7270126026401c804907d24e9c01080a101b22c142a9853501c6034451240e380722efa068c487160902861dd83610342099c1638e71287e078204cc08716a6021c04c803901422c142808087121202640438b0512e60344154887f078a4e3c59d40d181a2021c50540d1960a154c29a809907920e9c02640a18086038c0458aca8133021c06c8b408127021c04d8093013e025e04b8a0a8127)) (q (ReplayFast.packedGroup 6 0x840088859008608645af404f802a008404b85530072012400e807b0a6a013c1d38055078a01343ad809880ab01ec01c80150092008402182191509013e00a80390092008400888590209010e00a8021012e00e402480110776010c02782af00aa0164037888f11263ed44e8406f813e016601c8015009200840088009009e0abc02a8043012e0eeca1180b9111e2592027c043007200540248021003a0eec03d805900de013c32180c90835013e02c8039002a0124010801110b2013c29a8043012e28540558a2a80df016401c80150092008400888590012013c29a80970aa625441d3814080b301ec01c8015009200840088859009e010c04b801d0776508c5b981d30c86096202ac039002a01241c68010809f004401c801527a20122021c0150072004402483bb00f6021c02182af111e1e841c689df002a008404b80390092004442c807b25ce3a1c5b24043810e00e400a80490042004442c80970aa601ec6338c691f1a010c5268a2d160e07c2021c039002a01240088c6718d23e3404385351d0e0054010809700720124008885900f62e7c3318b64802b29cc01c8015008601540278059153a01bc506803929ea004449a839719ee1e7466f888d056247d430a902080df00540218055009e016454e8b050a6e155401c806f0a92280441880b50ae101be01c94f50aaa002447c83970f2e20c40684059807253d42aa8501126a152429b8058809f01540218555002a0eb40378b05153a013c008849d013a140c03b841929024adc36d86d701da52da03bc0091371013e027850300ee14d4004803929021b242c78fdb0e6501de00481f2809f002444f804f116101be00482ce80ab005403b4043802a00e4058808729ea010c54e8a0d0239010e29b807b0072154c280877105021524248849d083215c40db8946802b00e4021801506e2024a00ac01500aa01bc29b80970aa6004401c8043018a0abc31b808b07960984136864717c615c2062c0390a6e025c27e855301160f2c064826d0ae202d45d6408b818a0382037c055002a14dc04b85530072010c008806f055a0edca6a888f10ba48fc41882250ae101be01c801500aa0b1429b80970aa60044021821501960abc03783cb02a63a1c13094f104da1cfc32385710dca55ac1f382d7051e2d9c0ff808a80df00e40218011002a015406582af075614dc04b84fd0aa6002409e89d90ae220c43cb8883275a57940378732819700e404b855301960f2c13680d2819700e41628537012e154c03d856b1c9215c441788311ec61fec08583691e5501be8c0828480ab015400a806f018b152429b80970aa6016601c805880df025c27e811c80b310640d3828080ab005429b80970aa600e4114807b1531005601c80430022015404380c510a600e4021801d002201bc29a8009002a01644b740c58072010c00e80090d1d01be20c82af01fa17fc24e806f1dce13bc2264055812e154c01c80430012004429a808700aa0ab41db885d247e30842b8882f0396254c35b895a80ab021c02a80090bfe29d44fb89a680ab025c04383ad001214d42a98039184215c441788311ec6220c39986c900aa0da438f86e524b2269a02ac0391f6a154c03d81d500aa2dca058c009038e035a055c3d10dde126464a409f8012255204ec0091155026e004896a812713c4008408b816e06f2043c009012500564d38009802200240e38087013600542808a9d0ace524c37a815702360c1a043c0150116027200ac009002a027c043409d802a002404f809d0a022c145a9879915950276004809f002a02742aa81c71422013c7aa89e2813b01ec0e38a1316b61e647aa8ad0810f140c5a74015802a021c045c009013a071a00ac0110012021c335801507420d5c12d8039011615541e58e1b291a1fbc3f88f63110649642e2853524421be49fa408b80f6032a043c087002a00240458e1b0fee1fb43f88883007215541ab83cb038e14d491093f502c615c204dc0b72931022e04d807b001200545db812b003a0d5c03d803905520fec3fb87ed0a6a022c1d78570814f0a8c5804087802a002404385030136007414586c11759026e8b58008810f00540048087003a05a403d8b95011632e2043c00902d201ec152405185522ad200ac0090a0600540e3809d1535005654480150aaa00240e38169007214d428183ad0a022a74582815900a2021c80485711062220c39986c92901021e17b804f13d901460048501160a071c54e83ad002a1554028809b014e2dcc1a982c1010d029e29a80390932013c64b8ad6813700540048501160a026a028ca890012140458281c7153a0eb429a83b9002a15540088039013601444178881044615c204dc503175a15541034087a4ce52f404340519ec63d9c2a6930d294e49fc7e080af025a191c3729499181a3f8c0288484810f524c1749480802b004400a87cf0209005608283ad00720024281853500f6005454e8b0502b2021c09595d10ae220c444187330d9252040e3408780f62eec57e822b009d0056004807b038e154c7aa813a8013235c05380b1059a026c008803900862f0c04b8535001255ac1e58039192a1bbc4e840098012004401c8043178608541df89cf03360052004c09b012e004401c8043178614d42a9815313a20f2c0088215077e066c01c83e1010e0abcab58e7f0c8e) (q (ReplayFast.packedGroup 6 0x17f402a85ff00de324438b9605151101be03785fd00aa2992037c5ff1542275c676805f0af22a249a28a9d0ab62a4c131896a80bf017c3af806e80ef01dc4af809112d101de046808f14ad01be2ff8aa080bf17fc2bc805f00de0aa42f38ced2aa625a2037cced12dd017e2fe80550bfe0c9c2bc805f00de2a5c19d8a6a80df0aa4a6283a50c4a4e24636405f8af2023c549405580aa01661f491e880ab2ff494e404d8a8e4922025c011153a010e679801c8027482400e40118012004494c8a9e80230044945801d0086127c009801d00863d54008804b19da2d045058acb16aa1d5470194230fde123c59d4043803a422c0098043009a00742a38ced00aa41845054055879201543aa80e680ab0f2407381cb0fde22040fb82a90a9d013600e908b003a0044215801314163d4c04a88db19b233b41e480e70eaa508c02683e103fe01fc7b286e5052a5922026cb3d067e2ce2021cb4100270044945801d2116004a00cc7551545004e00e8ced0a8e004c8308bd50af6146c00c8f5500b2010c026875500a901662a38111041a4a8a021cb8b16be01ec03b4019803a151c8308013002200646ef8087003a004c00c80430a8e4184676804d0eaa0162026c20b00dd0066021801d0a8e41840098ced077e3f9c1fe80f300321d5400c805f06a2013200cc20b160e2dd40288018808700742a39061002600440408ddf0086021e0da92a306fe52a415e952e808700740098ced0085020600e801319da3f9c021cb8b008601ee3a88b8880ab01545b983cb16de2b5c29c8d6e80ef3ed4443889280df2e2c5838b7500320aa4053401986a2072400c405f808601346e680a304820aa4521405980aa01365b982a9009901566e682110145013e2b1877a80871f447d28042809b2c1c1d08325067e1fc45f88b6880871d3c8c794f71721004e00e854706d22f542bd851b0026044426884470321004e00e914b003a2f5428e857b06d200441f0922519da151c0218ddf057a01647c091f7021a04041c08013010202bc026820b057a08743208e9f05520152026c20b171601343728347025a013a026c04d171501661b483e12952415c34982891f563ea42e986e308961c7c1a0818e809b28947e0804d112501561178a5c809f289498287a1009b220c3a7918f203e2b8a021ccd91ea6236c04a800f002500e61ce91ed18c23eac11940118022007494c8b09003a4a640088ced00863e242bd922b2026030401c908b141602cc0268b52808700742a390610072007494c801100862ab45054043a5322d0201cc01d19da4a640088b548043156c7cd4015ac0e188430f8aec802300445eb801c8023004484580150041004600a801107da0b4c01c8111009e33b47c08fe70092020cab482b900aa281c50289e1014618844fc836900860644149864100560b841fa405582223e040418ced1fce01249848c411c021fbc3f88f63035e27cca0689f4809f002408883ed075a4df45018a4b053a1d7c7f392a313e20ae4041820f0c42522c58f82e5183a089a01cc015002200846768049007227f2024c75f0eaa293201cc011053a00540108ced0b920fb41d6803907de012415c80c10ca6199464d8de90632089c4f540499eaa277c4ea8de713b900e63f787f11ec6220c8c78a45281a290a010c00913b5005600a908b0091005600a802100220fb41d6804919da3f9c153803907920fe43f78f67039600d497b404980122cbc00ac011002a0072021c1111f020da40214021803a422c008801d002a33b401080398ebe1d5459b4021875a004400e8015079200841fc87f11106463c5954021855229aa00ac3c90ab60fb4059829d002a020c7a993b480331e14522401581660a741948c528023004484580188023002400883b9245630fc9118295002a276c0108009016600e45b84043827e0c7c0c5403987a606541d6813905821bbcaaf87430f421e943d187bf0f961f6c132832a8033299400e803900324414021804913e6290c14c820f0da6451c8a58a348093010c67683b917aa0dc491d855119ce0f0c3298a3f239a1d444498f2f19e24d844f5404393ba3d5467683ad17aa154451f8b0f13a9006601c801d075a28ac6768a2d0ab200645878a22807300740ca80b307a600e41dc91051f8633b4041922b17aa0dc414a8ce720520304024804316e60b04aaf87a12a3a2bd2021c04d175e1b4c29c804315ed013632587511be101261dc9029241e04040798fc319da44141e980b30ab606541108f55012a33940c7812d038a1e843d38883112e01245b98bad0582220c40e87d5075a129c36985391f6e100c26282eb08ca1142024d1cd175e0eb4369945f1531010e1079462807300746768b8928262e2a010c00914d100760048a9e80333d5415382b90e72030433282690dc237a200ac009156500465c3800980720044004801500920eec10a8043033a0f9c9a3801d246e0abc2de86551f5a0a3c02f9399016e185404d8963042a0eec62b8019049d007600a80390092008400880430432025c2a9822107760b4c0278055079614d41d3804d030e0a5400e888f1126044a00ec53500aa0e9c02783cb002a008404b8553009a01ec01c8049003a0eec004864309fa270a02ac04f007200540248021003a025c008885900f614d402a83d10dde325424c875b11fd015601c80150092) (ReplayFast.packedGroup 6 0x12c0ea8a9d03b6158419881ad03c30aa455041ad874a0f241f987ef0fe23d9c3cb92e727ca06b45d141db8ac20cc44d383c903af26c419f89bc83ab00740c181d38abe15ec2bb844127c507466b384e31b3507362af84f50a2615da0e5c4e51ac9072638a8ca700b239d20e2cd6109c636320dfca8f0542298a04ac0951c7906861af81a082771a6c09d41af842a377a0cbc54119dd0576b399342827b0d5c1aa8a6e82532d14469401f9c5a007c6ad40ef8a8e3e04016887c81cf15742a08871032e304a068cb8f2119009e00e92a719f2009c37f926b0af6041421f871b211639d2013c0270039032e0d7813c804f1bfc013805f1bad009eb0586ff268a4a9c27d92a505760e2c67c802700be1c6c39186dd019644fc7ae82a6804f03bc952838b06fe0e2427d92a719f20c9c2b286ff01a20c4418486dd0e320dbc89f802711ae3d7407386b101d2389c7658eed1e363c142e6913081cf03a471381791a8d034637f80cb00be1c8a065c2ff00be1c6a045c4e309c2396a017ce5709ca3c42011c215076e0f6c1ce400980124fbc011802f007f114c22a849b081d00be07280c300ca1c8c1b8836706da02ac0ae92d10249008e392837106ce0db405580e6801317fc02f93ef229600240df857b088a10fc06b87132bf648ac38b93ef038a008c60096051db642bc12684f1019603a403b8da31a0a36746c1803f1b2d008e389871702d24fbc09483b5250657f439883db048e4d54060866501a200bc0e48cff1a7234c401184bd08da022a0e4c1c91baa35546e48003221d072618c80c71af504a638b871327de039412681290066550c0e484f10166371c6ea8dcb1b8200fc68541c581ca40a464183b721b207220dfc5fd0bfe1c5c389805f01560714383833d24a6072c0df8b8e83970f640728121076a3d7c185936d048e13c411b86650a56184a0e2c0ab01ce30040b0853f0a86427c2228c5c8157026c679926d02c10026004837106ce0db438c80e7013633cc05540e7824a20642a18e4c8013452c9f785ff038a0f6c27892690152039c60092d10af6190421f812502d203a476580771a0a00246ce40e7a29607142ff81cb229607141ed926901560744816914b038a13c42ff83db24d202ac0e881250c822ac438f855f202e001caa190a5039a4f540738f4d0a4e1464295883e83a3427c21f8cd0839b17dc2fe967329fa402c1a28d3b024a13241c982330c1e45f2055cb8f015502ce4eb80b314c907162fb937727de017c2ff80e50af6102c21f829520260adc1db9223080e0f740608105153a059c0e68033038a004400641cd8af612448fb802f039a00d454c827d12e10736000873b1cd23adc4128e8883970f6c27892890152072632081c781d201dc6bc41c58156026c0dfcc0125a20552055c0e502c249b43c08120814f02ac05340b9967e02e20dec57d213906ee064818d11ad06e62f180670abe10da05cc0b915e103ae54880ea82db36ac0b78db482d7015ca0d8f9102bd03260b5816d019101d60c48074835f05f40d741b5836a05bc0bc8d28836f052c0988b2c836b37ec0b98d1a827304e455041b188d63c920d7c1751a5106b611c800481ef05ec0be8e1122aa34f207ac0f501ee2b320d4c06509dd069e0888d9308ce3652050d3a701410656a7c9502826f19040748d788197032c5de871081e33da4a5340ed86aa1d541e583a701da03c209ac55f250903ae59f8996811b2cfc4d9808d15d901d608588d6803f11b42358e2a800b15042ad83c9032a1d7c1d380eb082e0fe49dc8e9b28a61fbc3f886171ece1e5c0e08c6d026e04d403a801f000a1db43b38021042611643df87e70d720b7c3de406380c651cc7f695e724e1068e039805b0899068616383d9068503c64e69255291a03c419b86b30c061bb4408419989fe2a720cbc16f10d5061e866805d22e905de77d84e31ca505560aa88d682c704c40998a18821f043c65e8b6a82b3150c717920682af481c0924155824a0592074c1550c4203a20aad213174502e611080b8829f358c0b98d02829307f46fb81751c41051659f82fb011a269207ccb5301ea03e207fc0ff0cda19c433b8f3c8283050472e81731a9505060ba817d1a4d025e25f8096827f2df404789a8827b397c0b98d4c827304e4532413b80be199209cc64b154504ae0808ba2823b34dc0b98e40823739040ba8ea4822b144c8c94113841601fa088cf271e5211a46cb410f997a04bc519410d8a82304a085ce7d02f205bc68f41098b0a10da082c55f09e6144c9044101974a192c59140ff9e823cfc3408f3a81fb09a41488b2081f715040c987ef039a1fc207ccb5301f2270a078c3cb1b1503be36f8f6e81db15048c140eb87924e1c97b40e98c3e2baa073c3db076a0b1c075830a802f09bc00b40e1892e54c206bc01119e62a72069cd5d02f6365a068cd351af2031c6e840cb8b0a4c52064c0c902fa05ec68a40c99a4a05e46fc40c597d629c205cd093011a26da05ac4890c4218a45d540b18c4225ea055c61f0c4227a2053c5a51469028e4c186291369027e0988133143d027635a88ce81373e2400e409982f6024204bcfbd228102562718eb2801300242e5409380124cda048c0090be1022e0048412810f002428440818012142a03fc23b1a7901e603c94ec80f70854a878f9c80df1d44515405f80be)))) (q (q (ReplayFast.packedGroup 6 0x2a62139cbb11f4602a212cc2591745072e13984e1039509ce6b684e31b3d09c615a8a4f038909be1e58ba116de1d54409426d892202da0f5c1eb00a1058e0b18a9c81b303e43af80d8825f027c5bc812f148d099e133880c84d3061caa442679a6604c402440f581f2188407a42658072347a131d0fd030a162205ec0bd147100e60988038846b0af411a82ba84c302b434e93ce84bb2e2c3af8bb683a706bc0cf800c837b110c2e8416b8956569a0a6c6751e0d025e04b814d1e6a19e4789414d8d1219d478740979e623c2c33d8f32806300c44df401f82f6007a018c64b131900a605b84410896074c75980291d5605a426d817f029a165c04b8087104621348f08e1f282e16ec08d40298052111c0b54029806200a42db821b037900a621e8e6d005210f40708ea08053112421e8eb30892080421e80e109b605a42cc82612646062c2238087022a208c014884d23ca0972130c43d02fe0934223811484bb3bd470f8ed720624004043411b8236021a12cc75f0ea22e0212ac0e900ee36420fac1f528b509461d2958c823f12ac125403b807611f200ec11f003907de0fb801c83a7074c00e415982b200720e6c1cd0039093eb01801c849b2f7c00e424ba2fe00720dfc1bf00390926216801c80bb017400e41b983720072004c009003900fe01f801c848f582c00e40ef81de00720e4c1c900390416082801c83d707ac00e415782ae007209ac1350039090e90b801c837b06f400e4115822a007202fc05f00390136026801c80ab015400e405980b2007211fcbd5003908f6294801c8477329c00e423988ea007211bc331003908ce94e801c84633f6400e422fa0c20072116c327003908ae709801c8453339c00e4227a2960072112cf990039088e90d801c843f483c00e421dac3a007210dd63f00390866895801c842f4b4400e42159f860072109cf8300390846935801c841f481c00e420da44a0072103d159003908162be801c8407417c00e42018abe00720ffc543003907f62b0801c83f3158c00e41f3893600720f8c577003906de2b9801c835f151c00e419f8a8a00720cdc18b01c206220bec55d176505ae84f801c82972f9400e4127a496007208ec01d0a3e145c2bb411b9fea17b2072cd0702fa05d469540db81b650bc69540db82f205cc6fe40d79c6a138c75040ab99da0072037c9d5092e2772024c04900de28b204dc13b01ad020e2df81da807304cc0f8809e806700742a39209010600747e18039047e0ab402588d7241e00cc67681ad019a0ee404d819b01ca0ffc5ea851f05de09240cf812701560cbc0b040ab8af633b404d814b0cca483c08e84472bf649b460f4083803a3f0c01c824b055a012c46b808319da06b414a809b19e602ac2bd8bd50cca2a7424885510262036c71f8e451c8219bc18c4039a4da00e2072c6650182052c08d80e502d634da01cc1ad056e0f6c00e920f1f8600cc2a38ced0772066c934914b17aa41bcad494a9035e147c177803881af347c0ba81e4819b007406680d711ad0336679857b24da05a404d816119da01a41dc81c703e610245ea83db19ce030408e81b71b62033471941f38936071c93681690136058403481f3242203a432081731c7d07ce0b48295038e124404d81611f86020c676901317aa04742a8814b036e036c722815d86321d4401a413b80d205f40f2411f8d1a0d9c1ec92d1076a1b7c1638f5f0c1607cc08f87810e4a0c2c38294832032466c0ae925309e214ac09d861283ef0db436f805f0e4907662cc81d883df15641e58f5924b105769e0815c81171ec40f7402f811600ba0afc00d29f2057a0d8cd6902ea365a0d3ca29025e2d8a088c06520f60592058c1110362069a051c0a312fa188c05841f5874a149207ac0f512f9039e1e583a501cd07ce1b186df2a3107867898f0b0cfe3c320efceb308ee3aea0e3c4a1003906fe2af95da82a71c5c2e84093816e024c00e4129825213942708db6827b53e40b341299bda138c6df410382ea354a062c129027a04a453c835314e102fe05482152079024e2508092816f15ec00e409383c22a22028c011153900de01b847920b9013e028908b009e4a1c59881be80a30a549158093009f00747cc80b707ce158c95d804f1c0a489402581ad052a2a7419880bf00a210dc0ef85b1042a02a40e340518016339414a922b0506114c01d8421032201541b78050817f002c672829524562a7485e805f050602fc06281910e3215ec2228574818b040c028c20b018a0aa40288b5302a62a0a05fca8b05522aa2040c4bd21ae3eec040405d818202fc02e961c83e31d4451041e78f423d9c5f387ef1a39079669781731c69068e0d18456835b422c00e41859f720072050c3e10141060e9f28ba282b315ec90384470a3645fa070c371003a422c038c1ad009600740c1818500d201c40e98a9d03ca079c8a5857b088e11040ac85d10e2a07c42ba8957148628c41d282a901c107c6866820a83cf00740f1818502d215ec7648e11088e024475841e593a6158c866804f20560aec0df80fd1d31078e00e844b0af507562718db0835b0074845804b03c6269c02581d5153a06b40f189bd137e1d64a1183691341078e034801d03aa06b454e8183069e2a248a5857b088217443728aa1074a0aa40708ba50eb22aba0edc4e51c7906b6544834f003a) (ReplayFast.packedGroup 6 0x30c0d484370bee02dc11387230882057c19982351b89002e46b8511022e1c240d9800b01de042a005c0d500b6002c0394117822e03541008c49086e163465f411781aa080408b811b1892042621b8fdd0211046e06a88d70402144438481b301de042c221843d08821f62077c22701dd045e06a88d7040204940808065018610dc084c5f70e350406033810a81ab02dc1008a9d01aa01c40e381fd041503de28d824b088e0592077c20103f22d2206ac20103f2058446b80d5035a07f410580e1840207e407b8ea881ab06b419c800104022a740fe820b2341033e10880b980ce01c454e409fa9720b22020ca9d0082043c04f8b07067d025e72b91551c45021e0b5824c80a7173c029905280df06b45c4406d9c8a05d40b78e2880cf110405b402b8086235a005c00b005603ba023c16d02f605d46d3404198f2069a01ec0b7002b00540e38ba30ebe2dea00ac015038e2e8c3a88ba4802b00544ea8027153a156c116804311ae13fc01e81f7152900f653d822b0dca010c46b8777168d0056021821d0432061c00a921111ed005600a81af0096235c02081f0802b02a401e81c717461d7c3a8814501720054093404182d2071c5d181fd03f2080412c80410066087c10a83b92952102483d83d907b6043c11481011c8101060fe81c7174602a4020803d838e04da00ac1c71746010c46b81af03fe02a401e8641011a00546bc403d835e02a40e3864109fe2a7401e802700831d4405c403d9af219fc6bb843f088a04146b98713097a35f2014c34f00860dbc1b4804b151e2d4c541896f0742183200dc5e702d202440128227008e00a40f5845700ce00f4733859900360104036403da30200f487885b71d060dbc6ff83bb040a045c1188c7f095e4944084818c80cf01dc04885e70052115c0238227004a010c0d681691f9e019c2f181e9263a0c54106822d1cce006c10580870cee033c24b806f243e2a62043cefd06360d6478b840f1c4901de0d68aa080db3bac06780d51bba21b46c34029835a2a840488025087201b402381ad02d200a403b808719c63bcc040867f1de23bb42d68bf900aa4382043c02508723a3a03bc07719c6053478440298122009421c806d008e05a42ef85db047601dc67180291e1101de77986751ddd01b67e780670bc6132c98e90f2808f02446964045818639e47ee40418b86011485585ec804b0094100952309b602442f3845302d201041b791811cce16640438823109a179c2f685ef0b82170c0f080971dd216bc97940418122179c22a81f30235009604885e708aa114c012918104f6086a012ce6700a202442f3845308aa05a403b8221004a350c00d8c330f5e0d2c03680030082363401b8de2804b166454e80910bce05a427180471a46465c0ec8c33004a34640c0803f1a923502023c01b008e1d34619407780a2399c04885e708aa07cc0b480a900ee34046148d8c812309b40b3815302fe0a04070816702a605fc0b4809082ff111c749416784da112c74941599e02138c72a415382fe004a048cef91dfe0244710410980ca059c1018109040900ee21f81528023004401d81398026090c01380ab031e06247228a9d06de139403895611fba000201dc011002606b40b4804b016e049c1218027031e062454e836f2ac2072402f871b1fba114c04a821b007619fc8ab81df185234d2008c0110053010cb0940118026010c0088a9d031e091c1b48a89160e00a2008c013031e0044021834f06d257644b589d70bd629f206bc3a504a2516c5264029867e2a4a009c013005202dc220844b01c22a7406b80710e4a010c0d6820b00aa08b436e8a73052e2a22038c0711d7501e60d6825c80e3138c7224049808606b40248751137a22645c4402980f207fc28c8517008606b40388013153a02dc0c580290882174422581ad0cca43f498c87450c221c940f685d28053004c01480b7008606b415d8a9d088203042e894191932299203cc127035a07c411480130052030402181ad00e202dc15d8a9d02b2506464c8079089635fc5354079835a04e47674029845e081c0fc81cf06fe08348668043035a0aec0388013153a012c0cf8079016e062c220844b0ba21624392901704a601dc13840138052004c214843282b306f43914043816e48ac021819100a206b454e81f3088e11042258159076e0adc12d80e900ee02a43208d9d09c60a0c2708d691fda3b2a0acc191089611042238043153a0a1491580e1035a1cc4a1e82ad018205640bf80b303aa372a0acc19101c250f491581ad0e620ab40608159050e05745fb80bc850f05a46e78da901223722142d22b0086064402880e1030a049c93e88610882112c0cf83b7015206b43208447056e096c074828380ee36846ce8d991b1259ec8d6411b919a1c9200bc0172021010e02183710505010e0d68191048e00a421480e10422010c39280130d62144c126817f02360266054864101d201dc6cc8da11b2e02646ae411b8322038401490af0422091c39286b109b605a427880c1016637246e785970b82046a0c8c3710321052e21c814a806300c44de4283816e112c0c8c1910012063a140ce011d2a0264747427b83fe0dbc6468c271efa111c0db41bb83e6111c20781ba824352e409041e583ca09ec22080d7049e2a7213dc26d1d4509de32080d301ea356213ac971011e)) (q (ReplayFast.packedGroup 6 0x136422b845301ca12442ef8437007a009c01084f104a602cc0608665052a002c13e8030802f00ac0b2801f002e010c01d918d225a086201dc01d0e4a00ec36e8043003e06b4015821d00da02ec0238e75030a057201dc0010076010c11b823f282a007c00e86bb035a00ac00b85d3076a30046178877231a02ec15b825700da431c0ae80468077010ca9f8057211e00aa00fc02b02ca0004278801d0e4a08dc0d6823f0d62026200ec02b003a078c0b2401d800200ac11f8043001252bc26c826d003a10fc065401d8002002410e801d09b608dc0158043047e52bc26c80e5007a06b402f85f7002e082413c81411a42021caa1801f004213c4024815d0206053a010c641006603a40d8401f800200ac072821d046e06b411f801f02ba13c4019814f02ea33f200fcd0d1a2211fc684401d800200240158043047e52bc26c80e5035a017c10e8017153a00e468f8009027600aa00bc04311ae000400e87070e4600840ad81ad0bfa1c7c96283d9045a08fc11b80090bee59cc01d823d036e045428c81bf04da005c221843b0dc64aac34584b11f5600f40458273003e02c201dc01d0e0e1c8c21f8104802f0ed47af80171945008627c843f026900760008237003a06b401d401d8002008400e802b047e010c054800d09e2068441a8195019100eea83803a8093023c063896104ea0dd44b7403b8002008400e802b045a08fc01d80f3153a190402081b1016a028c0538c8702621e847228797034a00f2020c2d5153a00cc625403b8002008400e802b047e01b454e86410066034c05381311aae05ec6b14033967e00f2010c00100560f6411f80430432092410b8c01080e06b454e815502ae0edc1f2827709fe023200ec02b003a0594021809e803b00040218b8f047e034400e902c800b001409884ff14710056000820e800b39140ae8dba8003080454e81ad016e000401580430a22146c002840b00660054010908f0276079474b8447048a392c0904021800200ac00480f6802b000405b8005081600cc0f982010056010c0fc802102c20024070815f2446320c00a83b7167e09da010c001016e102c0198295092200ac02181f90aa2423c09d8125076a49cc27f83c307b628e40598ca8800b02dc10080010056010c0fc81fd06ce0db40b0803b000a008461b8441043e174404a80711c2a00e46f98e41006b19d407c402183f20004021820102c200ac0fe810b00fe04940668264800b07e4000804304020d9c0b0836d016e07cc01580051c8a00540108d1f021603340ca8d5f011e25aa010c1f90002010c100836702c2144428d84470882133c38a85d0800b07e400080430402058401581fd02e600e40678d3c80030014100800100a207e44aa800503f2289403b802104022a742a882a9074a00d41e5945b03de10543f787f10fee1bac3738f630e8219240c9800504022a740fc85510a22146c2a080e3032e1fa42538a38806b07f40fc8005147d008600281ad03f228f40fc800503fa00843ac8a3e804300140fc8a24800b00840fe8005028608040008051035a2a740fc803506324bdc7b387ef008226f490f80fd01ae0a5403282a6808307f400281ad03f200d418c86650182374c000820103fa07e402880210e76012201ac021035a07f4002866503f2030401a87590dc2010201ac021000a0804000805103f21544a108b1b131a0e940598f6a804307f40fc8005006a08040008051035a199406080210062374a010c00500e607e410081fd0286154401a81c31ece1fbc0d68a9d074a019c0108c51166d01ce0fe81f9006a06b433280c10081019e0fe875f009b06b455a4005800a07f40268078800b07f402681ad000a2eda032cf670fde1e845e781e716a500160fe804d000a0f245c5400583fa01345c58067074a08040fe804d153a314420a82a90fde1fc45d28f670f2e4b9c0028af71cde01945d7400584420012033c201000201440fe89bf009b0f5c00081f90aa2013403b8a8900ce01cc628406780ee2a24154804d04022a74a1183d7000201440fc85511342019c039c7ef1ece0704096801080cf0804028851f2b1a07d41d080a1133101960f993f0809b06b43a887551711004e009818e808303f46e9402d91ae09b40da400b9a2605cc6dd4001840207e40fe85110a3603540dc800b005a01040d6800102c205c40328e77035241ec1998437266241f411a85850b1610e4136828d04be18ec10580ff14d5000606a800b00ce235c288851b016e10e4267807f01aa0104005802d00ce02dc21c81ad096e080454e81f903fa1c54000808304ce076c68f8e3722de4392020c02d00160354288851b008210f422082450345010606a88d7040207e4088809a805b002c06a88d70402144428d85d5088610ec21b84cf00ca1c6404d400b81aa235c10081f9001636145c7802d0201002e0058041009a035446b820100e60594a5784371fba17dc390407383f2002c020804d01aa235c1009321020252bc084404d835a035446b820103f207f40268119020e39dc6c281128083002c0d680d50372235c10081f903fa01cc0268107060239dc04d8443087a110402d81dd26ba0d2413680411c7501ce00580d511ae08040fc8073171e4c84816809f02c901ce033810b0602026a005c0d511ae002c092810103f2002c0d680d5037208040b0817100ca) (q (ReplayFast.packedGroup 6 0x136c0159339289209a405293a7003d000e02f80050006024c005800980363a52001c033001a08b400280930016009446b8009187a008c0014009845a001402f800d0e4a002c0128373044e235c22f80930e4e030489680ad07d600240fd861105dd000e61e80031b650096002809300be02dc01381690122006c6a28f1d1cb202042718f0308723c2a006c05f044e001401384db0126002c012802f0096024400d8e5909c613947858f1f03563f74006846e805f0094002800b0126235c01a80c1016e00bc22080b31b6605cc687402f800a02dc46b822d0126017c01384db005e1c540a48177037603cc01f9017018a05d40ac80971cce0b4c8d38e58806b235c01280050016024c02f802709b601846488c3d0e2a44b401f8148804b0014005822d0126017c01384db001e009446b802b2a82324401f87150b69009600780050016024c02f8227004e02440128f0b09c23c7c38a88cc806744dc015400f804e136c0d480c30475001e01384db0b0a10dc02d8007001e0054055812300e9008e01384db000231e43af802280330064000400380021b843af800280630004b08806e804f00c454e8027006a00cc0004035800a01ba019c755009900c60028001153a009cb09402d811e037c9f2402b804e08b40b04029835a00a2011c1ad025d007e0d68032803b06b40184017835a01ea004c1ad265d000e0d683188003000411f8005002e000c0048b8b000a049c1218027219a061c011819f153a013c46b801d09fe04fa004c003002e002400f89bf0047001405b82611d3d007e0d6804f0552235c4e48243004e06644e140098006005c002809300110076aa494f91b010026000823704da001474f800b044a02bc13f826b04662a62001c0050126000400e8017000a000c03794c5046e2dea001c3a528b61fc43cb83cb03261fbc7b193e704da1504a1a80f30006008c0cd8147153a1564b248fb50dce1d042e2801f0c92038c00487e7094e2dba001c001074a516c3f8888323ea3dfc2cd879718da021404492d90a821fd43c183cb03261fbc7b193e7258a0f8c54e8f710ab2592437380af0e82171443780dd0c92038c2c180030fce12a43b640238f2e235c00083a5288608dc5b3803504dd007600081ad003a0f2c11b81d6803b00144d34017800a008c4d3802b0046255400b801d00220aa41d3812d01e2516a011c0010056005c0168023298a08dc517402d800a00b409680110336004c03780f3069e0432016c001294e08dc0d68f670fde1e843cb802d18a2060a016c00500de53145bd402b802e00140168011005608b402f8ec90126018c00d8e8d0016096c02c80c300a63aea015c96b025a00b451f8005171653141e48c51174a1fbc7b381c1048e00aa016c01d035a005c0268127004e08b409c819f1746023c6c081d30279005e0d68039127200b40268127033e005a016c1ad007226f4011800500de06b401689388073000411b81ad0072001446b803b12aa269c1eb81d680770014a628b7b005a28ba01cc8d7044e005c5d294c5137d005e0d68027045a2a740b08016806b0c4c07687f10ab208e454e401789b6005a019c64104a900c606c8d32805b1d54073402b8ab605f2011c1ad147900860d68bac803f06b45b9401d835a26f2005c1ad057500260ff80fa800b0004021823f00160d3c1b3836d046e0024002819d043208741ee8217285a04740ab9339289255043ff805d014a00740118d5901d62cfc046806b007a0902002c001041e001200bce45025e043c0998131298a253a002c001047e002c1b3836d0086235c0048125000a058405c80da800b0004021823f00160db4092800906ce058446b810b0012010c00588d706ce058c0008017000a1bdc0058367035a002400f8263218e1c5454e804328da058446b84ff017a36f43968db8800b000400f8017001608dc01e8009153a010ca36823f282a0d9c0b088d7035a385401c815d000a354c0478030803f0004005801722761c540048a9d016e1104223844b008651b411b823f282a0db4092836702c2235c0d68bd90c82456c2dc80551c2a00e40208d6b1aae00d40e840178002002454e80b700161104021946d046e08fca0a836702c2235c0d6822b0252072c0ae9211008100260008043047e002c1b68009024a08dc00b801f242202a46ac80331c21007e0008043047e002c1b6800901390076000804300160db411f823711ae04940d692110c8203d470440178002010c11f800b06da0024092823711ae06b41b38017033a086410e83dd023a4cfc896807d003a177407c861f1c12480432094c1076e0e7200ec0010086002c00b8219225a0f749c981ad004e08fc1b68009024a08dc68b86651c163564024812a802f02cc00080c1001606b40138665008608fc1b68009024a08dc46b8367002e46340a8801d006204ac0478cfb02f2354200ecd1302f236b200bc001001606b40138665008608fc1b68009024a08dc46b801f006204ac047801d282a00b400b81cc803f36ec0b78dac803b354c0b78d50802f00040058043047e0db4004812511ae110408540098002002c11e80092166093c38a84390445002600084ab047a07fc005836d047e010c00484d3023e1c540a5400b8002083c000801d0e461c9411b81ad005608fc021801700120494a578279081e405c10e83b50dba) (ReplayFast.packedGroup 3 0x2001400c8030800302ac0008227000600140038233001200f41f4827f04260a5402c86e500aa017c116826d001604b40078a89001a1c9436e88cd00d200b453987f312c9003611380051512000401e875f0051002e0098011005100260008005004e235c27f801517061d7c01040078002000c119805900aa017c11680050126001c39282dd0b661b740048125003a03147104009804e136c048804508a5001e002809300be00240018005045a024c000823307d2015402f8227004e0dcc01e800b016e001c0069415017e00dc229400d838a2cfc1dd8016801700141168093044e000c1f48727004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34006 : (runProg 6 (evenMask 217) (s34006,get4 s34006 0) p34006).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h62 h72 h80 h84 h100 h103 h108 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have u8 := (R (R (R (R (R Z4791 u20 20) u39 39) u72 72) u84 84) u103 103)
  have good : Claims4 f s34006 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z980,Z5229,Z980,Z980⟩,⟨Z1643,Z6118,Z1643,Z1643⟩,⟨Z2681,(R (R Z7190 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z244,Z3873,Z244,Z244⟩,⟨Z1186,(R (R Z5357 u20 20) u84 84),Z1186,Z1186⟩,⟨Z1969,Z6428,Z1969,Z1969⟩,⟨Z2852,(R (R Z7414 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z486,Z4975,Z486,Z486⟩,⟨Z1349,Z5505,Z1349,Z1349⟩,⟨(R u44 Z2249 44),Z6719,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 Z3032 124),Z7643,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z594,Z5096,Z594,Z594⟩,⟨(R u93 Z1485 93),Z5724,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2499 49),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z5257,Z1095,Z1095⟩,⟨(R u100 Z1754 100),Z6188,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u62 Z2749 62),Z7227,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z293,Z4907,Z293,Z293⟩,⟨(R u8 Z1211 8),(R (R (R (R Z5393 u20 20) u39 39) u84 84) u103 103),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u100 Z2073 100),Z6484,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2879,(R (R Z7435 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z506,Z5005,Z506,Z506⟩,⟨Z1370,Z5541,Z1370,Z1370⟩,⟨(R u109 Z2321 109),Z6766,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7679,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5130 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z5789 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2530 49),Z7022,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3771,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1125,Z5292,Z1125,Z1125⟩,⟨(R u100 Z1851 100),(R (R Z6301 u16 16) u80 80),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2784 u126 126),(R (R Z7303 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4929 u39 39) u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1255 29),Z5427,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2152 44),Z6556,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2933 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z542,Z5041,Z542,Z542⟩,⟨Z1406,(R (R Z5600 u39 39) u103 103),Z1406,Z1406⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6818,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R Z3235 u61 61),(R Z7845 u128 128),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R Z747 u16 16),Z5172,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1552 u126 126),Z5956,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2578 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1155,(R (R Z5328 u20 20) u84 84),Z1155,Z1155⟩,⟨Z1924,(R (R Z6341 u16 16) u80 80),Z1924,Z1924⟩,⟨(R Z2834 u103 103),(R Z7352 u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4952,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,(R (R Z5456 u39 39) u103 103),Z1321,Z1321⟩,⟨(R u44 Z2197 44),Z6660,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2992,Z7525,Z2992,Z2992⟩⟩,⟨⟨Z561,(R (R Z5074 u20 20) u84 84),Z561,Z561⟩,⟨Z1442,Z5656,Z1442,Z1442⟩,⟨(R u109 Z2411 109),Z6920,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u62 Z3280 62)⟩,⟨⟨Z926,Z5208,Z926,Z926⟩,⟨(R u93 Z1590 93),(R Z6028 u128 128),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2616 113),(R Z7106 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z5236,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6134,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2693 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3877,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1195,(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103),Z1195,Z1195⟩,⟨Z1973,Z6444,Z1973,Z1973⟩,⟨Z2858,(R (R Z7419 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z492,(R (R Z4983 u39 39) u103 103),Z492,Z492⟩,⟨Z1354,(R (R Z5513 u39 39) u103 103),Z1354,Z1354⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u60 60),Z6732,(R (R u44 (R Z2267 u36 36) 44) u60 60),(R (R u44 (R Z2267 u36 36) 44) u60 60)⟩,⟨Z3037,(R Z7651 u128 128),Z3037,Z3037⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5103,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),(R (R Z5728 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2508 113),Z6966,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1102,Z5262,Z1102,Z1102⟩,⟨Z1765,Z6202,Z1765,Z1765⟩,⟨(R u62 Z2754 62),(R Z7247 u128 128),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z297 u72 72),Z4912,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u8 Z1221 8),(R (R Z5399 u20 20) u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 Z2096 45),Z6502,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2888 u128 128),(R (R (R Z7443 u16 16) u80 80) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z510,Z5011,Z510,Z510⟩,⟨Z1383,Z5558,Z1383,Z1383⟩,⟨(R u109 Z2325 109),Z6771,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7707,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),Z5141,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1505 29),Z5801,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2550 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3795,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1135,Z5302,Z1135,Z1135⟩,⟨(R u100 Z1860 100),(R (R Z6310 u16 16) u80 80),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2789,Z7309,Z2789,Z2789⟩⟩,⟨⟨(R u8 Z356 8),Z4936,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1286 93),Z5434,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2172,Z6570,Z2172,Z2172⟩,⟨Z2946,(R (R (R Z7478 u16 16) u80 80) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z546,Z5058,Z546,Z546⟩,⟨Z1410,Z5618,Z1410,Z1410⟩,⟨(R u109 Z2360 109),Z6826,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3259 u128 128)⟩,⟨⟨Z768,Z5189,Z768,Z768⟩,⟨(R u29 Z1556 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2588 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3536⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨Z1167,(R (R Z5335 u20 20) u84 84),Z1167,Z1167⟩,⟨Z1937,(R (R (R Z6348 u16 16) u80 80) u128 128),Z1937,Z1937⟩,⟨(R Z2839 u103 103),(R (R Z7400 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4957,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,Z5463,Z1330,Z1330⟩,⟨Z2209,Z6680,Z2209,Z2209⟩,⟨Z3012,Z7569,Z3012,Z3012⟩⟩,⟨⟨Z565,(R (R Z5079 u20 20) u84 84),Z565,Z565⟩,⟨(R u124 Z1449 124),Z5673,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2424 109),Z6927,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3323⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5213,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u93 Z1594 93),Z6052,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2649 u36 36) u60 60),Z7114,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1057 29),Z5243,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1733 u33 33) u36 36),Z6156,(R (R Z1733 u33 33) u36 36),(R (R Z1733 u33 33) u36 36)⟩,⟨(R u113 Z2720 113),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3881,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1199,(R (R Z5372 u20 20) u84 84),Z1199,Z1199⟩,⟨Z2030,Z6458,Z2030,Z2030⟩,⟨Z2866,(R (R Z7425 u16 16) u80 80),Z2866,Z2866⟩⟩,⟨⟨Z498,Z4993,Z498,Z498⟩,⟨Z1358,(R (R Z5524 u39 39) u103 103),Z1358,Z1358⟩,⟨(R u109 Z2313 109),Z6737,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3051,Z7658,Z3051,Z3051⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5111,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),Z5734,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6977,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1111,Z5278,Z1111,Z1111⟩,⟨(R (R Z1789 u33 33) u36 36),Z6228,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2770,(R (R Z7294 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z302 8),Z4917,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1236,(R (R Z5407 u20 20) u84 84),Z1236,Z1236⟩,⟨(R u109 Z2121 109),Z6520,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2892 u128 128),(R (R (R Z7452 u16 16) u80 80) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z519,Z5025,Z519,Z519⟩,⟨Z1391,(R (R Z5562 u39 39) u103 103),Z1391,Z1391⟩,⟨(R u45 Z2330 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z7783,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5157 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5824 u39 39) u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2555 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1143,(R (R Z5314 u20 20) u84 84),Z1143,Z1143⟩,⟨(R u100 Z1867 100),(R (R Z6318 u16 16) u80 80),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2810 u39 39),Z7323,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4940 u20 20) u84 84),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1304 u81 81),Z5442,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2184 u108 108),Z6588,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u62 Z2964 62),(R (R Z7486 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z551,Z5062,Z551,Z551⟩,⟨Z1414,(R (R Z5626 u39 39) u103 103),Z1414,Z1414⟩,⟨Z2382,Z6884,Z2382,Z2382⟩,(R u62 Z3266 62)⟩,⟨⟨(R Z774 u80 80),(R (R Z5196 u20 20) u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1566 29),Z5988,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2602 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3847,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1177,(R (R Z5341 u20 20) u84 84),Z1177,Z1177⟩,⟨Z1948,Z6402,Z1948,Z1948⟩,⟨Z2843,(R (R Z7405 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z455,Z4962,Z455,Z455⟩,⟨Z1337,Z5480,Z1337,Z1337⟩,⟨Z2235,(R Z6697 u128 128),Z2235,Z2235⟩,⟨(R Z3020 u60 60),Z7575,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z573,(R (R Z5087 u20 20) u84 84),Z573,Z573⟩,⟨(R u124 Z1458 124),(R (R Z5682 u39 39) u103 103),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2459 u16 16),(R (R Z6934 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3335⟩,⟨⟨(R Z934 u81 81),Z5217,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1624,Z6080,Z1624,Z1624⟩,⟨(R (R (R Z2654 u20 20) u36 36) u60 60),(R Z7169 u128 128),(R (R (R Z2654 u20 20) u36 36) u60 60),(R (R (R Z2654 u20 20) u36 36) u60 60)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3668,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),(R (R Z5250 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1749 100),(R (R Z6176 u16 16) u80 80),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u62 Z2742 62),Z7210,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z283,Z3886,Z283,Z283⟩,⟨(R u8 Z1204 8),(R (R Z5389 u20 20) u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2050 8),Z6476,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2872,(R (R Z7430 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z502,Z4998,Z502,Z502⟩,⟨Z1363,Z5533,Z1363,Z1363⟩,⟨(R u109 Z2317 109),Z6752,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3093 124),(R Z7666 u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5119 u39 39) u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1497 93),Z5742,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2526 49),Z6996,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1117,(R (R Z5285 u39 39) u103 103),Z1117,Z1117⟩,⟨(R u100 Z1845 100),Z6284,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2779,(R (R Z7298 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z343,Z4923,Z343,Z343⟩,⟨(R Z1251 u72 72),Z5419,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2139 44),Z6536,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u49 Z2913 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z531,(R (R Z5032 u39 39) u103 103),Z531,Z531⟩,⟨Z1396,Z5589,Z1396,Z1396⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6790 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3211,(R Z7811 u128 128),Z3211,Z3211⟩⟩,⟨⟨Z722,(R (R Z5165 u39 39) u103 103),Z722,Z722⟩,⟨(R u93 Z1529 93),Z5842,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2574,Z7063,Z2574,Z2574⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3818,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1147,(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103),Z1147,Z1147⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z6330 u16 16) u80 80),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2820,Z7337,Z2820,Z2820⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z4945 u20 20) u84 84),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1311,Z5447,Z1311,Z1311⟩,⟨(R Z2188 u108 108),Z6614,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2976 124),Z7507,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z557,Z5067,Z557,Z557⟩,⟨(R (R Z1437 u20 20) u60 60),Z5637,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2394 45),(R (R Z6902 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3273⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z5201 u20 20) u84 84),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u93 Z1580 93),Z6012,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2612 113),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3855,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1181,(R (R Z5352 u20 20) u84 84),Z1181,Z1181⟩,⟨Z1963,Z6412,Z1963,Z1963⟩,⟨Z2847,(R (R Z7409 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z475,Z4968,Z475,Z475⟩,⟨Z1344,Z5488,Z1344,Z1344⟩,⟨(R Z2239 u108 108),(R Z6712 u128 128),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3028 124),Z7633,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u44 Z580 44),Z5091,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1474 29),Z5694,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z6941 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3352⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z5223,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1630 u16 16),Z6102,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u124 Z2665 124),Z7177,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z983 u81 81) u84 84),Z5230,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1653 u80 80),Z6122,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2682 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨Z1190,(R (R Z5359 u20 20) u84 84),Z1190,Z1190⟩,⟨Z1970,Z6432,Z1970,Z1970⟩,⟨Z2853,(R (R Z7415 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z488,Z4978,Z488,Z488⟩,⟨Z1350,Z5509,Z1350,Z1350⟩,⟨(R u44 Z2255 44),Z6720,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 Z3033 124),Z7646,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z599,Z5098,Z599,Z599⟩,⟨(R u93 Z1486 93),(R (R Z5725 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6954,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3730,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1098,Z5259,Z1098,Z1098⟩,⟨Z1755,Z6192,Z1755,Z1755⟩,⟨Z2750,Z7229,Z2750,Z2750⟩⟩,⟨⟨(R Z294 u72 72),Z4908,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u8 Z1215 8),(R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6488,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2882,(R (R Z7436 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z507,Z5006,Z507,Z507⟩,⟨Z1374,(R (R Z5551 u39 39) u103 103),Z1374,Z1374⟩,⟨(R u109 Z2322 109),Z6767,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z7684 u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),Z5131,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5792 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2531 49),Z7028,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1132,Z5294,Z1132,Z1132⟩,⟨(R u100 Z1854 100),(R (R Z6302 u16 16) u80 80),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2785 u126 126),(R (R Z7305 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4930,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1260 29),Z5430,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2156,Z6560,Z2156,Z2156⟩,⟨(R u113 Z2934 113),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z543,Z5043,Z543,Z543⟩,⟨Z1407,Z5601,Z1407,Z1407⟩,⟨(R u109 Z2356 109),Z6820,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3237 u61 61)⟩,⟨⟨(R Z748 u16 16),Z5174,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1553,Z5960,Z1553,Z1553⟩,⟨(R u49 Z2579 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3824,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1158,(R (R Z5329 u20 20) u84 84),Z1158,Z1158⟩,⟨Z1927,(R (R Z6342 u16 16) u80 80),Z1927,Z1927⟩,⟨(R Z2836 u103 103),Z7372,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u1 Z420 1),Z4953,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1322,Z5457,Z1322,Z1322⟩,⟨(R u44 Z2198 44),Z6664,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z2997 u126 126),Z7529,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z562,(R (R Z5075 u20 20) u84 84),Z562,Z562⟩,⟨(R u124 Z1443 124),Z5657,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2412 109),Z6921,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3284⟩,⟨⟨Z927,Z5209,Z927,Z927⟩,⟨(R u93 Z1591 93),Z6030,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2617 113),Z7109,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z988 u81 81),(R (R Z5239 u39 39) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6136,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2708 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3878,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1196,(R (R Z5366 u20 20) u84 84),Z1196,Z1196⟩,⟨Z1974,Z6452,Z1974,Z1974⟩,⟨Z2859,(R (R Z7421 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z495,Z4987,Z495,Z495⟩,⟨Z1355,Z5514,Z1355,Z1355⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u60 60),(R (R Z6733 u16 16) u80 80),(R (R u44 (R Z2268 u36 36) 44) u60 60),(R (R u44 (R Z2268 u36 36) 44) u60 60)⟩,⟨Z3041,Z7654,Z3041,Z3041⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5104,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),(R (R Z5731 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2511 113),(R Z6970 u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,Z5264,Z1105,Z1105⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),Z6216,(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,⟨Z2757,Z7249,Z2757,Z2757⟩⟩,⟨⟨Z298,(R (R Z4913 u39 39) u103 103),Z298,Z298⟩,⟨(R Z1223 u20 20),(R (R Z5402 u20 20) u84 84),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u109 Z2110 109),Z6504,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2889,(R (R Z7444 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z511,(R (R Z5021 u39 39) u103 103),Z511,Z511⟩,⟨Z1386,(R (R Z5559 u39 39) u103 103),Z1386,Z1386⟩,⟨(R u109 Z2326 109),(R Z6778 u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7711 u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z696,Z5142,Z696,Z696⟩,⟨(R u29 Z1506 29),Z5813,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2552 113),Z7042,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3797,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1137,Z5303,Z1137,Z1137⟩,⟨(R u100 Z1863 100),(R (R Z6312 u16 16) u80 80),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2796,Z7310,Z2796,Z2796⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4937 u20 20) u84 84),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1287 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2180,Z6580,Z2180,Z2180⟩,⟨(R u62 Z2952 62),(R (R Z7481 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z547,Z5059,Z547,Z547⟩,⟨Z1411,Z5621,Z1411,Z1411⟩,⟨(R u109 Z2362 109),Z6830,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z771 u80 80),(R (R Z5193 u20 20) u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2589 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3830,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1169,(R (R Z5336 u20 20) u84 84),Z1169,Z1169⟩,⟨Z1940,Z6354,Z1940,Z1940⟩,⟨Z2840,(R (R Z7401 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4958 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1332,(R (R Z5473 u39 39) u103 103),Z1332,Z1332⟩,⟨Z2229,(R Z6688 u128 128),Z2229,Z2229⟩,⟨Z3016,Z7570,Z3016,Z3016⟩⟩,⟨⟨Z567,(R (R (R (R Z5080 u20 20) u39 39) u84 84) u103 103),Z567,Z567⟩,⟨Z1451,Z5674,Z1451,Z1451⟩,⟨Z2435,Z6928,Z2435,Z2435⟩,Z3324⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5214 u39 39) u103 103),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u93 Z1595 93),Z6056,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2651 u20 20) u36 36),(R Z7117 u128 128),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3651,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1065 u17 17),Z5246,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R (R Z1734 u33 33) u36 36),Z6160,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,⟨Z2731,Z7204,Z2731,Z2731⟩⟩,⟨⟨Z267,Z3882,Z267,Z267⟩,⟨Z1200,(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103),Z1200,Z1200⟩,⟨Z2044,Z6460,Z2044,Z2044⟩,⟨Z2867,(R (R Z7426 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z499,(R (R Z4994 u39 39) u103 103),Z499,Z499⟩,⟨Z1359,Z5525,Z1359,Z1359⟩,⟨(R u109 Z2314 109),Z6744,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3080 124),(R Z7659 u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5114,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),Z5737,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2523 49),Z6982,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1113,Z5279,Z1113,Z1113⟩,⟨(R u100 Z1799 100),(R (R Z6234 u16 16) u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2772,(R (R Z7295 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z308 8),Z4920,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1242,(R (R Z5411 u20 20) u84 84),Z1242,Z1242⟩,⟨(R u109 Z2122 109),Z6524,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z522,Z5028,Z522,Z522⟩,⟨Z1392,(R (R Z5565 u39 39) u103 103),Z1392,Z1392⟩,⟨(R u45 Z2331 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u62 (R Z3181 u61 61) 62),(R Z7786 u128 128),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨(R Z719 u80 80),Z5158,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5827 u39 39) u103 103),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2556 113),Z7056,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3811,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1144,(R (R Z5315 u20 20) u84 84),Z1144,Z1144⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z6320 u16 16) u80 80),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2815,Z7332,Z2815,Z2815⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4941 u20 20) u84 84),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1307,Z5443,Z1307,Z1307⟩,⟨(R Z2185 u108 108),Z6592,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u62 Z2965 62),(R (R (R Z7487 u16 16) u80 80) u128 128),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z554,Z5064,Z554,Z554⟩,⟨Z1416,(R (R Z5628 u39 39) u103 103),Z1416,Z1416⟩,⟨(R u45 Z2383 45),Z6885,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u62 Z3267 62)⟩,⟨⟨Z776,(R (R Z5197 u20 20) u84 84),Z776,Z776⟩,⟨(R u29 Z1567 29),Z5992,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2603 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3559⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3852,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1178,(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103),Z1178,Z1178⟩,⟨Z1957,Z6404,Z1957,Z1957⟩,⟨Z2844,(R (R Z7406 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z459,Z4965,Z459,Z459⟩,⟨Z1341,(R (R Z5481 u39 39) u103 103),Z1341,Z1341⟩,⟨(R Z2236 u108 108),(R Z6700 u128 128),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3021 u60 60),(R Z7577 u128 128),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u44 Z574 44),Z5088,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1460 u84 84),(R (R Z5683 u39 39) u103 103),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6936 u16 16) u80 80),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3337⟩,⟨⟨Z936,Z5218,Z936,Z936⟩,⟨(R Z1627 u16 16),Z6084,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u124 Z2659 124),(R (R Z7173 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),Z5251,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1750 100),Z6184,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u62 Z2743 62),Z7212,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z290,Z4904,Z290,Z290⟩,⟨Z1205,(R (R (R (R Z5390 u20 20) u39 39) u84 84) u103 103),Z1205,Z1205⟩,⟨(R u100 Z2067 100),Z6477,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2873,(R (R Z7431 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z503,Z5001,Z503,Z503⟩,⟨Z1365,(R (R Z5534 u39 39) u103 103),Z1365,Z1365⟩,⟨(R u109 Z2318 109),Z6756,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z7673,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5123,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1498 93),Z5743,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2527 49),Z7003,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1119,(R (R Z5286 u39 39) u103 103),Z1119,Z1119⟩,⟨(R u100 Z1847 100),(R (R Z6294 u16 16) u80 80),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2781 u126 126),(R (R Z7299 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z347 u72 72),Z4925,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5422,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u44 Z2140 44),Z6538,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2921 113),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z536,(R (R Z5035 u39 39) u103 103),Z536,Z536⟩,⟨Z1400,(R (R Z5590 u39 39) u103 103),Z1400,Z1400⟩,⟨(R u45 Z2336 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3216,(R Z7814 u128 128),Z3216,Z3216⟩⟩,⟨⟨Z724,(R (R Z5166 u39 39) u103 103),Z724,Z724⟩,⟨(R u93 Z1531 93),Z5849,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2575,Z7064,Z2575,Z2575⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3820,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,(R (R Z5320 u20 20) u84 84),Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R (R Z6332 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2822,Z7341,Z2822,Z2822⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4946 u20 20) u84 84),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1315,Z5450,Z1315,Z1315⟩,⟨Z2189,Z6622,Z2189,Z2189⟩,⟨(R u124 Z2986 124),Z7512,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z558,Z5069,Z558,Z558⟩,⟨(R (R Z1438 u20 20) u60 60),Z5649,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2395 45),Z6909,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3274⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5203 u20 20) u84 84),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 Z1581 93),Z6016,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2613 113),(R Z7094 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3861,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1182,(R (R Z5354 u20 20) u84 84),Z1182,Z1182⟩,⟨Z1966,Z6414,Z1966,Z1966⟩,⟨Z2849,(R (R (R Z7410 u16 16) u80 80) u128 128),Z2849,Z2849⟩⟩,⟨⟨Z478,Z4970,Z478,Z478⟩,⟨Z1345,Z5490,Z1345,Z1345⟩,⟨(R Z2240 u108 108),Z6713,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3029 124),Z7634,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u44 Z581 44),Z5093,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1477 29),(R (R Z5717 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R Z6942 u16 16) u80 80),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,Z3355⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z5226,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1631 u16 16),Z6106,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u100 Z2666 100),Z7180,(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3639,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z984 u81 81) u84 84),Z5231,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1654 u128 128),Z6130,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2687 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3875,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1192,(R (R Z5362 u20 20) u84 84),Z1192,Z1192⟩,⟨Z1971,Z6436,Z1971,Z1971⟩,⟨Z2856,(R (R Z7417 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z489,Z4980,Z489,Z489⟩,⟨Z1352,Z5510,Z1352,Z1352⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),Z6726,(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,⟨(R u124 Z3034 124),Z7647,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z605,Z5101,Z605,Z605⟩,⟨(R u93 Z1487 93),(R (R Z5726 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2506 113),Z6955,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3732,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1099,(R (R Z5260 u39 39) u103 103),Z1099,Z1099⟩,⟨Z1756,Z6196,Z1756,Z1756⟩,⟨(R u62 Z2751 62),Z7230,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z295 u72 72),Z4909,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1216,(R (R Z5397 u20 20) u84 84),Z1216,Z1216⟩,⟨Z2083,Z6496,Z2083,Z2083⟩,⟨Z2885,(R (R Z7440 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z508,Z5007,Z508,Z508⟩,⟨Z1376,Z5552,Z1376,Z1376⟩,⟨(R u109 Z2323 109),Z6768,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7689,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z5139,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5795 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2532 49),(R Z7030 u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1133,Z5297,Z1133,Z1133⟩,⟨(R u100 Z1856 100),(R (R Z6304 u16 16) u80 80),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2786 u126 126),(R (R (R Z7306 u16 16) u80 80) u128 128),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z352 u103 103),Z4931,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1278 u17 17),Z5431,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2161,Z6564,Z2161,Z2161⟩,⟨(R u113 Z2939 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z544,Z5046,Z544,Z544⟩,⟨Z1408,Z5604,Z1408,Z1408⟩,⟨(R u109 Z2357 109),Z6823,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3255⟩,⟨⟨Z750,Z5177,Z750,Z750⟩,⟨(R u29 Z1554 29),Z5964,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2586 49),(R (R Z7070 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1161,(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103),Z1161,Z1161⟩,⟨Z1930,(R (R Z6344 u16 16) u80 80),Z1930,Z1930⟩,⟨(R Z2837 u103 103),(R (R Z7398 u16 16) u80 80),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4954,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,Z5458,Z1323,Z1323⟩,⟨(R u44 Z2199 44),Z6668,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2999,Z7555,Z2999,Z2999⟩⟩,⟨⟨Z563,(R (R Z5076 u20 20) u84 84),Z563,Z563⟩,⟨Z1445,Z5662,Z1445,Z1445⟩,⟨(R u109 Z2420 109),Z6923,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3318⟩,⟨⟨Z928,Z5210,Z928,Z928⟩,⟨(R u93 Z1592 93),Z6036,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2626,Z7110,Z2626,Z2626⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,Z5240,Z1042,Z1042⟩,⟨(R (R Z1658 u80 80) u128 128),Z6138,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2714 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3879,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1197,(R (R Z5368 u20 20) u84 84),Z1197,Z1197⟩,⟨Z1975,Z6454,Z1975,Z1975⟩,⟨Z2864,(R (R (R Z7422 u16 16) u80 80) u128 128),Z2864,Z2864⟩⟩,⟨⟨Z496,Z4990,Z496,Z496⟩,⟨Z1356,Z5520,Z1356,Z1356⟩,⟨(R u45 Z2303 45),Z6735,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3042,Z7655,Z3042,Z3042⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z5107 u39 39) u103 103),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1491 93),Z5732,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2512 113),Z6973,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,Z5267,Z1107,Z1107⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),Z6220,(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,⟨Z2763,Z7267,Z2763,Z2763⟩⟩,⟨⟨(R Z299 u72 72),Z4914,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1229,(R (R Z5403 u20 20) u84 84),Z1229,Z1229⟩,⟨(R u109 Z2115 109),Z6512,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2890 u128 128),(R (R Z7450 u16 16) u80 80),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z512,Z5022,Z512,Z512⟩,⟨Z1388,(R (R Z5560 u39 39) u103 103),Z1388,Z1388⟩,⟨(R u109 Z2328 109),(R (R Z6781 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u62 Z3169 62),(R Z7726 u128 128),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z714,Z5144,Z714,Z714⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5819 u39 39) u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2553 113),Z7049,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3799,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,Z5309,Z1140,Z1140⟩,⟨(R (R u100 Z1865 100) u108 108),(R (R Z6314 u16 16) u80 80),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2802,Z7314,Z2802,Z2802⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4938 u20 20) u84 84),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u93 Z1292 93),Z5436,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2182,Z6584,Z2182,Z2182⟩,⟨(R u62 Z2953 62),(R (R Z7484 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z548,Z5060,Z548,Z548⟩,⟨Z1412,Z5624,Z1412,Z1412⟩,⟨(R u109 Z2364 109),Z6831,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z772 u80 80),(R (R Z5194 u20 20) u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),Z5980,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2590 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3542⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3843,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1172,(R (R Z5339 u20 20) u84 84),Z1172,Z1172⟩,⟨Z1943,Z6362,Z1943,Z1943⟩,⟨Z2841,(R (R Z7402 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z447 65),Z4959,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,Z5474,Z1335,Z1335⟩,⟨Z2230,Z6692,Z2230,Z2230⟩,⟨Z3017,Z7573,Z3017,Z3017⟩⟩,⟨⟨Z568,(R (R Z5081 u20 20) u84 84),Z568,Z568⟩,⟨(R u124 Z1452 124),Z5676,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u44 Z2440 44),Z6930,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3325⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5215,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1606,Z6064,Z1606,Z1606⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z7143,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨Z35,Z3661,Z35,Z35⟩,⟨(R u93 Z1070 93),Z5247,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1735 u33 33) u36 36),Z6172,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨Z2734,Z7205,Z2734,Z2734⟩⟩,⟨⟨Z281,Z3883,Z281,Z281⟩,⟨Z1201,(R (R Z5383 u20 20) u84 84),Z1201,Z1201⟩,⟨(R u8 Z2045 8),Z6462,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2869,(R (R Z7428 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z500,Z4995,Z500,Z500⟩,⟨Z1360,Z5528,Z1360,Z1360⟩,⟨(R u109 Z2315 109),Z6748,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3082 124),Z7663,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5115,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),Z5738,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2524 49),Z6984,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z5281,Z1114,Z1114⟩,⟨(R u100 Z1800 100),(R (R Z6236 u16 16) u80 80),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2773,(R (R Z7296 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z317,(R (R Z4921 u20 20) u84 84),Z317,Z317⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5414 u20 20) u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2133 u97 97),Z6528,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u49 Z2902 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z525,(R (R Z5029 u39 39) u103 103),Z525,Z525⟩,⟨Z1394,Z5571,Z1394,Z1394⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6788 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u62 (R Z3182 u61 61) 62),(R Z7793 u128 128),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨(R Z720 u80 80),Z5161,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5828 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2557 113),Z7057,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1145,(R (R Z5316 u20 20) u84 84),Z1145,Z1145⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R Z6326 u16 16) u80 80),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2817,Z7333,Z2817,Z2817⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4943 u20 20) u84 84),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1309,Z5445,Z1309,Z1309⟩,⟨(R Z2186 u108 108),(R Z6600 u128 128),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2970 u60 60),(R (R (R Z7488 u16 16) u80 80) u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z555,(R (R Z5065 u39 39) u103 103),Z555,Z555⟩,⟨Z1419,(R (R Z5631 u39 39) u103 103),Z1419,Z1419⟩,⟨(R u45 Z2385 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u62 Z3268 62)⟩,⟨⟨Z883,(R (R Z5199 u20 20) u84 84),Z883,Z883⟩,⟨(R u29 Z1568 29),Z5996,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2604 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3853,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1179,(R (R Z5345 u20 20) u84 84),Z1179,Z1179⟩,⟨Z1961,Z6408,Z1961,Z1961⟩,⟨Z2845,(R (R Z7407 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨Z471,Z4966,Z471,Z471⟩,⟨Z1342,(R (R Z5484 u39 39) u103 103),Z1342,Z1342⟩,⟨(R Z2237 u108 108),Z6704,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3023 u60 60),Z7599,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u44 Z575 44),Z5089,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1468 29),(R (R Z5686 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6938 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3339⟩,⟨⟨Z953,Z5221,Z953,Z953⟩,⟨Z1628,Z6088,Z1628,Z1628⟩,⟨(R u100 Z2660 100),Z7174,(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),Z5252,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1751 100),Z6185,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u62 Z2745 62),Z7213,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z291,(R (R Z4905 u20 20) u84 84),Z291,Z291⟩,⟨(R u8 Z1209 8),(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u100 Z2068 100),Z6478,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2876,(R (R Z7432 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z504,Z5003,Z504,Z504⟩,⟨Z1368,Z5535,Z1368,Z1368⟩,⟨(R u109 Z2319 109),(R Z6763 u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7675,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5127,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),Z5746,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2528 49),Z7004,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1122,(R (R Z5288 u39 39) u103 103),Z1122,Z1122⟩,⟨(R u100 Z1848 100),(R (R Z6298 u16 16) u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2782 u126 126),(R (R Z7301 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4926,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5423 u39 39) u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u44 Z2150 44),Z6548,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2927 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z539,Z5037,Z539,Z539⟩,⟨Z1402,Z5594,Z1402,Z1402⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R Z3232 u61 61),(R Z7836 u128 128),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5168 u39 39) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1532 93),Z5859,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2576 49),Z7065,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3821,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1151,(R (R Z5323 u20 20) u84 84),Z1151,Z1151⟩,⟨(R u109 Z1906 109),(R (R Z6336 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2828,Z7344,Z2828,Z2828⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4947 u20 20) u84 84),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1316,Z5453,Z1316,Z1316⟩,⟨(R u44 Z2192 44),(R Z6626 u128 128),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 Z2987 124),Z7516,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z559,Z5072,Z559,Z559⟩,⟨(R (R Z1439 u20 20) u60 60),Z5654,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2398 45),Z6912,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u62 Z3278 62)⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5204 u20 20) u84 84),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1582 93),Z6020,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2614 113),Z7095,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1183,(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103),Z1183,Z1183⟩,⟨Z1967,Z6416,Z1967,Z1967⟩,⟨Z2850,(R (R Z7411 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z481,(R (R Z4971 u39 39) u103 103),Z481,Z481⟩,⟨Z1347,Z5493,Z1347,Z1347⟩,⟨(R u44 Z2243 44),Z6715,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3030 124),Z7635,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z5094 u39 39) u103 103),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5718,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z6943 u16 16) u80 80),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,Z3357⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5227 u39 39) u103 103),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1632 u16 16),(R (R Z6110 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u124 (R u100 Z2668 100) 124),(R Z7187 u128 128),(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z5234,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6132,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2688 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z256,Z3876,Z256,Z256⟩,⟨Z1193,(R (R Z5364 u20 20) u84 84),Z1193,Z1193⟩,⟨Z1972,Z6440,Z1972,Z1972⟩,⟨Z2857,(R (R Z7418 u16 16) u80 80),Z2857,Z2857⟩⟩,⟨⟨Z491,Z4982,Z491,Z491⟩,⟨Z1353,Z5512,Z1353,Z1353⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),Z6729,(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,⟨(R u124 Z3035 124),Z7648,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z612 u80 80),Z5102,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z5727 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2507 113),Z6959,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1101,Z5261,Z1101,Z1101⟩,⟨(R Z1763 u97 97),Z6200,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u62 Z2752 62),Z7233,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z296 u72 72),Z4910,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u8 Z1217 8),(R (R Z5398 u20 20) u84 84),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u45 Z2084 45),Z6500,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2887 u128 128),(R (R Z7442 u16 16) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z509,Z5008,Z509,Z509⟩,⟨Z1380,Z5555,Z1380,Z1380⟩,⟨(R u109 Z2324 109),Z6770,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7692,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5140 u39 39) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5798,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2549 113),Z7037,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1134,Z5299,Z1134,Z1134⟩,⟨(R u100 Z1857 100),(R (R Z6308 u16 16) u80 80),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2787,Z7307,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z354 8),Z4933,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1281 93),Z5432,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,(R Z6568 u128 128),Z2171,Z2171⟩,⟨Z2942,(R (R Z7477 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z545,Z5053,Z545,Z545⟩,⟨Z1409,(R (R Z5617 u39 39) u103 103),Z1409,Z1409⟩,⟨(R u109 Z2359 109),Z6824,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z767,Z5179,Z767,Z767⟩,⟨(R u29 Z1555 29),Z5968,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2587 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3827,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1166,(R (R Z5333 u20 20) u84 84),Z1166,Z1166⟩,⟨Z1936,(R (R (R Z6346 u16 16) u80 80) u128 128),Z1936,Z1936⟩,⟨(R Z2838 u103 103),(R (R Z7399 u16 16) u80 80),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4955,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,Z5460,Z1327,Z1327⟩,⟨Z2205,Z6676,Z2205,Z2205⟩,⟨Z3011,Z7558,Z3011,Z3011⟩⟩,⟨⟨Z564,(R (R Z5077 u20 20) u84 84),Z564,Z564⟩,⟨(R u124 Z1446 124),(R (R Z5672 u39 39) u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2421 109),Z6926,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3321⟩,⟨⟨Z929,Z5211,Z929,Z929⟩,⟨(R u93 Z1593 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2628,Z7112,Z2628,Z2628⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z5241,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1712,Z6154,Z1712,Z1712⟩,⟨(R u113 Z2719 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3880,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1198,(R (R Z5369 u20 20) u84 84),Z1198,Z1198⟩,⟨Z1976,Z6456,Z1976,Z1976⟩,⟨Z2865,(R (R Z7424 u16 16) u80 80),Z2865,Z2865⟩⟩,⟨⟨Z497,Z4991,Z497,Z497⟩,⟨Z1357,Z5523,Z1357,Z1357⟩,⟨(R (R u45 Z2312 45) u61 61),Z6736,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3044,Z7656,Z3044,Z3044⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5108,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1492 93),Z5733,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),Z6976,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R (R Z5277 u39 39) u103 103),Z1108,Z1108⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),Z6224,(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,⟨Z2764,(R (R Z7293 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z300,Z4915,Z300,Z300⟩,⟨Z1231,(R (R Z5404 u20 20) u84 84),Z1231,Z1231⟩,⟨(R u109 Z2116 109),Z6516,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2891 u128 128),(R (R Z7451 u16 16) u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z518,Z5023,Z518,Z518⟩,⟨Z1389,(R (R Z5561 u39 39) u103 103),Z1389,Z1389⟩,⟨Z2329,(R (R Z6782 u16 16) u80 80),Z2329,Z2329⟩,⟨(R u62 (R Z3179 u61 61) 62),(R Z7729 u128 128),(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨Z715,Z5147,Z715,Z715⟩,⟨(R u29 Z1508 29),(R (R Z5822 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2554 113),(R Z7052 u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3800,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1142,(R (R Z5313 u20 20) u84 84),Z1142,Z1142⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z6316 u16 16) u80 80),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2805,Z7318,Z2805,Z2805⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4939 u20 20) u84 84),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1293 93),Z5439,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2183 u108 108),Z6586,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u62 Z2963 62),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z550,Z5061,Z550,Z550⟩,⟨Z1413,(R (R Z5625 u39 39) u103 103),Z1413,Z1413⟩,⟨(R Z2381 u126 126),(R Z6838 u128 128),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3263⟩,⟨⟨(R Z773 u80 80),(R (R Z5195 u20 20) u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),Z5984,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2591 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3845,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1175,(R (R Z5340 u20 20) u84 84),Z1175,Z1175⟩,⟨Z1946,Z6366,Z1946,Z1946⟩,⟨Z2842,(R (R Z7403 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z452 65),Z4960,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1336,Z5477,Z1336,Z1336⟩,⟨Z2232,Z6696,Z2232,Z2232⟩,⟨Z3018,Z7574,Z3018,Z3018⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z5084 u20 20) u84 84),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u124 Z1455 124),(R (R Z5680 u39 39) u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u44 Z2452 44),(R (R Z6932 u16 16) u80 80),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3328⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5216,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1617,Z6068,Z1617,Z1617⟩,⟨(R (R (R Z2653 u20 20) u36 36) u60 60),Z7148,(R (R (R Z2653 u20 20) u36 36) u60 60),(R (R (R Z2653 u20 20) u36 36) u60 60)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3665,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),Z5249,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1736 u33 33) u36 36),(R (R Z6174 u16 16) u80 80),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u62 Z2736 62),Z7209,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z282,Z3885,Z282,Z282⟩,⟨Z1203,(R (R Z5386 u20 20) u84 84),Z1203,Z1203⟩,⟨(R u8 Z2046 8),Z6472,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2870,(R (R Z7429 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z501,Z4996,Z501,Z501⟩,⟨Z1362,Z5531,Z1362,Z1362⟩,⟨(R u109 Z2316 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3087 124),Z7664,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5118,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1496 93),Z5739,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2525 49),Z6987,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1116,Z5284,Z1116,Z1116⟩,⟨(R (R Z1817 u97 97) u103 103),Z6256,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2776,(R (R Z7297 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z340,Z4922,Z340,Z340⟩,⟨(R (R Z1250 u72 72) u84 84),Z5418,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2136,Z6534,Z2136,Z2136⟩,⟨(R u49 Z2908 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z530,(R (R Z5030 u39 39) u103 103),Z530,Z530⟩,⟨Z1395,Z5583,Z1395,Z1395⟩,⟨(R u45 Z2333 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7807 u128 128),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z721 u80 80),Z5164,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5834 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2558 113),Z7059,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3814,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1146,(R (R Z5318 u20 20) u84 84),Z1146,Z1146⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R Z6328 u16 16) u80 80),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2818,Z7334,Z2818,Z2818⟩⟩,⟨⟨(R u8 Z369 8),(R (R (R (R Z4944 u20 20) u39 39) u84 84) u103 103),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1310,(R (R Z5446 u39 39) u103 103),Z1310,Z1310⟩,⟨Z2187,Z6608,Z2187,Z2187⟩,⟨(R u124 Z2975 124),Z7492,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z556,Z5066,Z556,Z556⟩,⟨Z1425,Z5634,Z1425,Z1425⟩,⟨(R u45 Z2386 45),Z6901,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3272⟩,⟨⟨Z900,(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103),Z900,Z900⟩,⟨(R u29 Z1569 29),Z6008,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2605 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3854,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1180,(R (R Z5348 u20 20) u84 84),Z1180,Z1180⟩,⟨Z1962,Z6410,Z1962,Z1962⟩,⟨Z2846,(R (R Z7408 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z472,Z4967,Z472,Z472⟩,⟨Z1343,(R (R Z5487 u39 39) u103 103),Z1343,Z1343⟩,⟨(R Z2238 u108 108),(R Z6708 u128 128),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3026 124),Z7608,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z579,Z5090,Z579,Z579⟩,⟨(R u29 Z1470 29),Z5689,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z6940 u16 16) u80 80),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,Z3351⟩,⟨⟨Z954,Z5222,Z954,Z954⟩,⟨(R Z1629 u16 16),Z6092,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z7176,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3726,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1091 u81 81),Z5254,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u100 Z1753 100),Z6186,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u62 Z2748 62),Z7218,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z292,Z4906,Z292,Z292⟩,⟨Z1210,(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103),Z1210,Z1210⟩,⟨Z2070,Z6480,Z2070,Z2070⟩,⟨Z2878,(R (R (R Z7433 u16 16) u80 80) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z505,(R (R Z5004 u39 39) u103 103),Z505,Z505⟩,⟨Z1369,Z5538,Z1369,Z1369⟩,⟨(R u109 Z2320 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z7676,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5129,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,Z5749,Z1500,Z1500⟩,⟨(R u49 Z2529 49),Z7007,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3460⟩⟩,⟨⟨⟨Z88,Z3769,Z88,Z88⟩,⟨Z1124,(R (R Z5291 u39 39) u103 103),Z1124,Z1124⟩,⟨(R u100 Z1850 100),(R (R Z6300 u16 16) u80 80),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2783,(R (R Z7302 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4928,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1254,Z5424,Z1254,Z1254⟩,⟨(R u44 Z2151 44),Z6552,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2928 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z541,Z5038,Z541,Z541⟩,⟨Z1403,Z5599,Z1403,Z1403⟩,⟨(R u45 Z2338 45),Z6809,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3234 u61 61),(R Z7839 u128 128),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5171 u39 39) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1534 93),Z5865,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2577 49),Z7066,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3822,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1154,(R (R Z5326 u20 20) u84 84),Z1154,Z1154⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z6340 u16 16) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2831,Z7345,Z2831,Z2831⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z4951 u20 20) u84 84),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1317,Z5455,Z1317,Z1317⟩,⟨(R u44 Z2193 44),Z6656,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u124 Z2988 124),Z7520,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z560,(R (R Z5073 u20 20) u84 84),Z560,Z560⟩,⟨Z1440,(R (R Z5655 u39 39) u103 103),Z1440,Z1440⟩,⟨(R u109 Z2409 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u62 Z3279 62)⟩,⟨⟨(R Z908 u17 17),(R (R Z5207 u20 20) u84 84),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1583 93),Z6024,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2615 113),Z7099,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1184,(R (R Z5356 u20 20) u84 84),Z1184,Z1184⟩,⟨Z1968,Z6418,Z1968,Z1968⟩,⟨Z2851,(R (R Z7413 u16 16) u80 80),Z2851,Z2851⟩⟩,⟨⟨Z483,Z4972,Z483,Z483⟩,⟨Z1348,Z5498,Z1348,Z1348⟩,⟨(R u44 Z2246 44),(R (R Z6716 u16 16) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z3031 124),Z7637,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z593,Z5095,Z593,Z593⟩,⟨(R u93 Z1484 93),Z5721,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2490 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3359⟩,⟨⟨Z979,Z5228,Z979,Z979⟩,⟨Z1637,Z6114,Z1637,Z1637⟩,⟨(R u124 (R u100 Z2671 100) 124),(R (R Z7188 u16 16) u80 80),(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34006 ok34006)
