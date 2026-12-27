import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s26760 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 352291) (lf 6715389547731715719196) (lf 352291) (lf 352291)) (node (lf 11806492703664705601592) (lf 1044925283906158628) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1876163)) (node (node (lf 13356032135) (lf 3195253) (lf 13356032135) (lf 13356032135)) (node (lf 101716168319113) (lf 109961766567966) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906183) (lf 9002902895471056437256) (lf 128107668906183) (lf 128107668906183)) (lf 132506789404873)) (node (node (lf 9731956875) (lf 94562496806956) (lf 9731956875) (lf 9731956875)) (node (lf 131953073684648) (lf 98967723868206) (lf 131953073684648) (lf 131953073684648)) (node (lf 102762089264516544363790356) (lf 7305658333195195957270) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7986913395)) (node (node (lf 10256777044239291965458) (lf 6420169578360718196752) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 7010591510958326464662) (lf 698136016694919176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 134156391448686) (lf 680011) (lf 680011)) (lf 3293449))) (node (node (node (lf 1335431) (lf 3457357) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 8264952078723155656732) (lf 125906229469349) (lf 125906229469349)) (node (lf 6778560517) (lf 1044943975603830854) (lf 6778560517) (lf 6778560517)) (lf 7047258149)) (node (node (lf 11342520453) (lf 3539327) (lf 11342520453) (lf 11342520453)) (node (lf 1417261) (lf 8855247895680004816936) (lf 1417261) (lf 1417261)) (node (lf 1925323) (lf 91268860657676) (lf 1925323) (lf 1925323)) (lf 7315742765)) (node (node (lf 44531361898509) (lf 11677491246) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308953267) (lf 8855446057362144362542) (lf 16308953267) (lf 16308953267)) (node (lf 9002984002601856041108) (lf 11140726822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443416757)) (node (node (lf 7896026205551422750854) (lf 7379472327789397770256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717040857256) (lf 10403020812) (lf 101717040857256) (lf 101717040857256)) (node (lf 794717) (lf 8781532974780047196196) (lf 794717) (lf 794717)) (lf 3440925))) (node (node (node (lf 4630814725) (lf 3359067) (lf 4630814725) (lf 4630814725)) (node (lf 100616656707719) (lf 8855446047466539712540) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490512007) (lf 7305586267904576503816) (lf 13490512007) (lf 13490512007)) (lf 15369543845)) (node (node (lf 1946263563) (lf 954848888547205148) (lf 1946263563) (lf 1946263563)) (node (lf 12684992653) (lf 8265105207707556298792) (lf 12684992653) (lf 12684992653)) (node (lf 16040648847) (lf 118756785979406) (lf 16040648847) (lf 16040648847)) (lf 7584210991)) (node (node (lf 14161191059) (lf 117653516083264) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025331) (lf 131953475846196) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441649815) (lf 13153992772) (lf 119311441649815) (lf 119311441649815)) (lf 140753864720572)) (node (node (lf 118759605043336) (lf 7822239221555506102288) (lf 118759605043336) (lf 118759605043336)) (node (lf 1466539) (lf 882790749048438804) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 8560262128882793775160) (lf 6376054815) (lf 6376054815)) (lf 3162407))) (node (node (node (lf 4764803079) (lf 3211625) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999397) (lf 7822203200455068467230) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964745) (lf 8560027915313891016712) (lf 48933166964745) (lf 48933166964745)) (lf 16577847527)) (node (node (lf 774698310208405636) (lf 1008893184392585246) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819226767) (lf 954857684640202796) (lf 12819226767) (lf 12819226767)) (node (lf 62127843385361) (lf 882786896194338836) (lf 62127843385361) (lf 62127843385361)) (lf 70926084153425)) (node (node (lf 10537312389) (lf 14228414548) (lf 10537312389) (lf 10537312389)) (node (lf 31339772698647) (lf 1080987063388209216) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332425) (lf 15972810832) (lf 53332287332425) (lf 53332287332425)) (lf 3195139)) (node (node (lf 990878240020267148) (lf 6641539521041959993372) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 12349300792) (lf 1564735) (lf 1564735)) (node (lf 141302345490649) (lf 1098987168514834502) (lf 141302345490649) (lf 141302345490649)) (lf 3424565)))) (node (node (node (node (lf 286727) (lf 3293509) (lf 286727) (lf 286727)) (node (lf 1400995) (lf 8855211860285916020764) (lf 1400995) (lf 1400995)) (node (lf 1441222253865304120) (lf 1071947981182058534) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 1892547)) (node (node (lf 40133315338247) (lf 3277175) (lf 40133315338247) (lf 40133315338247)) (node (lf 15637749897) (lf 123155906297886) (lf 15637749897) (lf 15637749897)) (node (lf 119310502109321) (lf 1098953083654373384) (lf 119310502109321) (lf 119310502109321)) (lf 1080992019110461640)) (node (node (lf 10671497359) (lf 1008900885470511148) (lf 10671497359) (lf 10671497359)) (node (lf 131952939434128) (lf 8264961095818015064110) (lf 131952939434128) (lf 131952939434128)) (node (lf 134704470319301) (lf 107763145932836) (lf 134704470319301) (lf 134704470319301)) (lf 16443662547)) (node (node (lf 12282159251) (lf 6198817656675055681552) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 738675560167014408) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 140753998184566) (lf 1810643) (lf 1810643)) (lf 3244303))) (node (node (node (lf 1597579) (lf 3375445) (lf 1597579) (lf 1597579)) (node (lf 6641602578041397330052) (lf 7822239228152575868956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276696404162) (lf 1098997066737025112) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 7852564549)) (node (node (lf 13490266249) (lf 1080953530431176720) (lf 13490266249) (lf 13490266249)) (node (lf 59926403915789) (lf 7896026211044618059816) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315529797) (lf 9395896332) (lf 7315529797) (lf 7315529797)) (lf 13429734148749317144620)) (node (node (lf 1225023080250851336) (lf 12080930868) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 31339638579237) (lf 8855256909476329340980) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254343) (lf 130853024677926) (lf 65426915254343) (lf 65426915254343)) (lf 7986798679)) (node (node (lf 12416376969) (lf 7379481334988652527632) (lf 12416376969) (lf 12416376969)) (node (lf 499739) (lf 1044920335097200652) (lf 499739) (lf 499739)) (node (lf 761885) (lf 8560181053094384680996) (lf 761885) (lf 761885)) (lf 3359007))) (node (node (node (lf 13221568645) (lf 3539291) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 7379454321087469649950) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14430036103) (lf 107761266884616) (lf 14430036103) (lf 14430036103)) (lf 7047274567)) (node (node (lf 3020038157) (lf 1080953531236483100) (lf 3020038157) (lf 3020038157)) (node (lf 1433647) (lf 131952670539816) (lf 1433647) (lf 1433647)) (node (lf 130855441318030) (lf 140747018862606) (lf 130855441318030) (lf 130855441318030)) (lf 16175194347)) (node (node (lf 29139004465171) (lf 524323) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 109963377180726) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 130855037943876) (lf 122609976533143) (lf 122609976533143)) (lf 1720445434319323198)) (node (node (lf 1286299) (lf 9664200720) (lf 1286299) (lf 1286299)) (node (lf 4362575925) (lf 1098963531162615828) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 9002902928456405270596) (lf 1827031) (lf 1827031)) (lf 3326247))) (node (node (node (lf 2617434119) (lf 3342697) (lf 2617434119) (lf 2617434119)) (node (lf 10920940896786378440740) (lf 7822230222052832739358) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 44535120437257) (lf 7969741112153366380552) (lf 44535120437257) (lf 44535120437257)) (lf 16577781927)) (node (node (lf 1171471) (lf 13087522846) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 7822320301741961707564) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7718215763) (lf 8781695095570539806740) (lf 7718215763) (lf 7718215763)) (lf 132507192107241)) (node (node (lf 14295408773) (lf 14362632278) (lf 14295408773) (lf 14295408773)) (node (lf 65424633159703) (lf 8265105225299742343240) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509781) (lf 127557845188696) (lf 123709622509781) (lf 123709622509781)) (lf 3293443)) (node (node (lf 34636696838159) (lf 7822131141761518780444) (lf 34636696838159) (lf 34636696838159)) (node (lf 532543) (lf 14496784472) (lf 532543) (lf 532543)) (node (lf 140752589668572) (lf 1108013059601662032) (lf 140752589668572) (lf 140752589668572)) (lf 3211577)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 7895990175650529263644) (lf 55528894308389) (lf 55528894308389)) (node (lf 680003) (lf 891820488761327684) (lf 680003) (lf 680003)) (lf 1925283)) (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3020251147) (lf 7822194198753371848744) (lf 3020251147) (lf 3020251147)) (node (lf 972888033719779464) (lf 8781695088973470040072) (lf 972888033719779464) (lf 972888033719779464)) (lf 1080992019110232232)) (node (node (lf 11745222795) (lf 11544059948) (lf 11745222795) (lf 11745222795)) (node (lf 7717953587) (lf 963865983540789294) (lf 7717953587) (lf 7717953587)) (node (lf 119311307415701) (lf 127554355527716) (lf 119311307415701) (lf 119311307415701)) (lf 2007157)) (node (node (lf 14429708439) (lf 8855148803294062952464) (lf 14429708439) (lf 14429708439)) (node (lf 31339772813353) (lf 891797947497889800) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827019) (lf 8560036937906308562980) (lf 1827019) (lf 1827019)) (lf 3522833))) (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 1008892084880932892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 1108016360619688046) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16443580645)) (node (node (lf 5033287691) (lf 9664225296) (lf 5033287691) (lf 5033287691)) (node (lf 11068532865973856059404) (lf 1008898681950699560) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12249052440094292082700) (lf 130851279847436) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 132507057823917)) (node (node (lf 9731956873) (lf 954863182198366262) (lf 9731956873) (lf 9731956873)) (node (lf 31339638464533) (lf 12080119860) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 12348686392) (lf 65426780905495) (lf 65426780905495)) (lf 135805928259798)) (node (node (lf 14563844233) (lf 6715425569931664982032) (lf 14563844233) (lf 14563844233)) (node (lf 11584834534455200006170) (lf 10403037198) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810645) (lf 9076770951952484466724) (lf 1810645) (lf 1810645)) (lf 3490079))) (node (node (node (lf 11074183301) (lf 3473761) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 6420241643651337650206) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 127552476479496) (lf 44535120453701) (lf 44535120453701)) (lf 7449927719)) (node (node (lf 95117487743115) (lf 774708756708950046) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142112669538808283150) (lf 810742495222071340) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510223433) (lf 135249863294996) (lf 6510223433) (lf 6510223433)) (lf 16040911023)) (node (node (lf 46732801187861) (lf 13422362659) (lf 46732801187861) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 117659958689846) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 118760544075846) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8657969249)) (node (node (lf 1286173) (lf 8855337954478412857360) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 882790749182656534) (lf 4094074909) (lf 4094074909)) (node (lf 53332690018385) (lf 1098986069003206724) (lf 53332690018385) (lf 53332690018385)) (lf 3440941))) (node (node (node (lf 10134560903) (lf 3244399) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402149) (lf 819741997895434270) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333810761) (lf 882780299124572168) (lf 57730333810761) (lf 57730333810761)) (lf 57731139051561)) (node (node (lf 25839664226311) (lf 92369916002344) (lf 25839664226311) (lf 25839664226311)) (node (lf 11745435793) (lf 8855392013067104190508) (lf 11745435793) (lf 11745435793)) (node (lf 14430134419) (lf 135249997512726) (lf 14430134419) (lf 14430134419)) (lf 16175194345)) (node (node (lf 117110136283269) (lf 15033720928) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091751) (lf 131954818023496) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 140751984918616) (lf 15101272277) (lf 15101272277)) (lf 3449251)) (node (node (lf 122606218043535) (lf 6641584557038233780252) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 15973179502) (lf 4228243487) (lf 4228243487)) (lf 876645) (lf 3506491)))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 6715425576528734748700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 1071964473856475204) (lf 1728707) (lf 1728707)) (lf 1876069)) (node (node (lf 9731907719) (lf 3408255) (lf 9731907719) (lf 9731907719)) (node (lf 15772000427) (lf 7379481348182792060968) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296242312) (lf 7231790286609372577804) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 7449960523)) (node (node (lf 11745353871) (lf 95668450885678) (lf 11745353871) (lf 11745353871)) (node (lf 12282405043) (lf 109962840309806) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 135250937036836) (lf 134704470204565) (lf 134704470204565)) (lf 16443662549)) (node (node (lf 118208171532435) (lf 7822176171160722800656) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974313) (lf 1098963530357309448) (lf 101717107974313) (lf 101717107974313)) (node (lf 1663131) (lf 8560118002699601379364) (lf 1663131) (lf 1663131)) (lf 3277079))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 109961632350236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736542807803314182) (lf 7305577260705321746440) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15906676933)) (node (node (lf 11476787339) (lf 774708756574732316) (lf 11476787339) (lf 11476787339)) (node (lf 15906218155) (lf 7896107275837910876200) (lf 15906218155) (lf 15906218155)) (node (lf 12249124504285802430476) (lf 7231871351402665394188) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 1957999)) (node (node (lf 3422740499) (lf 12214362166) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025198314593337380) (lf 8855401024664405458996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038389123694614) (lf 130854232637496) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17248985325)) (node (node (lf 118757323341960) (lf 8855247882485865283600) (lf 118757323341960) (lf 118757323341960)) (node (lf 1548443) (lf 1044920335231418382) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 882796791798988838) (lf 6510338135) (lf 6510338135)) (lf 3227941))) (node (node (node (lf 1105927) (lf 3195235) (lf 1105927) (lf 1105927)) (node (lf 31338833174537) (lf 8264916051025648255006) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852103) (lf 140746616209416) (lf 48933703852103) (lf 48933703852103)) (lf 16040927463)) (node (node (lf 95118293082253) (lf 86865915412510) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452175) (lf 819749694476828716) (lf 11745452175) (lf 11745452175)) (node (lf 6510223377) (lf 9002749779680795328532) (lf 6510223377) (lf 6510223377)) (lf 62129856946257)) (node (node (lf 12147925139) (lf 963886874261880867) (lf 12147925139) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 13422362688) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 140750776959046) (lf 1777753) (lf 1777753)) (lf 17248952545)) (node (node (lf 85837127663780156267462668) (lf 123154966773776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548469) (lf 1107970730551590934) (lf 1548469) (lf 1548469)) (node (lf 12987084341976450695256) (lf 9445777908613570691140) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3408175))) (node (node (node (lf 11208351879) (lf 3408241) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160359) (lf 1008893184392560670) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485861384) (lf 9445615746041636225032) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 108807456308923179341512744)) (node (node (lf 9961448974183116652550) (lf 11275624488) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174653609) (lf 8855446056262632734764) (lf 16174653609) (lf 16174653609)) (node (lf 48933972254741) (lf 7231862349700968775702) (lf 48933972254741) (lf 48933972254741)) (lf 17248952557)) (node (node (lf 47830836371475) (lf 16107044931) (lf 47830836371475) (lf 47830836371475)) (node (lf 100617327796375) (lf 123159664394326) (lf 100617327796375) (lf 100617327796375)) (node (lf 778333) (lf 140753058660456) (lf 778333) (lf 778333)) (lf 3178761)) (node (node (lf 999903581552459918) (lf 7822176177757792567324) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 17181139072) (lf 12819292319) (lf 12819292319)) (lf 106994141370981130044981282) (lf 3408193))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 155653) (lf 155653)) (node (lf 417827) (lf 7379472334386467536924) (lf 417827) (lf 417827)) (node (lf 11806492703664705601592) (lf 1071946881670430756) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1876131)) (node (node (lf 7305658333200028598407) (lf 3277173) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128105521160357) (lf 7896161313535881281566) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502125705) (lf 972852292208951304) (lf 119310502125705) (lf 119310502125705)) (lf 132506789388457)) (node (node (lf 87420906365063) (lf 900814488306286627) (lf 87420906365063) (lf 87420906365063)) (node (lf 1080959579624636560) (lf 819750793988456494) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 102762974726248130400632852) (lf 9076680872263355498518) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986896947)) (node (node (lf 10256777044238822162438) (lf 702640711002193936) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651925158) (lf 698139315229851656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 614427) (lf 135255903092846) (lf 614427) (lf 614427)) (lf 3326217))) (node (node (node (lf 1597575) (lf 3490125) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 8855247889082935050268) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 127553751547984) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852630117)) (node (node (lf 13490004101) (lf 783705503086960656) (lf 13490004101) (lf 13490004101)) (node (lf 24741897609229) (lf 98967321215016) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663115) (lf 101164465455116) (lf 1663115) (lf 1663115)) (lf 7584194661)) (node (node (lf 44531361898505) (lf 98966985769012) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308920467) (lf 123156980039726) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834291348) (lf 118758396592166) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1103514964915290292)) (node (node (lf 10134659209) (lf 7822194185559232315408) (lf 10134659209) (lf 10134659209)) (node (lf 516157) (lf 882790748511567884) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 9002893903664964468772) (lf 6510321693) (lf 6510321693)) (lf 3473693))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360903) (lf 123155772080156) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 90169080578056) (lf 118210990497927) (lf 118210990497927)) (lf 1892455)) (node (node (lf 1140957189) (lf 954870333855924252) (lf 1140957189) (lf 1140957189)) (node (lf 15906218125) (lf 8855401018067335692328) (lf 15906218125) (lf 15906218125)) (node (lf 16040845455) (lf 129751902421006) (lf 16040845455) (lf 16040845455)) (lf 7449960495)) (node (node (lf 14161207443) (lf 123156241842240) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 954863182198341686) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164807) (lf 118760409858116) (lf 135804116164807) (lf 135804116164807)) (lf 140753327849660)) (node (node (lf 1269787) (lf 100065222246416) (lf 1269787) (lf 1269787)) (node (lf 1466523) (lf 972862741596012564) (lf 1466523) (lf 1466523)) (node (lf 778271) (lf 8781695115361749106744) (lf 778271) (lf 778271)) (lf 3227943))) (node (node (node (lf 1543626759) (lf 3228009) (lf 1543626759) (lf 1543626759)) (node (lf 57727112224777) (lf 8855220868584682405918) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 6789149491433807593480) (lf 57729259986953) (lf 57729259986953)) (lf 16040911047)) (node (node (lf 774704907479523466) (lf 1080953531370700830) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040583343) (lf 963864884029161516) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192721) (lf 8560172037099036901396) (lf 62128917192721) (lf 62128917192721)) (lf 13577380161132323242088)) (node (node (lf 12147990677) (lf 14227767363) (lf 12147990677) (lf 12147990677)) (node (lf 65424767508519) (lf 15033172032) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549287205854937160) (lf 16375513168) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3219847)) (node (node (lf 990895282651873428) (lf 6715326497336932417564) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592311) (lf 13154607172) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474265) (lf 1107994367903793222) (lf 141302345474265) (lf 141302345474265)) (lf 3473717)))) (node (node (node (node (lf 548871) (lf 3342661) (lf 548871) (lf 548871)) (node (lf 1466531) (lf 94568469331996) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 1153012774474874918) (lf 565315) (lf 565315)) (lf 1892515)) (node (node (lf 40134926016521) (lf 3342711) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560118005452542083208) (lf 131951999451166) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595131529) (lf 1107960283043332104) (lf 128106595131529) (lf 128106595131529)) (lf 1080992019110461608)) (node (node (lf 11745239183) (lf 1008913530458210348) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 100067235512366) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 108862657576996) (lf 117112149942421) (lf 117112149942421)) (lf 16443662515)) (node (node (lf 14429642899) (lf 6346391609265000529936) (lf 14429642899) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 747682759421771784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 6789149506826970382372) (lf 1810635) (lf 1810635)) (lf 3326223))) (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855906) (lf 100066027552796) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 954873085387358340) (lf 1108013062084804712) (lf 954873085387358340) (lf 954873085387358340)) (lf 7852564517)) (node (node (lf 7379454313395251101828) (lf 1080971122617221136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11068316684945203691532) (lf 100066832859176) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5436383245) (lf 118756651761676) (lf 5436383245) (lf 5436383245)) (lf 132507057873069)) (node (node (lf 1225023080250834952) (lf 12080144436) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 31339638579221) (lf 100067638165556) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106488855) (lf 135251071254566) (lf 48934106488855) (lf 48934106488855)) (lf 7986667575)) (node (node (lf 14563860617) (lf 7822203192758487072784) (lf 14563860617) (lf 14563860617)) (node (lf 516139) (lf 1098963530625744908) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 9002902910864219226148) (lf 15101305045) (lf 15101305045)) (lf 3408159))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 7822176178857304195102) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503777927) (lf 108860778528776) (lf 15503777927) (lf 15503777927)) (lf 7047274535)) (node (node (lf 1946263557) (lf 10940022812) (lf 1946263557) (lf 1946263557)) (node (lf 25841409253391) (lf 7822203208151649861676) (lf 25841409253391) (lf 25841409253391)) (node (lf 130856783528078) (lf 7969732108252646506510) (lf 130856783528078) (lf 130856783528078)) (lf 16175194343)) (node (node (lf 46731190509587) (lf 1335360) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025317) (lf 7896161326730020814902) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 135253084520516) (lf 135804116066455) (lf 135804116066455)) (lf 1720445433782452286)) (node (node (lf 1302683) (lf 7822320286348798918672) (lf 1302683) (lf 1302683)) (node (lf 4362575917) (lf 1107970730417373204) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 972885277557784644) (lf 14967038111) (lf 14967038111)) (lf 3457321))) (node (node (node (lf 4764917767) (lf 3244397) (lf 4764917767) (lf 4764917767)) (node (lf 11342766245) (lf 8264952079822667284510) (lf 11342766245) (lf 11342766245)) (node (lf 57730333745221) (lf 8560036922513145774088) (lf 57730333745221) (lf 57730333745221)) (lf 15503777959)) (node (node (lf 17043571204107) (lf 774711505823563816) (lf 17043571204107) (lf 17043571204107)) (node (lf 11745468585) (lf 8855337969871575646252) (lf 11745468585) (lf 11745468585)) (node (lf 14430150867) (lf 90170020102166) (lf 14430150867) (lf 14430150867)) (lf 141303419363565)) (node (node (lf 14295670933) (lf 14362001475) (lf 14295670933) (lf 14295670933)) (node (lf 93696104730989123407855638) (lf 8855401035659521736776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384981) (lf 129756868477016) (lf 14564384981) (lf 14564384981)) (lf 3318163)) (node (node (lf 10551960982613777399830) (lf 8264852999531353325596) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 15570526312) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668568) (lf 1153049056546455632) (lf 140752589668568) (lf 140752589668568)) (lf 3359035)))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 1106053) (lf 1106053)) (node (lf 29140078338053) (lf 8264925057125391384604) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 107762542051396) (lf 1614019) (lf 1614019)) (lf 1990851)) (node (node (lf 9740205152082650513412) (lf 3416479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7181017131) (lf 7895981175048344272936) (lf 7181017131) (lf 7181017131)) (node (lf 1044945627757707400) (lf 9445777875628221857800) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1080992018976014504)) (node (node (lf 96217938911367) (lf 11543273516) (lf 96217938911367) (lf 96217938911367)) (node (lf 3691405331) (lf 1008901980485582894) (lf 3691405331) (lf 3691405331)) (node (lf 134704738771093) (lf 129753378816036) (lf 134704738771093) (lf 134704738771093)) (lf 1675403390463279188)) (node (node (lf 12282159239) (lf 86871082516496) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558569) (lf 972862740790706184) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826971) (lf 7231952429390097743908) (lf 1826971) (lf 1826971)) (lf 3178773))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 1080949679992602652) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 76974940848136) (lf 1630279) (lf 1630279)) (lf 15638241477)) (node (node (lf 9597722763) (lf 13087408144) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865973856010252) (lf 1080956277062369320) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12249124497688330010636) (lf 134149814779916) (lf 12249124497688330010636) (lf 12249124497688330010636)) (lf 16175177901)) (node (node (lf 9731940489) (lf 1008906383028650038) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864357) (lf 7822320306140008218676) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151174) (lf 118759604551736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 135805928259766)) (node (node (lf 14564139157) (lf 810727102059282448) (lf 14564139157) (lf 14564139157)) (node (lf 1564861) (lf 738675560569667598) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 8781695104366632828964) (lf 14832803997) (lf 14832803997)) (lf 3522847))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174565) (lf 6641602572536254922782) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964805) (lf 129751499767816) (lf 48933166964805) (lf 48933166964805)) (lf 7986798663)) (node (node (lf 95118293049483) (lf 783715955963707422) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328850567594852390) (lf 8264952087519248678956) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7583965257) (lf 140747421515796) (lf 7583965257) (lf 7583965257)) (lf 1080995317913796782)) (node (node (lf 10182981046450943836164) (lf 13423108168) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002857885867424759972) (lf 123157516910646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 127556637229126) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8657969217)) (node (node (lf 10478020865789331144716) (lf 109960827043856) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 972862741730230294) (lf 4094009373) (lf 4094009373)) (node (lf 70925010280529) (lf 1107993268392165444) (lf 70925010280529) (lf 70925010280529)) (lf 3457325))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 12416524455) (lf 100066161770526) (lf 12416524455) (lf 12416524455)) (node (lf 48933703852041) (lf 7969876220142187741192) (lf 48933703852041) (lf 48933703852041)) (lf 62129453998121)) (node (node (lf 25840603766799) (lf 900812289283219496) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174669993) (lf 116559775957036) (lf 16174669993) (lf 16174669993)) (node (lf 8929188018558074372242) (lf 140747555733526) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17248952559)) (node (node (lf 7822230220957683957892) (lf 15033172035) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 117661971955796) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368585) (lf 129757942218856) (lf 14564368585) (lf 14564368585)) (lf 3482023)) (node (node (lf 855771350710796430) (lf 6715371533333206204444) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516143) (lf 16375832692) (lf 516143) (lf 516143)) (lf 942183) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1597573) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 7379508363183486566428) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5704851525) (lf 1098986071620747332) (lf 5704851525) (lf 5704851525)) (lf 7315726437)) (node (node (lf 11342520455) (lf 3441023) (lf 11342520455) (lf 11342520455)) (node (lf 11745452171) (lf 7895990182247599030312) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 82472767504396) (lf 1663051) (lf 1663051)) (lf 16040960235)) (node (node (lf 6420178585566483398790) (lf 1008901984982138926) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12148170899) (lf 7896161322331974303790) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 140748495257636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16443662517)) (node (node (lf 100615985488007) (lf 8264898028930557345808) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639157) (lf 1107970729612066824) (lf 12416639157) (lf 12416639157)) (node (lf 999920077649821850) (lf 9076626836764408348708) (lf 999920077649821850) (lf 999920077649821850)) (lf 3326231))) (node (node (node (lf 2483134469) (lf 3178841) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 7896161312436369653788) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 666607517010395144) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906676901)) (node (node (lf 13624270987) (lf 783715955829489692) (lf 13624270987) (lf 13624270987)) (node (lf 12684992677) (lf 8265042157312772997160) (lf 12684992677) (lf 12684992677)) (node (lf 16040681671) (lf 82472901722126) (lf 16040681671) (lf 16040681671)) (lf 7584211051)) (node (node (lf 5570224147) (lf 13087719478) (lf 5570224147) (lf 5570224147)) (node (lf 93091568025198314593337364) (lf 117659824472116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 135252279214136) (lf 119311441748167) (lf 119311441748167)) (lf 17248985309)) (node (node (lf 118759605059732) (lf 98965710602256) (lf 118759605059732) (lf 118759605059732)) (node (lf 1564851) (lf 1098963530759962638) (lf 1564851) (lf 1564851)) (node (lf 794719) (lf 891803991053746214) (lf 794719) (lf 794719)) (lf 3260709))) (node (node (node (lf 1006706695) (lf 3309923) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999399) (lf 94568603549726) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874311) (lf 6125057697579801018376) (lf 57729796874311) (lf 57729796874311)) (lf 16577798375)) (node (node (lf 95118293049477) (lf 900806791725080606) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 7822239236948668891180) (lf 12819226791) (lf 12819226791)) (node (lf 7583965201) (lf 9076536755975767752724) (lf 7583965201) (lf 7583965201)) (lf 62129856913489)) (node (node (lf 14295408787) (lf 963886874261880899) (lf 14295408787) (lf 14295408787)) (node (lf 9002857885867424645268) (lf 963886874261880896) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 14496235600) (lf 53332287348821) (lf 53332287348821)) (lf 17248944352)) (node (node (lf 103914386137229) (lf 131951059927056) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 11006148635) (lf 12684992669) (lf 12684992669)) (node (lf 12987084341976450695248) (lf 972886377069412422) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3457327))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 12416524453) (lf 1080950779504230430) (lf 12416524453) (lf 12416524453)) (node (lf 119310502125765) (lf 891787498379329544) (lf 119310502125765) (lf 119310502125765)) (lf 13282128667113555558440)) (node (node (lf 9961448981879765196810) (lf 783720904101576748) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16174653585) (lf 123156845821996) (lf 16174653585) (lf 16174653585)) (node (lf 64327403610133) (lf 7305649325995941199894) (lf 64327403610133) (lf 64327403610133)) (lf 17248952553)) (node (node (lf 47830836371463) (lf 5829873768000938803216) (lf 47830836371463) (lf 47830836371463)) (node (lf 135801968418983) (lf 131955757547606) (lf 135801968418983) (lf 135801968418983)) (node (lf 761931) (lf 130857722298476) (lf 761931) (lf 761931)) (lf 3211529)) (node (node (lf 8191210140077751713934) (lf 8264898035527627112476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 747687708499165220) (lf 12819226783) (lf 12819226783)) (lf 1892581) (lf 3473729))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 90119) (lf 90119)) (node (lf 1351843) (lf 7895981168451274506268) (lf 1351843) (lf 1351843)) (node (lf 1441222253865320508) (lf 828753601303609382) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 1925351)) (node (node (lf 1122313) (lf 3309941) (lf 1122313) (lf 1122313)) (node (lf 12416524425) (lf 116558836432926) (lf 12416524425) (lf 12416524425)) (node (lf 128106595147913) (lf 1044909887320621064) (lf 128106595147913) (lf 128106595147913)) (lf 128108474212521)) (node (node (lf 9731956871) (lf 900814488306475052) (lf 9731956871) (lf 9731956871)) (node (lf 131953073684624) (lf 7822239238048180518958) (lf 131953073684624) (lf 131953073684624)) (node (lf 102762974726246480931749908) (lf 91270471270436) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 13651122103080490516530)) (node (node (lf 10256777044239291965446) (lf 7379400270195359711248) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651925142) (lf 698140414741495816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955020955674) (lf 140753461313646) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3162383))) (node (node (node (lf 1204363) (lf 3178833) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 98966515908636) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 1044953871208480856) (lf 117111478853765) (lf 117111478853765)) (lf 7315693637)) (node (node (lf 11342585993) (lf 79169334018064) (lf 11342585993) (lf 11342585993)) (node (lf 59926403964965) (lf 7379517376979811090472) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436432453) (lf 107761535320076) (lf 5436432453) (lf 5436432453)) (lf 7584194605)) (node (node (lf 44531361882121) (lf 954862082686738484) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929043885775664726162) (lf 131953073193006) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 127554489745446) (lf 1761367) (lf 1761367)) (lf 2023543)) (node (node (lf 12416376981) (lf 8264916043329066860560) (lf 12416376981) (lf 12416376981)) (node (lf 499763) (lf 85221547048972) (lf 499763) (lf 499763)) (node (lf 761941) (lf 9076680879959936892964) (lf 761941) (lf 761941)) (lf 3490077))) (node (node (node (lf 10000343173) (lf 3440987) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 131951865233436) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007083520135) (lf 91268592222216) (lf 127007083520135) (lf 127007083520135)) (lf 7449944167)) (node (node (lf 24740957921293) (lf 963856087935901724) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 117659019165736) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783528134) (lf 130851414065166) (lf 130856783528134) (lf 130856783528134)) (lf 7449927727)) (node (node (lf 7748434236364146507923) (lf 131952334995520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 963870381587300406) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211661586583) (lf 127556503011396) (lf 118211661586583) (lf 118211661586583)) (lf 134156258083004)) (node (node (lf 237595) (lf 900799095143661584) (lf 237595) (lf 237595)) (node (lf 855787295240175770) (lf 1044920335634071572) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843423) (lf 891820483728162884) (lf 1843423) (lf 1843423)) (lf 3260711))) (node (node (node (lf 2617368583) (lf 3260777) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999369) (lf 95668115193886) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852101) (lf 7305658325498614562824) (lf 48933703852101) (lf 48933703852101)) (lf 16040911015)) (node (node (lf 774704907278172292) (lf 1080950779504255006) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040452239) (lf 1008900880973955116) (lf 16040452239) (lf 16040452239)) (node (lf 12396716473473078722576) (lf 891794095449096212) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 13577380161132323242064)) (node (node (lf 14295474325) (lf 14228676692) (lf 14295474325) (lf 14295474325)) (node (lf 65424767508503) (lf 16107044928) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549291054346977352) (lf 16509747280) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3227907)) (node (node (lf 990895282651873420) (lf 711654507326717980) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592303) (lf 13288824902) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095064) (lf 8560262136579375169606) (lf 123709958095064) (lf 123709958095064)) (lf 3424567)))) (node (node (node (node (lf 155659) (lf 3162439) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 6715398554930970476572) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 1044936279022436408) (lf 581699) (lf 581699)) (lf 1990891)) (node (node (lf 9740061023700435124228) (lf 3449251) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 6715389554328785485864) (lf 1400875) (lf 1400875)) (node (lf 128107668906121) (lf 1152996279988125704) (lf 128107668906121) (lf 128107668906121)) (lf 8855486620552901755048)) (node (node (lf 96217938911371) (lf 1080958479508570156) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691421747) (lf 900815587818078254) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237829) (lf 11006509092) (lf 121510599237829) (lf 121510599237829)) (lf 16577880275)) (node (node (lf 10671546503) (lf 6715326490739862650896) (lf 10671546503) (lf 10671546503)) (node (lf 1515577) (lf 828747552714588168) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 7305658340891777351716) (lf 1810587) (lf 1810587)) (lf 3408145))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 954848888547180572) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 1153049058358591592) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 6778560549)) (node (node (lf 1138699) (lf 9663963152) (lf 1138699) (lf 1138699)) (node (lf 11068532865973856059428) (lf 900812289283194920) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7315529741) (lf 127552744914956) (lf 7315529741) (lf 7315529741)) (lf 15906726061)) (node (node (lf 79724190736521) (lf 13087703092) (lf 79724190736521) (lf 79724190736521)) (node (lf 29140480991253) (lf 963869282075672628) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254295) (lf 140748629475366) (lf 65426915254295) (lf 65426915254295)) (lf 13798700558169410289718)) (node (node (lf 14564139159) (lf 8855220860888101011472) (lf 14564139159) (lf 14564139159)) (node (lf 516123) (lf 1107970729880502284) (lf 516123) (lf 516123)) (node (lf 1843421) (lf 8560262117887677497380) (lf 1843421) (lf 1843421)) (lf 3440927))) (node (node (node (lf 11074117765) (lf 3375457) (lf 11074117765) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 8855193846986918133790) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 9127460872) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7986864231)) (node (node (lf 3020136461) (lf 10469531676) (lf 3020136461) (lf 3020136461)) (node (lf 61026049810447) (lf 8264925065921484406828) (lf 61026049810447) (lf 61026049810447)) (node (lf 130856783495310) (lf 90169885884436) (lf 130856783495310) (lf 130856783495310)) (lf 16175194287)) (node (node (lf 46732801122323) (lf 548928) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702591025301) (lf 116560447045686) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 140750642741316) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1720439936224313406)) (node (node (lf 1269907) (lf 7896107262643771342864) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 10403102742) (lf 4362575901) (lf 4362575901)) (node (lf 1826975) (lf 1044942872669454404) (lf 1826975) (lf 1826975)) (lf 3375405))) (node (node (node (lf 4765048839) (lf 3162479) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335525) (lf 8855247890182446678046) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166948361) (lf 8560117987306438590472) (lf 48933166948361) (lf 48933166948361)) (lf 9076870068535266164902)) (node (node (lf 25839664226315) (lf 783718705078321192) (lf 25839664226315) (lf 25839664226315)) (node (lf 11745468561) (lf 109962706092076) (lf 11745468561) (lf 11745468561)) (node (lf 14295916691) (lf 108861718052886) (lf 14295916691) (lf 14295916691)) (lf 16175194349)) (node (node (lf 99516339626117) (lf 14362894422) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 117661166649416) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272279) (lf 130856380121176) (lf 15101272279) (lf 15101272279)) (lf 3326211)) (node (node (lf 10551960982613777399822) (lf 86871887822876) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 15838961772) (lf 4228309023) (lf 4228309023)) (lf 140752589652184) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 8855220867485170778140) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 972885282054144068) (lf 1630403) (lf 1630403)) (lf 1990819)) (node (node (lf 9740205152083120300038) (lf 3359103) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11745468587) (lf 94569274638376) (lf 11745468587) (lf 11745468587)) (node (lf 8560262138234951729288) (lf 78074720927756) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1925227)) (node (node (lf 10671480967) (lf 13087637548) (lf 10671480967) (lf 10671480967)) (node (lf 7717969971) (lf 11677466670) (lf 7717969971) (lf 7717969971)) (node (lf 134705007206597) (lf 130852890460196) (lf 134705007206597) (lf 134705007206597)) (lf 1675403390463279156)) (node (node (lf 14429642887) (lf 756683906530738192) (lf 14429642887) (lf 14429642887)) (node (lf 35737953542185) (lf 1044920334828765192) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728715) (lf 7305739405685070168100) (lf 1728715) (lf 1728715)) (lf 3277077))) (node (node (node (lf 2483101701) (lf 3408215) (lf 2483101701) (lf 2483101701)) (node (lf 30239724216359) (lf 10469507100) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736550504451858498) (lf 78074452492296) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 15638241445)) (node (node (lf 11476770955) (lf 734173611149213724) (lf 11476770955) (lf 11476770955)) (node (lf 11611234469) (lf 11274813480) (lf 11611234469) (lf 11611234469)) (node (lf 12249124504285802479628) (lf 135249326424076) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 15906676909)) (node (node (lf 79724123619464) (lf 1008906378532118582) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864341) (lf 109963242962996) (lf 64325255864341) (lf 64325255864341)) (node (lf 103366625961301253300994070) (lf 127555697705016) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 135805928128694)) (node (node (lf 14564139145) (lf 7379508356586416799760) (lf 14564139145) (lf 14564139145)) (node (lf 1548467) (lf 882790748645785614) (lf 1548467) (lf 1548467)) (node (lf 1810589) (lf 9076843009546522525732) (lf 1810589) (lf 1810589)) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 774706001621647390) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 130851011411976) (lf 57729259987013) (lf 57729259987013)) (lf 7986798631)) (node (node (lf 86321394720901) (lf 810737553727979550) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328850567594852366) (lf 8855247897879028072492) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436416017) (lf 6789140490831622602772) (lf 5436416017) (lf 5436416017)) (lf 1974385)) (node (node (lf 10182981059645083369476) (lf 13422362691) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002857885867424759956) (lf 131953610063926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 129755660517446) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8657838145)) (node (node (lf 10478164998020038606868) (lf 116557896908816) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058221) (lf 1044920335768289302) (lf 12685058221) (lf 12685058221)) (node (lf 106390194929471084095537232) (lf 1153029265336959044) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3506477))) (node (node (node (lf 13355786375) (lf 3342703) (lf 13355786375) (lf 13355786375)) (node (lf 11342766217) (lf 900806791725056030) (lf 11342766217) (lf 11342766217)) (node (lf 57729796874249) (lf 8560172030501967134728) (lf 57729796874249) (lf 57729796874249)) (lf 13282160193960349040712)) (node (node (lf 25840603750411) (lf 1008898686447255592) (lf 25840603750411) (lf 25840603750411)) (node (lf 16174669969) (lf 8855401020266358947884) (lf 16174669969) (lf 16174669969)) (node (lf 1744981) (lf 6125057705276382412822) (lf 1744981) (lf 1744981)) (lf 141303419347177)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 123159530176596) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272265) (lf 130857453863016) (lf 15101272265) (lf 15101272265)) (lf 3514795)) (node (node (lf 999886538786652302) (lf 756690503600504860) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516127) (lf 16509747227) (lf 516127) (lf 516127)) (lf 843843) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 99517413531813) (lf 7822230220953321111580) (lf 99517413531813) (lf 99517413531813)) (node (lf 6778691653) (lf 1107993270875504708) (lf 6778691653) (lf 6778691653)) (lf 7852597349)) (node (node (lf 13490004103) (lf 3473791) (lf 13490004103) (lf 13490004103)) (node (lf 15772016811) (lf 95668786282536) (lf 15772016811) (lf 15772016811)) (node (lf 876619) (lf 7231799293808627335180) (lf 876619) (lf 876619)) (lf 1071986469458493610)) (node (node (lf 1187857) (lf 1080959579020197934) (lf 1187857) (lf 1187857)) (node (lf 16308936883) (lf 116559910174766) (lf 16308936883) (lf 16308936883)) (node (lf 8117540287063797563540) (lf 101166210285606) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443547861)) (node (node (lf 118208171532423) (lf 92368640737296) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639145) (lf 1153006725885853704) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 7305793448880598712356) (lf 1810525) (lf 1810525)) (lf 3375389))) (node (node (node (lf 2483200005) (lf 3277145) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 116558702215196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430052551) (lf 8559955857719852957704) (lf 14430052551) (lf 14430052551)) (lf 16443547845)) (node (node (lf 7453250302387237781643) (lf 89620667170844) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611185293) (lf 109962437656616) (lf 11611185293) (lf 11611185293)) (node (lf 13624729743) (lf 90169483231246) (lf 13624729743) (lf 13624729743)) (lf 62129856929839)) (node (node (lf 10134659219) (lf 109955995164736) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 8855446060660679245876) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748119) (lf 140749837434936) (lf 119311441748119) (lf 119311441748119)) (lf 140753864851676)) (node (node (lf 972878684649324680) (lf 819734301314039824) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564843) (lf 698140415546802196) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 8560262118987189125158) (lf 6510338079) (lf 6510338079)) (lf 3309861))) (node (node (node (lf 1543577607) (lf 3342691) (lf 1543577607) (lf 1543577607)) (node (lf 57727112241161) (lf 783713200876404766) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 6789140484234552836104) (lf 44535120453641) (lf 44535120453641)) (lf 15638257863)) (node (node (lf 6346382602072256233604) (lf 954849988058832926) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745419407) (lf 7896026213243641315372) (lf 11745419407) (lf 11745419407)) (node (lf 62128917192777) (lf 828743700665794580) (lf 62128917192777) (lf 62128917192777)) (lf 70926084202577)) (node (node (lf 99516339626131) (lf 1008922871206674499) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 14227767360) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 15570108496) (lf 48934106603593) (lf 48934106603593)) (lf 3162371)) (node (node (lf 121506572181645) (lf 6346391615862070296604) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548461) (lf 11007123492) (lf 1548461) (lf 1548461)) (node (lf 12987084341976450662480) (lf 1044943972181082182) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3277107))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 11342749833) (lf 10603724830) (lf 11342749833) (lf 11342749833)) (node (lf 128106595147973) (lf 7969885227341442498568) (lf 128106595147973) (lf 128106595147973)) (lf 13282160193960348811304)) (node (node (lf 9961448981879765196806) (lf 810742501865848876) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16174620817) (lf 131952938975276) (lf 16174620817) (lf 16174620817)) (node (lf 64327135043605) (lf 8560027923010472411158) (lf 64327135043605) (lf 64327135043605)) (lf 1153054011731837160)) (node (node (lf 47832447049751) (lf 6198808649475800924176) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322663) (lf 131956428636256) (lf 135802505322663) (lf 135802505322663)) (node (lf 778323) (lf 135255768875116) (lf 778323) (lf 778323)) (lf 3227913)) (node (node (lf 303139) (lf 92369446043676) (lf 303139) (lf 303139)) (node (lf 105015575691422) (lf 828752501791981604) (lf 105015575691422) (lf 105015575691422)) (lf 1925349) (lf 3506497))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 155655) (lf 155655)) (node (lf 1368227) (lf 8264916049926136627228) (lf 1368227) (lf 1368227)) (node (lf 1441222253865320504) (lf 1044926383417786406) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 1990887)) (node (node (lf 22541129293831) (lf 3252619) (lf 22541129293831) (lf 22541129293831)) (node (lf 15637881001) (lf 117658348077086) (lf 15637881001) (lf 15637881001)) (node (lf 128107668906181) (lf 1071931485487497224) (lf 128107668906181) (lf 128107668906181)) (lf 132506789159081)) (node (node (lf 96217938927759) (lf 963864884028997667) (lf 96217938927759) (lf 96217938927759)) (node (lf 131953073651856) (lf 7896026214343152943150) (lf 131953073651856) (lf 131953073651856)) (node (lf 119311307530437) (lf 101166076067876) (lf 119311307530437) (lf 119311307530437)) (lf 16577896691)) (node (node (lf 10671546515) (lf 85771570872336) (lf 10671546515) (lf 10671546515)) (node (lf 9076626847213796245654) (lf 10402988040) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 135256305746036) (lf 1827037) (lf 1827037)) (lf 3211535))) (node (node (node (lf 1335435) (lf 3244369) (lf 1335435) (lf 1335435)) (node (lf 125906229436549) (lf 819740898383806492) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907571875973) (lf 1071975468972752984) (lf 125907571875973) (lf 125907571875973)) (lf 7315693605)) (node (node (lf 13490069641) (lf 900799095143686160) (lf 13490069641) (lf 13490069641)) (node (lf 59927477723173) (lf 7822239234749645635624) (lf 59927477723173) (lf 59927477723173)) (node (lf 5033730061) (lf 108861046964236) (lf 5033730061) (lf 5033730061)) (lf 7315693613)) (node (node (lf 1225023080250851340) (lf 1008905283517022260) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1482805) (lf 819754092523339828) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 129753513033766) (lf 48934106587159) (lf 48934106587159)) (lf 7986896983)) (node (node (lf 14563860629) (lf 94567664025616) (lf 14563860629) (lf 14563860629)) (node (lf 499755) (lf 972862741059141644) (lf 499755) (lf 499755)) (node (lf 6241820701) (lf 7969885242734605287460) (lf 6241820701) (lf 6241820701)) (lf 3522845))) (node (node (node (lf 11074084997) (lf 3490139) (lf 11074084997) (lf 11074084997)) (node (lf 6715398561535624495238) (lf 6346436652957855711262) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503909063) (lf 101164197019656) (lf 15503909063) (lf 15503909063)) (lf 7986815079)) (node (node (lf 1946296333) (lf 1008895937198424092) (lf 1946296333) (lf 1946296333)) (node (lf 8707709974640019669132) (lf 123156577386536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122059348295822) (lf 135249460641806) (lf 122059348295822) (lf 122059348295822)) (lf 13503521126143666995246)) (node (node (lf 1220629) (lf 131954482479168) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 12214337590) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068487) (lf 129755526299716) (lf 135804653068487) (lf 135804653068487)) (lf 8658018415)) (node (node (lf 253979) (lf 954842291477413904) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 1071941933398343700) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 7969885260326791331908) (lf 15101321375) (lf 15101321375)) (lf 3309863))) (node (node (node (lf 4764852231) (lf 3309929) (lf 4764852231) (lf 4764852231)) (node (lf 10920724715757726105608) (lf 810734798640676894) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57729796874309) (lf 747672310303211528) (lf 57729796874309) (lf 57729796874309)) (lf 16577781959)) (node (node (lf 774704907479523460) (lf 10603749406) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 131403384938639) (lf 11543248940) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 1044916484390387732) (lf 5839167571) (lf 5839167571)) (lf 13577380161132188991568)) (node (node (lf 12147925125) (lf 14362001443) (lf 12147925125) (lf 12147925125)) (node (lf 65424633258007) (lf 116561655005256) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549291054346960968) (lf 17180917840) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3260675)) (node (node (lf 8117414155484147122316) (lf 7379409283991684235292) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 1269840) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942040) (lf 1044953867785797712) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178809)))) (node (node (node (node (lf 548883) (lf 3211591) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 783712101364776988) (lf 29140078370853) (lf 29140078370853)) (node (lf 614467) (lf 1071957876786708536) (lf 614467) (lf 614467)) (lf 1925315)) (node (node (lf 9740205138888510980100) (lf 3187075) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154485291) (lf 7379472340983537303592) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296258756) (lf 8560262102494514708488) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1049465172316979368)) (node (node (lf 10671480971) (lf 11543085091) (lf 10671480971) (lf 10671480971)) (node (lf 3557187603) (lf 954858784151830574) (lf 3557187603) (lf 3557187603)) (node (lf 134704738771141) (lf 118758262374436) (lf 134704738771141) (lf 134704738771141)) (lf 1108019665060905138)) (node (node (lf 12282224791) (lf 711647910256951312) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558581) (lf 882790748243132424) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 7969741127546529169444) (lf 1827027) (lf 1827027)) (lf 3457297))) (node (node (node (lf 1089541) (lf 3473749) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 963856087936139292) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 1099009161364930670) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906709733)) (node (node (lf 1006739467) (lf 10939924496) (lf 1006739467) (lf 1006739467)) (node (lf 11068532857727317475340) (lf 954855485616947240) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7315431437) (lf 129751768203276) (lf 7315431437) (lf 7315431437)) (lf 16175177957)) (node (node (lf 9731956877) (lf 100060054945846) (lf 9731956877) (lf 9731956877)) (node (lf 64324987412517) (lf 1008905279020466228) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003799) (lf 107764488110136) (lf 65426781003799) (lf 65426781003799)) (lf 135805189939383)) (node (node (lf 12416360585) (lf 95667175669776) (lf 12416360585) (lf 12416360585)) (node (lf 417835) (lf 698139315632504846) (lf 417835) (lf 417835)) (node (lf 15101304989) (lf 8781623046772594769956) (lf 15101304989) (lf 15101304989)) (lf 3473695))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 92369580261406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 118756383326216) (lf 1646665) (lf 1646665)) (lf 7449927751)) (node (node (lf 86321394720907) (lf 756694358199435294) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049777679) (lf 95669054717996) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978770662473870) (lf 9932767252) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16040943791)) (node (node (lf 46731190509573) (lf 1597504) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322458773) (lf 8265105215404137693238) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 13288210502) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105473)) (node (node (lf 1269899) (lf 8265042144118633463824) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 738675561106538518) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 1071964470836330564) (lf 1843297) (lf 1843297)) (lf 3391789))) (node (node (node (lf 9597689991) (lf 3211631) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 98966650126366) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 7305793433487435923464) (lf 57729259970569) (lf 57729259970569)) (lf 1908841)) (node (node (lf 17043571204103) (lf 819747502097350696) (lf 17043571204103) (lf 17043571204103)) (node (lf 16174669997) (lf 7896161321232462676012) (lf 16174669997) (lf 16174669997)) (node (lf 16309215443) (lf 10066984982) (lf 16309215443) (lf 16309215443)) (lf 141303419363561)) (node (node (lf 117108525670533) (lf 15033172003) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 123158724870216) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384969) (lf 135254426697816) (lf 14564384969) (lf 14564384969)) (lf 3350935)) (node (node (lf 105014031999119) (lf 6346436651858344083484) (lf 105014031999119) (lf 105014031999119)) (node (lf 516151) (lf 15972810779) (lf 516151) (lf 516151)) (lf 843877) (lf 3473723)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 95667980976156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663171) (lf 1044942876092203076) (lf 1663171) (lf 1663171)) (lf 8929278100447367282850)) (node (node (lf 9740205152083120300036) (lf 3383707) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11611234443) (lf 6715398561528040243240) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874296258696) (lf 81373255860236) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7449976939)) (node (node (lf 11745222791) (lf 810743601377476654) (lf 11745222791) (lf 11745222791)) (node (lf 92487031301390908245950482) (lf 7896107279136445759534) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330671253) (lf 134151425392676) (lf 121510330671253) (lf 121510330671253)) (lf 13724904574675183108148)) (node (node (lf 14429905047) (lf 7379454313390888255504) (lf 14429905047) (lf 14429905047)) (node (lf 1405154423445291048) (lf 1071941932593037320) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1728667) (lf 7969822192339821985828) (lf 1728667) (lf 1728667)) (lf 3162391))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 7896107269240841109532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027664485213765386246) (lf 7231790284410349322248) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16443613413)) (node (node (lf 13624254603) (lf 756694358065217564) (lf 13624254603) (lf 13624254603)) (node (lf 11611234445) (lf 7822320299542938452008) (lf 11611234445) (lf 11611234445)) (node (lf 12249124504285399777292) (lf 140746884644876) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 1080994218402152620)) (node (node (lf 1543675923) (lf 12214255651) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 116560312827956) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 129754720993336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 135805122822326)) (node (node (lf 101165137297544) (lf 8264952072126085890064) (lf 101165137297544) (lf 101165137297544)) (node (lf 1548459) (lf 972862741193359374) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 8560118003799113007142) (lf 1826911) (lf 1826911)) (lf 3195173))) (node (node (node (lf 7231862348606289805445) (lf 3539297) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241189) (lf 7822194193255813709854) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 135249057988616) (lf 40136939708425) (lf 40136939708425)) (lf 6912794663)) (node (node (lf 95117487743109) (lf 89620801388574) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745452199) (lf 98967589650476) (lf 11745452199) (lf 11745452199)) (node (lf 7584096337) (lf 7305649324896429572116) (lf 7584096337) (lf 7584096337)) (lf 62129856946281)) (node (node (lf 10537312403) (lf 13423370312) (lf 10537312403) (lf 10537312403)) (node (lf 9002839869819446395028) (lf 954873077803057216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 135253218738246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926084087873)) (node (node (lf 10478164998020038606860) (lf 117657408552976) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058205) (lf 1098963531296833558) (lf 12685058205) (lf 12685058205)) (node (lf 12986944728738600517712) (lf 8560262135479863541828) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359023))) (node (node (node (lf 10134610055) (lf 3375473) (lf 10134610055) (lf 10134610055)) (node (lf 15637749927) (lf 963857187447767070) (lf 15637749927) (lf 15637749927)) (node (lf 57730333745161) (lf 9002893888271801679880) (lf 57730333745161) (lf 57730333745161)) (lf 13282160193960349040680)) (node (node (lf 25840603750407) (lf 1080956280485314600) (lf 25840603750407) (lf 25840603750407)) (node (lf 11611218065) (lf 117659287601196) (lf 11611218065) (lf 11611218065)) (node (lf 64327403610181) (lf 6789140491931134230550) (lf 64327403610181) (lf 64327403610181)) (lf 16175177961)) (node (node (lf 30238650327059) (lf 16107462768) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669463) (lf 131955623329876) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008925627905638600) (lf 135255500439656) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3547567)) (node (node (lf 999903581552459926) (lf 7379454319987958022172) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 16510050422) (lf 12819292335) (lf 12819292335)) (lf 942147) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 7896017197248293535772) (lf 99517145063557) (lf 99517145063557)) (node (lf 5704818693) (lf 972886381565771846) (lf 5704818693) (lf 5704818693)) (lf 7047258181)) (node (node (lf 9731907717) (lf 3506559) (lf 9731907717) (lf 9731907717)) (node (lf 8633859947400709554314) (lf 810740296198815784) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 614411) (lf 90169349013516) (lf 614411) (lf 614411)) (lf 1941613)) (node (node (lf 9346855575561) (lf 11677319203) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388627) (lf 117659421818926) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 107763280150566) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443547829)) (node (node (lf 118209782210711) (lf 774698305040252944) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622761) (lf 698139315498287116) (lf 12416622761) (lf 12416622761)) (node (lf 6510321749) (lf 7969876235535350530084) (lf 6510321749) (lf 6510321749)) (lf 3391773))) (node (node (node (lf 4630683653) (lf 3342681) (lf 4630683653) (lf 4630683653)) (node (lf 100617059377319) (lf 117658213859356) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503794375) (lf 6124994647185017716744) (lf 15503794375) (lf 15503794375)) (lf 16443547813)) (node (node (lf 1155085) (lf 900805692213452828) (lf 1155085) (lf 1155085)) (node (lf 15906218149) (lf 7896161319033439420456) (lf 15906218149) (lf 15906218149)) (node (lf 14966907023) (lf 9530114062) (lf 14966907023) (lf 14966907023)) (lf 7584211047)) (node (node (lf 12013707411) (lf 116553870237760) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 123157382692916) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 108864805060676) (lf 122610110881991) (lf 122610110881991)) (lf 140753864851644)) (node (node (lf 118759605059720) (lf 7379517363785671557136) (lf 118759605059720) (lf 118759605059720)) (node (lf 1564827) (lf 10403086356) (lf 1564827) (lf 1564827)) (node (lf 778327) (lf 7969876246530466807864) (lf 778327) (lf 778327)) (lf 3326245))) (node (node (node (lf 2617319431) (lf 3178857) (lf 2617319431) (lf 2617319431)) (node (lf 31338833158153) (lf 7379481342685233922078) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745223) (lf 7969732104954111623176) (lf 57730333745223) (lf 57730333745223)) (lf 15638257831)) (node (node (lf 702640716170477700) (lf 963857187447529502) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452263) (lf 100067101294636) (lf 16040452263) (lf 16040452263)) (node (lf 53331750363153) (lf 7305793440084505690132) (lf 53331750363153) (lf 53331750363153)) (lf 62129722695761)) (node (node (lf 117108525670547) (lf 1080980466318344259) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772796967) (lf 14362001472) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348809) (lf 15838576720) (lf 53332287348809) (lf 53332287348809)) (lf 3187075)) (node (node (lf 846763051944411276) (lf 6420178592157042720796) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548445) (lf 11141341222) (lf 1548445) (lf 1548445)) (node (lf 12987084341976316444752) (lf 1071965570347958342) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 3391797))) (node (node (node (lf 13355901063) (lf 3359091) (lf 13355901063) (lf 13355901063)) (node (lf 15637749925) (lf 7896107270340352737310) (lf 15637749925) (lf 15637749925)) (node (lf 110514274869385) (lf 8560181037701221892104) (lf 110514274869385) (lf 110514274869385)) (lf 13282160193960214593576)) (node (node (lf 87420906365067) (lf 94568939257900) (lf 87420906365067) (lf 87420906365067)) (node (lf 95669055717520) (lf 810743594733699118) (lf 95669055717520) (lf 95669055717520)) (node (lf 102762974726248130400632900) (lf 9076536757075279380502) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1990771)) (node (node (lf 10256632915856606773254) (lf 6346382602065745772560) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135801968320663) (lf 698134917183275016) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 140753327095916) (lf 778315) (lf 778315)) (lf 3260681)) (node (node (lf 319523) (lf 6641602571436743295004) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 882795697320525860) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990885) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p26760 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x224623e868c91171fd44454859912221642fc4809840e09323b5c76b10113bee402808e9d2f3bec04740978caa3a5a04ac0950002025a785c47d0d110dd61ba824c9e13102c01b84229dff104c77f45498a92166a783c6f10d213a1e3cf87aa900b3a1c4024f05806e3b92781c1ff0caa0da411d4eff80a63bfa780c1ff0cae08ea044c65f01113bfe243842e9dfb205477782389df71e0c77cc7f5102e3a4277bc40d0ca614a421d4ef585be3972779c8670cf521a643487c89d9b0d8419a87c11d993bc600980230c7a143c21742c185820adc1e24eef90961f1a776c2c301c13bae30d867a9dd319ec773ce7710bd3b96205862909ee108a2aac40d102610da2a9c5530b1e1552771c56b09d61542770c4f908453b7e205806b08aa14c476f8ee1030539fe31e850f1cfd38562098e1490d31fd443486769dc30d6c4094edf8ca614c421d4edd9d72018476dc8671db3024c3c0c84b0f010e26333807508990e1e1c383bb071104b6021812d0e6d3b5e318868e9ce307f47384ecd83fe3b3276ac1ff06c6096c11d8e850cf93b4e3e18789910e1e22768c54108993b3e0ff825904723a240494ecd8c9601a411d47c583fe04dc1b0823b03061f141adc8730f3105c610f817106af0d6c1da83569d97071c2dd83f50e9238040f54ec98b9210f42a64e3b810238ea763c1910b961542762c5c50bd13b0e7618ec51a22097c69a4ec584c609946834ec398a2311c1308c429d83081402682289d7f0f9c2de8e689d7b16b43ac85e88fa721f43e94ebb899a131405d811a9d73192433d4eb78c8208c2285c50b0b353ad634d86d29d6702cc06e41f987720ecc2e381f89d63043c016424f87f20fec1274eaf87ee0e02756c61500593aae3fa88688ebf1d7c42f421983fa00ec15482189d5302cc08d4ea78b92166a39bc0b301c11cd639a86070e6d3a962c3858b098917b620985ab086107de2e681f68bd717b42c385ea8fe722841d888010fe53a8e1b58ea191361f9644687e49d3f104c31e84310b6614642034e4387f6390a0f2c1c903c93a762e385e49d3702cc06f48819122220274cc209052e00b2741c0611d053a5e1b1823a9d2b1de43afc75f101a10e2749c0210c2d3a4632b8439881a10e2747c2e30da53a36206806d0875220e43988829d170c641e24e899c261de229ec1430a7a13ca3dbc7b71d0f22443bd4e859c26217a741c40d08720244740c80d111e1de2416c88d105939fe2098489009210ba73ec6590d1539ee1f284009cf3213c2ec4c998076010464c4435881a10d273bc88f101939d60fe82189ce717142f247098e12166a738c3310c4200f410d4e6f8c3e11ac33d47c1872e1f0444787e69cdb0a5405c811a81cf1c843a040e381c600540734e6b89b2049a70bc3f91c2d39a673185d89ccf1c7438c86169ccb176c731c4051cc3214c42a87fc8973072c0fb44b3896615ec25c4e5f8b3e15842ea4e558e821d0c38386370c2d0a0610280470c7e0d2c140822e8ec7014c215476180221d8c3b04e458bb61efe3a5877f9bfe213228ac63308510226103837304f20932043c83d0efd002603081250012353a02cc62104310026092805d19de0494030805b001232fc7228d608013105409280870112017c02d80590012000465f8d2105ba081c3358e5d1c82092c6ae837304d619146988d0d0c421efc33d8d4110c21d8c3db821b04320cc419982a9199e358c6af80530a323952284c5090a2a166a72ec2070cbe09dc1254e5b86420f1272cce4f0fd1395e31c84289cab18e421848859caa19ea436c88f10d91dae3b588849cab393c4304e538c8201542164e5190962022727c8910f6d393629285628f7f191430f8009000219ec064886904321dbe3b787be9c8f00b405ec1cf01790b6e16d82d7078920f6439883c8eef1ecc2ed877710ad009601281a08f53391c3d44e4b8cd20932724c207049d37e62d78df89c8f225c426415f82de057c016416982b605a401641e38b66078a722c4c11a9d390e2e681cb023207e2720c2070cd6093a71fc8070f2b21cc3ca486b910e21aa71ec891100938ee335824c9067225c41948398f3e213a3e7c8930f9d20de42a88388ee31dc441b4e35839238d271cc80910961ef271ac5b51c6938de402889110c138d61ef81e4961b0fa41f98b0c90f721ec37246938cb61a22348c6910bf61a4a44ac6610e6521ee44a889710ed1dce3b9887a9c670e2c718c3c105d138be104820b078938761f18e1c9c5b1dcc3c781269c571fe43cfc8930f3d38a63fc87df91261f7a713c4170832166a712c4e70a6d388e18c8e21852a0f541e24e1f87ae058c2034e1d861a0daa70dc39d037d38660b581c09c2f072c0c781f69c2b18f42174e13911e1f02708c8a108021ffe3bb87fe8fb721f43ed47d7912e1f5a707c13d005938360e581f89c1713ac28f4e09843e0a2a703c1c707ce10140f68e058fee380e44b87a89c03227c3d8c8550f6137fe44b88949bfb10146fdc895112e1fda6fcc3db03c937de1e681c5080a03143fe81d70eeb1dd43d24df5838a03140eb878d824e1e7c449878c9be7033406389a6881318342fe83df0b6a101c0f1874502c61c8a0f1c1c902ca078a203c1c903c50e8e20483a3080d37c60e285a3079a07526f7c1c70b7a0f9c0f545df815207022eec5df0af217726f6c4a10989) (q (ReplayFast.packedGroup 6 0x28404b4f5d8c6610b27a0c663089936566cc845b1b293b5668884671a11025e04b81a91a0d2cce68884711a1d025e0388d0d012e06ac0d18efd111e13247b78ed51dc213346668d0f071a18cc3188d090a3a0d5c68b84f9066a2cca77ecd0f1a1a344477e84c9199611c4682825b15793bf668884711df9025e14480969b6336c474840978356025a444c6390859025e04b8d0d1e8209440d180a51a1e32f46888d0b199a019c3248e4b0872342473b888910be19f427189d29e8301c477ec44d0a96224c33187c3997a34446828d190f863452770c58f0b2a131a04bc1ab012d3b76688845b1a15025e04b8d0c9dab343c22c8d0a812f0944038828904ea225c2a5809708e23442769c3b307053b3e067802c9c3b171c7064df58b5e07826d3c0f91da608e244bc8971b4e116c6d64db1902e1f2411c4daf8dde1a426cfce730b8a3dca6cec4c919970b7c332824a90ff21fc6d384511b3d21fe23284591b391f1e3ca80108f87019436d887c812f332c6d68d8f1b62019404b864b00ca1f1c40a87c31b4e116c21c47c39c26217c3e188710c961134331887f1b5d225e23884591b51224e335844c911f1974226488d81ea1d82444c6490872204c73b883d10be159c75c84f50c3210ba443ce730b8a3db243fc6db059e3dc20a1ce2702850936139824c90fb192c76a487380be3b3a42ec4631db9216e1e98df490ab192c7ae48538c9e3bf2425c45f1e81133632c84cc86fb18bc1be48498de63a3a02cc1fd00b107560e281d483db071c0f6421783fa085a10dc1fd0435075e0e281d683b307140ec41d3838a074a423c38f1c3907ae0e381ea847b07fc11e423783fe08da21dc40d087508e60ff8238900311ac77047b390021eca3d3c8010f4d1e4640087908fdf21543f7482390aa214a3fac85510451db63fa876c8f171fd43c547838fea1e0a3b4c84b0ed120564258814904321f4410481990fa20623e5c87d0f951e3e43e878e8fc322343f047ed91261fb23b3c8930ecd2076449881c8e0b225c38247f1912e1fc218bc873062d21164398888904f221c413475d911e1d72382c87f0e0917e642e85f89087216c2fc458590921612420c8450b091fc642085848fdf211c2c247ed908616121d8c7f107611f763f783b08ecf1fb41d843178fba0c5a008c76700211d963b280108ebb1d7400847698ed200423b6c76d00213c4e0338f129e0301b47804389882a0e22787c4611e1d093e103824e9d6f081475b42198c4e086229ec4190a793a460368e90993300f464c4e7184c239c23b1c4130ec5395e2098e568a2b104c28a4df9839237e20a2c1cd02890a7e104829e8497081c1254249840e09220efc1c903bd07860e481e083cf07240f34231840a08c2117c205045d08ae102822a845b08141164247840e091a215c413085510c62098430889b1054226432584160c92279c41909e508a6102822883eb072c0fa41fb839607ea0f9c1cb03e510b6209842c8853104c214437f80fa0dfa2a5c6670a95022603e80889cbb01e472e4e4181023902729c4131ca53dd6016860904953d7e0c3802c9c9711ac7af423b8c9607fc725823a9ee7162c2654f718d8e17c433b4ee1807e3b827b7c5871edb162c2634f6b8c723c72711c3f71c451e963d283b110aa1fc23e4c7f50f913c7e12d8f1e9ed30dbc1e24f6782360bfc754830701723d9637c82c69ec719843984f619d0a19e23afc6490ebd3d7e01f8e6f1c6e3b82766c25b1d99222e396879b91161e6a7aec25b012e392e742867a86ff081c1bf8e4a9dcf3b9c33c4edf86ca3b7a7adc5950aad3d662e48550849b081c126824b06de0b6a1bac20706e93d5e27f8f55909e20ae449882a9dc3102c30f8ee09ea709cc71d4f3f80be19ec79f8f469e8738ac1ff4517881a3d0a0a1c7090b36050c27941418282166a285c5170a15108e20584229ea3187433d4f4f83fe08ea78fc1ff0c963c7a7a6c3d907893bf60ff8f13059e3bf274ac6491d293d2e08f80909e93192421c4e3b840e38ea7a3c03301253d16088802c9e8714ac21d4e3b86e638ea7a0c61d1d710dd633483749d571e0c75586789e7f3aac3c14547900a024a2a1c5470a853b4603f8ed09e7b12fc2cd454b882a01fc2a5844c8f8b01a43e244cd85121332783c2891e0d003600680f89c8b16ec72244cd8de21a32264c4c90b22133279dc62909fa1c5a3c2c88f0f0921c644388709dff18cc2888efe8fd7225c3f583b08f3319743cc4f39826e13e401f81549e6f13ec2b14f358c0a1a2a799c7070e613ca67948f129e5f3cbc0474f318c5e1a6c37486b69e5f1e0c3fa8817086f103421b483b81e60612406c80d111e20ec2b14ef980da3be47804523840e38ea290c5210b12148a78bc06d1e2d3be677c87c89e5b1dac38b483f826e13e40c185630f361fd441f4f2b8c621bbc73e442f882610ba794c0f90f122042793c6311e4b196c3454f238b2a16442a64797911e1e5a790c3650e593c7e1b0823a9e3b104c027842c9e370d3428987229e330d0416c83c49e2f3bdc777809783fe025a0fbc1f71d513c5609b81829da3197420a84811da1397616e8e5c9e171824305802c9ddf3bbc40a47998c663c2a2a1c5430b3515563cc88730aa93c4e32784389e2316b47394f0f80c23bda786c70b07890df613b86f70d150dee1bd837d0789) (ReplayFast.packedGroup 6 0x22123e3c03f081604dc3e38f389553393c10d4a7f8f2a1eea432c049091602aa096c0410c4219e44308e4f1cea0a8409648638c4219ea42ac81510ce214e3258cd6908b192c12e8238904b173c3ad481380be09747a347c38cd6042c125472d93ae2764374c55b13a90b9e17386651c9117c609b817e8a2f01ac28b45678e023b943968845100d01c60388cbc8acb1f4c3ee45278bb21fb4427443386320d421bdc66904950d8e3aa8ebe81fb0a7430b40fb8b1e1654265400581fa001407d42d78b26166426340978a3210c2038c0711b42025c0398ccb03b710cc26440ad8c8a0d8a038c071015a342c2418d0e815b025c0398071089e343413a80ad023a3db45ee8d0b1996121423f866b0a4634546888d090496191436d861f05920b5c33a886110be219471e886d107a20043638ccd0d2e068c6898ceb058613642b2852d01c634640ed837a86c72094413886d10c61b1c2f88674815b025c0398275199602b42648071090a3442056c071012e01cc13a8ccb06c602b4031844f1a1611fc68a8d0919d6191430f81a3199a200471b8674815b3434038809704ea01cc66583630146029c0398207089e342c20a847f0cd63454684824b0c8a187c164867510c2217c71e87850956200407c8c9f199a02b4016815701bd0d8e68686db1a2908f632c862f0dd21a2a04bccbd1a0a025c6d083631a1a01c4293844f090a12340538d0f1d22205c3e48813107a0d6c40888270cae01943e18567199a06bc0d18d0719d63d741b0823c8acf204c41e84f909b2159a3e1c7c3034633ac29589d68f871f0c2b3856509ca13dc27c85290daa33647938cda8f87174c68d86fb0ba3135c4ed4527891634221b1c071012e12146854097997a0d8c04b80710ba2123c682844f1a1606d40d58d111d22205c3e487c31a0e01942938f1f19f120ee37983068a4f187c12d867b10be06ac29345d18912343a1b1ccbd1a0a025c2e883628cab16b439e45d180e206a40d780650ab2113c6858ccd1eba33ac748881306b63c541ae83690e6a34621b1c3631a2108f641d823c8ac7186c36f867486c7025c1b1452780ca384c73b8f1f1d2233ea1b1c071089e01946858d071d22096c73b88531e2e217c68a8d19109629fc68b40979a0a025c65e415380d23c7a04bc0710906025c687836300e206a40d78d1100ca07fc205844f1a1a149c05f8ceb17b6333401f880109f204dc40188070eba1e5441e80b102a5149e7b88d0c86c701c423f8d08812f34441b1809682a73ce40a985670ac60f442d181d70ba2149c3f8879c86c7096c68340979b42025c038847f0906029c0d78d0f089e0d8c686409780e2120c687807100ca11fc6d0844f1a1a025c32a8d110c96365c42f8e131a0e3c7c6754655814e113c68681a306c726746848d1116d6333204bc06508fe113c1b18d9b1b6a36943258b691c96025c0d18cda86c711fc227836310aa0e1c1b4852d15510d8e32a806508fe120c22781a319aa0d8c6848b691a21368e21c86db1dcd365e33d867d0c3a187c36d8d971b453b5642f8da99cee3a426d0c0a900e1367632484390c3e3ba26cbca7f1b41335e30f867a96d7200427c88071c7a20f4430856709c619f25b4c61f047529fe3838f62939b18a4211489787660e2a3b2c76501f11f0e32586571b5119fe32d868e80e327343e188970cfe01c453f8f07099129fe0218a7f02662c5e0398275015529fe0da8cd6939b32f43e188970cfe01c40998d0d0992221c4e589cd14fe03cc7ae8b1716d21b342718b6a9b270fe40f94a7f9eba29fa66acd9319aa36647258d9699eb0c6c0a247c380e2225c03a8f411126223c1c4867f1a1a1f0c099807511260e240218edc912f343444b8cf499ff1bbc3444cfd8cb63cca67bc31f028919fe64f8d0d0cfe12ac6844cf599ea342c2288d0899eb01d44478ed48ecb1e243b24b338b22179243fc27500e6332a42accfd19ee33e467f8cf50c3e019442a47c38f86341a33fccbd0cfe18cc71984cc8cff225c038887f0cfe36724dac1f50b1e2cca33fc1b1036a39fc2648ceb1a1a3db433f80a50132332c6888ccd1a0e345c7668d048cff0d5c4da8d07199a0cd468b467d8cfe17bc33e4d9d90fe36740d78efc9eef171c0fa4efd9a1a3db444b8071139a029404c84c91dfa332c6824efd9a161034748880f00ca07fc6668c9f19d604dc01c80af0ec136766868f6d10fe225c77e80731eee02946ce4f7780e227364e68f5d9a16343c2958cea9dfb21fc44b807119af34146838efd19ae3be46854efd86c233aa70ac5191c2921fe024807510fd3b760558d05073a33ac68c83691691391e37d86909c6701d44474dab8cb2132244bc8971b1b01247ae4b3383e607d41dd83bd0b22051472344cd899a132244bcd0d112e01d476e48979a1a3b7444b80711a1a0e244498d8d036a2cca6cac3f71c6536361c38d071a0a025c5558cd784b6344244bcd0d112e10cc76e49cb8b9a07d244bc0711a1a0a1413a89cb19f6225c6d48d951b1a06c473f8cd71d9a36aa4e5c04910ff11342fd842c812f0d841b18cfe80e321fc0388efd111e025c02280430092272c686487f80e23bf44478097009234340d5887e9ee312ac64f49cb8356027c4e58f6d997a048464f49cb939a3dbc77088870a3a273c4e5855b1a1d3bf60388f6d035206ac77e8d069edb))) (q (q (ReplayFast.packedGroup 6 0x3092842c415098941860239060a10707340e78413009200b2840c25120ff16642c9907d847a131283dc65f0d1541e660c8bc7181e273482e8c2e978f300c6078283178d41de33f85509def13e477b4bc3939a3c145e150758c5e1adc3028688a05b0144816507384a21a2a838c413082a1252756c1cd039e184c756506f80c241b612f8092a0d709640494f0b839a073c7855069839a0efc1e181cb034206b41c14bff97fe01540248b8897ff2e3c0238bfea0cf16f47ad4f158a4a0d7402e8f14a0cb197c1255063882a133a830c1cd039e08b410286010059304e1f38402974b2e9425684a917452e965d284af1825417e3248e8281cf16c41ec80e69def14a44068ef699b719ac0408cdaa0bb0d2c115505b819a075a82cc56113a5415e71a804b203906760cc819d005941562dd81c50b461fb2816c34f2059414e38d871f0c2d41461fc85cb033e12e2827c6070bf61c8a826c5a31ba9412e1fc818f03e541262e5819103e9411e2e581910971066e1fc819b03e541162d18dd5208720e42ec50418b46375481fc8390bb540f62ee81270f231e4442b503b811604aa81cc5950b2215427adc1ed05671ea42ec42af85660e9c1574ecb8b923d6c2674dd98e4a05d47654dd587a603140eb4c9388d2119c6494c799baa31e423a8dd8a06f041422484c8a06b09041c350338a76131a818c3df0e813fee2da8ffaa03b16d480e502f87963ff2816c63f046140ae2da8e1e894b16042528500a05302fc09a470d89e61c341c350278e1213ca812c74f1d89408e0ca81bea04316bc70f501f91361d2280ec3df080d3fc62d68ff0a03713c40a2501980f2091a80bc28f0d4a033415850158b5a3b12809c54b11260e0a808c6c1201f0fd42e1874aa01b05640b3802ca017128c05e50098c7608b27ccc6371f321ada803c5af1ce540163f587cd0559400e31d822aa00316bc7624339875e0ce27ffc63f0c761d127fec28f05613fee1ef87429ff30f7c0f14ff38f9e1f7c7f94ff78d9a042c2654ff5889613227f9c2b1075e0cea7f8c7591d893fae2518fea9f8708cc39283868d63090c75746ab8d621aac30b4fa787d21d2243dc3951cf521e643d86e50afe3f0c43c40d987b603640ef815702c23e9c2c58099005a3a6409880bc9fbf0f747ef40d181ae03427f7c39508013fb6360874a81a303440164feb820202f27f4c31906a93f9e25284fe9fcb18e42174fe38e4a05d41c34ea19d421d227f0c5af1bf2101c02580d302ae00b23d6c7e50f593f7e2d68fde9fb70f6c7ed44ed89da0512418c7a710613f7e3ac8fc49fbb1d642f54fdb8b5e3e9a7ecce350b6a0b0c3a14fd7843a0d4a7eac4eb0a9d3f4e06c8e349fa3111c30b4fcf8ada39ca7e6c16b06a93f2e2d58fc98ae239ca7e3c6c110f53f16359874290f721ec3a54fc3903a12d27e0c5c71c2d3efe3ed82d29f5b0fec7d64fbd87ea1d2470081ec9f771c243914fb98e562dea7dbc8370e993ed63f7889e9f671cac3a44fb1861a1faa7d5cfab09613ebe1e785a5019a05440ec4fad820e38727d5c8210f4520de41b889e9f5318fc1154fa781b20792735c51f0a36014c4444d0180a208a2632c5af03c9310606480f303da39ac3c787ae987f3404620806d00d630fa620cd0118ca01a46204d0180ba017c0308d008877017c230865701263a0421d4fa5808e08b2719c4851c65224631988909f473db41998a7e9c7301047b68e391dc93e860258173039207742cd4e0f80ee383a7a6c72306323d32192c13f06490b9e03c82e68fbb188401a877b0ef2393c7098059043621141e7828f0fb90026049800901291f76325805f108a3d3c18683eb05aa1f6c3ee49cd89fa27327cfc11d1d053e763c088671f37192c33d4f998c1a1c8a446c7eb0f9a0ac22f8c03308da33e211bc04d045907fe3bc87971c261dec0ff8db506c204dc2fa8237111a17c27bfc6411efd3e5e3db821a850701441414f958e160c9266dc64100aa336a7c9c24b1c4620227c8c0510c7e0d3c1174835906a14ca7c7c04f08553e36019885c9f17190402a84309f130a7c1e24f87806e024a7c2c60d0bfa1c8a7a5c03100b63d2a7c1c54108f6224a7c0c27b069608ba7bfc055085d3aae0188645024a14fe36d8eab012114ee29f853b0b3505560aa821a9de71e047794f7d8a221d8a6d1c6451b453dee150873699d701546754e1580a63852675c27119d53b763198edc9e7b12f479e4283850618d47bcc349045d3db61998f6c9ee318c43444f6d8c56086a7b1c64f006204947414f5d8cba1a3272cc319070929fe72c839682ab29fc0aa4f279b521de278fc633090e1a3a552c38706c22a9278bc65d08fa3b5a744c65100be048c16780911d1208e2783c65d09021a3a77ec07d19d53ba6773824d0bf608bc116833f056a0b6c1e28371048d3b9e15d834704513b7623e842c9dab19ac1254ea7856a0f12725c05b1e263a040474e0b807e0cc410d4db580d20d847a74841905a2102554caa910c136962fd822c9b4319743474d9b82d6382a6cbc18b0289345e31a822c9a1713ac7534cff8b1e179267dc0410c5a33e4198880b0ede086a67cc4f90845152676a86788a8b15142a446598cb233fa675c65f0c6a336e404824b045e388c1164cd98c8208b266ac87f0991333615e822c997b145c295880c97b7192c5b5ce710c42) (ReplayFast.packedGroup 6 0x14b45a84087907e094404381a517f601448044087907e02b45c98251077216341e185971706021c0e18b8903d20d645cc851f09f60cdc59b41e984a216642c98f1720f9070e02a9008810f20fc37b8b8f010e20fc31782511e4a2e6c11e8b970e721d1c5ce4087810e20fc0568b93170613e401f86f70c5e09445cc86291dca201c4418f2517361c043894087907e02b45c98251089e114c7ae8b90801b2fb4056883f04a207340e5868d001a083431d9009057e014482e8013005e08ac193808717e62ffc5ca8b9317062e6430f846b19f213e44038795107a220c79c8f3b170a1c045cd83771c9a0682043cbed001a18ec12882bf04560c9c346905d015a402402a80510a4200bc009804d041a20fc2c9859706e60d8c1ba855106fe07a40438bb9176e2ebc5dd8bb52126070c78241e997aa2f445de8bd317b22f5c30f85f109f21c04796408780b6021c6128c15174e30a4849811f1df62f0a043c0870a5a30ac60e8bcb0c3e17c40e1ce3f1e71021e0e181c90396021c1008203120e231446f83d303d24012043c5671796021c5d6456780b614840e58785178a2f245e08b9f2126191c78284f70ace102c057880b150605dc3b64785810e2ea45d58ba321263c143b5c7010ed5021e02d811f015e1f1c60b8c1b21263cdc043808e86ff164c2cb8551005e2ffc5c98b8316fe2e145c08b9b08163ce427c8137015e018c296879312b21d72006cc05107e301c5c6800d002601e45d9837f023a047c5f08ba886ff0944056868d107e301c1b98bcf171a30940068081184214ac2308c01006a0174797400d84a202b4346883f180e0dcc5e78b8d180200d4612805d0b26165c1ba8c2b0aa20dfc0068779011e113c230889318410036296805d04a239dc3c287971e1e308476a852305920b741ae8bb3001a060a1bfc83f180e2e3408e8be31766048c6114373839a164c2cb81cb00fa0dfc1b98e3b0a9a06825c6c26317b91a3641f868d171a30446064b8d971a3bdc5ca468d907e09448048bfd04a2004c84140ad907e0944056868d0c760afc79a8bfd06c641fa5fecbfd172a2e2c12d8b8ca0ff166434682512012004c2c990988d1b02b441f82510b32164c5fd836320fe2e3477b868d172941fe128883f015a2fec1b185990b2641fc3468c0ca0ff094441f80ad17f60d8c2cc859318221a363468481098d2fee5fd8b891716094c5c640ad907e09442cc8593015a41fc785862f214541fe12883b90b1a18ec15f905d0e8241de37c830897c307240e78be0815b094483f909f058609440568013201220fc83b8c06a0ff18bc783907e9807302412a8c02a13f09440568013201220fc0e481cf01ca41dc603862f1e6941de03c8134815b20fc128907720120afc02680ad0602042c09a4f358dee3cd48505077a0ee09442cc8593213e428e783907ca13f094441f8c072107332c2c9859906c6132a83bc83f0c5e18ec7854c07980e41dc5ca50818216012c09a4f0ba1062e1a3b5c76b1e752ece5dc826317652f3e5ea8263179d301641f8b8697fb3c2c8404bfb97fa097c12c8bfa97fb301412a8bfca1072f741318bea981b30341318bfc982309946084c07a106301c12a8c00a10709741318bfaa103303412e8c04a0ef2e2c12b8b889e17099412c8c069def09841328b8898232e5412f8c0097cb065c0dd468d8dee197c3464be3839e072c16e811a97c30b0c06e4bbf8c760b14116483f977e20fc5ef837d8cbe0df241fc83f17c2094412990a2979b2f34130825b17f52f365fe825718092efe41f825117c22fac13090a2907f09442c98597035e06d40d490a520ee081c1ba90830aa2420441f889318222f345f28be9177e2f8c5fb806b1ded20fe1039083035206d40d781cd039e113c0518f0b005a202420a835d179a2f945df806b17c62fa4295883ea10306d42c981a90b2e0dd42a885991c6641f283bc1a9036a09442c985972102427c317848520ee38ca840d081213d4296128806f00e601d4852909f84a2427c851d0a317b942962c98599047a133a851c0472011428637b862f0d6d3d7637b862f1eb9427e5ef825717d5402615f9008a13b20147a34f818c7e3e020aac62b066e05523dbc7b71ce1426e2878722a133332c26550978b32164c0e781cb02360b94262436385ba01e46658362a1130954048506180ea0124841847f0c0610b26d3c373048d30b616786511b4d302e2e181ec97e72f7c12e8bea8c33186c12e867886c716642c98362815b16642c986ed211202b416e83639daa1312056d0890dee1bb405682fb02622e1c5d08bf117d62f7c5f3847500be0974755908f0c3218745ee905d17e502b684486f90dee1bb436a81c9039e072c1b18c0b17f22e845f88beb17be2f9c5c38be90ba601bc238811b05920bbc056906109ca2f7406480c704ae27ba605c58d0b2617a45fc8ba117d62f7c5f38be904ba04942e9899a86c706d45c3836317ce04945d043638b2615642c685e906c62654616825d181526564ec897d8eaa27221b1c1c9039626244be899513360f342d18362a12b3814201509388de11dc60a4ed581023b52848c7f907fd423e23a862104c63aaa846c7d30ff5422e6f98986a1131bb4843c5990b26132a7b1c45d1ec51a36317868c983f14ac21d4c119822421c22a846b183d30466088c1708be3052843cc2108a6)) (q (ReplayFast.packedGroup 6 0x11bc1318362800300340fd80011d621d3c0768e4d14861e8c3e983f70632047407183d912ea25c457d8df301e21a7c158828d17420f12078c3f70632039c1ec873f0e861c6c38f858d1e9a03f4787829b048a05640b3802d03263aba076ca43001a00041f48eef0ff23adc1798c2a80071c945c74001801a07ec1f48327023a3ac43a780e31dce09445218e931dde03b43d187ab0ff20d743e98eb7072e1fa43f38e4f0f2e0c641ae80e707b20fa4193811d16462bec5ba8df318020a3c8178a8905561a7c35381cb031e0fe439f821b1e1e025c0008003083e05fc64e40ed823a038c0fd83e91d263bbc3ce87a30eea1eac3ec87f90fa63adc0e280e707b20fa408e896f12e62c8c57d8b7516a637cc600828f07620aac8178a890fd603a407680f1041a189c34f86a106160c4c18a835f06a60d443a182d30b9a025c2c586b90d8a133c2fc8e410eda107c65c4ee7801a047417f4eb1801a07ec1f48eaa83f70f341e58a06801b00341c6802387d23cd2006c0231e7200340b583e9028e3ac2011c2ef05f2003477383190d660f6479b81cb031e1e541fc8385040e0f1433482991f26008c03c905303f6161c3a24eb19dfa10143fc879f1d613b9e17c814707d230ac7968a43079a3d0c0e94eb194862dd42d381d4801b3ac4773800d05de1d6a773c3d91d620c641a8821d06aa1c7c38d8ee71e6f0fa45218b2315120f3477b8c009d633cdc17c8eb11e731d4c5be4eb187d23ac279bc3e918563cd652183cd1dd13cb60638a429e5317244494f2582d60d5a5e9c3d517a60d425f2c39b17c90d8e1b1821a9e2f1b4401681131fe93c3e1a883c5041a0a341554f058e8a414c14ec29d1829303e26a903a93f7303c2a7400d87b2388c2c687430d3e0b0c175800d1742031c4fd4efd879a290a77dcc250f253bde74387929c4f1cec71390529ddf1e7c7494eed8f3e3a4c5204ee99e861e4a773c1cb031e1e541fc83c5070a19a414c837504952e561e68b949db3059c1a84eb787fe2e141e68a069d63290c1e68eab880a3a9e3fc879f1c993a4e1e687929c9b1e4c5214e3f835a12e271dc1a1037938b621e84c89c4b065422185529c172e3c6d8ce0103d5368e1058c10970306445c04d9d85320f12600c5c31801364e0c68f5e9b1b01bc0554cf99c5a1eba66cc18709d9333608a8eb098830fc40f64113822e3d12086c113021930c6111816706ad2f8607983f117c130be8178c2d8fa61e8a615cac707262d4a614c07d0495309e0e78599098a132c220811a984b38ac2024c23831e2e02610ce050809307670281ec821b04340164c1b82b200b260cc41720c51c3e18e870e982f0144116490b9212242c30b4c1589421a72608c31b0059303e2ca84c4981b357468682571a4103f671780fd078930260268d16980f0794203804b0e6d301671583a298070c741e24c0181e607b2435cbd306b11ee643587b897ff105c8424bfd87aa0cfc7534bfb809e10c25f9c073048d2f8e19f83c497c317040f64bdd87ce07b25ecc04d19992f5e0be85c103d52f565d3822d008e12625e9c3c1058d1b2636486cb0c2d2f461eb8406979f172426541ff80d207fa5e5c3f118812f261f98fc68ebf11443af4bc788ea3aaa136c26d1dd11f1e3a987c68b2f195c2cb461980ca30b22bdc64b0c3112962bd84a4978b017c8354bc388c241ba5e0c0671e512efe22d8da284e309c477e468d88d61a325dec4551b392eee31e842897730fcc7f648078b72201a2b3c62b0acd2ede2e18fbc976b0f747ec4009806200225d9c3d51fad204e23b88128f8702043e1403f807e33e25d7c04f1dd90c5e1018316975b0f4c5cb4b8f8b862e3a5c4c3ef1711224632e8890939b00fc4e64bab84f63b9a5d4c07f1f052e062e68b80858b18ec162413f868a04fa04bc63d012d2e9e02a8cd8974716d48184b9f89163632449c08111252e7602a8eb697370fd47018dff0b862e3c0f5872502ea15425ccc5a109ae176a19cc33905552e5e2d4905a972b16a47a1905a972716a42018e2b20b52e460f2905701c105be0b781e6971f0fd43a44b8d87b205ac3908354971708fc7574b898b7e3eca5c2c3cb07fd2e0e2e18e031bfe07ac1b287488f2716a43c94b8187f604640fd4b7f8eaa2da62dd85d896a30f6c7f04a838b72168c2ec419f833e364a4acc3930745241e1eb81e291bf042409a48c58b9a042470648458bb220f63bf8748900f156c71247c787d23f1a3cac18f07f20e023c9c0c703ad0ec61f1828f07fe0ec41af82d08f0b011c13e9008858b013416282308ed700d4310885c827f04fc7ca474780be211204bc053012d1c4e2428d8c8d1b096c5b445978a2e3bbc6da43bf80fe152c1df4567866e086a1e1c27b06a90efe2a0906886ff3d8411c43618dc219f211dc361047507a603681e886ef01043168e7486eb008c7494373834a0d8e76c87bc83d3195c6d841a58c5a382a056c7b50f2e060a043c04d177d00365f6800d015a164c0d2865d010e1ae42cc84c4834b1bdc3179072815b1bdc31782511e49021e128823d034a021c31780ad04a230246018c271862095412c9009057e070c6078bc7005e08ac60c905d064e11b4617876b20f10696128862f0dee41ea043c6f70c5e094483d883f010e2e145c580ad17261bdc31782510b260efc1e185971e4a15441c58b9b06d2) (ReplayFast.packedGroup 6 0x2f1a839d07316bd0036701800ca15b113430384f2a1570c6c0ac81449a6706442b7854e90fb356c6a18d231a6635a46b7846710f930467178c11078942a641185daa14f429421e9059a0b22752852c5cf0e592c0e5819066a1472a1c2ad8a8496073d6c1f883ed1605427e26c903ca13316f41f390938bb61ea40f6508596ba15845ac5083872629ca83ed08320ce0fb44dec9bd20fa2b62841ca5520fa263a4c4c4d9131141fe32887c4a0fb1364064903ca0e7156c5ae506b8b1205127adc5bd07ce3d6a267c595099d418e2dc8532a0bb04248244fc3975a38ac7a2432987ca170c3a983c9051e2ee444c88a10f9e37cc3ff82ad06521002169c5c31c0637fc3eb81eb0e9a0b4c0ba8fc2a0b70fe44624b97819a1a945cb503b861a37ca81cc19304860e1a7f9c16503cd3dce0f1872286e700dc1b940299d5600a430b437581b605840ef402986ea00a408d4ea38982123a1b5c3ed06d5384680e815720e6412a558c20f15612b4e1238bf300fa06da2b2c20f158d0cae0c4905a847f38445c441d982fa3a8a0c2c1c520760cac0ec402380022cfc2b28bb5047e3bf42b28001023a2b4c183829507ba061469e8023074129e639280e90d720dbe81c8bce804734f45fc83f7078a0dbc0118a3114f20f44174906a830b0614600c39516c505be2d983db01b605ba569c11d047e390c1834a6b87e630022b2d05d1dfa2bec11f8001158e083c0648cb71d82346a1bcc0bf1c690c4e30686b6847f09445b181851fe608fc175825116c63fcc0c2823f00022df459e83e91dfa0c4c0c283db06f22c8a11fc001167a0e342b2823f14d63dcc0c78e1720a20ed419083870b0e078c398904f0e8129ae0008b7d167a418c56983cb14d5418e0008b3d0792418c544431395120c4c5914ff3830a2ed47f9433b87920cea7f9c001167e2d8c1e48efd07461fe40c28ffb0d3e2e8c3888e35203a02fc0a38ff315f541ee2e48b9aa0f30f241e58ad2a0e7415c086506f85860c1273ac62b1ce93a9e6668ea7005937ce14783cf0ecd2e2e1fb823f07ea170c5c58df307053ec61ee83c49ee708fc1ce87949df718f43914eab804e008408d43eb87d63ec20c2c185158d2cf65b18b3d16a5074e2c38f72830b074c1758eab158d06061e68efa800f061400381809df310f424b4eab9646074c5218001167e0fcc1e88b631d560be479c4d9d8b6213ac2b58f3d0a9d0de61fc835d03961b046c285cd097238342608d591ace138477c8d2d06f23672835c79d0f2541a618f838483a72bec0e98ac6967b0e3c59f41d383a60bcc3ad906894d70004535906316790ba67018dff1816403c07482e8a0d32b1c52181d305e6031408e80e31dfa32da831c3e90b861d4c703840501d21fdc7018dff03d62e3c80781750e4a1ae46ca42e98d720ba2196c7070e65074e57d8a43164641741f98b63051e0cb43fc80c507a607141ff903b03a50cb6062832c83a703141e981c50656074a2b2c11d06090cae198832b0aca0aaa81dc3cf20752e5e7fe8c2d172d41760008b3e865b0f4c0e2879f0f9e1d9c0e9832d055538167028bd6a0b70c7c5c5503b8f3a1e8c3f587d320630ebc19482aa9d470fbc3958ea3171140167018c0a9dc7065c2e48ee29feb0f442d3815103a90f8e1f1840297af0fb45eb47ad8f3e07521b5c17d0b820dac3d681ea9c43009c00c80de9a6b388469a4fed823a0c227f0c04d00960d427eccb531faf1cac5bc4f359e6a1fda7e8c29b17210ab61e582ac87870f0c1ac4fc787960ac27dec05306a13b6600e801301c1087e10f8ed89f67170c1fa81ea9f270f6439085b10e892e0e1fa8b82962f010c58b4c0b87ea302a7c4c6d1008e0d427c1cc030c2d3d8621e817f8b9205fa622c29b20151b461a8863f04591b3e36786d10c2d0d9e1f785c3171e0d9c0f54c4398a2311412b8c429ebf32846568c3304ba32846568c33193e32a465780350c42086c23a8e4f10c215ea7a2c3cb08093d0e06486a50b4a21e279dc4cb099212847e842378c7e08dc1a8463f86a218fc1aa4f3787d2101279acdff171d3cb661682b09e1f0a3c1554efd9e722d8a776c5cd1c2d31ae61682aa98c702ec2508f8898b7318c62d826118d5281e503837b07091a9e3538c471a3a097469a4ee78eb62ed275bce2b080521e626d83f30d8221e2758cea900263a6a1a6c5b5203a0d343a24ea7831a272a726c5b51c6a0b0c3a24e2184ae3472000c00116c51ac60c986b09c1719943694e0187aa1c7c35a873e9b3b19946ce86d29be71c940ba8e0a9b63164406980bc997733344e54cb9887e1322355c6ab193b305430b4b7587ea170c6d8900e940f0c641c049fb887a1724262496f8b9227ea3f4c89917111f9e03780ab002a046a3ecc5c107ea2e240be8db08eeb0fc4189476d8eda097c12c8d048edb31141298c428d4f1a9c12d825918a11a9e692826518891a8618c83b1831e0ec43ca466984c234121d8c3850cd2092c03c81f2872f01e403e8cba86c71c943a6431580e62022189c6c118023804807428d8b7e2ee2122c3fb1c4105fe770854e81e30c6c09e8350800340ac00040ed84d60ba2006c7f70745000600681fb07d200041c68ea71d6d000600683e900023ce40fd8327080a1fe43fd87cf103a3bbc776878f0ee6281c35284db01921b9c093812b09660abc310805b006a)))) (q (q (q (ReplayFast.packedGroup 6 0x2f8e1ec858b09461d146c9834f03792ef61ec8bbc97a3390c1cf82fe977b389c3a24b93a09215da554c5bb07d2399200dc6f300352a4e2da874493df0fa472242d980f20b624d4cecd199d006e00d89a18df23e4a4b4c20504123d9239dccaf195212a4652466da182356a1a4c43f0cd90d0e1e98b9282331acc7c9411598be0d0a00dc1190d66006c1778115216210ac8158eb1151a046e26c90c0822b046417782f90df6173c1ea801b01d21d3c2e6810f023615642bb8e172056411c80c83bd022a3d9405f80df009e1cec6ae8c4d181a35042378c5c822b17345ff8115021e08141118aa9068a00b208dc5cd17fe043c2d083490b9e1ee44a9908502362aa41c681b9074606443fe896921490d2610282231b260d223dccc4f1ad2356c6878263148d1aa63dc86a8930b0f340eb470fa08a27921a1cd5b189e35a423a870e823304641cf801b0e9e26f481580e30df20bcc54684d906850f0e0308bbc823717345ff8aa9023606dc0c88576868b13c46cb434386860d1426889a0868b13444e28d8b13510d0e268898485b340641bd8e588233006c074874f07b204644de86f90df60bfc17082d905ba40ac0718b87152615641a181c082330f64074874f0daa0c9c1cd86f90df60bfc08c82e105b20b741a285a101c62e1c5f183c51ebe0d044f787451d4a429c4c3907d079a0f0a1a2c3d9039216d41e283410e890d0e35383c5148e0d0c1a28d311aba35046268d631a1a11dc71c4aa98b9a2ffc6344a938d4e291c62e90b51ab92a366a08d5f095e32a2523c4d109b2265a4dece5308521d8c31e835693130e8c3fe89699046258626c886b8b76176a39dd09f218102e671a90570e6d006e00d82f9017108961f7822486db1cac5af42259d420db205cc01b07b21be405c8ea50e8a1c7c34384970ab2124c3a78431044a168439d85bb1b791cee2dd83e91cd21a761e683cb14150f0e2dd83e91cd1046e63481c0817310f400d82f30df203a43a7869d0ab240ac05c85a10e7502e61cf855907b210fc03d84bf082a0c6470b8eab0236309c05c8c15078a414c1f0874507860d4c2ce81a704d630441c3473b8b761764426884f10ae37fc3cf87ff0e760fbc5c48dad1e8a2bda39dc5bb0bb2215c3ff89bd07d239a47a283cd14011a7600d82f30d0e12641cf81c10d3a0d0c18c8e4105151c3e6b48c4f1ad6348c687861b0af600d4554469d873e0f6410f870f0e761a72387c3d91f160d4a357c05510d500ae51587d9147d006e00d802b1d4a1bec249869d87b21abc3a2871f08610a764b0855b12d1006e015801300360f54111829d0926125c02780531eca0f041de8e6d06a2173471f401b80560064009801b053a124c213805300aa113c074874f07b21a741a8835707820c7439c8c150c2e0bfc164811905ba1a9c33690b30e4a2edc4c4469d87b23a9437c909705fe1d141708f18853b00ac75286f50d021a7414e82b68d3b3a9485885cd1bda0ade00c801b044f0f648298744844b3a940b68bd083df2a3454987d9148d00ae20a84bf00f610fc37c86fb00560f64113869d05fe0adc2ac8e9b044a3d9c16381cb03de0ef425c422587b21be43a78205044a0ad4355871b1d5a1d1460185890b3a0f843878c118e4a21162dd8844856f105403d86f90df600ac1ec82270d3a0adc24c469d82220b8417782d905ba3acc5c38c10856f0f6403d84bf082a0bfc7c58f6703960f640f784b903720ef46348e211ec9089e1ec843f097e105400c869d09320adc17082ef05b20a7478280e30b1a363460182270c2d0ade0b3801907b20bfc858822300ae0adc60a905318620d641dd8e3e8d3b00641ec804f084e015434e82ff05c20b6416e829d170e3e0a34ec3d9009e21ac163829920a500ae1eb86f9087a10fc25f84bd082a16d481387450056414c782869d05320bfa0f7c10f1b2607bc71746af8d5e10c2813c1c9219216d48138744a19307242da859aa18f0814103828aa18b269c5d6897aa187031c4ee50c189a2274a85fcfe101c942f64678f5b11e142ee42788570f3e1ffc1d190b994aa2eb44f24d978636365a85bc3cd1d7d42d6626846f1a8134d669a8d06a167353c6908c0d03d127be4f78c0d024a310a858c0150026046a4f7c0c7019227ba62ecc5d13ee031c4cb50af900a2f12806c55912a640340e05083838206fc0ac81a09b7b17646dbc84f0f3e36b65738bad1469254e4a9856112c136665a38bd716bd36461f38d9115ee2e4c51f4d9182fa156c5a64d6d8f3e2eb260dcddb1bce118c6414bc79ad2313c6b6825d1a452e965d28bec970f2fb45f88be717d62f7c5c38ba10c36017c12e8bc697f718e45fd4045808a306a6c7ca7d2106293a6c6c16700ad362e1f28fc2986b30d46c58ca9023e31326c5c121024630ca023c075008e02aa65fc7a903d530d665f8c95024a30d2660cd6b1ab612b4655487d9982348c032887c856716f415981ea98db0f9c60e4c61808e36325f1c34717c50d260dc8349037d317684f899698b731846368c5d04ae098c62d4c6d98c2099412d8c5a98bb317412e8d8a98c33184636825304be316a636cdb704aa31b2630cd991b2209646304c6982ce05646664c5f9b5a317c12b826318d1317e62f825d1b1d36b66d68c8f04aa36f2435c3d5009e014c4354d6d995635a46ad8d6d1a4635ac627861b00be) (ReplayFast.packedGroup 6 0x17145ff4e8d8b8a166a737c4551ab9371620a84131b8a34fc22d8d449b8b11442338d5298df371420a84131cde31bc22c8c709cdf11942298c7a9b8b11b46e24e4d814e124271fc0c71f5538ee20a84170b9a04242634e3987d2100a71bc4ad1a8d371620a841308e611846e2437186e23da2713c5fb0c0a1ada6ccc05b024611d40484d9180ba36426cbc6210cf1364601a906c9b1b1c845c34ced950e1574542452b9b1a293a294c52919da14b46ab45298a5614a46784d8d8ce62a2a6b5c5ab0bc9348e02084229a3b3b9471b8e6e9a0b01847a34cdd80a23de266cc05d197d1cde09787368a8f151c7844cc1806204940484cbf88de3e1a65cc7551f4d327630f84551d71318e31a827f057e08aa1bfc64b06fd317e621826304ba3412627c75516fe39841f14c478d823912622c3e70b7a39922cbc2530b2d1c5e2f987168f831f047804c0984fe3022620c035211130c615e8ba698130af46044c198cae3a3260ac35d06290cde19b8cdc9823341c68e8255188d2ff66128df097ab30c47d34bc78b7a1d442ed877f171d274626c84d113a12f0e2dd883c977b20e42eb4b8786320e6c7e64b17841e34323f9c28f0fe62ee2581c3d103a92a6e1ee8e4c94e31d5479c476b84c61daa4b4c03517850cae1ce832a92a704cc58b487d82b633622b3c03d0acd1f760888c448f8700d468647bf84ba1f7219cc3cf06711abe2e490328d5701fc809434f879a25a21a6c5bb0f7e176214ec541172508de6398467191d07be26584a301c904561e981d680371bcc00d40b5971229c2015c01d0026039200dc01b0daa1be437d82fd05ea0bec3a7802b0632416c1cd81150b9240dc0cb80df17fe40ac0df81b70b4202d42ac816701d2040411b802d040a316c85e411580560e6c82d83191f261d3c81585a1016a03a40828101022a07040b38159046e1a9c0f7829d0d5641c40164237840e3dd208ac0e90b9e3e4c2d0839b20b60c643a785590aee04543e181ef8b7617644268e030d4e302c52741159f260f64752849318ba3e2c1a640b58b9e3e4c1ec83270992074c09a84151daa31747f090bf046e1c7c1168027016a07bc60a90530d5e2ff408a402b8e9e00ac81b905d048e0ff443e834f020204bc2e48bff01be40ac7c983d9170e2f1c717802d02ce07040dc838d02ea254c62e858b13f642141d187f70ff2380c3cf8def14b62eb44f6495387b21c7c1a0834b18c636344fd8428869f17241ec84c903a62f3c223834e90fb1d3c2e7905d07fa40ac2d085590ade21f40748b031b1e42ec54084d10bb921f62e48f9307b2074c5e78bfd069f16642508e2f177900ae3a7902b1f260f64193802b0b9a042446288df1396132c26481d3077612842518e4118ba42fc38f834b071a06b4627811520e61aac1d185bb188630343fb84731bfe3e9c1a2cb490e562db2015c74f005507be62d8fe1045900ae7c9902b0b4207bc2ac802b01d204141a2838d210500ae7c985a103de15641ec84c903a6317438f8e410b4207bc83990a3069e0e341d187f71c0637bc01583cd1b210d3e43e86ab18b608b41a78017002638ea43ec415087e2f5424c887d069907be2dd85d9109a215c70187ff1822363c54d895303de0fc47a28ab49823215c3ff884d1c0642ec1d18d989537363c54d895907ce28ac7e18ade953736646c749699d6e075a1a6c09706a10d162dd85a1068a176458190ba868b41cc851800d1815037e0ac834480371bcc00d81d31c3e173c00d834d0de61be47c98bfd03a6317438d871f07b2132420a80df0e9e25a454d4bfd899232e42238576953715640718c3515352fa631e8430953716844c98a9b0b7a410a54dc9a7175a261a54bc0f31881254e54d87d9152d0d365f4834d00361b5419386f30df21bec17c82ef0992074c20a8ed51c3207040df816702b201fc74c86a717fa3054357c41518ba0d3c60889530d5e111c1134c11882a10fc21e829d044d2ff65e382bd02292fa61a680df00361b5437986f90df60be417784c903a63b541cd83fd023231745f48341214e30d484382c092d325a414c4be9864e2fa45fe811497a31bbc2644ab78b92153a1a6c6f306991abe4498ab6869b006c1a681c102c6132470c86f90d5d133e2c784ce972701fc2264abf997e176a43ec20b10f92ade14586aa93430d3c62e487d87820c7464e434d93421bcc00d86f909920f641a686af81c6330461a90a681bf1bcc06f46ab8d562adc2ad8ab88d5715842af8abe856f1abc21542998c2e0a6435540df80362f442e780df10fa0ada4b4ce2112d121f608c8b92856f2f4408c801b0992006c2e680df056e26f45e88c190daa1bec17784cb1822128c4e5807f0a96403443e49898b7639923dcc3cd1cc90ade00d84c9071a2f4435980df003617343a784cb0b1631741a586fb05f216843dc90851312429a06fc01b0b9a2f4465c84cb0b16128425183d50b9a072c3598bbd056e25a481580de97a326845e84be38bf611325e8c6f90036173437984cb0942162c60c86fb17a2072c2e783d918ba1c7c38d8be318be389c79d8cb90aed317e0e590c71c5e0fec17f4be38036173437984cb0b16317438f84a10992306437d8bd1189e390c17f8c11218e0a2c7048be298bb0f643a24c4f893232e415b8430986342a444f483d907a176a613c4a3098d3046720819f1125)) (q (ReplayFast.packedGroup 6 0x42261ce82fea10f081c1028c9f1942094c65142ffa0fa04741038021040a0bfc64f8ca111f2095c12a8309195a30cc43286f70e750bfe08e8019004e03741ef811d0032009c06e81c90c16180c30a820b05fe0fdc07e508385d21fda636cc6d074541f605f8e351223232c0628910a0e30f241ca83fe9b371c846cd506d80ee01fc7b75053a12a07aa813c01d0026409a610c4b10b02140254bc3e718422a5a821c5a109b2311281fc109139540de35c84c8a06705fc2648b7582ea1ae45ba50278b8e364c08181f49fcf3f9c3f841298f2204a2809c5b91ccd343e1078d0ea01b13c40cc8550a01737ec71c4fb78b462dfa7cec5bd152d3cb60628f2d20993a860b58ea09df71d5477d4f55887a2ada79dc55b09ce175c78bcf550a05044614a80d30222402a637cc6f0d8d38ae1e68e2b1c713bee1f488449063169c0a888309de7028c04e802c9d9f187c02f825d1f3a32fa753c0b30096001274cce0d1c3b0ecc0f24c05980a3752691c5ad0b8e0f7c2038c6520ae387425c80b30009198633087430d36313a27cc62d09f2348a402c62d127620146914e8387d216fc7db85389cdf3594663812318ad399e2cf85d88a6b139c2dc85348493199416f8371049139560278bfb0862383e31e8744800b00147074299800a0a62113c005044d368e0028da298d300146344045800a011271dc0051d4d364e0028d929977001465d4e11800a3842367c0050d9d371e0028f3a8d9300143644113800a044a666c0051999369e0028f16821b001408640fd800a03f25a8c00516a10676002819c82d300140b44cdb800a414a0afc00502bd034600280d081b3001406c49b5800a26d2649c0051d3131ce0028e66989f001472a4617800a185a016c00500593106325805f04be00d404986211de51cde16187369783017c3df89148e2f187438b8f5092eb048c741496d84d6336a4b2d09d0be11d7e32b806d09b61d7c6cb495780d62efa4a7c0490855251e1bd8385048d24ee01a805d01250f8e1c783e2925b0bac17680aa922b017c62048e985ba369a1bfc2cf00ca0dfa461c5fb0e6122ce1f383cd0b461e2661281d68c27138c732460987820edc1a84601815e2f0220cc20f055d105e00280d51d9d10565fd8efb0e8900a61ca83a2800b00a4002855918e5001600286010c12184c392900d082e253c1f488b312ea1d5420a841912ca167c1598175128e387a002c6010c261c948068417129e0fa445989750eaa001420a88c31eb60acc07481751d95184e20b80290c251806806894f116625d43aa86008c13105c01486090c2715ac63946098e4a18244598975129e24ec4b2892d0b3e183e1e4838f189d182620b84150832065c6e344179c76105c47446019cde2eda20bc96d005222cc4ba894f0eaa255c2af8e6f0b423d6a014c94f07d222cc4ba87551c76001430786090c02105420b861313f6132426280e90b26324c014900d18162edc70187890fee404c48a84051c460f244964c93882a001426480e9129e22cc4ba8755192616847ad900c9fdf0f247f75013929e0fa445989750eaa3d1272cc3f9031e0e6c72c481f905a207a806ce3b11d13f8607381190eb51dfe2d18b7f1cc238e226ec4dd0efe2ee2083c5cb020d38e61e68e3886e7097c1b94c478ea2311a7e2c7511f893f362dd8bb89f8b0fcc6234e9b9a56360c1678cc69cdf03a40028415099138ee0028415082e17342624dc78b92155a608cc111a352ffe6588d15055235ea3f9c3f30fe522ce0028bfe8f1324ec395896c8d1f1d3c80a40058d1e25d400287590d1e40544ba468f8d1e22cc3c44dc58eaa27ba459c8b31c76371426889569b8b23a4459868f0d720fd464985a10699324e2ac8dc6916713644594b6989b2359a4a3c5870aad1e2635c894f0b4227ba347c755129d041e0838e9a8ca712ac2548cae89870f9c7a2441387ca1012002c609000a113c3008689082510e66498c7888273714002c60f0c1239bc2e289750986172436982c90826156435c84150c26251c347811d0b423f146648b691ab221340338dff0e623624329843910221e2480780049f8b39bc2e2875a8d1f39bc2e28975128e1a3c7d5c75b1acd39be304860f0da6105420b82e5098d2e5e81f8bac91570f4c5cb468f89ae136445544138d1e182430084150826255c248848f05121a2a6e2cdc5082a104c6a08e6f1a9d3e0e2d183cd18893de65de8ff49187168c2cf88c293a3135c4e84f75904221427b4ce6108053d9e6b6884e9ecb168c42d47a98f52175a75ccfd31d713d7e5d186f90e893c162da83df1e0a3fea79cc3dd0d661cfa78cc3dd1f893c163598b9090633fd441885029dcb1fe45c24eb98d6e3fea75bc3d906a93ace22b8c509d5b1d6c0114d338b9634ca715ce2b03a93a8610e83569c9b20e42ee4c1198b20954696476d8eda304265cc5bb19711dfe3bf85d49b8f10542098e4c98e71a3c4ab4c6f90ea1e2c07c468f8d1e31bc20a845308ca353a637c41508261a3c6a084591a7d1a3e63784130d1e371c1448c729bb7161c2034dc7882a3542347c4151aa2113c30486010d1e104c639cc731b9611546f34c7388b611446eb49478ea21d544a34c6f98de10542098dc718e631f42288c829b8f10542098ddb08ba11a46e34ddb882a104c6e584571bb52afe2de83ed157d3a6e1fd8e0c97ff) (ReplayFast.packedGroup 6 0x3da42ec42a787662312152c5af1f9d03761038d2d040a346c1678cc905f60bf4098812f18b232dc6b3825500be423c4758d7905521bdc6bf40918c22182c74786250ebe3614619809118aa04cc65880dd1ac10a8e1028bff121a23ac1448c9a81bb184430182a481231d7c6c2862518660ecc30886030032009c165894b017e38d4312875f1212081468a8d8518660a9c12a82a301222fbc1f080dc854f1d7c6c28625186618443018cc5025e358465882a5895a244206ec0dd11721faa06ec2051a2a00d43af890904aa361406e80910fae189461983e107660ebc1d284050ff61dcc1538cc505aa0b84097891d11f632c415482a50dc61ed47098746854f18443018019004e0a9c165ccb11ac21adc0728d7b0b6a40743a2809709523522153c0e9010a40a431240dd8c4e18ac06e8d7a85470a8c16588eb05e223ea152c219043635ec19780dd8e723602048c6250ebe361461982051a2a24241f083b30f9a1fdc43b82a5054e10144a288ff0d4a2fbc1028d151b0a03746bd86e305621b9439c8257017e00ec6c088f106a634e41428c55026a017c23a80e90f7e02421a9c20b040a0e34199835312450a9e1028d150c22180c45488ff054e244635b8d7a91531d7c30886030416081445c83a3115240741c68353012e1adc6b08d49095235ea152c8770fee0e9c202894511fe0a3c15289190dc60bc412b88f09213184430582071a5a212469448b987960f3445c48e38c16008408488fd20ba15d446bc44d0991232618681d8916b3f0c47d48af8aea17aa3afc97712951aa631286110c063ae2312c8af01bb03744844513871e0c3419d40dd81ba0f7c2da811d004e144c5c882ef09b2144c36a80dd07be16d408e8207003208140138b9105422ed435987451d3e1bec37982f91a8230346b08d0d1abe18941bb88ed0d861aa2289c0dd0ebe3b9c06e83df0b6a04740138b9081bb144c721875f01ba3d34465894b1212037406388b311c504861e683e70b7a3e0c20281211839144e48480dd1222144c45e894509c6031c46b4513823a2444755890901ba22d43ab8e210a2623240638c94916b244448480dd17e20f9448489110ebe03745f88c9f030222d264fc11d1d5603cc3ad8cc897e322ec48e8cab11a5238e47188b51267138c49949119222072c48480dd17e20f841f48e2f07ba39425f8c4d90b4624cc66f89189267168c493c3cd15352446484875f01ba184430588bd11921d5c3698c970eb63612484c75f12e1037608e8e210ebe2fc406e89111932250c4638001121224cc1f48927071e2e5264cc4d919512fc6104820507ba1acc1634bdf840e081464f8ca1192a32b465882cf04ae23b25d8cbdf17620b3c5f84bfd879a2ff246bc9191932235a7a6c74f00461d443aa89448a27144c4714f0987be16d47af4a9b87d22a6a728c8bd11fe251482685bb0ea21e7c4278b9899cb0f443c94a9b8eaa26223afc75f07be16b4672811d004e2a6c5c84ce58c0618548108f72994f0324817475f99ca3fc42d68fcf1196182c3018019004239cc06385710aea10bc344844d040e08146508c9f194a32b46538ca904ae119c3af4d75928a1b0448c49778ea625da672c11d1c41337e4a28c4789c6311a655c4e31f05328e1e4904299333e740798cf89867184430588490766082410282f705da30cc1638133193123d647888f7119e22dc62188f49933182c3018207040a1a2c64c8c9b0a3223da64dcd7b1ac21b7c6ba4c998c16180c3458207040a146447b86c111d9325e45d86c1119130ce1618c330c22182c4248c968aa306a40da8550992f182c264813503a60084053844d1f9e1d6a62fc3cd0b520752621c4d71f0530e64e5860b004204d42648191014e1132619c2f707c204c47e980e90212232c4a583cd0e9e182c3018207040a1a2c20285190fee4014467491789ce20c247ec1091b3d23561f28b9491530f241e588fc8f8316ec3a547a58b6a0782346c7a51f5d1a1e128854b8c16180c345451998be310c69282551a21144e45480f312390dae395836a8847108c2898ce508d2337a289c45708ba3382211cc39186e114461d42ff8ece424206ec20b040a422406e871105fe0f641a942ff92520374844907d023a0064102802701c2327c1998ca281bb422417f907d06ba245c21183f907ee047475583b30a26152c3438519023a1f041038019004e078c06e4687823a3aac1d985130a96180c10380190c2a009c3918687085e1f040b180dd8346037464d8ca1194632ac65280690d1a0a2465647c1823a081c00c8205004e0a2c18286f70df630d47fd80dc8d0f0474103820501520a2c34383048a97047400c802701c206c461a4513823a3aac00c820b040a009c1a8901d01ba327c6518c95192e0cc446a4423922e422417f825120fa047430182070032082430a820b040a009c1ae8383070232cc06e8c9f19422e846518f4d09ea1f04289850f192e329464c862d034a1ed43de8e131ca23c042118ca7089e152a3e0d07d023a00640138917196603745d082090c2a180c1ae82ff2112082c103838307023d346518ca1040a327c1288cab1866325c19881970bbe07041c487c1194d30ce27a8519194a068c020862d186611b48578f0894ff0cc453f8e7099670724104820b07be0f1248bc11d0032009c83e80e11965235646a80f3122d))) (q (q (ReplayFast.packedGroup 6 0x122c29f86e180de02346bb44fb891601bc6bb84fb036a15ee0468c5689f7122c0378d7709f6097462b84891ca513ee02a864104f62f6465a8f811b0e122c0378d7719a213ec29fc1b518ad13ee30e805f00723b6c33d448b80de35dc6688bf71ade122c62b847709f6355c2bd8d3b0cea14fc68c80551f0225b46c38d2b0c3a097479f453f80de35dc27d8d570af634ec33a8d6f0916315c23b8cd10c42098c29f8f3f1a5514fe0378d770916315c131862109f6355c2bd8d3b0cea33446b7847700663d4c040827319e2332c76a805d1b060b746b28e6f0a7d19d632586451a56360c04085ef84e6332a2bdc4fb1aae01bc6bb8d6f0916315c23b8cd104ca15ec68c8c4116d629fc695864506ba360c16f8e408af701bc6bb8d6f0916315c13284fb1aae11dc6688bf712da34ac32588130f02219c7a88eeb0cfa361c2a8cd7d1aca1b8439c8d8889f733446b7848b18ae01bc6bb847700c213ec69d82650a533a5468244fb80de35dc3248cd11ade122c62b847700662fdc3b58d1900aa3e046c3861d09f6217465e825d19e234ac03e826c891735bc2458d190aa2355c0378d770c9214a43108cd10af634ec2f7881510ce19ec33a82571a5621fc328cd830c4f1b6c6b245ef80de35dc3248517035233c22bdc26116d515466b7848b1a3214a40378d7719a215441288275050a34ac5ed8d3a8aa335bc2458d1900de35dc024852908fe154469d82611579154603a80ab02622af412b8d2b10fe3ca444980fb0aa114a60378d77099b11c46b2448b8f0a35f4320827d17b220020ffc50f1efd023623a8d6480df01bc319848b090e023462b871309990236668806f09163594663808d03fe36ac78f43319c96360a0ffc6331e0d0236091803300b60944143827f04ee34ec68c8d2b066202343bd81ff1c9e33c410d8ed10bde355c284c45d12e9122e037850918ae1c4c319848b099914266b7806f19a20214019850909ca0a1c0e044e5998e016c0428d651cde11cc047877d104e14a46ab88910daa1bec27285d31b1114a602d808f0ef239dc7488e4b1a563bd46c1450999a235bc019806f198e016c042850919e201fc03e8d571a5611847378e968a1302140ba81b888fb331c02d80850102355c2948e6f08c23cba037ccd108fa01bc03d807918ae355c69580330c4e34643288d6f17de11842848e81183111f623e8d190af635bc328c4871ca515ee5fb847d1a3212fc6ab8ceb1a5633445cf8c57006611847938509981232d402f808f024a359225fc0551db911f6668847d1cba34aa23ec57b18ae095441d8d5708fa223c26085251b0635943288509025e32d42568d7d1eba0a1c69d84bf0f8a11cc64a8cf0907700f46b287998cae15ec62b82550a1211747cf46278af6315c12a80350c66004c03b807b19e2355c60f8d6f090e3bfc778842f19a2361c27a813702a914261728d770af6315c12a883b050e34ec284844f08ba11cc6ab8d6f111e130477f85410a4a360c668907f19e114261728d770af6315c41d82871a76095401a805f01261dec3bc8e4f1eda361c3138cd11c2a11f4284462785ca35dc41d82871a7615ec62b803500be095404987790ef6393c198821b0c4e35f437b87990a1336a46ab44bf8af6315c01a825500be024c3bd8e4f1eda361c3bc8e770c662fdc2928c191aae11f425f84bd0a1210a241dc2e51aee15ec62b8255006a20ec02f88650ef2024a432c2e51aee15ec62b886508fa355c41d8da890cb0b946bb857b18ae095441d8633132e049478e8cb4907718cc22e84731aae3c1c6b7457b80de04c4144886485cb0b9465a804f016604bc5d78d7d0dbe15ec62b806f1076113c23880ab1ade0a1473f81ab0362337c69d483b80de04bc02782570c96188433c886110be393c7098da91aae11fc05582851a7639c46da8bf08af70b9465a812f01662ebc6be86df009e095c01a84750af621847278f7b00b10b960748bf505ca315c02f8475024a423c5e042e584ae18840378131198a355c0368bbf08b6360c1728d15091235bc12b8d5700da18845df8d8308b602a466c8d3b035220ec2a985291b1217ac2e98ac09a2b012405582851a7633646b78e7f035606c466fcd8719e23b346684cd984ae192c2cb8b6b17e13316024847f095a22246be4cad834633c2655c4c1198d32862348d64993f352c64dc4511ac932562a08d6e986334ec1308d190f0a35f4618848918ab352c2548d649863098468c87851afa09d427b8c31100335942568cb489ef35bc3378d4b1002123a140c64904ae096c68c8d3b050206a46c38cf109ee32f2400c44f1aca200469582571a321e1460ec4a91af9200630f825110fe3b546c182c90db619142558675196a218442f8e3d10da20043638cd10d2e06bc6be8d3b010e098468c4c0f8c3e0a1413e82751a763464695823b19f62fc667881a319a12fbe03b807b0a512a4e1ef8a92979707d40f985871c39151e01b8546976b04dc1b2818292ef0f34734492384ca3e3211dc069047514d62ad8534923b15ac6cd424583960912488c26519b122a62de8bca90ef1d447e647bf8b964032372ccb31a451b8e1ec8d8c85a70fcc169418587a60612194c1c706510ebe2e48d9c8477096c11d43538b92371a15bce57056d0a663648298865f0e9481842e18c16369a16ac0c9181d087e1cf821e8597) (ReplayFast.packedGroup 6 0x360c6188956806b001462b803d091235bc22780091aae19240198517195900c60198065007a113c0048d570c92001462b84891ade00c46788517102a219c6b2884b0ac609440e18d7c8063001462b81a3006500260028c570e2611fc01e8d76800b01bc6bb80351a32001425f8d56800b00cc0378d77006a34641418d3b17ee014c0398cf104e234ac12c813d1dfe35bc10284610102331c03b8ea7000a32d405d8031001210ec3bc85251c263c041ae81a103e2142c7c54081806a34640378d7717ee00cc029807319e209c46958657050634ec12c8c09196a3594018850880e700cc0378d771dfe00d468c8283010a05d40df4035806a00cc0378d771dfe35bc0298edd1aae35940398d2b04aa307c32b8cf10a12331c03b879880e700cc0378d771dfe35bc0298edd1aae025c6c380731a7600d413c80891cba11f427240738c5600d44b4833304be3e5a037c06f1a5601cc01e866f010a00cc6b28497010214447c58d18810301bc69580731aae192413180350a12331c03c808c80df01bc3c0886704ba00f42278033012e361c30e8f9a80df00f4227808500de346448a8d6505ca39ba037c08100de00ca040c25d007a113c0198d3b1882346410280ad010232d415e902d1b0e187411d8cf11d4e113c0428e6f012902b6325803d089e00cc3c088671ea20192040c05f089e1f12039c08100e50236019805317ee023413282631a7609b468c408d80e6355c3248207007a113c0198bf7011a360c33282df199609ac68c80351aca142466380ad023a049465a8ea703ee093c75440ad806a417a046c0731aae021401e866f092e018401985111aca2efc7b1861b196a2fec6be4073840e00f4227803317ee35940398d830c8a1b6c4b68d1904c600d46cb88670f02366466382dd1daa09cc69d8d91001233c47538cb480e701cc1288cca80e701cc2f78d3a80e700cc5fb896d05be3464720803506ba3e8c032c0971b0d00f601980531c2a361c0328073007a315c7298d19006a3db47278861015a3f946be808d0cfa047e36f8d64815b394c68c8073006638546c38065007a315c01a8f6d1c9e21843dd8883066613d4288871708ee35ba01ec0ad0066014c08f8d190c823dfc137803c823f047c6b780ad00e601940198e151b0e0ccc0ff84f504321eec727888310c2133438b4219806638546c38f6d0076254c65a41ff8ec600ca08fcf7d006502b60198f7d1ade1334039866f00663854695864b1b0e019430e8f510476219c6788781015a068c62b40ad871a00cc55e8085051600247bf8cb502d60af45ce4073806634ec0398d1900df09ec03740739a7602b4695827300e502b669d80ad00e601940198e151b0e18741428c57006a017c76d8f9a815b01cc142857a80e701cc62b808d00ca2af2039c1af00650196019825100ca34ec0378d1904c606bc62b406f8c823372032c2510066014c1308d190c823dfc01ec16b045d00ce0378d77091600cc69d811f007a0944132826104b6315c68c8d2b009239fc3208f7f045a08bc03982bb125a2e1c5f9403d807a355c08f806519e201ac05680331a7601bc6bb8cd103fe361c4918ecd18ae34ac43f8d83177e35920ffc11f007a355c0198d3b091601bc6bb8cd11cfe143c62b8f7f08c634143db8d18823f00f46ab80331a76122c0378d7719a2113c2448c5704ca0184294406580ca02b6245806f1aee188430e8d1903fe361a032c03d1aae00cc69d848b00de35dc66889230356315a01ec0ad006634ec245806f1aee33445fb847b007a34644b68f7f1a56143c286850704b6361c30e8ecd19e20a743318f3d1b063a6c66380651aca08e436d8868807b122c23d80ad006634ec0378d7719a200f43108e7104c2393c430811f18ae39fc6c38677043233c47668d2b1f4619ac13a8c1484330a743318650823f00cc69d806f1aee047c69586e11881047e0198d3b19a201bc6bb8e710f7a1e042458ba919e202346c840ad806634ec245806f1aee33445fb86490c9619146ab8d2b1b0611ec4b68ba9112621fc16f8d1919e2149462b8e411ce2017409b835d015900ce0378d770066015632486751aad00ce245806f1aee33445fb842f1a5609cc0da8c57043200cc68c80550c822eac4b6826d17b208b46ab8079196a0ad42318cc70492047c1984219891610bc6958273036a315c0378d770c42098c1cb8ccb1b061dac10c847b1aae35940308bbe843310bc6958273091606d462b83971996360c0378d7704c6086465a8f6b1afa1a5c36b862119a200f40fe88f31b2e218472788590ace086c37f8d87064e18f484d439780de35dc1318cd1007a01e40408cc71aae14246b24219885e34ac139848b09f6361c73f8c570dc2086449d8f4b19e2331c1cb88e889f710bc695848b00de35dc66885670f6a1e5c27d853f089e09cc2318d571ea6148c4498f1519e113ee66885671c9e218403788631aed10be0378d7719a213ec68c82570ed61df462b805f085e013c65a85511002361a2a8c42f009e32d427d8d1900de35dc12b876b0efa315c02f87c5043301bc6bb86210ef61e0472788670432154433c48018ace1ef43c087c599823592217c4fb1a3201bc6bb82570ed61df462b862119a210bc6c388850acd10be0378d7704ae334401e848b0c7a143c217847b1aca355c1728509198d1df60da848a8ed7)) (q (ReplayFast.packedGroup 6 0x1740998c390d721bcc37889091a36095c6bc406f8c4a01b617e88f880cb189417e88f90c4a04c402ec207040a304437d851880b70fcc623405983920f6c717405589b22a6a01fc5751ce500f610382051a26349c6618257059e35cc3788d7a806f380c6ff8fb31fc62e3a01acba700a21482019c673011611e2018c13700c61d72004c063015e1d92002c0091aee00146a5803108ce3592018c0051a9600246bb861f007a00d462b80371aca00cc69d80310ef61e04727888110ce12a425583611afa32d46c487391b0e3db47a88d190be61c5419382c4806300cc69d8009000a00d401884931aca352c62b8037007a35dc30f8d991222331c678805500be34ac103866b05ba30a401f826b1b06346432286db095619e465a88611d4e393c7388cd080ab001401a8c571a9600dc01e8092806700240188005006a124c62b803d00aa002400280331a9600f466b8d768097376c25c403f80b632aa01ac0051a9602246b287851a3200fc6c1887f1a5600d40048d770c9600146a58041007a00c40258d871a3a35bc241806480971bb434d8637000a352c2558cb505861ada01fc0051a961e1468c8041007a00c40048d770c3e1914025867910c2217c71e8e4f1cee21b41bb82a11aca12ac65a8043026604b476c80e1198e009c789837f1aae34ac241866b04ea0c546b7824b07ee347401f82c91b0e33443638637035e068c34a86170e160e12025c0090c4e35da01ec03d1afa012c02c8c568097012c6958251001235dc5fb826504c634ec02e8d1880b300c40048d77000a016468c82611a7606d427b4059807a1e146be404b801235dc12e825700da315a018c03118ae012c02c8d6480bb18ec15f9009045600540098347067e093416d8605053e0dc41234059800a352c2558cb500b23072025c0051a9600246bb861f009601746ab806f0cea19ea037c05d1aae012c0188c5700ab219c3c080051a9600246bb8055197d01760028d4b0062315c00483c31aed012e0188c57001235dc0028d4b009601741e18d56809735940028d4b0062315c0048d770c3e1de43c08e1310ce12a47cd867b0cfa35f469586450daa360c34d804b1c1501766b28d3b000a352c0188c57006e00246bb861f1b3224446638cf10982360c322867b0956218465a8e3d00ba35bc2f88bc519a234ac1038ea680bb00c462b80091aee00146a5854111263b3c6954059801235dc1288263010e346202ac05f00ba34ac7a98cf0809700246bb82c905be1d1c6954033801201546bb4031806634ac0028d4b12a600c2019c0051a9600cc68c87851afa012c2578cb4809700cc68c80091aee012c12d8d3b04a200146a58059036a355c1408d6e8097012c6be803300db1e1468c404b806634640028d4b095e32d40258d5704fa01660998046809700146a580091aee192c30f85490012047c6bb4033801235dc12b803310c2012a019c0331aae01d40028d4b008200246bb825717ee393c02c82a100da00f46be8e27089a35942558cb5008604cc07080e3015602dc80e81dd181e14ec6b7406d800a352c04486d5001235dc12b864b000a352c30f86ed1b063594255837f196a04b4663404b800a214c6a54035800a352c0048d7704ae2152019c0051a9600246bb8257006620544338c9c806700246bb806d1e91002601a8c5700de33440d7806f19a200cc68c804b006a315c0048d2b1a7602346b78073090a355c2cb8cac80e700cc68c80091a5634ec129806f19a2012c040803518ae068c039408d806634640048d2b1a76094c01a8c570096020424681ab00e72a94678406f801234ac0198d190096020401a8c57000a352c0378d3b04a6069467d87b51ade39dc246807300c901be0048d2b00663464025803518ae00146a5806f1ade13e44018e77011a1214032408d800a352c04086910dee022660e8d64809702040028d4b009635bc2328d64810300d41448c568097113c0258d190c6a02046d08d568103001464f404b80de34ec22780051a96012c039c0051a9601040048d2b04a600d462b865d1da206c476b8cf119a2361c09b84fd02a901be01a853e8097326c6ab4035800a352c65080351afa00f60028c54806b00d469d80091a56017c0028d4b006e00f412882551a320a0c37b8c63057e33441a58d87139a202c3c18fed011d00f601e80351a760024695805f000a352c0258d19050633444b286291b0e0d2c631404b9aca00f40048d2b00be00146a5862d12ca33442558cb50586012a01ec0351a76002469580051a9600dc6b780331a3209541438d65095632d401e8d831d12331c097806f1e0e355c0f484a9059235f437b82c3060501be0028d4b0c5e307201ec0351a76359414380051a9608f460e4035806a3464019c0051a9600cc6b24035801234ac12c805f000a352c01a837319a200f43bd8e4f06ee0a840258d6480cb3a446ab404b800a352c0048d2b006e12ac2548cb51afa012c79887371b063a24663403d801234ac02f80051a9600d412c8f86806b00146508d4a806730242558cb4806332d42558d64801335940028d4b09520df46be4005801235dc0028b9f18ad00260028c570066068c0028c57001200c401a8cd51a5500d60028c5719e200d440b87c90066054c0d78d3a806300c468c80091aae001462b803d1aca188401982e51a56068c43f81af19e2) (ReplayFast.packedGroup 6 0x415c36a829f060a033c81f8175025a0a0214fc8e7053b38d40699057050a407214cc4d309b6229a142c15703b90a0e208840f0b7e3ed45c4427184d609c4269895484e3239c3a983cd04e216b4135840d11623eb41f48921080a1fdc6ff8e73207e0a346a7896b088e0a72140c9210d820a0213ec27d11cd0a06208840d127225ac3958e8284fb017c4bc427189b609c213dc7350e56001213cc43d156e25bc0bf84ef09e21bbc7518155084e054a13ac43d1a6509ce2e385af0bd109c6205840f1d2616a471f426f8d3e2a4a136c6dd080909ae2d6803e84c7071c208840f0b0a1ecc0f54261887a3c8c4fd425d87ce17dc2fa88990f561fe45c781eb1e42304a12cc43d2065095e2e58fd484ab18b42368546849f0fa414783cb05fd09363ab8f8284970c6475b4249845a091e41c8ce4847b103c20887ec84772db42b08b7281bb16b43a2407381ba01ca117c15703fd08b62d08960844f1a7c3a78ffa84370f2c54d42198b52216a105c29b017908261dd8e3080330064813420780323bca102c0190cc107fe00c841683ef006414c41f18032089a0f2c01918d1011600c804483bb006471d41c38032364a0d2c0191975067600c8e1082d30064367415f80320d4a0aac0190d91044e00c811282a70064666410d80320432096c0190339049600c8168823f006466d40e18032057a068c01901a1036600c80d8817700645a840ad803226d204ac01918e5024600c8c4e811b006430b402d803200b2034c0691e05022678687408103083c19c406f83be07841d98587097101961e48a9a80bf171c75e40278df61bdc7fd40218d6e2a4a00cc019004201bc4a54019804e00843a78603003217b4762402780421d3c02f80650c4a40547fd82fb0032009c072806f01121cea039c653194901be3aa897080db0e545ca405f8c4a017c17d806480bf1894308860300be01b435b405f8c4a017c0998207040a01bc032c75f0041017e34f86250c22180c02f81310d6e428417a82fd0dda38d40398207040a2f7c60684ab040e08146848d1f04ae351202fc69f0c4a184430180650216017c35b82fd1c6a01ce47588ed116e0174478406f8dee146202fc611040e0814850851880bb03346178bac807b31e421c8deb08de3232010c207004234b45fc805d007a1894354805f1c5e0f84048901500de04241fd8cc91aea325c16788b505ee23b2037c6a90c4a01bc17b88f480df1aa41028d1b0c22182c30180190c2a009c35b80e51afe1d0c65b859d0b5a022415484ad121622e462288d080bf008401e86a90c22180c00c802707ba1adc0728d7f196e12b46b3405981ca04d2010c03d00ba01bc02c8021040e017c5498cb307c201cc478830111d6023472183f7119e23bc26185c30fee380c6ff8fb30e920da469340738c161844659884907be189430182070c2a08143ad8c65200e40740978f1b09920a2c2408f7080bf00f402e806f00b21894308860b00be390c36988e300e602040568945012a22f2056c8b91e6d0206013801901ca1fdc6ff8081121a21dc47d40818ff21e7c308860b0da608145d68c9717fd017e01e805d00de189402f82f111e223ac45b83e91f85017e01e805d00de017c0408090812b23fc4558918810335d445c809480bf1844305803d0da6009c02e806f0032039402c80811c5e0f1c02f80951ac212b465840959aea325c1f48405116a1fdc3fc8dff0f3e2eb4486901111a1017e308860b007a1b4c02e8059004202541038019040a357c6298d7b1a26349c7b1805f1aaa12ac8478d471dba35ca04ac02700320394657408197da2e842568be680df016431286110c16081c104820b040a30cc17682f71f620f7447682c7025e1b4c5d840598c4a1844301820904161adc61982ed05ee3ec402c88ed11ee23c445b81cb07ca0f3446784050fee37fc8084021807a1894308860b0c0601bc35b8fd305da0bdc369802080df1894099813100de0b5c8308ba480df189401e82090416025404040218c4a04c402e803d00de008447a40818c4a04cc71a805d007a0204052808d91ee1a9447540818c4a01740998131007a0474308860b040e32bc6938cc3015e186415186d305e223ac06688b680bb02343128081026201741288207040a02b42c68593077216645e6883f09961d147958bea815b00f4128805d0c4a020404681330c16180c30a820b015a0c0471a80bb01fa0f643458207040a421c69a8089072a24a206eca8d0ca638da05dc6250262184430588490eb6008626481d30c1600846cf84831f9e1132056c6250412082c04acc331f61023602e8081007a1d6c045c5ad036a39ca043c8490991020601e8207040a1a1c28c406f8c4a390c4628c330601019609a862480bb094401e8207040a152c68d8d7904ae34b201ec625040e0814037803d00ba04cc608405d9c6a009c31282fb00320394032805d1195019601e8cb680bb189417d82f500ba033447d405d807a01bc3128207040a34b468d80dd04ae36143788d78807b017403780650c4a0bec17e82f5040e081437986f90df6074c040813317be303404380890116023401e88b4811b0f941f388d28117189417a88bb007b12b401e408991fe033445e408783ca0ecc65940818df601bc10382050a3101ce308860b0c0618544a1890b1236362c463405d8c4a23140378065040a))))) (q (q (q (ReplayFast.packedGroup 6 0x38d405c89cb016e050c784410d842a2d7c08689d705de168426c829d0b76176c4268e0306ce2a1a086c9d705de0432122c31907360914825818f07f20b643ca40db81b600b210acb7908f22dec4eb84e31f55084e1098215081511e63aa8b5e86b70d6c008443b940a0f342d18aa88873168410d442795ee0f2c213442f81921a941584427a0862a1a20bc6b50d5a02320f9ce610459043658f8263147d012e1fd829507b60dd402581f3021a070c6d88e0c8097061c0ab804a867738a419d41d787a2075a20ac8391d2510462b88d6a881f16bc1ba83db0176101c00e8284881b1c44282437587b60dd2205c3ad078d0aee15a82bb078900c60a2802c8017002c018400980160022008c00b00210f1e00588428787002c42c43b9801617e21d6c00b0ed10e66005876080e701cc546437f99f2302a1becf8f0ec637d21b9cb4f0e6a3f5c0024121824222ca1b3ca6b163d0d867e186a5019a2eb41d58c2d1f8d0cfe1f48dfd17710c0e1f28e6485cb3ce43598e010e3605540fb86810df90a0e1fa81c71c0637fc1b387ea806b08a47d4803484bb0c641cc8b8a82073d9c5cc40b38ab20dba005c1030506239c19f8411081e02cc82a88991972168c1b081c50b76149c1e682e500161e6c12e4283867e16ec1b080b30b4610442079055038a149c2ac87ab1132236480782e518163ecc5c786b9128203a40ba872506dd040e141905b067e16ec1b080b30b4610442079055109e176c081833f06c202cc208840f20aa1fe41b9428386060cfc1b080b30822103c82a87f905060dce1e68f3685070cfc2dd83610166168c208840f20aa213c2ed81c50a4e156444c892f114a0fbc14184df1282098449e4303867e16ec1b080b30b461044207905506061e9c44c85cd207e042446283e10e961ae426584a30386027c46f80bf01ae261408a890086d316c404a873c86c30cfc3aa894c860702cc19f85a3038a104420785bb0b090a663ad80e684fb13ac83d426d879a05f42e0905284c70f940c040b384da02cc4b9423d9c52144a059c8cd04fa3fe41b08ff9053209f47fc83030332102c206901d1c6a415c0ab823d209202cc016807b1a7d08f62dd855911ce071c1fa8263047a0da40ba88990f561d3c5c7900f14f2302a181c27d1ff20f7c2da85590816103471a902b087a0c0c3a7837311ce34cc27784151a7d0dce2dd81c707ea098c11e81751132000c2a943699c6a3fec5fd840b1a9a174c6a043039ff6102c2068e3517f634fa0ccc303177606643d241ff83fe38d21b2c6310c5e2a4a027c449156d003e0278e9e8017003c0058411081e071c1f387f104c61fdc0c1836508050d864b5855b12c50a9e15381e285cb104420781c71f6a0fd4172406f80de41240b0815706ed0976208840f038e1fb412e42618e921d2c39286b904c1040e26c88a480df0644823904900de0eec1d98103080e41ac0ff430380a638547f28a9284fb253419f87550b76233413e8303203a1d542dd814702c605941b9892505320da41b088dd071e41444984373881610441b943038816104480e8ff9028e0dcc4ad419997f62a4a0aec4f10332057467a427d919a0cfc13e88b109b240740a381651c6a02fc181896284fb3fe413e42d78312064c0ff427d84fa407404b905702ae0a641bf83ad11ba0df4498893f0e561d5416b43ada03a38d41178099028e02fc2058411081e14044178821072e0c0c25b84d709a21a7c47288db020a3fec2208bd109250e5e80e8e35019e0e1682b828486ff40740ab814720ae09b42058411081a2574470850106fa20a449a88330b7e1cac299433186ee2f2a13ec27d0b4209f42e0837f10362134198437f8b82071c208840f0fe109f62e081c704da102c208840f12ba40742d2814704f90dde081837686fb412c1b8837781fe00b20f9c3fb021a07ca1b9c59f0a0220ac73c43718206066a1b4c411081e071c29342d78b721044206906305ae1dc41d6901e86c3104420785d906c221341d487f086c3104420782cb075a149a04bc3df0b6a39543d28053012e10c431c8a9286a714040a387a4868f1d54201433f84da25ca198c5d90e9e3fec34f840b081e0de425b4303881610442078302862b157428042d78822103416b43038b4a0bfe258881f0a0109b6136894c85cb098c16fc52d171d09c62d682de84db09b41388fdc85bf1d642f342d7847a20d2136c26d12f10b160ba903e84f70d7413d42a98e6a0012151c42b0852004c5f1427d90821402138c27104da09f2138c5c305461d3c13881c70ab209b42058411081e16943f8879d105213fc38889791fbe2e8c4898bad11990a8e2e181c707d21564136840b0822103c2b882a90b5e0a8c3f887f7105209c42808147080e0f1c20242a98ae20aa42d485a511810aa62b885c3038e0fa42ac8411081e1fc411e82630f3a1fdc4148899171e102c20888cd12c6317c5d68e391fea13fc0a38913071a0d94495871107aa3fa449c42a384d6102c2d2895f0eb23fec72b8d4c84db09b42d282711e210a662d2896284e315c44b1426d8816103c20882710b86071c3f8881b04da12c405f87530fee0f9c20283cd1c6a2332136c2710ea6170c0e3823d1132403c20784110fe21fdc1f3826b09a60a647a2826d120a0f347ed88be853f1a7c140c711152509c613888cd1c6a239c37283fb07f2) (q (ReplayFast.packedGroup 6 0x35c404a8129000e416421e834908fa0e340c8904903ca06ea221c44305ce039c003444385ce35c40949059087a154c0c8847c85cf062c1738435800e172400d80a3086a1bcc0b742e7831604a4003811920b219b20c5c8250252024c0038095130e062c4c985d1049a0b9a1acc43d0b42154c0ba8191032e110a1a4c987201632e215bc4d1137d087e333865b092d011e214863d056d010e055804700862f4a094c0070252046410f425789d60f540b580df0322411c76381a504ae0eec111866706b1087e09480070b9e0a62094c129079a3cdc09481f19dde1fe20cfc261075d04a604a8129045a2134701849505de285c53589ec8253025411688570ffe21343eb8dff000e390c0948495142e0fa421e85cb080a0e9c2dd874b19721ae439284c91bda3a9407486b305a207c411986810691062e2b7843d03960f540c88d330316162418c819f048a087c28b4129812a001c11688570ffe0ebc26c80df209203a40f2815304460e8c81e8129071a02fc04289bd00ad0ebe51c8561147909e62d1859f145909d60a88e2a80cb16ec5ea4007800e09e44e4400784f212bc13a8065000e1acc2d883dd0e8a1c7438c81f7075e270c3978ee2875f168427c427984ea019400384d90d660f742d887450e3a1c640aa815f04f22f9c1d744af84ea019400385c90ab21acc2d883dd0e8a1c7438c81f7088e3f5413cc1f7088e05542e4815f05de01dc75d427580ca001c35985b107ba1d1438e871903ee055422384c9039606441d74065800e02542d0827500ca09e421e82ef0b7611f427885d888fb17242ac899308fa2dd4257427989ee019604a82750b42001c03282ef09ca142c2dd85d9109a213c701879f04f1142e21e85a10b920fa41a686b913f63aec75284c90b2a166403b850a89cb001c03282ef04ea14a453e85590b9205bc5ba84e48a5315642dd83e904c2142644f8823045909e613c8ce513ca29ac507427994ce29ac57f4275800e09d427b843d032215bc69982790b123c6227bc09520b213dc4e389b3130627142688e4d1fe913de82c85a109e22dfa21bc9d51fea261a13ac007086e3c642c4827500c910de00380650ade064413c4065812a019484284d90bba213c3cf8b3119ca28d2032c0950b4213640328927144905be2b7816e864b13641924435887a172413c812d021e309a003c525000e13d427588250ad6024c227843d1eaa065c6b88d59101a019a1aec04911110b9e4ed8b65148a098c5924067886e3a4421a80671a5a193c66482e71b09001e04a800706ba13dc0c8856f20a2062a27bc5a1132616f427885d10bb50d76003905913a217744ea884f0f3e02541ae44bb897614ea278c84f0f3e27541aec9871fea26ea049c9d11acd0186030809308aa3aca049cd5308de312a030cd3f1a8a118c6244007800e15bc28440078a4a1424227843d104a01841ae81971ab233cc257800700d61552030c8250a1210f404a852501263d542788d5900c20e84294418b9eaa13bc21e8553112a25ba049c43d0b4214940ba818b0322356403083a11a7a363c26c8abf09ee2d1a030c44f04a202a462c8061086e205c3c180931e8e00bc0b98cd28a5306fc0dd80a302e514264e888251acd12c62dd8b0d107912862718a8a892b173c3ad8b68850b172414242c79efe3f94163447d8ab205bc82c41e787b600b406d81e68887264c4e185d1157d079e0b081e6886316f484942859dc2155a0b7c43d08f90256142816f09d614a42da81c90b9e122c2e48d0b0942128c04a84470b42120c2844285812e0a142e7848b0a7e156482c8431053a264c82c8559087a12c4277872306ca123a218c5b50e36058c24a8013032a3894221809d037a10c41cd87328a7f0a142d08529053a40ac4dd89930a670f2475f44f996fe0d7427c89bb0792148a294c2851391148e1f4884d10ae2e0c3ff8346899b13446e5449587b6058c06f84cc886317ec32d8431092904a609485dc86b30cb41ac451782a613c479e8ab68a2317743c8812a8a1f162c05e450d9dc21422285cf3d0a132adc2ab85590e4a3bea283c44902fd14162778ec889fb13641e48e6489f70f241f144f994de183c5394483832a120a27bc5c90b7627bc84c85db109a1ae40748b9b0b2a2f3a272d085087a12ba266c1e701b7034c06d44bf832a153c03a81b889730c7c7d844b18b922adc6ec854c850b0a141ba83f50b42407471a815701a600b40ca8449095e1564422834d20ce1c9435c80e91d9512be2a98725176e03a40bf44ab84b24212246c0850035122e5d18a930d661d6a142c28514fa13642d08a9b079240ac537448589a2397a241c18b00591206221849088ff15bc0168207204511f675d819512dd0a161ba81dda08e0eec8248191021e0774142901a88f7411c1dd819110fa0692192c5bd0eee3e7209fc13f064a2a4c189c5ff062510360d38f7686ff03cc26a837e821b04347f88b7b13ae04345af840d07d21d4c0c08a3e881b0fa426d85ad0ea600fc5b6902b1ff2407471a8b3b16e6051c05f83c90b4a106c20287f9103a20ac25984b10d3e16042068a9288f3090c6ca443b87f61b92213c2c3196d04365bc847902190d9e2d085610836175c16ccf75096508561e68788821b2d7c10a89d7021a0b642d084d9043610ea16cc9d7084e16d41ef81c9203a078c2e68161050a) (ReplayFast.packedGroup 6 0x2cf45a9815d097e1fe20e9c28f0fc61f7c3e987f90562089c0ae405d85560cf457d83ad051e0f946c58bad172a01743a7879d071a1a7c70182d318161ae40748b3f07b2074c3a1437381fe02942c681b6867b2bec1f28185851e0612155c01105560b3e521902b167d0aae57d8a4305fa16d41ef84071c6a02fc0a383c905563fec5d1869f0e2240bc3e887e10b2e159419e42ab851e0f243a7859702ba1fe43e785650555085617e8c2a81832cf45ca401196c603045be801105da0852068c8c5207e0ef40c3818d038603447f5421580223f4c167838d0b2e30ac2e88a89042a2cfa167c75300223f4c1f48373075a2a2452183cd08021fdc6ff82cf047e41745bc42cf96120a3416743ada0b62a221b9cfd30ba108fe1f4823e802300445be421587f21a82008c2150022290a18bc30d071e0762167d05d169d08567fc902b04231d6c2c040c185e203020fdc5a90429030617b8a710eb603042c2859d03f615e419f85b70b7e385c82e8372818329c43ad85850b95023e1ac850080231d4c1b08afa80170f342e183e9080a159c3fb87f90ff6153462f8e031bfe1f2c06080cb1f6607b48078b8f026e018c00586c50d860b3416783ad00221de43b382830e060f1c18b8211072a09a41338671011d17462e18a43079a0cfc59145cb8b3a172c2bccaf90af229022e5c1fb067e170c52c88ab13d5167656685791425166604c802c8b2f3004563425b814e15bc21e8f2304b516360ac8167005916162da8e1f1ff216067fd8f99174515ee2b78f6086af0d5c39c8bd28407080410187ea8af315e45898361164115e64558d8b16c1088e111802c8a9f40fc084906d03a63d047b744db89b6153a2b3c3e91849158e1db8fd08aab10641ca87cf1dc90dae186836a8aa703346358bac8aa303a481b41858b5203340c28b94849f0e3c186824e8a9f2f242bc88788a9b16a44c2425b84b627ea2a5c3dd0d6a18c43a2446d9b9a379c2368c848a930f342e1833e89730a541fb84b88a8f2e5457b45419d0e36b229fc2fb08f914ee1e5852989ae311228ec12f1c69145e6c58a5a8a1f17644268e0317ae2d1a15ac2b50c11111e14d844687830f041db835486a702fc2538352865f0cbc6f9450d9712270a11ac4d9046a32a21b6c36d168d142e3cf82fb1b5913e65c48a72899f133c5c844f78796410a278c75515cd139639c8d62899f02dc5e7444787ee3a2a023c5cf14e2011a14bcb9915150a161e589dc82ab1b34716411f8b920a5c384859b023e055422384ce842f2eb42688bbc840b10f41f881ed03d603a40ba84c9042e081414244e189a2175a094c4d1025112fe1f9903a846b0324861405380a608d201dcc93007501963aa8064896313642e8434787d20d1a19fc753067d09b61f6826c8067138401944438b72110a257c55b202509ee292827a892b1d543bf448f8b5e00fa23ec0070219110e2cf8f3a886b0f9c829442d87a63cb2213c5a30bad105e1ee86b30e89057e38c871d02bd102e2d190b687af0f941f38a6286f7168c1e682ca816716f444c87ab109e2e3c8078fb31816176439286b902ea03a4059436387ea10f42e48e031bfe07b40f580e902ea38b477086b906c6155a08fc3d9023e1d021acc41f083a102a0afc15502bd0cc63ab8b2483bf0a3c0ef423187ca3d120fac3d90e3e1cfa0b6c6a50f8d05761e58e7a825b05540e940d58b9605740b680d5019e0ddc09681f482db172c0ae816d066204b41bb823083bf0f4c0e2830d0d1905b61eb816d03bd0d260718ca8866f001c18242319c1a0ef42878e98809b08c4028804d0f490a5e2e482971f750cb62d0804285cf0d9434440899ff616d4044416f890605ba044c089082d0b8e07780eb07590ade1998336852f16c4685425b892e12443198e7c84af147438e842c84a70a5c05e4235911238543a24217887a3dba0f2cd3503ca096c33441e59a22094c692418b9aba34c412d8d20812716f43d48f9c807700b406d80bc800f173c0038995000e1d3c01d80931e32380479c871b02aa07dc2238ea48077024c177803b0126001c3a78f190b62162c2c385891e721acc7fd84d9031610f42638d3321623ac45f4807283172cc451a8b5d16b216ec094416f8ade3d52094c5a30ac23de204ac47708d631c2049c03b000e011e3a88b6480771d54003c03b1392001c5b4404389ae3f12003c18b104a001c08c803b1392209400386b300360f542d080930ade06d40d581b109b2011c17c804302de1f9c5e88ccf19de34c46a08d4f1aba04dc22a8edf0961024e412803b086a421426c8d5a80cf16c448e4049891e012424b403b812a0bbc292812903ca024c2278007012a2fe4711843d1ab2019c4088871101e393c14a82c90b420f5419382a101be15bc1ac8725046a361432782571afe0b0c15f84270fba346c01d8601040e085c66482dd1821095e34b86c70db2019211ac89505c6300a0f2c09503170bbc4124095812a062c094856f2182359a0c5c007012a062c2e485a107aa006c359856f035606d40d882f902de010c3f3850c80871124021416fa08e41241dd8c6106a10256003809502d62f940c5844305f213ac39282e717f204a42d083d50b9212fc0f2837b1a5a0ff411a843d02de1b2c44a832d1806147c7368f6e846b26bc03282b7046a291a0f2d05104ad0256221872505ce))) (q (q (ReplayFast.packedGroup 6 0x13c4454897c869f085419b80432056168419289c90a1602ca172c01b05c904de05f813716b10cde1a7875500b60854021834f20560cdc17d8366866f001c1b34285888a1a0424b425b9cd215e414240ff8b46167c4f44043808e010c5bd902b01fe010c5af824d147d05be27585c9087a029c248842502de128c10fc101098d010e07f8215066e40ac02183b108861564522806716ee362c2b08afd16e210f40538497092218cc17b825b043e1a2a221c3f10b7a15e452243b1865a0852126c4d70499010e5b282152056019c13c804281ff016c10a902b069e2a2c4f683cd01fd0d9e52d8d8b13d90d3e02d8a7c866f0cdc086433189ae1ee210ac0af160107ee2d183e70b7a21344278e030f3e37bc0f68df1042a261209bc4d106cd02be02d8331015e299409b834f0e9e039c0fd8b1e869f2c7c2ad8b1d0dc61f645854137962a1d5403385bd0ab22c742b08b19026e40ac0538a17069e2c2c1cd8197037a051c6f8835b86c61e721a7d02b142e047458e859f123e0fa40bb87f71e8a0bec56741778b7a380c5c18def03da0d3c7158177076104de2de844301630d8c3fb40af8662016c0578a650162030e3aa8b1481632c5458f85a1123e0f9c2de81c70daa17647ad82b3109e018c0bc817d103a20ac58586e3163a21141a684e70e521c9c29380b10d321b1c437887507320f0c3c5835901f213fc26c80c30c4612ca057c05b14ca16f42928067123e2c5458e83e70b3e1d5442285d91eb60acc42780630f3e40ac50b837b1be2261409b8bb5029e02bc1ad4443800e110a198c05b14ca0cc4592902b162a310c50b444389862b3a1d8c03900110cc61988b14874b0f2c2cf8ebe80bb2c9427189ae80b7017402d8b1486f33bb40b64371907241320cdc0050e562caa02dc05b00ba2cc203cc07903350cf642784ae80d7345c3b6405b80ba01ac02d412d96be157c5ac406b86e24174122405b80ba2724035833d0b46016a035c9c9067a168c0e285bb07e604b4003847d07620de43a78f39023225243888b5d20e61364273842708862134427814b1bfe20cc3f8879f10561d344039063093e12743c984ff0d8a01ac1d2870506b10ec63928e5906d90de62d18845023241ca096c33d06f21d3c27883d902590de619e84d90b76410457343738ab628f219ed02b1469091639a836d0009016e02d8b6483eb1364820418d8e56135c032405d80ba2c040fa805d031a1d5412283971449091682d905d079a16ec19f8b391652362c2f38ad505ee2a820c6c75500ba07d4122905d20b640fc0c3818d05fa07fc17d89f1143e28644ff83cb0bcd09160fa85a3079a0f9406a80bf0f11035646283bd207e237c7f5833c80bb01740fa80d506e205b658f827b1615035606a83790322091404f81670ab2285c0b681b686e30fe418c904b0736063c1d8837106e505b61c6849481ff16ec19f405d83ea05b4023816d01fe3f4c2e785bb00ba17c43ad8a4501ce21dc2d08a3d113e135c41185d50ab2156c1228a3e8be316ec1e6833f16aa09ec216d05d16f505b617d80ff81fe011c81585bb085a29140b68a0a8b3b0f2c787442d8b760f3419f8d8b15f903fe3aa83d901fe40ac216869d1456417451f82fd0bce27f2216c3d901fe362c56f827b20ba2bda0b6c4d702d909161bc816706f2064404f81b883eb07d4580875503ea26bc0fa822d109e1e7c749902b142d07ee2ad8b1c83eb1d540fa89bb03f6289414e8ad70433168402ac3cb00a907ee13189ba83eb173c0fa899503ea07ec10c8007205604342dc85a1130e0f3425883028433001c08c8219021a16841f28245079a1672122d02b130d07ee1f2902b03f508762d085791cd20f2c4bf41fb930e422c0fd41f58eaa07d481585f107ca17cc23e84b1085a098c1cd8319048a087451e45f38dc61c8423e85b90962168473285db079a215c51587ff12b20e8c4fe838d1d4117c6815847d043210b62d083e509b2098c2ee8a2a84330be412241f58eaa17c2096c42d09b21a7c10c81f50e7e1d0c074871b025917c6815869d03e6104a2f7caf30ac22bb22f6c72b171220dc40345e7872608fa2eec72b178517462d1875507d237da2e5c823095d10b6147842c8b531d5c2d183cd0c2516762dc84051cd21fdc2ad8dff0b032e244e0421d843a0f541a88bb3028e1c4422145798b4625da112c5c302fa1cac1124031813e06bc0184565831241a211bc095046d15361da88968a27005c00981a0812b144c04a846c8a271194238847318e9117e6428c1b08be31ea11bc23719050e064a3838089db0f3419f44818d6a1c7454944018ade12021d6c5b10e32105a1bcd04901be0dda19ec09f038503fe18c904b031e0dc41cd80ff0b1a0b4e0db80a51f11056e18f815b09d90b3e79a8e38802300445b142ad897e2262155c0a51c35089e1e99016804318340104215826e053c00441d38b2e2cfa0aec28f04624234156404d87be16d47ff804c818315bc248405d87360fe417b86a08023004417d805c80df413c799405d80220bd45918afb0022017403782cf042a2352037cafb064e01741f280c102ba01bc3a783c9064e290c59e8b530b6a0f7c2038ba306f2051c38881d30a2501be1e4832714862cf45a98a89047e01bc5bc415d851e0f241f281c702ba1d3c5218b531c6a3fec18680bf0d3e22320aec1c7064e) (ReplayFast.packedGroup 6 0x390c2cf905d20b6044c51f414f871e28aa072ce4320b62c3c5a180e50fd1052e1c7823e822b002408a814b1c86231482e905b07c22b8c58881df1689052e02d8b81165904560e285b90ab6139c076815120b640fc0ba85ed15b23ebc3ce87a10f3e1fc4416884f094a1752089c0ed0b72156c08488c5207e0f840ba81150f9a1fdc42685d501aa02fc2f68a01141a289c26b811305fa27cc107859c82270f3c5aa8a330226285208acdff10661f0429a86b903b5044e1c78e7a82073bb44e082ad0b01039657084bf16850096289802b004a039207ec72b145503b6721805a801b213c42b879f0ffe08c485c4009801a241c07683270012016c057836714f903b61938009015e0fc400680430e423e4c371869f120e03b407e823102ba1fdc1068e031e4a2f5c1c68343145503f63718b470a822f5a076c3270012010c00686e30fb22b7a006c5a1064e00240218525001a40ac07e80af0b72176442b87ff01da08c451a40ed801a40ac50540a3846242342ce400d864e0024021852500b6028c8518a8310ae1ffc057800d046229f2051c327001202bc0218525014603b46c5907281db028c193800900863d9c54140a3864e00240218525005e02bc1f885b90af22b9a006c3270012016c52d4009801a0bd42e7829900110036004872102d600341cf8171171a3c941e083bb063a0c6c11080a281bf157c51c40a382d2044c0764009a056390c0048a5b0012052c505802f0146086c17a89a6814700240a585ef07b2037c081831907361ac403581cf032e028c0164103801216f456f8103022a2e6457e414b8012282c2de85a30bb2040c00482c902422bcc48781fa822b0f34291410395ce002600481031c86002407f8a7d022a15647218a7d21460fa45d685bb0f3a1e7c6ff884f10d613441308a80822b3d9c7db41039c8627b203ec361151500260048103146a0f2c08a8a3d01fa0ebc1ec814b087a28ac1288319073601ac0cb807c8297167c51a85bd0a46176c17a84d9130d04560818a3d02060e9451a4103822a0024081812105ea003412e89c282070f4c16481030fee3cda08ac115210a41cc2de835b1b5904562d185bd1b79040e2d1812107ce05dc100828280fb028c3684009801201f451e83cb0b3e14a4522407d946a002603e800906c22dda004c07d0592040c2ad856102420f9c2d185bd1e8a2ff43fb87f9029e052c701879f1bde07b408a8175001203a44a8857b12cd040e1e985a31d7d01f62de810316c9019e2dd83e904b5005e2ac84aa801b056400685cf002e40ac0339059037a1cb2033c017001a0f640338e43059216844c985bd0bb2213c3cf89d5130e22b44d389c303aa04541f6814b029e01f20b1cfb30012302a00bd02b002d03f61b98a3e805f081c57b4017805e005c0b180df001a092c07e908484970034017801702c6037c09080fd075d058e839810d02420dca00bce43002e29f2017d02b005e16f400683d900ce092c82285a1145627f451a83ed0726058a125c02f0437282c0908ae6805f00341ec80671c86363c2dd802e80cf0c641cd8066840f156c57941bd81be03f607e820680fb0acc004906680cf01ac7c4401793da174452d400d837a272403e80170736003403381bd168e0fb4815827901c630d407484d9086106f603e85bd2056005c1cd838d07ce06f42ac821b134e0f2c20184350ff205d43cf81b9028e37c44c3421b8b4201f4090902b09b2086c50541bd8b7a0f9c2d0816386f61764165885707961ffc54a8959140101f600680672056005c1c68e4301fe01f2006c01707360e34721810d205600340b181590ab60dcc839826d1699058e4f685a300f90036815810d07360e34006815981ce41dc7c9400d8b7200bc00682790a1d00362dc83e7001a0e8c1bd87fd0b9628a2017c0ff0bb2215c3ff83a3005d01f64f6899314fa301452d402f94aa1c3c4c7400d801a2f5a00dc17d0869005e721801b037e07040ac8167005e0f640358017032a109c40485fb0cbe305c761402f8036070470c81bf07b201ac0b181671c8600bc527807d090603f607187dc80fb2b142ad87d9154d01ae18c86b1039e163200bc1a1002e01f4035402f8b7600bc733884f0f3e06f200dc01b061100be4cc89f9208a2a4200dc5591c8600bc07e8175003634f42d08d8f07ea0aca07ece430ab200bc81581b702ce006c62c8d3d0b42363c2de85d9109e1e7c07e81bd837a2a5207ec26504be35e468b8d1a805f173c16483f706321ac41ec86e3039e16340db824b0c7e1b440cb871b005e15dc227801b17f2316469e82db01fa34b43218872839f073c22340179d861a9c03e81a11012005c6d241bd93fa41344ce40a38ade028c0de44458b3e12bc2738f568887001467785311a9d10f6515825d13f9109e03586a686e30dc4213434f8f5a213a19bc45d1bc908762378d4283ab0f4c2d181d4840b16d40a18a928163027c2cc4043816204340218215040a1d5417d8af72056362c51f420596be02c61a78755066e0d3c10a8043205614fc03385a1064a02c410e8559040a0ebc6c585ee840b0f641f885bd014e006c10287b1113e098210ec5a10d3a3afa058c0670b7a087482c89a7016208c210ec3f10b7a08721a7c337008608541a780672056110c17d843c888716842de8dad0f3a1e7c1b1884f210a13845ac443d800e)) (q (ReplayFast.packedGroup 6 0x3d432682cd0d8614b43f58553165a0c3c0ce400b830601f400b811d07d2003406f81c701460f3408a8d8b05fa10143fb820300162a5208ac115159d028e2b9816f0b760fa40048a17141616840e383cb051e08c46228ebf0fee028c7018dff03fa37bc0f6806301ea32e480787eb0c9a14b436181390e06084c50f40df809e0d9c532400d80fa060c00b800d01be05cc6c583cd0b42071c08e82fd188a13445478903001505ce56785a1175a1e743cf8e031bfe213c0598def1f6e05cc58f4115842a0f342de83e90daa04745d6840b0f3a380c6ff811481bf168450b81b9079206f41188c451d7e1fdc06f84d10ab209f451b41bd83720f242d08a030377134462241b98b42002450d89ff09a2067e1e58c44801b060c02785a1001a145c5288a5f0b7613445cb400d8b42279c4ee89df09a20034435419d8622084a0c1c2f500f905ce2968cb880fb01f45b281730b7a01f40c14191831200b20b1ce03038e0fd41018162830736dc5cc4173809e29f403ec17315fa01f40b98a451b162c9203ec07d02e6060c57e800916820f9c03682f1159105de1e68176830729140b9c07d188605ca0bbc4350a5a0b3a0b9c5bd001205cc4ff8067173105ce2de84c30ffa208c5cc4171809e296a087c56b02dd03961188a6480cf0f241f38e62802f019c0728279028216f40878017145a2b845d6879d0f3e380c6ff884f0bb613445ab82591f662e3c2968b5a802f043c07281410ab6005c5af410f81ca05042de82790bb2213c3cf810f145a2eb4570410f81ca00240a085bd04f21764427879f021d05060278a7c821f28d45d68172820f380c6ff80ff85be3eca072c0ff021e041c072815902822bca0acc00915ad039608380e5028205620aec2f5163904566f781ed022a1d220acc2f51b162c7208ac52d02b1039607281079416041c51e401b871e006a083c107079616841f385bd038e05dc118828f0fee3afc7018dff0ab637bc0f68063049e1d2c3a481150fd61b140b840a3814612b40ae417785ea285a0accdff00c6071c3a587490c9a05643f58115050605c6188888a82b30a441498c6e822b071c14187eb061e060a087c0ff0b7a019c2d0810f022a05641268af11fea1e743cf8e03109e37bc257848502ea2bd47b08aea82b303fc087836116ee1684087811502830f9c0a88bfc822b0f3400481150a522b5208ac00906c22d02087c5a1021e0f2408a8529141104560818a450b7a2e62087c009144614ec4ff410387ce056207fc04f00fa03b407f8103009e043c52b8d8b07d2298403682f31495043e081804f14b63fd43cf87f90ac208c453286cd214638b454040ff81fe043c08a814080fb03b4027807d14b5019e02780090ab21684033817114fa16f42ec884f0f3e2eb457081739fea2b420b8c067146905062dd85d910ae1e9c5d68a56822b3fd43cf884f1f6d043e0048a5313c203966c582f50429019e2d0855900ce16f41f385330ab2013c2bc80e48207013c0048a6e81db013c4f640678ab2013c07f806681cb002450e89ff074a2782050c173039a050202bc4250a423ea402b404f81ca03b4081810d0ad613ac0c8804f00124124087812520a206e40dd847b01420e82076c0ed1ff20392076c17101da136408a40ed82e21364076417182ee05c4081800915ae09244d3418f848e176a0bbca0b02e316e40b885a3172d05c621c8a34827f3bb45a441158206269a076c0ed0206261c08a81c502062e2444c84bf1c8626ba08aceed1385044e2af89d2820f002451241038206041c82d8b46820f040c1f481071f86416c56f410781ca0a9c82d8a2a8207039482e82a7022a040c5af905d00122cec0898af6820700240838a1f145e040c5084107820e28fa08ac11507de2e2444c813f038a390c02d830d07a21d9c58a828f15cd04fe08a80e5054e28d208ac72b1712226c3f28e4300b60b14423411387de0452081ca3f038a093c57b40fb87f6072c80e85b5033a0f7c0ab8b9105360f147ca8f09027d039607281030172412471a83df0b6a2e4405b901d02ae415c0e580090b9e17340d28143040a3e841088ba30dd603ea081c39701cb044c0b880e51c86016c1e8818f0b76040c5708b0f209a410482283f30f3a137c2ac8dff04c22d5a081c5bb0b460fa42e88acb08261fdc3dc8e691bfe137c2ac826115d103960b8811301ca390c02d810302ee3bb40cf827b15b5067e826879d1bfe2e245a641039c86016c0b881c5022603944d589d70206268a0c7c11301ca27520b8ca3d0227039408981710b7603b47fa879d0f3e37fc42784af1cce15647218177210a09841f98b1482ef09244eb41718226390c02d815107d22ff20acc8570ffe3d12089ca350b76390c02d83e90792039420287f71bfe0564086859f022615640cf41598b3e16e42ad8113879239a2072d05b02b2390c089905d038a016c0728b4b15de2c6c1278b5a81cb0714072816b15b6362c582416b971237ec27d41599c86016c089905b1452056482e8a3a82b32e2445087ff09f628b208ac38f0685044e2cf8e4300b6044c7fa83d10f3a1e7c6ff87f9109e0454257805b0b3e05c41f481590806385c0c7838d072a16dc2ec85590ac205aa0b8d04707c206448248403071a16ec7d38b7f0e4a15643df81bf013e0dda0b5c2ab037e029c55c415989f62c1c1188adc8227) (ReplayFast.packedGroup 6 0x2d7a036c00f16be1d3c7fd8ff901ca38d434f813716b9015e036820f0756058a007c5cf02b61d543a7805701ce003c2d085b90a4a2d748398a3509ce02bc17d84f0815f1d3c0738b5d07a603345d687a30f3e1f4c42785d7015e2eb43d0882d0f3a07143888fe6815f0f643a0873f0b0e162c34f8ff71ffa02ba02bc7550e9e04542d88f1900ae174c17e811a80af04540938573014e0bf43a785b11e3213c45988ab500ae343a093c115001e28d42dc8525025a2d643a785b11e3213c42d1821682372cc4278874f156a083c686822b200617ec2fe8368822b003c292874f20e62d742738a35022a13c479c871110622cc208ac00f146a07145ae84e70a4a41cc13c85b9166205447d7879d0f421e7c3f8882d109e12942eb4027922e2d72007c00f0e9e3f4c2c2400f8e9e2e8c1ef8ff91c6a4074007822f0132009c3aa85250b9e15dc8398b5901da1332087c18919ed00de1fa8e031bfe00dc0f6900f1126154206bcb9914d9005e00582ed031e005c5b2832d01ad005e0b883cd031e005c06b83f1023616f479b85790fee380c6f781ed02ea03a42bd8c430229035e00b8171031e2c946218b14802f002c0688a6502e2168c53e83cd002e010c2dc80d702822a2a06bc00b0236029c17240178016046c0688a6514fa0f940b883cd024e063c79b8bfd0ffa05444118a85021e005c54340d181a2035c06a4127824e29ba08dc00b05da046c0c78b19065a2dc208dc00b05da046a029c5b10a3e014c28d411b831e05c42d1811d033a134408d82151f8a2d940c18a8a823716ec2d185db109e1e7c42683d1033e075c58180390292046c6228b64833f2a2c53e833f14c906762dd818f02e2002c09383d1033a416c0cf833f16aa05ac216419fa0ba05b20cec5bb02e2168c58a8b6509ba4174096418f85f6002a0c1c5a3079a06ea0b8c00b05f605c2063c41b018d05ce1e4887a82e305c47e9800a82e328d40b88a448283135c0a041718b4205c41e483e909ae26220b8ca4507620bb4005406b873601aa0b7c55b0889058e1e9855282bb14941b6408987b602220adc0471df905660e684b880870c9c02140af864e02ba0a0c757060502260e4808882731d5c309412785da016a08dcfc502c504560838b7a812b156404a405784523b04680805680ab0f4402a41038502140a02ac59f02a20152071c513036d019e7fa879d1c0605d47d940558b7a0d3c2ec404f9bfe13e4543400d827a0682005c00d15ce0154004800b001a038c03381150236013c0268102823713d42d085bd13922cc42588b650192176c352884f10a200bc3e7878f08320abc093812b01de095208ac00b00ce13d4071800d009e002453e89c91662013408a8b650207168408141158b4216f42ec88510ee6213c3e783cf09b20324352842f083200bc15786e70a220eac23788050565019e00685a1009e038c0058009009a019c081ca7d13922cc426c8325162a0bcc58b8ab480cf0024033800a81db2d7420d8b5881c7002c7fc800b203a38d41178099012e00340768e35017e40740a38b5d01c62d64013c441004e124a076c00900163fe4033c5cf04210156027800d14f900be26b82d91731003601780550b7a00342d080ed00ce176c26c89a6805f002c02a800d1ff2168407683c9005e03942f78ebe805f0f240178ebe81db00340ac405582e2003602a85bd0b42003407684c30ffa208c2ed87f70b7a0d8c08d405581da16840278055132503fe0cb8e1a81db002c2d0800d079600247fc901d20ae38d40a380bf019e08bc24180ed0a52039407f8103033e13445b3410387ce16f42d080e316e2040c60982cb0fee156470181ed01d2141a081c39505fa2af207fcb3701c62cd2076c00b203a38d400680bf028e3fe402780e5150a038c54040e5a03a38d411780991ff2025c20040e38b42134420d8561018e213c2ea857f0afa0bfa063c81d10563082014c23d07c5005e2dc8296801b08642dd83cb0012031c086800d0206168429485d9002e041c4dd89db135e0bcc3fb80291339031e0058ff90016013c1e580c701c6168400580090b9e084404b8ebf0ab208ec71a901d045e0264013849881c700242d0804f0016031c2e7821107963afc2ad801702b9031e2dd83cb0b42428c2ec88570ffe407471a8231045e2a1c13d8efb068e29cc5328725071a40e200bc3cb04623afc08387f68017038c00580e9018e005c60587ab0f3e2eb457340e3802e050206fc5a10649031e51a8017801603a400b80c70b7a0f9c0f687ab0f3e2eb400b80c70242037c4d340c7809e037c00b80e301ca262c0638c9881cb013c00b80df079a168c2b38dd52189037e00b83cd001603a406f85bd1c0d037e0b8804f002e002c08580e51ada1fe203ec18902b5005e00580e901da16f41f381ed1c061fdc2618a0a8017013c004800b002e01f42d180df14aa267c56885bd01ef13640c740df809e002c00b807d01be16f40fa89c881bf00245338249131d02ce44c87ab109e03fc2ec407d946a005e0278009002e01f409085d10492294a03ec00b134e01f400b80a387ce3f0a03ec04f0016264a00bc00b009e005c0718235001213dc65189fe802f002c4c3400d809e264a005c00b001216ec0c18141146a2b9c1fa85a3038e0f4c5d6879d0f3e380c6ff8203109e02cc6058fb3171e403c2ec8b1501ee)))) (q (q (q (ReplayFast.packedGroup 6 0x126005800f02422cc201ccb27136224cc5944015800e2894005c027001e002c00a802f00720bbc1f485a30b76003c25887b88073001c0724015804e0054007800b0092001c01785a100720bbc5224049800e28d200ac987000f012400a80068077003c28480b4800f00bc007800b05de00bc007800b0096168408e80070942016c02a85b9005e003c005804b0bb6013c426401580921684007800b005e0bbc02a80571056207400787d9038e16e400a805b16aa138c01c8bc71b8a42642ed87290e4e1aec07780eb109a380c0838fb302f214bc3f88055001e002c2e7848b126e2cac390803b1699016e02d802e802b015400787d9023a002c003801516aa138c1b68bc68077003c1ac8353018605ba00ac02f001e002c1fa84d9086203a414a83f700aa16e42ed884d05d2090c0e38bc31c063ecc29787f1093616d40ac81e7002a00ea02dc00f00160a542e783f700b617ec3ad808880b704442da829507b607241fb81591cb63ec40f381690486045c1044049801e005c02481c9001e173c005805500b6213402e8fe11375017600784af0dd216845bf89c680b700bc6ff805b1c4626ea024c00f005e01742e7875b1ff601241ef800f00160b0c0364049809201f6017800f00bb0bbc005405b801e1432024c00f002e0c9c2e7875b009211f4108404997460c9c827800f13aa12bc4268dff001600bc007829501120fdc286402f80aa14940248379005d00e62dd83e9007101560078017012501260248055001e00bc02d807d03e6017203ec11d005e039402d404980aa02cc0078017001611f4017805b019227240b5898713861acc1d683dd0b62412c03e874502a61c740fb80cb1f6e15640898681087e0122065c3c907e6398a064c00f002e002c064847c8167003c00b812880ab03dc017c02700aa00bc5324047801e278c26c85dc805f0154017800f132627b41318a7c805f02cc02a802f001e002c065811914de16841f985bb001e13f402340cb801e002c1f9847d0b42001c00785bb0b6a3c6420b804721462a143888e6916fe1364273816f07520f2442687f1094e29bc2468510816701544c940578b7a003c0594055819601544d7805716290156007800b019601542de802f001e046406f8047152e04841e48a2481bf003c23e81190b7a16844c389bb13920f2475f817705f2039a065c0cb01bd024e049810c81bf085400789af19462c52065c00f01be015401783df001e002c036848102320eb42d0800f001611f43ec89c3008e26ec0fb807d07923afc06d85590226027414240558196003c005847d01ea049c10a8a1700aa2c7207ac00f001611f406580f5042a26ac02a898081eb003c005847d07e2003c2de86e9130e15e44e440cb812604342da85bd038e00bc007800b082e0fd438880cb024e08542d08b1d123e2c542ad84e702de045426c8f5b00ca0d34293841d083e053439487270d320b8c1e340cb87ea024c00785a1214a419c1598845069a26bc4ea88ad00c605e439487270d8603d4065402f805e2a2c01785bb001e2e644268dff001e2ee4532405d8792104a017c02f024e024c02e810c81970d640b7405d801e08b44268107042a2c5400785a10a6500e61e48138805f024c4eb800f0b7a071c09488a3135a01741fa800b07ba2e642d0843117863914426884f0e4e1ca435d8e03020e20ac7d9817b02f214bc293849f01f21e1c1cc83c30d46108401780bf019600e44c0850100da26aa094c32d13b5049e00780de808f003c02389c880d70f541cd81cf00d60c6421986b10445035e00789e1082a035a08dc3cb15ad0156007855b00a9045600784af09ce156c78b40f7801e0a7400540e7872a2672072c093021a16e42d0800f146a03dc4e440c9801e275421b879f067903161e48f3681871c4413784b2815f0e742b280db032640d2049c00f000e002a02bc00f14ca048450b404781be29f2013c017001f011c064800f05de13c405784d90189003e3aa802700b629f42e7815b001e1364057400f8e9e030c07380af004e003c2d080e509e2001c02b809305de0852072c0c5019340ac06140c5815e0324150800f0691030e01387551661009e2e7802702b5019e0ab81cb0b9a06941c281dd006b02dc0a14027801e1d3c01a84f1000e11f479c86b31e321c447fd85b10eaa009a01ac06705e600d202bc75520e500d6007897d09b20a8419380e5041e00d40268d0c806b003c4be80e509b2019c08a904d00ae3d943d180e90f1e0b545ac80c30ab200d4007897d09b2030c0aa9072806b083c1508327006a3432061c00f12fa16ec1b840678eaa003c033847d000e1d3c79c86b31e321c447fd85b1004f41cc0138a3480cf030c27883cf015e1d3c14780671ff61a7c26c85a1019222a415887cd0faa1fd425a858307d61d5453e8eed168d019e05784f1022a031414783cf0b4637543ce8e031f3a071426c806701d21d541f58a7d20962d1a08ac755146903963aa8ab4819b03f451f40af801e25f2036c5b31fe5019e3c681d680873b0468081e0801f1d5400785cf02b6019c59882f50085019e0078b5f0b9e056c3a785bb00da02bc53e80670b623c646d6879d1c06302c7d980e902ea15ac27585b10af6057c735873c80cf02bc53e85bb00da28d40078b5f16ba019c7fa879d1c06302c07481290af62d62057c00f20ba) (ReplayFast.packedGroup 6 0x4074032875b1c6a02fc7fc801b009a000c086809700ce0214054804700ae0fa478480470e9e1c4439c804b1a6e34bc20187f90ff601543c784a90255015e02b8d0680cf38d482b901d02ae11fc05b856f0b6a07240df8545092d01960d78ef8807b00f44e7405d846e025410e846d08d2375a02dc72309de1c1c7ac4057800e2b945588b2e80ab001c3ef87cf136e2694040899a809f08dc04a8dc108de36fa025c00720f1011e00381d28067001c5b740298366407200dc01b003f16bc0018fcf0219006e00b800700360bbc756401b800e005c80e81571c6a036c05f83db03c6025c001810d053a2c8c003801b15120dfc5b7401b889202740604015800e00a2001c003204200ba001c01f0006005400d85250eb200cc023401f8096007c00a85af0a4a07241ef8ff9203a38d405c8b9102ae3b6405b85c50b3642b4263401f8096006c00a8003003e401c00a401f8176007c1ba85af07b6101c6fc80d3036206cc17082e705d60af47618aa28097123c00a401b80361d3c800801480670fdc0e483df1ff2407482b8ba31ff6055c31b87230642396c14d802d0bd606cc358401b802a3fc401980150096000c21d801b02d629ca00dce35017e40740a38ff90792170400d8b55169a3cdc3fb87f9091e041c5a484d30b4a031a025c033002a000c164815d168e10ec7fc830d0b7e2e2453e8b5d03b2089444d817d09ce0e443b885390a6e15740f440339ff2013c00a8fc10006149402a89931c6a012c7e083e9150a2a2c1758a4f1fde1fec2478819150233b420d803280ab013c00a80551c6a012c00a40558792000c1fb82950176090c1f390830809013e7fc8003002a0f7c80e8e35028e055c027804b80960c22027cfc114fa2d7427385c1038e0fdc2d7852503920a5472d84f30b4a013c414848f01da0c545ac404f8fe2126c746404b80060cac1ef83f70b5e14940e485631722396c05b84f31d1900560038015167d01260038ac68073001c57d40299e32008a00ac003002a001c0148b3d15120dac5a94029800e00a402683df0b7e000c00483e9002e3ab45448afb007201b405f80070092001c5c287f90f9e1f7c1798ac7041e155414f833880731494003803900930bcc2cb4039800e1b345c287f70ff6380c3e58bdd03d603a40ba82f3158e083c01c8267046636540378f088073048c6864029800e000c1778ead13b1005602580fa8017001c5444003801600e48108b010072000c01480148007000c01c902100161494023c7350335000e01c9021001601240278003008e1d3c71a8ffb017e1a7c5378be10f561f3c8178ad6808f00e4810800b008e294c7fc8a691fe23d0c53640478236011a001c0390016000c3a790010071000e05d8193204229bc1f285c101e6011c5f08c6d074e1ebc3d8838d0fb6227c168823300060e1a027d0211661012601c9021001626ea023c5c1152d00e6005800f005f001c00089d8801f001c59f400b8016001c591800f0017002c80e8157005238d47fc83df0b5e171c29281c9081e02e45c88f77016e166c102831309e500a63ac8272801f00bc004800b0b6a40747fc8e3520ae003c3a78038801f001c00583c9064e14940148047001e2cf473d87f71bfe16fc7d340478172412a014c007203a051c7fc85b500760f241938525082e1c4482780291e662d4c003803b0b6a105c38890571c6a034c0e1901d02ae036c0a383c9064e0fe403c80af0716074c185833b1cf500ee0038eac8073019c5d1402f8016005c2e385af005e0f7c80e8fdf04e2301c206402f802e002c00ac40f0609003e0038fd88017003c0038b230016003e7f8800e8017003c0058017000e2a242da83c90b822a5c5f0874f0f563fec78c87cf0d3e001c6538afa801f002c00a8a65135e009c1f4901d028e0f7c6328ff9001e16fc1e4874f164a031458e891f1c0e1fdc3fc84e701de03ac7018dff020e20ac0f58fa7201e05e439487270d7616940474027800e2c8a00ac5b50016009c762802f002a3fe41e4874f02d62a145458a7309ce0a3444c88a110561ffc73d8173071a293c01c8f4314b500e67fc8a85203a051c1ef8c65017e02ec0c9809b09b616940df869f0ab2040a017c993002b0f7c63283c90b8200bc00785c1038e40740ab83df18ca02fc7fc83e507921d3c4ed8bb9113222843ff8e7b002a269c05d803902d6270a01cc1930b82071c1e483270a4a2ee444f88a113aa1ffc2d284e702e639ec3f7899d071a171424d82410e1a3e82017c5b5204a2a5a013c00700162a241e485c1002e001c011874f152d005e00389d8802b1f3c197400b80163fc4004400b9c6a002c007d06f1ff5002e3a78a7d13922d943ba8b1480132d8c003c02f1c86003c0058009005e0bbc0038015004e168c02a85b900720fa400b85a909422d543958064802f003c00b8027007201544c6818d132100e602a800f002e00ec4c74015801e01543ec802716aa001c1268055001e1f640138b46800f01f40058055001e005c004802f000e00e44f2897b002a0fa42d080468073001c00780550fb2009c5aa85a109ae03f45e340278016003c004802f002b0564035400b804e01f400a804f00aa16e400785a3001613642ed884d1bfe01245c48038809f01542dc800f002a168c00589b313720fa4198404980aa16e401780491846002c00380d714cd)) (q (ReplayFast.packedGroup 6 0x4d480c851880a71a9c7618ad3057e268200dc0070aea006c5ac82ed05ee001c7ed856d0aea011c00c83dd0036011417d86910096004401e839b06323b0c02982bd057e01ca022cab9155a29244fb8a990b8213b200dc0070aea011c00c8fdb05f60bdc176801b0a5619cc4fe8a9d0a922ad200dc0070aea0f7400d839b0632012c02982fb0089006e00380470ada3f6c17b803d156a19cc0038fdb0ada00f40258b5d000e3f6c2b6803d008e15d4025801105f60bdc17680650d2228d458a8b3100361b040a8904f1f0a1b4c6488ce904be3e446d94065800e3f6c2b6803d008e0bec17b85750d22012c1768a35162a2cc436081510036413c7c286d31b8606cc674401b87ba037472b801a808f001c7ed804b00220bec17b82ed01a2011c5b240539efe3ef42154047948a15d42b6803d16e20f341eb869115162b245bd8047071a0e6c1ff8e0516a9011e3538ec31daa3dfc030404585ee1a440088c511aba11a46a2403b98a2357422e84691aa6351476a8f7f0a31006e5b280ed09a63732008c099013e029c0998131000e16b41ee80110ae21044033858f04a6014c09282568023001c2d68fcf01b2006c01e80108037011c053809f0076006c0d8806a803700ec00385ad00360f740988133013e0264176802700ce163c2c982530162368c02290ab03120d441fe82ba8077001c0988133036a00ec03382528023001c2d6801b05ee04c4099809900da01941d081b5004e019c2c7825301620c7c008406d836239ca00dc01b1d39019604f80a70856001c2d68fcf008e01945ac83dd026204cc17d82ed00f21c4406e869f0f0a01c4036807d00de0ada03ecb41165a2bfc26985c1179101e6039873916b2358c037c4d316c901b653d8a7714ea297426985bf179101ae1ee8133056a0d5c163878500e5019e2c58b3280cb1d3c023c0070bd615c40d581b1026204cc2d683dd0bd21d0c3a0858f0b221ad415c80bd0162051485583230e4500ee04f80991b4600440da85890b1e179400340398aea009a00cc019000d006e04c809f035606c409981310159006682e80d100323eb42e381cb0daa2314084903f00360e5c06a84110a9e0eec1d981a7035a17a400a80390e8a389c75a88d68073413c7c2844d010d00d609f803320ba2d6481f8187003207fc01e83d90b5a1d4c2e381cb14722db41e6823f071a231473980d101aa10441dd81a70029009e2d685e48037153c7394015a17e00d41aa400b801600bc032400b801200bc1f48017003600fc01d8047001e002c01c82f3030a009a005c00b05d6009a005c3cd002a002c77b8a6a802b385c13185870e9e0052018c007002d00460d48030800f001c0084065800e2cf2000c007000101760038b2e80b7001c5184057800e288202ac075089900fe0038a42807b001c0088037806e00f451f8ff100aa2dea01ec037007a3f0402f803f038a017c7d68fc100ae1a3c2df816b1f5a3f045aa8b0b177222643e7822680af16fc1f483cb16022d04595828f0ea61b045dc87f3047e22741af8fbe807f0f2c5128a2b148a1d4c0a5403d806e00f401f8ff1151601563a98360807f40543a780a2807b16b451289ed007a285c7f88a450ea601541fb875307d2042c739803f05e228e44fe820f072a3fbc33987f70ff637fc3e58b8f201e09a439286b9046613246ca8209035a1aaa01ecff1148a1a941944037804600f401b8a2516762d041e685bf067e0bb45804037800e00442d680d11f9200da02aca2b029e232201bc3c9006e2a1c5bd85c3067e0bb458f4037800e00442d680570ea600fc739855900ba0bb43a985bf0792016c01b8a17147a404427385a508362264450882b0ffe140427f83351cf500de3a985bf0792015419f8b1d1fea0e340b680370f39017654289ed1502054427385a7083614044148dff051a0bb4532405b867e2c6202ac7530b7e0f2402a833f1639015e00383c9002216b45bb8a451fea40942b340558b4e09d201ec03d15ad012e0038fcb002100f600380230022012c01e404f800e3c44008404b9f82012c57b816b15bd00f60118007002216b40258fc9000e00442d68a5b007e00f2025c75315f900f62e18af314163fd43ce85a504ea0e341c7803715bd008e0038ff10021000e001810d054a006e011801b000604340e485b51c6a0d947fc804b009e2e8c8278f85007a0b9a027c003021a008c1b2804b0cb2006c71a83df0b6a02e4267404b9ff2008c1b283df0b6a000c086856f00962e8c8278f8500a9012e001810d0ade008c1b2875b0dea1a042048a93011a13bc3838ec88047407401181af03663fe40258199000e01745b740239ff24074001810d009e2e8c7fd8637004606c40d1805a8047000c086801b009e2e8c7fd86371ff23e140258e350b6a0724011803d9e0a02e405b811e8047001c7fc81990046056c01e404f809638d482b801b009e015c76c80aa80af38d482b901d02ae013c04d802d016e006c05c875b034606c42da8003021a07240bf85430de60dba027c0071ff2012c0cc801b009a000c086875b00ae06fc0ca8197167a019c027806480cf0a2c78482f3209e392202bc003021a006c02b4065800e3b0c55d40579c6a0f7c2da81c901722e4405b86ae80973fe41ef85b5000604342b7804b17463fec8278f850c6e015604885050e45012e001810d0ade) (ReplayFast.packedGroup 6 0x44003888f0b8a004a00fc56d01fd00760d382d71be90056006839d014a001c0088015003e15d42b8856d006e0df400e805f009a224c145401d800e003400f85710aea15b41ce82fd002209dc83a801c803f0054052800701fe401c01e4015802a013a00ec01f0cb6413c00e401f8d123dc4040801d81ba0ed4769401585e20bf400385750ada004400a8a7d00462d7c5738b65162a1704352806b17910036006804f003a007c003856d0489007e003856d0ae206b42ba838d002200f41f4801f0a8e28fa00fc0070b5a0f6403c80110d3a0e3400a83e9003e29cc11f80238e9e011a00fc7350d3a007c51e8a2b019a00d402d401f87fe1fdc7018bd7172a2b7a00ec00d0052013a00dc7391cd500661358006801b001c00a80110036029400c800d0aea177c0df813d0a26068400e8077200e0162006c01900360294003801f001a008c810900100220bf40528893000e003400a8023004a40742d785710bc200b409a822f08960134173828a804b144c0b081b6801b00540df81c100fe0032011c015000e02942b88061112600442d680470bc2004c447844d0516181c0448051005a010a009c013020a010a00fc0190036007c0118047000e0054052857100c20bf402f827f000e1d3c00a857100c2020c01e8011002a0f6401d8147036e00940788135020a0682041c73506da02e40358b648077004434e87351e6e00143fc80cd0f3e317a011d01d000e007c00d80a5002a00642b8806100be09dc0d3815703fe1474041401f8032006c0528007002a06fc0e0813d034201dc443401b800e006400d8ff1000e16b47398007014e1a4404c80110ae2253c01d8093112611340f285fb1f49006e0118019000e006c2ba8571003e1a4400a806100bd007e011807300320214840802300e6001c00c801b0aea004400f85c502164004021401f8032006c0118073000e15d444980110bc2042c00f8043826a022c0f7401f80321cd400d80070bc61d3c2ba80230d22005400890210086316c0578097003e2ad40508aa2803f1a4400f806b1bd102860b58aaa812f2d545a08a4d15660c5c5614085802a00440db810b026a407401240638eb2011a016c07b020212f42c6802d02ae0282030c42b0ec6038a020cd0d0f8601046384027804e372404f8c76804f02ac05a401b8032001c00a81bf038204f40d0807f003617ac37d8060803706fc00c8015038204f40d0807f003607040b280270d220182013c0970921006e0df8015038204f40d080770022009409a40198036001a00ad05d20b6005400c80070aea0304457401980320214154401581aa030c06281d10032001c2e381cb002204bc7bb81f91c1a009c1dd81a7082206b4031854f0029018e0e88062818b00640618397148902be0578ac48187001c2e3808681831bcc47e40bf81463132024c0b31899005e02480168127024c05f8d45011e354a05fc0a9013a34fa05dc39b063206dc16980a507660e02049cd4f1a82024c6ae40b99ba6378c04a8c8a816735740598d40816b32040478c88815f1cac555403991260e1a00cc0070b8e00e400c408b8cc61304226802b805604d2044c1b70382017c012853d077e3cf409a40378ada00da00fcb7b003e2b12001c08b0005012602480a9015e356a024cd430112350200bcd691a8a01f46ae400f8b8a087a001c007002e02d400480490736000c01f800f07d207c483840b7810219fa05ac03100020e8200fc673003d02ce237801e815f11ac00f40ad89aa007a055c469003d02a6233801e8147118c00f409f88ba007a04ec45b003d026e22c801e812b115c00f409388aa007a048c453003d023e228801e811b11d400f408988e2007a038c48700e1021e75e8006805f00bc62e407d88ca007a039c30100220c1a038c5710a2901b655789f502a22a7a035c4d3003d018e01e8b64808b007c022888f084500be03e85ad005d018624b806d003d017e249805d80c2007a01ac41b003d00ce2728d5e803f00cc4a88b5907d201ac00f89d3006a2a040e385c300be2bb41e5807116e20cfc1b08f450d4a2c6451c87f70ff2042c2e29007203a38d47018dff0f9e02fc0678c0b1f66403c5c78fc702ea018c35c86bf0d761c9414884cb093601cc5b3856901c211e402e4073903a16943f684b7027613a41ac405f806a2a042e1801f13a62d640198fdb14720f3402f8b19067e3f7c5b8405f803e0bb44e94035803e274c019803500be2dc200fcb5900d60fa400f818114710116022807319c211d4671407388de11a4673401f8066047400f406b80663fc403540719fe200ca02ec735068a001202dc17d1a05015e02d805d079a015a02dc3c907a2016a037c11d000501b6036807100de01cc63e40859f722d52040c5ff118501f62d6800680f310a472b8e0e80e701c422d8c8e80e301b4037847108b231fa037c47508e60cda036c45f183611dc2308ddc80d71d4c5b840658b1233fa029c5ad0a95012e36f86d71ac1011e80a8006808b30dc61d84671879006e2d68fce8023001c788801b000e0bdc2b6801100772b1413d8aaa80230114023867305da001c2ba82fb05ee1a4402580110075011600d82ed000e15d4023801907fa15b439a85ad05f60bdc3488fdb00220114002836d007a014c032834b0682146478582c1203204d2032c3dd05ee0bb406e82c3057e))) (q (q (ReplayFast.packedGroup 5 0x35740198cef009234840da81b1135234c200bc011000600a4003803b007a015472b80488023006c0138017000e197400840178036005a013c0270037395c01b80450035011e37a800b000d00460088d431aa2023c6ad400180e20002022c0650001010e7f88000807f1784000403d8ae2000201dc56d000100e62e28000806f16ac00040358aea0002018c759000100be2f28000805b178c000402b8b5a0002008c0111a9e02446a04011813601f469f400b8022389a004cec50001001e34880070d1100060188001001201bc01f811d00ae002c1f48ee8805301ac05689da804f1bd400b40258d22001c34940139b5e1964003c0250c5e18c432a82870026001c0058d30804b18bc0098d5f050e004c31a862f0c621a0c0128d0d0eb6014c0178029004e34c2014c6a515ad00960128287002634c2012c6830c5e18c401286310c6a004c68680278666358a012c02f1681008e00e8d40801f003c643402198ce36e404a8dba801f003c6e7401d989a02546a740138d061a1400980ad0006276a00acc49013e34fa009c68500d50036024800d189202a4628400d811a0032007c0950156377a006cd45015602ca001c04f001a004c0078015008e001c2b6801d007a06b40d38193000615c42ba80111c8e008402f804511262e4c03685fb0456316a010c003000e15c42ba84291f1e395c31e8135000e178c2f0856d0e8a021c04083b5076601cc16e8382802b0034009800f0006001c2b88575002a011c2f085e31c8e017c2148f8f1cae18f409a80070ada1d14043808100e60b742a64019804e378464480951ba1005600a80070ada15d44498011203a06cc1c386671e6602043988ff10041005600385750ada15c444980030022008c2268667209e15347f88e2701b9000e003856d0ae215d400180990356253c00a801901260e2401c4019a0ca02dc1c340158266005418f87dd0161005600385750ada04c40d58003002a3354757400f80260034003801106320e6c00780a7013200642b8856d035606c44a780bb05ea005400fc6910125006604c81330262001c008806500ce0064058858d021d00661cd8319017a082c1de83b71f12068c503400f801a001c810801f0736001c0df819303821634033800f073606fc0e08167032e0064012401f801a0e6c00380130aea15c42b68063137a0c64348807300ba00561fb88930d563aba009c00d000e004417e80a5073a007c00a90210632013c2ba8571137a004c02f827704fe41d41ec802f06a233f40d383868027001c2ba80a5003e0e7444980131c12009644980070022008c22685c50086199c0808191070d008e03d802a8027) (ReplayFast.packedGroup 3 0x2346a940179a9e02fc6ae401598a202746254013802a02ac0478c4a802301d425d8f40801f00f401d82a2801712244a740078cba001a000c003006200040088029007a06ac72b80491a823b4400e400180620044005800f06ba000c0148000801f002c00780470125003e005800f20ea024a007c00b003e0afc1508251001e002c1448092801f00440148d0d03fa002c01f805f0c5e1a4c00980070cbe02e4262800f0c8630fc01087390b2a00642ab8701002e18ac3da876f0772384c11c8f4f0d7a3ee200bc0411cea3432000cd4f003a31346a080a300023572005c0170016004432e866b007a00a4008869f1cae)) (q (ReplayFast.packedGroup 2 0x94014801a800300d404980350006010c0148009036a00d401d80011a8233bc6af8d5d0c3e0012004c02b001100165f3802d1c66224c1c480111aba34840c5800500960062003c013000e0032007c015001e003200ac015002d004e0098022803700ec08681ab0885006632386771d0a01a200ac015013e) (ReplayFast.packedGroup 1 0x5600e40178035007a000c02185150002001a001c035001e00060d58003007a00140058000800b00d401d80431c66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26760 : (runProg 6 (evenMask 217) (s26760,get4 s26760 0) p26760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h38 h60 h63 h76 h80 h88 h96 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s26760 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5090,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1628 u24 24),Z6378,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u113 Z2509 113)⟩,⟨⟨(R u65 Z130 65),Z3843,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1029,(R (R Z5274 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1852,Z6853,Z1852,Z1852⟩,Z2660⟩,⟨⟨(R u103 Z330 103),(R Z4327 u96 96),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R u88 Z1249 88) u96 96),(R (R Z5518 u60 60) u124 124),(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨Z2158,Z7323,Z2158,Z2158⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z535 u12 12),Z4754,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1407,Z5958,Z1407,Z1407⟩,⟨(R u45 Z2306 45),(R (R Z7483 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3675,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z5122,Z924,Z924⟩,⟨(R u38 Z1731 38),Z6578,(R u38 Z1731 38),(R u38 Z1731 38)⟩,(R u49 Z2526 49)⟩,⟨⟨(R u76 Z181 76),Z3886,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1095,Z5348,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6933 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u38 Z2744 38)⟩,⟨⟨Z357,(R (R Z4411 u60 60) u124 124),Z357,Z357⟩,⟨(R u93 Z1293 93),Z5577,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2186,(R (R (R Z7415 u16 16) u80 80) u104 104),Z2186,Z2186⟩,(R u126 Z2991 126)⟩,⟨⟨Z564,Z4803,Z564,Z564⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R Z6042 u16 16) u80 80),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z7527,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z970,Z5183,Z970,Z970⟩,⟨(R u103 Z1798 103),Z6770,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2558 113)⟩,⟨⟨(R u38 Z256 38),Z4163,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u88 Z1135 88),Z5403,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u103 Z2022 103),(R (R Z7075 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u63 Z2796 63)⟩,⟨⟨(R u65 Z441 65),(R Z4531 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1337,(R (R Z5647 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2224,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2224,Z2224⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4842,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1493 93),Z6194,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z7712,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1004,Z5228,Z1004,Z1004⟩,⟨Z1827,Z6800,Z1827,Z1827⟩,(R u113 Z2612 113)⟩,⟨⟨(R Z296 u102 102),Z4235,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u88 Z1182 88),(R Z5457 u96 96),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2049,(R Z7249 u104 104),Z2049,Z2049⟩,Z2857⟩,⟨⟨(R u76 Z496 76),(R (R Z4662 u60 60) u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1368,(R Z5743 u96 96),Z1368,Z1368⟩,⟨Z2253,(R (R (R Z7464 u16 16) u80 80) u104 104),Z2253,Z2253⟩,Z3319⟩,⟨⟨(R Z719 u80 80),Z5060,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1553,(R (R Z6306 u16 16) u80 80),Z1553,Z1553⟩,⟨Z2467,(R Z7773 u104 104),Z2467,Z2467⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3639,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5098,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1632 u16 16) u24 24),Z6434,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,(R u113 Z2513 113)⟩,⟨⟨Z148,Z3855,Z148,Z148⟩,⟨(R u88 Z1034 88),(R (R Z5304 u60 60) u124 124),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1859,(R Z6860 u104 104),Z1859,Z1859⟩,(R Z2675 u124 124)⟩,⟨⟨(R u103 Z335 103),Z4350,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R (R u88 Z1253 88) u96 96),Z5527,(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨Z2170,(R (R Z7401 u16 16) u80 80),Z2170,Z2170⟩,(R u113 Z2927 113)⟩,⟨⟨(R u76 Z541 76),Z4768,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1411,Z5974,Z1411,Z1411⟩,⟨(R u109 Z2314 109),(R (R Z7488 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z930,Z5131,Z930,Z930⟩,⟨(R Z1759 u102 102),Z6642,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u49 Z2530 49)⟩,⟨⟨(R u76 Z187 76),Z4034,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1114,Z5357,Z1114,Z1114⟩,⟨(R u38 Z1936 38),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R Z2756 u62 62)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4458 u60 60) u124 124),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1309,Z5594,Z1309,Z1309⟩,⟨Z2197,(R (R Z7419 u16 16) u80 80),Z2197,Z2197⟩,(R u63 Z3016 63)⟩,⟨⟨(R u76 Z599 76),Z4816,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1471 29),Z6078,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 (R u38 Z2338 38) 45),Z7533,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z984,Z5198,Z984,Z984⟩,⟨(R u103 Z1809 103),(R (R Z6783 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u49 Z2578 49)⟩,⟨⟨(R u38 Z263 38),Z4174,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1148,(R (R Z5412 u60 60) u124 124),Z1148,Z1148⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z7081 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u103 Z2816 103)⟩,⟨⟨Z465,(R (R (R Z4541 u60 60) u96 96) u124 124),Z465,Z465⟩,⟨Z1347,(R (R Z5669 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2233,(R (R Z7449 u16 16) u80 80),Z2233,Z2233⟩,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4856 u60 60) u96 96) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),Z6222,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7738,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3800,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1011 u24 24),Z5240,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1831,Z6811,Z1831,Z1831⟩,(R u113 Z2616 113)⟩,⟨⟨Z300,(R (R Z4244 u60 60) u124 124),Z300,Z300⟩,⟨Z1200,Z5466,Z1200,Z1200⟩,⟨(R u45 Z2089 45),Z7279,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2867⟩,⟨⟨(R u76 Z500 76),(R (R Z4682 u60 60) u124 124),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1380,Z5774,Z1380,Z1380⟩,⟨Z2269,(R (R Z7468 u16 16) u80 80),Z2269,Z2269⟩,Z3325⟩,⟨⟨Z741,Z5066,Z741,Z741⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z6322 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7806 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z898,Z5109,Z898,Z898⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6534,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2517 113)⟩,⟨⟨Z164,Z3868,Z164,Z164⟩,⟨(R u29 Z1050 29),Z5320,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1866 u104 104),Z6870,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R Z2679 u124 124)⟩,⟨⟨(R u103 Z342 103),(R (R Z4358 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1261 29),(R Z5536 u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2177,(R (R Z7405 u16 16) u80 80),Z2177,Z2177⟩,Z2946⟩,⟨⟨(R u76 Z545 76),Z4780,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1415,Z5994,Z1415,Z1415⟩,⟨(R u109 Z2319 109),Z7495,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z934,(R Z5143 u96 96),Z934,Z934⟩,⟨(R Z1763 u102 102),Z6694,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u1 Z207 1),(R (R Z4039 u60 60) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1119 u24 24),(R Z5368 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u38 Z1946 38),(R (R Z6942 u16 16) u80 80),(R u38 Z1946 38),(R u38 Z1946 38)⟩,Z2773⟩,⟨⟨(R u88 Z385 88),Z4487,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1321,(R (R (R Z5605 u60 60) u96 96) u124 124),Z1321,Z1321⟩,⟨Z2209,(R (R (R Z7436 u16 16) u80 80) u104 104),Z2209,Z2209⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u76 Z606 76),Z4826,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6110 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7550,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,Z5208,Z989,Z989⟩,⟨Z1819,(R (R Z6787 u16 16) u80 80),Z1819,Z1819⟩,(R u49 Z2588 49)⟩,⟨⟨Z276,Z4194,Z276,Z276⟩,⟨(R Z1169 u24 24),(R Z5432 u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u38 Z2041 38),(R (R Z7200 u16 16) u80 80),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u103 Z2832 103)⟩,⟨⟨Z478,(R (R Z4577 u60 60) u124 124),Z478,Z478⟩,⟨Z1354,(R (R Z5695 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2238,(R (R Z7454 u16 16) u80 80),Z2238,Z2238⟩,(R u63 Z3272 63)⟩,⟨⟨Z671,Z4864,Z671,Z671⟩,⟨(R u29 Z1506 29),Z6254,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2440,(R Z7745 u104 104),Z2440,Z2440⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3821,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1019,(R Z5247 u96 96),Z1019,Z1019⟩,⟨Z1835,(R Z6840 u104 104),Z1835,Z1835⟩,Z2644⟩,⟨⟨Z306,(R Z4270 u96 96),Z306,Z306⟩,⟨(R u88 Z1233 88),Z5490,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u109 Z2122 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u88 Z2873 88)⟩,⟨⟨Z505,(R (R Z4698 u60 60) u124 124),Z505,Z505⟩,⟨Z1391,(R (R Z5783 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u76 Z2281 76),(R (R Z7473 u16 16) u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3333⟩,⟨⟨Z768,Z5075,Z768,Z768⟩,⟨(R u29 Z1567 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2491 49),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z906,Z5115,Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6554,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2522⟩,⟨⟨(R u76 Z172 76),Z3882,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1077 93),Z5330,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1870 u104 104),Z6907,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u49 Z2693 49)⟩,⟨⟨(R u103 Z346 103),(R Z4378 u96 96),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1281 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,(R (R Z7409 u16 16) u80 80),Z2182,Z2182⟩,(R u126 Z2978 126)⟩,⟨⟨Z551,Z4792,Z551,Z551⟩,⟨Z1441,Z6018,Z1441,Z1441⟩,⟨(R u109 Z2326 109),Z7516,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z959,(R (R Z5154 u60 60) u124 124),Z959,Z959⟩,⟨(R Z1788 u39 39),Z6755,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2554 113)⟩,⟨⟨(R u65 Z232 65),Z4130,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1125 88),Z5376,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u38 Z1950 38),Z6961,(R u38 Z1950 38),(R u38 Z1950 38)⟩,Z2787⟩,⟨⟨(R u1 Z420 1),(R (R Z4503 u60 60) u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1329,Z5639,Z1329,Z1329⟩,⟨Z2215,(R (R Z7440 u16 16) u80 80),Z2215,Z2215⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4834,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1487 93),Z6146,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R Z7589 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3491⟩⟩,⟨⟨⟨Z88,Z3767,Z88,Z88⟩,⟨Z997,Z5217,Z997,Z997⟩,⟨Z1823,(R (R Z6792 u16 16) u80 80),Z1823,Z1823⟩,(R u113 Z2602 113)⟩,⟨⟨Z287,(R Z4211 u96 96),Z287,Z287⟩,⟨(R u88 Z1177 88),(R Z5443 u96 96),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u38 Z2045 38),Z7212,(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z2843⟩,⟨⟨(R u76 Z488 76),Z4649,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1358,(R (R (R Z5714 u60 60) u96 96) u124 124),Z1358,Z1358⟩,⟨Z2242,(R (R Z7460 u16 16) u80 80),Z2242,Z2242⟩,(R u126 Z3304 126)⟩,⟨⟨Z696,(R (R Z4895 u60 60) u124 124),Z696,Z696⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6286,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2458 u16 16),Z7758,(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1024,(R Z5263 u96 96),Z1024,Z1024⟩,⟨Z1844,Z6847,Z1844,Z1844⟩,Z2651⟩,⟨⟨(R Z323 u39 39),(R (R Z4302 u60 60) u124 124),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1240 88),Z5499,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2151,Z7310,Z2151,Z2151⟩,(R u88 Z2881 88)⟩,⟨⟨Z525,(R (R Z4711 u60 60) u124 124),Z525,Z525⟩,⟨Z1400,(R (R Z5854 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u45 Z2297 45),(R (R Z7478 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3351⟩,⟨⟨(R Z774 u80 80),Z5081,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z6346 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2505 49),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5092,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1629 u16 16),Z6386,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2510 113)⟩,⟨⟨Z139,Z3847,Z139,Z139⟩,⟨Z1030,Z5292,Z1030,Z1030⟩,⟨Z1853,(R Z6856 u104 104),Z1853,Z1853⟩,Z2667⟩,⟨⟨Z331,Z4329,Z331,Z331⟩,⟨(R u88 Z1250 88),(R Z5521 u96 96),(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨Z2159,Z7360,Z2159,Z2159⟩,(R u49 Z2908 49)⟩,⟨⟨(R Z536 u12 12),(R Z4757 u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1408,Z5962,Z1408,Z1408⟩,⟨(R u45 Z2310 45),(R (R Z7484 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3677,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z5123,Z926,Z926⟩,⟨Z1736,(R Z6606 u104 104),Z1736,Z1736⟩,(R u49 Z2527 49)⟩,⟨⟨(R u76 Z182 76),Z3993,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1101,(R (R Z5349 u60 60) u124 124),Z1101,Z1101⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6935 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u38 Z2746 38)⟩,⟨⟨Z360,(R Z4426 u96 96),Z360,Z360⟩,⟨(R u93 Z1299 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2188,(R (R Z7416 u16 16) u80 80),Z2188,Z2188⟩,(R Z2996 u124 124)⟩,⟨⟨(R u76 Z593 76),Z4806,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1468 29),Z6062,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2333 45),Z7528,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,(R (R Z5184 u60 60) u124 124),Z979,Z979⟩,⟨Z1800,(R (R Z6779 u16 16) u80 80),Z1800,Z1800⟩,Z2575⟩,⟨⟨(R u38 Z260 38),Z4164,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u88 Z1137 88),Z5404,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u103 Z2023 103),(R (R Z7077 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u63 Z2802 63)⟩,⟨⟨(R u65 Z447 65),(R Z4534 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,(R Z5656 u96 96),Z1341,Z1341⟩,⟨Z2229,(R (R Z7446 u16 16) u80 80),Z2229,Z2229⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z618,(R (R Z4846 u60 60) u124 124),Z618,Z618⟩,⟨(R u93 Z1494 93),Z6206,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7719,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3795,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1005,Z5231,Z1005,Z1005⟩,⟨Z1828,Z6807,Z1828,Z1828⟩,(R u113 Z2613 113)⟩,⟨⟨(R Z297 u102 102),Z4238,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u88 Z1183 88),(R Z5458 u96 96),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2050,Z7251,Z2050,Z2050⟩,(R Z2862 u24 24)⟩,⟨⟨(R u76 Z497 76),(R (R Z4663 u60 60) u124 124),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1369,(R (R (R Z5744 u60 60) u96 96) u124 124),Z1369,Z1369⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R (R Z7465 u16 16) u80 80) u104 104),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3320⟩,⟨⟨(R Z720 u80 80),Z5061,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2473,(R Z7774 u104 104),Z2473,Z2473⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5099 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6446,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2514 113)⟩,⟨⟨Z160,Z3857,Z160,Z160⟩,⟨Z1039,(R (R Z5307 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1860,(R Z6861 u104 104),Z1860,Z1860⟩,(R Z2676 u124 124)⟩,⟨⟨(R u103 Z336 103),Z4352,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1254,(R (R Z5529 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2171,(R (R Z7402 u16 16) u80 80),Z2171,Z2171⟩,(R u113 Z2928 113)⟩,⟨⟨(R u76 Z542 76),Z4769,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1412,Z5978,Z1412,Z1412⟩,⟨(R u109 Z2315 109),Z7490,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,(R (R Z5135 u60 60) u124 124),Z931,Z931⟩,⟨(R Z1760 u102 102),Z6666,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u49 Z2531 49)⟩,⟨⟨Z190,Z4036,Z190,Z190⟩,⟨(R Z1116 u24 24),(R (R Z5360 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u38 Z1937 38),(R (R Z6939 u16 16) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z2764⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4459 u60 60) u124 124),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1310,(R (R Z5595 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2198,(R (R Z7421 u16 16) u80 80),Z2198,Z2198⟩,(R u63 Z3018 63)⟩,⟨⟨(R u76 Z600 76),Z4819,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1474 29),Z6090,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),Z7536,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z985,Z5201,Z985,Z985⟩,⟨(R u103 Z1810 103),(R (R Z6784 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u49 Z2579 49)⟩,⟨⟨(R u38 Z265 38),(R (R Z4178 u60 60) u124 124),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1160,Z5424,Z1160,Z1160⟩,⟨(R (R u103 Z2027 103) u104 104),Z7088,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u103 Z2819 103)⟩,⟨⟨Z466,(R (R (R Z4542 u60 60) u96 96) u124 124),Z466,Z466⟩,⟨Z1348,Z5687,Z1348,Z1348⟩,⟨Z2235,(R (R Z7451 u16 16) u80 80),Z2235,Z2235⟩,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4861,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),Z6226,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),(R Z7741 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1016 88),Z5242,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1832,Z6812,Z1832,Z1832⟩,(R u113 Z2617 113)⟩,⟨⟨Z302,Z4254,Z302,Z302⟩,⟨(R u88 Z1228 88),Z5469,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u109 Z2110 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2868⟩,⟨⟨(R u76 Z501 76),(R (R Z4683 u60 60) u124 124),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1383,Z5775,Z1383,Z1383⟩,⟨(R u76 Z2272 76),(R (R Z7469 u16 16) u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3326⟩,⟨⟨(R Z747 u16 16),Z5068,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7807 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z900,Z5110,Z900,Z900⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6538 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2518 113)⟩,⟨⟨(R Z165 u12 12),Z3875,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1051 29),Z5321,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1867 u104 104),Z6873,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z2680 u124 124)⟩,⟨⟨Z343,(R (R Z4359 u60 60) u124 124),Z343,Z343⟩,⟨(R u29 Z1266 29),(R Z5537 u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2178,(R (R Z7406 u16 16) u80 80),Z2178,Z2178⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨(R u76 Z546 76),(R (R Z4781 u60 60) u124 124),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1418,Z6002,Z1418,Z1418⟩,⟨(R u109 Z2321 109),Z7512,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,(R Z5144 u96 96),Z936,Z936⟩,⟨Z1765,(R (R Z6716 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2551 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4040 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1121 u24 24),(R Z5369 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u38 Z1947 38),(R (R Z6943 u16 16) u80 80),(R u38 Z1947 38),(R u38 Z1947 38)⟩,(R u126 Z2775 126)⟩,⟨⟨(R u88 Z391 88),Z4494,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1322,Z5610,Z1322,Z1322⟩,⟨Z2210,(R (R Z7437 u16 16) u80 80),Z2210,Z2210⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u76 Z607 76),(R Z4827 u96 96),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1484 93),Z6114,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),Z7553,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z991,Z5209,Z991,Z991⟩,⟨Z1820,(R (R Z6788 u16 16) u80 80),Z1820,Z1820⟩,(R u49 Z2589 49)⟩,⟨⟨Z281,Z4198,Z281,Z281⟩,⟨(R Z1170 u24 24),Z5438,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u38 Z2042 38),(R (R Z7201 u16 16) u80 80),(R u38 Z2042 38),(R u38 Z2042 38)⟩,(R Z2835 u127 127)⟩,⟨⟨(R Z481 u12 12),(R (R Z4578 u60 60) u124 124),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1355,(R (R Z5699 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2239,(R (R Z7455 u16 16) u80 80),Z2239,Z2239⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z692 u16 16),(R (R Z4865 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1508 29),Z6266,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2452,(R Z7746 u104 104),Z2452,Z2452⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1020 88),(R (R Z5255 u60 60) u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1836,Z6841,Z1836,Z1836⟩,Z2647⟩,⟨⟨Z308,Z4275,Z308,Z308⟩,⟨(R u88 Z1234 88),(R (R Z5491 u60 60) u124 124),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2133,(R (R Z7306 u16 16) u80 80),Z2133,Z2133⟩,(R u88 Z2875 88)⟩,⟨⟨Z510,(R (R Z4699 u60 60) u124 124),Z510,Z510⟩,⟨Z1394,(R (R Z5840 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u76 Z2283 76),(R (R Z7474 u16 16) u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3335⟩,⟨⟨(R Z771 u80 80),Z5076,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6338 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2496 49),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z5117,Z907,Z907⟩,⟨(R u38 Z1723 38),Z6558,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u49 Z2523 49)⟩,⟨⟨(R u76 Z175 76),Z3883,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1082 93),Z5334,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,(R (R Z6917 u16 16) u80 80),Z1871,Z1871⟩,(R u113 Z2708 113)⟩,⟨⟨Z347,Z4402,Z347,Z347⟩,⟨(R u93 Z1286 93),Z5566,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2183,(R (R Z7410 u16 16) u80 80),Z2183,Z2183⟩,(R u126 Z2979 126)⟩,⟨⟨Z555,Z4794,Z555,Z555⟩,⟨(R u76 Z1442 76),Z6022,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7520,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,Z5172,Z960,Z960⟩,⟨Z1789,(R Z6756 u104 104),Z1789,Z1789⟩,(R u113 Z2555 113)⟩,⟨⟨(R u65 Z233 65),Z4134,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1132 88),Z5377,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u103 Z2015 103),(R (R Z7053 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u63 Z2789 63)⟩,⟨⟨(R u1 Z421 1),(R (R Z4504 u60 60) u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1330,(R (R Z5640 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2217,(R (R Z7442 u16 16) u80 80),Z2217,Z2217⟩,(R u126 Z3196 126)⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z4835 u60 60) u124 124),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1489 93),Z6158,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7597 u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z998,(R (R Z5219 u60 60) u124 124),Z998,Z998⟩,⟨Z1824,Z6793,Z1824,Z1824⟩,(R u113 Z2603 113)⟩,⟨⟨Z290,Z4215,Z290,Z290⟩,⟨(R u88 Z1179 88),Z5447,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u38 Z2046 38),Z7213,(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z2846⟩,⟨⟨(R u76 Z489 76),Z4651,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1359,(R Z5732 u96 96),Z1359,Z1359⟩,⟨Z2243,(R (R (R Z7461 u16 16) u80 80) u104 104),Z2243,Z2243⟩,(R (R (R Z3315 u96 96) u124 124) u127 127)⟩,⟨⟨Z714,(R (R Z4898 u60 60) u124 124),Z714,Z714⟩,⟨(R u93 Z1534 93),(R (R Z6293 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2459 u16 16),(R Z7769 u104 104),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1026 88),(R Z5264 u96 96),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1846,(R Z6848 u104 104),Z1846,Z1846⟩,(R Z2652 u60 60)⟩,⟨⟨(R Z324 u39 39),Z4314,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u88 Z1243 88),(R (R Z5500 u60 60) u124 124),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2152,Z7311,Z2152,Z2152⟩,(R u88 Z2884 88)⟩,⟨⟨Z530,Z4751,Z530,Z530⟩,⟨Z1401,(R (R Z5857 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u45 Z2299 45),(R (R Z7479 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3352⟩,⟨⟨Z776,Z5083,Z776,Z776⟩,⟨(R u93 Z1593 93),Z6350,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2506 113),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5096,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1630 u16 16) u24 24),Z6406,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R u113 Z2511 113)⟩,⟨⟨Z141,Z3848,Z141,Z141⟩,⟨(R u88 Z1032 88),(R (R Z5295 u60 60) u124 124),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1854,(R Z6857 u104 104),Z1854,Z1854⟩,Z2670⟩,⟨⟨(R u103 Z333 103),Z4331,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R u88 Z1251 88) u96 96),Z5525,(R (R u88 Z1251 88) u96 96),(R (R u88 Z1251 88) u96 96)⟩,⟨Z2161,(R (R Z7398 u16 16) u80 80),Z2161,Z2161⟩,(R Z2916 u61 61)⟩,⟨⟨(R Z537 u12 12),Z4758,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1409,Z5966,Z1409,Z1409⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7485 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z927,(R (R Z5124 u60 60) u124 124),Z927,Z927⟩,⟨Z1753,Z6630,Z1753,Z1753⟩,(R u49 Z2528 49)⟩,⟨⟨(R u76 Z184 76),(R Z4007 u96 96),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1102,Z5353,Z1102,Z1102⟩,⟨(R u38 Z1925 38),(R (R Z6936 u16 16) u80 80),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u38 Z2750 38)⟩,⟨⟨Z366,Z4443,Z366,Z366⟩,⟨Z1304,(R (R Z5581 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2189,(R (R Z7417 u16 16) u80 80),Z2189,Z2189⟩,Z2999⟩,⟨⟨(R u76 Z594 76),Z4808,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1469 29),(R Z6070 u104 104),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u38 Z2334 38) 45),Z7529,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,(R (R Z5187 u60 60) u124 124),Z980,Z980⟩,⟨Z1801,(R (R Z6780 u16 16) u80 80),Z1801,Z1801⟩,(R u49 Z2576 49)⟩,⟨⟨Z261,Z4165,Z261,Z261⟩,⟨Z1140,(R (R Z5405 u60 60) u124 124),Z1140,Z1140⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z7078 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u63 Z2805 63)⟩,⟨⟨Z455,(R Z4538 u96 96),Z455,Z455⟩,⟨Z1343,(R Z5657 u96 96),Z1343,Z1343⟩,⟨Z2230,(R (R Z7447 u16 16) u80 80),Z2230,Z2230⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4849 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6210,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7733 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3797,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1009,(R (R Z5232 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1829,Z6809,Z1829,Z1829⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z298 u102 102),Z4239,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u88 Z1184 88),(R Z5459 u96 96),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z2055 u39 39),(R Z7257 u104 104),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R Z2864 u24 24)⟩,⟨⟨(R u76 Z498 76),(R (R Z4664 u60 60) u124 124),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1370,(R (R (R Z5747 u60 60) u96 96) u124 124),Z1370,Z1370⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R (R Z7466 u16 16) u80 80) u104 104),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3321⟩,⟨⟨(R Z721 u80 80),(R Z5062 u96 96),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7776,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z883,Z5103,Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6510,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2515 113)⟩,⟨⟨(R Z162 u12 12),Z3861,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1042,Z5315,Z1042,Z1042⟩,⟨Z1864,(R Z6862 u104 104),Z1864,Z1864⟩,Z2677⟩,⟨⟨Z340,Z4354,Z340,Z340⟩,⟨(R u29 Z1255 29),(R Z5532 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2173,(R (R (R Z7403 u16 16) u80 80) u104 104),Z2173,Z2173⟩,(R u113 Z2933 113)⟩,⟨⟨(R u76 Z543 76),Z4772,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1413,Z5986,Z1413,Z1413⟩,⟨(R u109 Z2317 109),Z7492,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z932,(R Z5141 u96 96),Z932,Z932⟩,⟨(R Z1761 u102 102),Z6670,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u49 Z2532 49)⟩,⟨⟨Z194,(R (R Z4037 u60 60) u124 124),Z194,Z194⟩,⟨(R Z1117 u24 24),(R Z5363 u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u38 Z1940 38),(R (R Z6940 u16 16) u80 80),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u126 Z2769 126)⟩,⟨⟨Z380,(R (R Z4460 u60 60) u124 124),Z380,Z380⟩,⟨Z1315,(R Z5602 u96 96),Z1315,Z1315⟩,⟨Z2199,(R (R Z7422 u16 16) u80 80),Z2199,Z2199⟩,(R Z3023 u60 60)⟩,⟨⟨(R u76 Z601 76),Z4822,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1475 29),Z6094,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7546,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z986,Z5204,Z986,Z986⟩,⟨Z1815,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1815,Z1815⟩,(R u49 Z2586 49)⟩,⟨⟨(R u38 Z267 38),(R (R Z4179 u60 60) u124 124),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1164,Z5426,Z1164,Z1164⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z7188 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u103 Z2823 103)⟩,⟨⟨Z469,(R (R (R Z4543 u60 60) u96 96) u124 124),Z469,Z469⟩,⟨Z1349,(R (R Z5690 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2236,(R (R Z7452 u16 16) u80 80),Z2236,Z2236⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4862,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7742 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3818,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1017,Z5243,Z1017,Z1017⟩,⟨Z1833,Z6833,Z1833,Z1833⟩,Z2626⟩,⟨⟨Z303,Z4258,Z303,Z303⟩,⟨(R u88 Z1230 88),(R (R Z5470 u60 60) u124 124),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u109 Z2116 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u88 Z2870 88)⟩,⟨⟨Z502,(R (R Z4684 u60 60) u124 124),Z502,Z502⟩,⟨Z1386,(R (R Z5776 u60 60) u124 124),Z1386,Z1386⟩,⟨(R u76 Z2275 76),(R (R Z7470 u16 16) u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3327⟩,⟨⟨(R Z748 u16 16),(R (R Z5070 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R Z2487 u80 80) u104 104),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z901,Z5111,Z901,Z901⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6542,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2519 113)⟩,⟨⟨(R Z166 u12 12),Z3880,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1070 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1868,(R (R Z6886 u16 16) u80 80),Z1868,Z1868⟩,Z2681⟩,⟨⟨(R u103 Z344 103),(R (R Z4360 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1267 29),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2179,(R (R Z7407 u16 16) u80 80),Z2179,Z2179⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R u76 Z547 76),(R Z4788 u96 96),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1424,Z6006,Z1424,Z1424⟩,⟨(R u109 Z2322 109),Z7513,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z941,(R (R (R Z5145 u60 60) u96 96) u124 124),Z941,Z941⟩,⟨(R Z1786 u39 39),(R (R Z6733 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u113 Z2552 113)⟩,⟨⟨(R u65 Z226 65),Z4122,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1122 88),(R (R (R Z5370 u60 60) u96 96) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u38 Z1948 38),(R (R Z6944 u16 16) u80 80),(R u38 Z1948 38),(R u38 Z1948 38)⟩,(R u126 Z2778 126)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4495,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1323,(R (R Z5614 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2211,(R (R Z7438 u16 16) u80 80),Z2211,Z2211⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u76 Z611 76),Z4828,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1485 93),Z6130,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z7555,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z992,(R Z5211 u96 96),Z992,Z992⟩,⟨Z1821,(R (R Z6789 u16 16) u80 80),Z1821,Z1821⟩,(R u49 Z2590 49)⟩,⟨⟨Z284,Z4202,Z284,Z284⟩,⟨(R Z1172 u24 24),Z5439,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u38 Z2043 38),Z7204,(R u38 Z2043 38),(R u38 Z2043 38)⟩,Z2840⟩,⟨⟨(R Z483 u12 12),(R (R Z4579 u60 60) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1356,(R (R Z5702 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2240,(R (R Z7456 u16 16) u80 80),Z2240,Z2240⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z694 u16 16),(R (R Z4886 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1531 93),Z6270,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2456,(R Z7747 u104 104),Z2456,Z2456⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1021 88),(R Z5258 u96 96),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1837,Z6842,Z1837,Z1837⟩,(R Z2649 u60 60)⟩,⟨⟨Z314,Z4294,Z314,Z314⟩,⟨(R u88 Z1237 88),Z5495,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2136,Z7307,Z2136,Z2136⟩,Z2877⟩,⟨⟨Z512,(R (R Z4700 u60 60) u124 124),Z512,Z512⟩,⟨Z1395,(R (R Z5844 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u76 Z2286 76),(R (R Z7475 u16 16) u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3337⟩,⟨⟨(R Z772 u80 80),(R Z5077 u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6341 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2497 49),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z920,Z5120,Z920,Z920⟩,⟨(R u38 Z1729 38),Z6562,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u49 Z2524 49)⟩,⟨⟨(R u76 Z176 76),Z3884,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1083 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 (R u38 Z1879 38) 45),Z6922,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,(R Z2731 u125 125)⟩,⟨⟨Z353,Z4406,Z353,Z353⟩,⟨(R u93 Z1287 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2184,(R (R Z7412 u16 16) u80 80),Z2184,Z2184⟩,(R u126 Z2989 126)⟩,⟨⟨Z556,(R (R Z4796 u60 60) u124 124),Z556,Z556⟩,⟨(R u76 Z1447 76),Z6026,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2329,Z7522,Z2329,Z2329⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3729,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z962,(R (R Z5175 u60 60) u124 124),Z962,Z962⟩,⟨(R u103 Z1796 103),Z6758,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2556 113)⟩,⟨⟨Z244,(R Z4146 u96 96),Z244,Z244⟩,⟨(R u88 Z1133 88),(R (R Z5379 u60 60) u124 124),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u103 Z2016 103),(R (R Z7068 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2791⟩,⟨⟨(R u65 Z434 65),(R Z4515 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1333,Z5643,Z1333,Z1333⟩,⟨Z2219,(R (R Z7443 u16 16) u80 80),Z2219,Z2219⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R u76 Z615 76),(R Z4838 u96 96),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1490 93),Z6170,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),Z7612,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3774,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z999,(R Z5224 u96 96),Z999,Z999⟩,⟨Z1825,Z6795,Z1825,Z1825⟩,(R u113 Z2604 113)⟩,⟨⟨Z294,Z4227,Z294,Z294⟩,⟨(R u88 Z1180 88),Z5448,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2047,(R Z7240 u104 104),Z2047,Z2047⟩,Z2848⟩,⟨⟨Z491,Z4655,Z491,Z491⟩,⟨Z1360,(R (R (R Z5735 u60 60) u96 96) u124 124),Z1360,Z1360⟩,⟨Z2244,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2244,Z2244⟩,Z3317⟩,⟨⟨Z715,Z5058,Z715,Z715⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z6294 u16 16) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2460 u16 16),(R Z7770 u104 104),(R Z2460 u16 16),(R Z2460 u16 16)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1027 88),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1847,Z6849,Z1847,Z1847⟩,(R Z2653 u60 60)⟩,⟨⟨(R Z325 u39 39),Z4318,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u88 Z1246 88),(R (R Z5503 u60 60) u124 124),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2156,Z7314,Z2156,Z2156⟩,(R Z2887 u104 104)⟩,⟨⟨Z531,Z4752,Z531,Z531⟩,⟨Z1404,(R (R Z5863 u60 60) u124 124),Z1404,Z1404⟩,⟨(R u45 Z2302 45),(R (R Z7481 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3353⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5085 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6358,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u113 Z2507 113),Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5097,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1631 u16 16) u24 24),Z6426,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u113 Z2512 113)⟩,⟨⟨Z147,Z3854,Z147,Z147⟩,⟨(R u88 Z1033 88),(R (R Z5300 u60 60) u124 124),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1858,(R Z6859 u104 104),Z1858,Z1858⟩,Z2673⟩,⟨⟨Z334,Z4345,Z334,Z334⟩,⟨(R (R u88 Z1252 88) u96 96),Z5526,(R (R u88 Z1252 88) u96 96),(R (R u88 Z1252 88) u96 96)⟩,⟨Z2164,(R (R Z7400 u16 16) u80 80),Z2164,Z2164⟩,(R u113 Z2921 113)⟩,⟨⟨(R u76 Z539 76),(R (R Z4765 u60 60) u124 124),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1410,(R (R Z5970 u16 16) u80 80),Z1410,Z1410⟩,⟨(R u109 Z2313 109),(R (R Z7486 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z929,(R Z5127 u96 96),Z929,Z929⟩,⟨Z1754,Z6638,Z1754,Z1754⟩,(R u49 Z2529 49)⟩,⟨⟨(R u76 Z185 76),Z4011,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1113,Z5356,Z1113,Z1113⟩,⟨(R u38 Z1931 38),(R (R Z6937 u16 16) u80 80),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u38 Z2753 38)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4450,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1307,(R Z5587 u96 96),Z1307,Z1307⟩,⟨Z2193,(R (R Z7418 u16 16) u80 80),Z2193,Z2193⟩,(R u63 Z3011 63)⟩,⟨⟨(R u76 Z595 76),(R (R Z4810 u60 60) u124 124),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1470 29),Z6074,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2336 45),Z7532,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z983,Z5193,Z983,Z983⟩,⟨(R u103 Z1808 103),(R (R Z6782 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u49 Z2577 49)⟩,⟨⟨(R u38 Z262 38),Z4170,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1146,(R (R Z5409 u60 60) u124 124),Z1146,Z1146⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z7080 u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R Z2810 u39 39)⟩,⟨⟨Z459,(R Z4540 u96 96),Z459,Z459⟩,⟨Z1344,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1344,Z1344⟩,⟨Z2232,(R (R Z7448 u16 16) u80 80),Z2232,Z2232⟩,(R u63 Z3216 63)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4852 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,Z6218,Z1500,Z1500⟩,⟨(R u109 Z2412 109),Z7734,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3799,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1010 u24 24),(R Z5236 u96 96),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1830,(R Z6810 u104 104),Z1830,Z1830⟩,(R u113 Z2615 113)⟩,⟨⟨(R Z299 u102 102),(R (R Z4243 u60 60) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1193,(R (R (R Z5461 u60 60) u96 96) u124 124),Z1193,Z1193⟩,⟨(R u45 Z2084 45),(R Z7266 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2866 u24 24)⟩,⟨⟨(R u76 Z499 76),(R (R Z4681 u60 60) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1376,(R (R Z5771 u60 60) u124 124),Z1376,Z1376⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R (R Z7467 u16 16) u80 80) u104 104),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3323⟩,⟨⟨Z722,Z5063,Z722,Z722⟩,⟨(R u29 Z1556 29),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2484 u80 80),(R Z7797 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,(R Z5104 u96 96),Z894,Z894⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6518,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2516 113)⟩,⟨⟨(R Z163 u12 12),Z3866,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1044 29),Z5317,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1865 u104 104),Z6863,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R Z2678 u124 124)⟩,⟨⟨(R u103 Z341 103),(R (R Z4357 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1260 29),(R Z5535 u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2176,(R (R Z7404 u16 16) u80 80),Z2176,Z2176⟩,(R Z2942 u125 125)⟩,⟨⟨(R u76 Z544 76),(R Z4773 u96 96),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1414,Z5990,Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z7494,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3395⟩⟩,⟨⟨⟨Z35,Z3712,Z35,Z35⟩,⟨Z933,(R Z5142 u96 96),Z933,Z933⟩,⟨Z1762,Z6690,Z1762,Z1762⟩,(R u113 Z2549 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4038 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1118 u24 24),(R Z5366 u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u38 Z1943 38),(R (R Z6941 u16 16) u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u126 Z2771 126)⟩,⟨⟨(R u88 Z382 88),(R Z4471 u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1316,(R Z5603 u96 96),Z1316,Z1316⟩,⟨Z2205,(R (R Z7434 u16 16) u80 80),Z2205,Z2205⟩,Z3045⟩,⟨⟨(R u76 Z605 76),(R (R Z4823 u60 60) u124 124),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1477 29),Z6102,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2359 109),Z7548,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z988,(R (R Z5205 u60 60) u124 124),Z988,Z988⟩,⟨Z1818,(R (R Z6786 u16 16) u80 80),Z1818,Z1818⟩,(R u49 Z2587 49)⟩,⟨⟨Z275,Z4190,Z275,Z275⟩,⟨Z1167,(R (R Z5428 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u103 Z2029 103),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u103 Z2829 103)⟩,⟨⟨Z477,(R (R (R Z4544 u60 60) u96 96) u124 124),Z477,Z477⟩,⟨Z1353,Z5693,Z1353,Z1353⟩,⟨Z2237,(R (R (R Z7453 u16 16) u80 80) u104 104),Z2237,Z2237⟩,Z3264⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4863,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),Z6238,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R Z7744 u104 104),Z2435,Z2435⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3820,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,(R (R Z5244 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1834,Z6839,Z1834,Z1834⟩,Z2628⟩,⟨⟨Z305,Z4266,Z305,Z305⟩,⟨(R u88 Z1231 88),Z5488,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 Z2121 109),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2871⟩,⟨⟨Z503,(R (R Z4697 u60 60) u124 124),Z503,Z503⟩,⟨Z1388,(R (R Z5780 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u76 Z2277 76),(R (R Z7472 u16 16) u80 80),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3328⟩,⟨⟨Z767,Z5073,Z767,Z767⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6333 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u49 Z2490 49),Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z904,(R (R Z5112 u60 60) u124 124),Z904,Z904⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6546,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2521 113)⟩,⟨⟨(R Z167 u12 12),Z3881,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1076 93),Z5328,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1869 u104 104),(R (R Z6902 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u103 Z345 103),Z4370,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1278,Z5545,Z1278,Z1278⟩,⟨Z2180,(R (R Z7408 u16 16) u80 80),Z2180,Z2180⟩,(R Z2970 u60 60)⟩,⟨⟨(R u76 Z548 76),Z4789,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R Z1437 u12 12) u60 60),Z6014,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2324 109),Z7515,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z957,Z5151,Z957,Z957⟩,⟨(R Z1787 u39 39),Z6754,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u65 Z227 65),Z4126,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1124 88),Z5375,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u38 Z1949 38),(R (R Z6945 u16 16) u80 80),(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R Z2783 u102 102)⟩,⟨⟨(R u1 Z408 1),(R (R Z4501 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,(R (R Z5635 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2212,(R (R Z7439 u16 16) u80 80),Z2212,Z2212⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4833,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1486 93),Z6142,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,Z7582,Z2382,Z2382⟩,Z3489⟩⟩,⟨⟨⟨Z87,Z3764,Z87,Z87⟩,⟨Z993,Z5215,Z993,Z993⟩,⟨Z1822,(R (R Z6791 u16 16) u80 80),Z1822,Z1822⟩,(R u49 Z2591 49)⟩,⟨⟨Z285,(R Z4210 u96 96),Z285,Z285⟩,⟨(R u88 Z1175 88),(R (R Z5440 u60 60) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u38 Z2044 38),Z7206,(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z2841⟩,⟨⟨(R u76 Z486 76),(R (R Z4580 u60 60) u124 124),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1357,(R Z5710 u96 96),Z1357,Z1357⟩,⟨Z2241,(R (R Z7459 u16 16) u80 80),Z2241,Z2241⟩,Z3284⟩,⟨⟨(R Z695 u16 16),(R (R Z4891 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1532 93),Z6282,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2457 u16 16),Z7748,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1022 88),(R Z5262 u96 96),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1838,Z6845,Z1838,Z1838⟩,(R Z2650 u60 60)⟩,⟨⟨Z317,Z4298,Z317,Z317⟩,⟨(R u88 Z1239 88),(R (R Z5496 u60 60) u124 124),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2150,Z7309,Z2150,Z2150⟩,(R u88 Z2879 88)⟩,⟨⟨Z524,(R (R Z4710 u60 60) u124 124),Z524,Z524⟩,⟨Z1396,(R (R Z5847 u60 60) u124 124),Z1396,Z1396⟩,⟨(R Z2289 u124 124),(R (R Z7477 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3339⟩,⟨⟨(R Z773 u80 80),Z5078,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2502 49),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z923,Z5121,Z923,Z923⟩,⟨(R u38 Z1730 38),Z6574,(R u38 Z1730 38),(R u38 Z1730 38)⟩,(R u49 Z2525 49)⟩,⟨⟨(R u76 Z178 76),Z3885,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1091,(R Z5341 u96 96),Z1091,Z1091⟩,⟨(R u45 (R u38 Z1880 38) 45),(R (R Z6932 u16 16) u80 80),(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,Z2734⟩,⟨⟨Z354,(R (R Z4409 u60 60) u124 124),Z354,Z354⟩,⟨(R u93 Z1292 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2185,(R (R Z7413 u16 16) u80 80),Z2185,Z2185⟩,(R u126 Z2990 126)⟩,⟨⟨Z557,(R Z4802 u96 96),Z557,Z557⟩,⟨(R u76 Z1453 76),Z6034,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2330 45),Z7524,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3732,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z967,(R (R Z5180 u60 60) u124 124),Z967,Z967⟩,⟨(R u103 Z1797 103),Z6766,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2557 113)⟩,⟨⟨Z247,Z4151,Z247,Z247⟩,⟨(R u88 Z1134 88),Z5397,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u103 Z2021 103),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u63 Z2792 63)⟩,⟨⟨(R u65 Z440 65),(R Z4527 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,(R (R Z5644 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2220,(R (R Z7444 u16 16) u80 80),Z2220,Z2220⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4839,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7690,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1003,Z5225,Z1003,Z1003⟩,⟨Z1826,Z6799,Z1826,Z1826⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z295 u102 102),Z4229,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 Z1181 88),(R (R Z5451 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2048,Z7248,Z2048,Z2048⟩,Z2852⟩,⟨⟨Z492,Z4659,Z492,Z492⟩,⟨Z1362,(R (R (R Z5740 u60 60) u96 96) u124 124),Z1362,Z1362⟩,⟨Z2247,(R (R (R Z7463 u16 16) u80 80) u104 104),Z2247,Z2247⟩,Z3318⟩,⟨⟨(R Z718 u80 80),Z5059,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z6298 u16 16) u80 80),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2461 u16 16),(R Z7772 u104 104),(R Z2461 u16 16),(R Z2461 u16 16)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3833,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1028 88),Z5271,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1848,Z6850,Z1848,Z1848⟩,(R Z2654 u60 60)⟩,⟨⟨Z328,(R Z4326 u96 96),Z328,Z328⟩,⟨(R (R u88 Z1248 88) u96 96),(R Z5510 u96 96),(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨Z2157,Z7318,Z2157,Z2157⟩,Z2893⟩,⟨⟨(R Z533 u12 12),Z4753,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1406,Z5954,Z1406,Z1406⟩,⟨(R u45 Z2303 45),(R (R Z7482 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3355⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5089,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6362,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2508 113),Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26760 ok26760)
