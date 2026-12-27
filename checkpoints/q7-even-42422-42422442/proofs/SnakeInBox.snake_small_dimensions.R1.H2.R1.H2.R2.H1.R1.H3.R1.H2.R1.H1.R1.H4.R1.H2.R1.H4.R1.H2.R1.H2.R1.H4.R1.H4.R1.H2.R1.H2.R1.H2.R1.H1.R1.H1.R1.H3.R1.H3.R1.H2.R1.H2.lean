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
private def s30663 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408145) (lf 57349) (lf 57349)) (node (lf 999903581552459926) (lf 1597504) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575901) (lf 131953073193006) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 7231862345302922264590) (lf 14832803997) (lf 14832803997))) (node (node (lf 11208417415) (lf 3178821) (lf 11208417415) (lf 11208417415)) (node (lf 12416524455) (lf 711654505045000216) (lf 12416524455) (lf 12416524455)) (node (lf 15503777927) (lf 972862740790706184) (lf 15503777927) (lf 15503777927)) (node (lf 15638241477) (lf 140748495257636) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961376916589078724614) (lf 3195253) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8781505959233624260750) (lf 8264925057125391384604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040845455) (lf 1044936279022436408) (lf 16040845455) (lf 16040845455)) (node (lf 132507057873069) (lf 7969741127546529169444) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 30238650343447) (lf 1080953531236483100) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508519) (lf 95668786282536) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038389123694614) (lf 7969885227341442498568) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1103514964915290292) (lf 1107993268392165444) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1597575) (lf 3473693) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 16107044931) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309023) (lf 1008906378532094006) (lf 4228309023) (lf 4228309023)) (node (lf 70925010313297) (lf 130851816718356) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 79791760605864921497911300) (lf 3244369) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745468587) (lf 810742494416699416) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745221) (lf 698139315632504846) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798663) (lf 129754720993336) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745353871) (lf 3408255) (lf 11745353871) (lf 11745353871)) (node (lf 131952939434128) (lf 8855337961075482624028) (lf 131952939434128) (lf 131952939434128)) (node (lf 5839167571) (lf 1153040262265569368) (lf 5839167571) (lf 5839167571)) (node (lf 16175194343) (lf 8707745998485074772004) (lf 16175194343) (lf 16175194343))) (node (node (lf 963857191810515078) (lf 819747502097350696) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135801968320663) (lf 109962437656616) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603545) (lf 82472767504396) (lf 48934106603545) (lf 48934106603545)) (lf 17248985309))) (node (node (node (lf 4630683653) (lf 3211559) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 7822122127965194256400) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 1008922871206674496) (lf 581699) (lf 581699)) (node (lf 876645) (lf 118757322850326) (lf 876645) (lf 876645))) (node (node (lf 1138699) (lf 3490139) (lf 1138699) (lf 1138699)) (node (lf 11068532865973856010252) (lf 963870381587218456) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107668906121) (lf 738675561106538518) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282160193960349040712) (lf 129755660517446) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1204243) (lf 107212987154456) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 774706001621647390) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 101164197019656) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 9076843009546522525732) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028832560988180) (lf 11544059948) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339638497305) (lf 100067101294636) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311374647496) (lf 6125057699778824273932) (lf 119311374647496) (lf 119311374647496)) (lf 2105473))) (node (node (node (lf 1543577607) (lf 3408183) (lf 1543577607) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 8264925050528321617936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026930679425286276) (lf 123159530176596) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925283) (lf 9445471638550141501462) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743115) (lf 3228009) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049810471) (lf 8264852999531353325596) (lf 61026049810471) (lf 61026049810471)) (node (lf 7315529797) (lf 15570526312) (lf 7315529797) (lf 7315529797)) (node (lf 1080992019110232232) (lf 140751984918616) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 99516339626131) (lf 1597464) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447573) (lf 963857187447767070) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206549) (lf 6789149491433807593480) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662547) (lf 1044936275599687736) (lf 16443662547) (lf 16443662547))) (node (node (lf 121506572181645) (lf 12080930868) (lf 121506572181645) (lf 121506572181645)) (node (lf 417835) (lf 7379517380278345973806) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 1071933684510752780) (lf 1826971) (lf 1826971)) (lf 3350935)))) (node (node (node (node (lf 548871) (lf 3522833) (lf 548871) (lf 548871)) (node (lf 319523) (lf 963886874261880867) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 954862082686713908) (lf 12685058221) (lf 12685058221)) (node (lf 794719) (lf 82473304375316) (lf 794719) (lf 794719))) (node (node (lf 1122313) (lf 3342661) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 900805692213133336) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964805) (lf 1107970729612066824) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676901) (lf 118758396592166) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365067) (lf 3211639) (lf 87420906365067) (lf 87420906365067)) (node (lf 11745435793) (lf 8264952078723155656732) (lf 11745435793) (lf 11745435793)) (node (lf 130856783528078) (lf 107762542051396) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175177901) (lf 9445480653445977653284) (lf 16175177901) (lf 16175177901))) (node (node (lf 47832447049751) (lf 756694358199435294) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 8264952085320225423400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 1044909887320621064) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 1071965570347958342) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335443) (lf 3408159) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 810727101253746704) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516127) (lf 8265042165009354391606) (lf 516127) (lf 516127)) (node (lf 12987084341976450695256) (lf 6789140490831622602772) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 92918464454791) (lf 3424597) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772016811) (lf 11543085080) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852041) (lf 972862741193359374) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577798375) (lf 108864805060676) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361898509) (lf 3539327) (lf 44531361898509) (lf 44531361898509)) (node (lf 7717953587) (lf 116558702215196) (lf 7717953587) (lf 7717953587)) (node (lf 16309199059) (lf 76974940848136) (lf 16309199059) (lf 16309199059)) (node (lf 1974385) (lf 7969885242734605287460) (lf 1974385) (lf 1974385))) (node (node (lf 7896026205551422750854) (lf 1008898686447255592) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 117659019165736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 91268860657676) (lf 53332287332425) (lf 53332287332425)) (lf 16443613373))) (node (node (node (lf 10000343173) (lf 3326247) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 7379409277394614468624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 1080981565829988416) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 135249997512726) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624254603) (lf 3408225) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125925) (lf 123151745286168) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874296258696) (lf 1098963531296833558) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13282160193960348811304) (lf 140750776959046) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12013707411) (lf 95660598911000) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 7895990176750040891422) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307530437) (lf 118756383326216) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194345) (lf 7969822193439333613606) (lf 16175194345) (lf 16175194345))) (node (node (lf 237595) (lf 95668450885678) (lf 237595) (lf 237595)) (node (lf 101717040857256) (lf 1080958476085624876) (lf 101717040857256) (lf 101717040857256)) (node (lf 761939) (lf 7969732107153134878732) (lf 761939) (lf 761939)) (lf 70926084087873))) (node (node (node (lf 2617368583) (lf 3359035) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241189) (lf 8264961079325340647440) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504451858498) (lf 131955757547606) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876069) (lf 1062931982679932950) (lf 1876069) (lf 1876069))) (node (node (lf 95118293082253) (lf 3244397) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142328850567594852366) (lf 6715371533333206204444) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12249124504285802479684) (lf 16375832692) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 15906726059) (lf 140753058660456) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108525670533) (lf 774708756574732316) (lf 117108525670533) (lf 117108525670533)) (node (lf 103915996881045) (lf 109961766567966) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406036) (lf 8560036922513145774088) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16309182643) (lf 9076770962947600744504) (lf 16309182643) (lf 16309182643))) (node (node (lf 990895282651873420) (lf 963870381587218467) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548459) (lf 900815587818078254) (lf 1548459) (lf 1548459)) (node (lf 999920077649821850) (lf 91268994875406) (lf 999920077649821850) (lf 999920077649821850)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3277079) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 14362001443) (lf 1368227) (lf 1368227)) (node (lf 1548461) (lf 7822320306140008218676) (lf 1548461) (lf 1548461)) (node (lf 778271) (lf 91269397528596) (lf 778271) (lf 778271))) (node (node (lf 40133852209159) (lf 3260743) (lf 40133852209159) (lf 40133852209159)) (node (lf 128105521160357) (lf 86865713807384) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874311) (lf 10403020812) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 134151559610406) (lf 1892455) (lf 1892455))) (node (node (lf 96217938927759) (lf 3309943) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174653609) (lf 100066027552796) (lf 16174653609) (lf 16174653609)) (node (lf 7583965257) (lf 1098986071620747332) (lf 7583965257) (lf 7583965257)) (node (lf 7584211051) (lf 8560118002699601379364) (lf 7584211051) (lf 7584211051))) (node (node (lf 100615985488019) (lf 89620801388574) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 100066832859176) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571270) (lf 1107960283043332104) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805995245751) (lf 1062968266563715152) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 872488965) (lf 3522847) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 954842291477086224) (lf 99517413499013) (lf 99517413499013)) (node (lf 105015575691422) (lf 116560447045686) (lf 105015575691422) (lf 105015575691422)) (node (lf 141302345490649) (lf 7231952420594004721684) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 110512261111941) (lf 3424599) (lf 110512261111941) (lf 110512261111941)) (node (lf 24741897609229) (lf 11677319192) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147973) (lf 10403086356) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 129755526299716) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225023080250851340) (lf 954852740864573456) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12148170899) (lf 8855446047466539712540) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 78074452492296) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856913489) (lf 9002902910864219226148) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31337759301641) (lf 810742501865848876) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 8264925065921484406828) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438565960) (lf 9395896332) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 140753327849660))) (node (node (node (lf 11074117765) (lf 3457325) (lf 11074117765) (lf 11074117765)) (node (lf 127005875314855) (lf 756683906530738192) (lf 127005875314855) (lf 127005875314855)) (node (lf 5704851525) (lf 16107044928) (lf 5704851525) (lf 5704851525)) (node (lf 1876163) (lf 7231862349700968775702) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 15906218149) (lf 1080973869248479256) (lf 15906218149) (lf 15906218149)) (node (lf 614411) (lf 12348489755) (lf 614411) (lf 614411)) (node (lf 128108608430249) (lf 15972810832) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7748434236364146507923) (lf 10939269144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 8264952079822667284510) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319253) (lf 134149546344456) (lf 134704470319253) (lf 134704470319253)) (node (lf 17248952557) (lf 891803991053746214) (lf 17248952557) (lf 17248952557))) (node (node (lf 1269907) (lf 11678277678) (lf 1269907) (lf 1269907)) (node (lf 12416630952) (lf 117659287601196) (lf 12416630952) (lf 12416630952)) (node (lf 680011) (lf 9002749775282748817420) (lf 680011) (lf 680011)) (lf 3187075))) (node (node (node (lf 4765048839) (lf 3350935) (lf 4765048839) (lf 4765048839)) (node (lf 31338833158153) (lf 9664200720) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504384708614) (lf 698139315229851656) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 108862657576996) (lf 7047258149) (lf 7047258149))) (node (node (lf 774698310208405636) (lf 3285391) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819226791) (lf 8264898035527627112476) (lf 12819226791) (lf 12819226791)) (node (lf 12249124504285399777292) (lf 747687708499165220) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 7584194667) (lf 134156391448686) (lf 7584194667) (lf 7584194667))) (node (node (lf 954848892909928580) (lf 89620667170844) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857885867424759972) (lf 8855401012569777553438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 8560117987306438590472) (lf 1761367) (lf 1761367)) (node (lf 1675403390463279156) (lf 9445840952411284226104) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10551816850382935736334) (lf 13087719478) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564827) (lf 8265042160611307880494) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 118756785979406) (lf 6510321693) (lf 6510321693)) (lf 3227913)))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 15033172035) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 117659824472116) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 9932767252) (lf 1827031) (lf 1827031))) (node (node (lf 40134926016521) (lf 3391821) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560118005452542083208) (lf 92363272028184) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259986953) (lf 972862741059141644) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 108863999754296) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671480971) (lf 3219847) (lf 10671480971) (lf 10671480971)) (node (lf 131953073684648) (lf 1008892084880932892) (lf 131953073684648) (lf 131953073684648)) (node (lf 7583965201) (lf 127553751547984) (lf 7583965201) (lf 7583965201)) (node (lf 7449960495) (lf 9076626836764408348708) (lf 7449960495) (lf 7449960495))) (node (node (lf 118208171532423) (lf 10603749406) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669479) (lf 11274813480) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061472918) (lf 81373255860236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 135805928128694))) (node (node (node (lf 1409392645) (lf 3260709) (lf 1409392645) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 5829873768000938803216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441222253865320508) (lf 123157516910646) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 140752589668572) (lf 101165136543766) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7379454313395251101828) (lf 3277145) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11068316684945203691532) (lf 963869282075574296) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147913) (lf 1071941933398343700) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 140750642741316) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956877) (lf 9664225296) (lf 9731956877) (lf 9731956877)) (node (lf 8929043885775664726162) (lf 7379454321087469649950) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 7305586267904576503816) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577380161132323242088) (lf 8707836070477622345764) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 48929945329673) (lf 963864884028997667) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558553) (lf 8264952087519248678956) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622509769) (lf 130851279847436) (lf 123709622509769) (lf 123709622509769)) (lf 1720445434319454270))) (node (node (node (lf 13221798021) (lf 3195187) (lf 13221798021) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 92368640737296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111478853765) (lf 123158724870216) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 8707601875600417259542) (lf 1892547) (lf 1892547))) (node (node (lf 3020038157) (lf 3309923) (lf 3020038157) (lf 3020038157)) (node (lf 130303739076749) (lf 14362001432) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436432453) (lf 13288128539) (lf 5436432453) (lf 5436432453)) (node (lf 1080992019110461640) (lf 127557845188696) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46731190542357) (lf 117653515821080) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025331) (lf 8855256897381701435422) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307415701) (lf 6789140484234552836104) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913395) (lf 9002893914660080746552) (lf 7986913395) (lf 7986913395))) (node (node (lf 10478164980977407000588) (lf 98966985769012) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499755) (lf 8264952088618760306734) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 9445561705045130936332) (lf 1810635) (lf 1810635)) (lf 3260675))) (node (node (node (lf 13355786375) (lf 3473729) (lf 13355786375) (lf 13355786375)) (node (lf 11342766245) (lf 116557896908816) (lf 11342766245) (lf 11342766245)) (node (lf 127008023060679) (lf 747682759421771784) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 129753378816036) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 16040583343) (lf 8264916049926136627228) (lf 16040583343) (lf 16040583343)) (node (lf 16040681615) (lf 1071946881670430756) (lf 16040681615) (lf 16040681615)) (node (lf 7584194605) (lf 140753998184566) (lf 7584194605) (lf 7584194605))) (node (node (lf 1237015) (lf 954848888547205148) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 7895981175048344272936) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65427317907479) (lf 7969876220142187741192) (lf 65427317907479) (lf 65427317907479)) (node (lf 134706483601589) (lf 972885277557784644) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 105014031999119) (lf 131954482479168) (lf 105014031999119) (lf 105014031999119)) (node (lf 855787295240175770) (lf 116559910174766) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101305045) (lf 135249460641806) (lf 15101305045) (lf 15101305045)) (lf 3162383))))) (node (node (node (node (node (lf 548869) (lf 3440913) (lf 548869) (lf 548869)) (node (lf 999903581552459918) (lf 13422362659) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074925) (lf 819754092523339828) (lf 4094074925) (lf 4094074925)) (node (lf 1810589) (lf 7305649321597894688782) (lf 1810589) (lf 1810589))) (node (node (lf 13355901063) (lf 3195205) (lf 13355901063) (lf 13355901063)) (node (lf 11342766217) (lf 774704900767711256) (lf 11342766217) (lf 11342766217)) (node (lf 8486466154191170060422) (lf 1044920334828765192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 101166210285606) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961448974183116652550) (lf 3277173) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11745468585) (lf 95667980976156) (lf 11745468585) (lf 11745468585)) (node (lf 130856783528134) (lf 1071957876786708536) (lf 130856783528134) (lf 130856783528134)) (node (lf 15906726061) (lf 8560036937906308562980) (lf 15906726061) (lf 15906726061))) (node (node (lf 47830836387863) (lf 10940022812) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508503) (lf 6715425583125804515368) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 8707754990291166740488) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 8560262135479863541828) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1204363) (lf 3490077) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 702640708586242064) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 516151) (lf 1080963973643763766) (lf 516151) (lf 516151)) (node (lf 70925010280529) (lf 135249863294996) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 79791760605869319544422404) (lf 3293523) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611234443) (lf 94562295316504) (lf 11611234443) (lf 11611234443)) (node (lf 48933166948361) (lf 10403037198) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798631) (lf 130854232637496) (lf 7986798631) (lf 7986798631))) (node (node (lf 6420178585566483398790) (lf 3441023) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466419) (lf 109961632350236) (lf 1466419) (lf 1466419)) (node (lf 7718215763) (lf 1108013062084804712) (lf 7718215763) (lf 7718215763)) (node (lf 16175194287) (lf 8781532974780047196196) (lf 16175194287) (lf 16175194287))) (node (node (lf 963870386419851410) (lf 92369916002344) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 7010591510958326464662) (lf 116559507521576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 6051207673089068548108) (lf 53332287348809) (lf 53332287348809)) (lf 17248985277))) (node (node (node (lf 4630814725) (lf 3227943) (lf 4630814725) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 85771570872336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 1080980466318344256) (lf 614467) (lf 614467)) (node (lf 942183) (lf 127553416003606) (lf 942183) (lf 942183))) (node (node (lf 1006739467) (lf 3539291) (lf 1006739467) (lf 1006739467)) (node (lf 11611234469) (lf 1008906378532012056) (lf 11611234469) (lf 11611234469)) (node (lf 1044953874296258756) (lf 882790749182656534) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282160193960349040680) (lf 130855172161606) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1543675923) (lf 92369915805720) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412517) (lf 8264916051025648255006) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 107761266884616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363565) (lf 8781713118765142343716) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330573028832560988168) (lf 11543273516) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953443865) (lf 954857684640202796) (lf 35737953443865) (lf 35737953443865)) (node (lf 123159866687688) (lf 6789140486433576091660) (lf 123159866687688) (lf 123159866687688)) (lf 8657969249))) (node (node (node (lf 2617319431) (lf 3424567) (lf 2617319431) (lf 2617319431)) (node (lf 1384489) (lf 95667175669776) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 131955623329876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 7305658333195195957270) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049483) (lf 3309929) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049777679) (lf 86871887822876) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436383245) (lf 15838961772) (lf 5436383245) (lf 5436383245)) (node (lf 1080992018976014504) (lf 129757942218856) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 117108525670547) (lf 734173611149213724) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973625493) (lf 1008893184392560670) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 7305658325498614562824) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 1098979471933440056) (lf 16443662515) (lf 16443662515))) (node (node (lf 846763051944411276) (lf 12080144436) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11584834534455200006170) (lf 7896026214343152943150) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728715) (lf 81373390077966) (lf 1728715) (lf 1728715)) (lf 3449251)))) (node (node (node (node (lf 155659) (lf 3178773) (lf 155659) (lf 155659)) (node (lf 352291) (lf 1080980466318344259) (lf 352291) (lf 352291)) (node (lf 12685058205) (lf 1008905279020466228) (lf 12685058205) (lf 12685058205)) (node (lf 6510338079) (lf 6051207677487115059220) (lf 6510338079) (lf 6510338079))) (node (node (lf 13745036271623) (lf 3162439) (lf 13745036271623) (lf 13745036271623)) (node (lf 12416524453) (lf 1080949679992307736) (lf 12416524453) (lf 12416524453)) (node (lf 57729259987013) (lf 1153006725885853704) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 127554489745446) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956875) (lf 3228023) (lf 9731956875) (lf 9731956875)) (node (lf 16174669993) (lf 98966515908636) (lf 16174669993) (lf 16174669993)) (node (lf 130856783495310) (lf 972885282054144068) (lf 130856783495310) (lf 130856783495310)) (node (lf 15906676909) (lf 7231952429390097743908) (lf 15906676909) (lf 15906676909))) (node (node (lf 84022336846697872777953286) (lf 774708756708950046) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 98967321215016) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 1062924286098538504) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 1098987168514834502) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597587) (lf 3440927) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 819734300642705424) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 8855337975369133785142) (lf 12819292335) (lf 12819292335)) (node (lf 12987084341976450695248) (lf 7231862348601457147924) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 110512261111943) (lf 3539285) (lf 110512261111943) (lf 110512261111943)) (node (lf 15771984011) (lf 95661806960664) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874249) (lf 1044920335231418382) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 13153992772) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898505) (lf 79169333690384) (lf 44531361898505) (lf 44531361898505)) (node (lf 7717969971) (lf 8265105201110486532124) (lf 7717969971) (lf 7717969971)) (node (lf 14295916691) (lf 6789032397843495747592) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 8560181053094384680996) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13745439023113) (lf 1080956280485314600) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 123156577386536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332377) (lf 101164465455116) (lf 53332287332377) (lf 53332287332377)) (lf 140753864851676))) (node (node (node (lf 11074084997) (lf 3375405) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 86871082516496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 14362001472) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 140747555733526) (lf 1892581) (lf 1892581))) (node (node (lf 11476787339) (lf 3440993) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 131948912050200) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044953874296242312) (lf 1107970730551590934) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13282160193960214593576) (lf 14496235600) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 14161191059) (lf 98966985670680) (lf 14161191059) (lf 14161191059)) (node (lf 64325524299813) (lf 8264925058224903012382) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311307530389) (lf 127552476479496) (lf 119311307530389) (lf 119311307530389)) (node (lf 17248952559) (lf 8560118003799113007142) (lf 17248952559) (lf 17248952559))) (node (node (lf 253979) (lf 1008901984982138926) (lf 253979) (lf 253979)) (node (lf 101717040857256) (lf 11543248940) (lf 101717040857256) (lf 101717040857256)) (node (lf 761931) (lf 8560027917512914272268) (lf 761931) (lf 761931)) (lf 17248952545))) (node (node (node (lf 4764852231) (lf 3391803) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174537) (lf 8855256889685120040976) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027664485213765386246) (lf 131956428636256) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315726437) (lf 91270471270436) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049477) (lf 3342701) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 7379454319987958022172) (lf 11745452199) (lf 11745452199)) (node (lf 12249052440094292082700) (lf 16509747227) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16040943819) (lf 130857722298476) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136348821) (lf 783715955829489692) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702859460757) (lf 7896161313535881281566) (lf 134702859460757) (lf 134702859460757)) (node (lf 9002984002601856041108) (lf 8707610875103090622472) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1108019665060905138) (lf 9445705844422462865464) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 8117414155484147122316) (lf 1008906383028650038) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548443) (lf 963865983540789294) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 101164599672846) (lf 1810525) (lf 1810525)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3326231) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 14362001475) (lf 1400995) (lf 1400995)) (node (lf 1548445) (lf 109963242962996) (lf 1548445) (lf 1548445)) (node (lf 15101321431) (lf 101165002326036) (lf 15101321431) (lf 15101321431))) (node (node (lf 40133852209157) (lf 3293511) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416524425) (lf 10603446296) (lf 12416524425) (lf 12416524425)) (node (lf 44535120453641) (lf 738675560435449868) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944167) (lf 135251071254566) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671497359) (lf 3342711) (lf 10671497359) (lf 10671497359)) (node (lf 16174653585) (lf 900805692213428252) (lf 16174653585) (lf 16174653585)) (node (lf 5436416017) (lf 1107993270875504708) (lf 5436416017) (lf 5436416017)) (node (lf 62129856929839) (lf 8707691955289546227748) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118208171532435) (lf 963857187447529502) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091735) (lf 900812289283194920) (lf 105015777091735) (lf 105015777091735)) (node (lf 8191327264458147414166) (lf 8560262102494514708488) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805189939383) (lf 1062977062656868432) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 963849490866044944) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 8265105215404137693238) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345474265) (lf 828743700665794580) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 110512261177481) (lf 3490135) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926403964965) (lf 819754091852234776) (lf 59926403964965) (lf 59926403964965)) (node (lf 110514274869385) (lf 882790749048438804) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 130855037943876) (lf 16040911015) (lf 16040911015))) (node (node (lf 1225023080250851336) (lf 1080953530431176720) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16308936883) (lf 123155772080156) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 81372987424776) (lf 1744981) (lf 1744981)) (node (lf 70926084202577) (lf 9076689887159191650340) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 48929945346057) (lf 94562295316515) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772813353) (lf 95669054717996) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691760790363645214744) (lf 118756651761676) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 134156258083004))) (node (node (node (lf 13221601413) (lf 3522861) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360903) (lf 7379454313390888255504) (lf 100617059360903) (lf 100617059360903)) (node (lf 6778691653) (lf 8855392028460266979400) (lf 6778691653) (lf 6778691653)) (node (lf 1876131) (lf 7305649325995941199894) (lf 1876131) (lf 1876131))) (node (node (lf 1946263563) (lf 3539297) (lf 1946263563) (lf 1946263563)) (node (lf 12684992653) (lf 13422362648) (lf 12684992653) (lf 12684992653)) (node (lf 1925323) (lf 12349300792) (lf 1925323) (lf 1925323)) (node (lf 132506789388457) (lf 16375513168) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1220629) (lf 13086752792) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 98966650126366) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510599237829) (lf 135249057988616) (lf 121510599237829) (lf 121510599237829)) (node (lf 17248952553) (lf 1044926379995037734) (lf 17248952553) (lf 17248952553))) (node (node (lf 1269899) (lf 11677491246) (lf 1269899) (lf 1269899)) (node (lf 12416614568) (lf 123156845821996) (lf 12416614568) (lf 12416614568)) (node (lf 12765570287955020955674) (lf 9076536751577721241612) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3195139))) (node (node (node (lf 9597689991) (lf 3375425) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 7822320286348798918672) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430052551) (lf 698140414741495816) (lf 14430052551) (lf 14430052551)) (node (lf 7315693637) (lf 11006509092) (lf 7315693637) (lf 7315693637))) (node (node (lf 774704907479523466) (lf 3342703) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11745419407) (lf 8855193845887406506012) (lf 11745419407) (lf 11745419407)) (node (lf 12249124504285802430476) (lf 828752501791981604) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 62129722712109) (lf 135255903092846) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 954862087519248530) (lf 85766403784732) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002857885867424759956) (lf 117658348077086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 8707691939896383438856) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724904574675183108148) (lf 891820483728162884) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10551960982613777399830) (lf 123156241842240) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466539) (lf 8855337970971087274030) (lf 1466539) (lf 1466539)) (node (lf 761941) (lf 127552879132686) (lf 761941) (lf 761941)) (lf 3260681)))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 1138823) (lf 1138823)) (node (lf 24741763391493) (lf 15033983072) (lf 24741763391493) (lf 24741763391493)) (node (lf 4362592287) (lf 123157382692916) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 118757188632596) (lf 14967038111) (lf 14967038111))) (node (node (lf 40134926082057) (lf 3457357) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 900812289282998296) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 1044920335097200652) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986864231) (lf 12348686392) (lf 7986864231) (lf 7986864231))) (node (node (lf 11745222795) (lf 3416479) (lf 11745222795) (lf 11745222795)) (node (lf 1080959579624636560) (lf 1080949679992602652) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 62127843385361) (lf 1044953871208480856) (lf 62127843385361) (lf 62127843385361)) (node (lf 7449927727) (lf 7305793448880598712356) (lf 7449927727) (lf 7449927727))) (node (node (lf 118209782210711) (lf 13087522846) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669463) (lf 7896107275837910876200) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 6051198665889813790732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1112522164304265398))) (node (node (node (lf 2483134469) (lf 3309861) (lf 2483134469) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 6198808649475800924176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441222253865320504) (lf 131953610063926) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 140752589668568) (lf 107762206408726) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 900812293645844612) (lf 3359067) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11068532865973856059428) (lf 1080962874132037656) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668906181) (lf 1098963531162615828) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 13288210502) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731956873) (lf 13087408144) (lf 9731956873) (lf 9731956873)) (node (lf 1482805) (lf 8264898036627138740254) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 675614716265152520) (lf 64327403610133) (lf 64327403610133)) (node (lf 13577380161132323242064) (lf 8781623046772594769956) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 48932092846101) (lf 1008900885470511148) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339772715033) (lf 98967589650476) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709622493385) (lf 134149814779916) (lf 123709622493385) (lf 123709622493385)) (lf 1720445434319323198))) (node (node (node (lf 7231862348606289805445) (lf 3391797) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707362447522) (lf 94567664025616) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125907571875973) (lf 131954818023496) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892515) (lf 8781388851895389683734) (lf 1892515) (lf 1892515))) (node (node (lf 1946263557) (lf 3342691) (lf 1946263557) (lf 1946263557)) (node (lf 8707709974640019669132) (lf 15033171992) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7315529803) (lf 1269840) (lf 7315529803) (lf 7315529803)) (node (lf 1080992019110461608) (lf 129756868477016) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 46732801155093) (lf 286744) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 100066161770526) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771093) (lf 7969732104954111623176) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986896979) (lf 9076680890955053170744) (lf 7986896979) (lf 7986896979))) (node (node (lf 10478164998020038606868) (lf 107214463828020) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499739) (lf 8855247898978539700270) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 891789697402585100) (lf 1810587) (lf 1810587)) (lf 3293443))) (node (node (node (lf 10134610055) (lf 3506497) (lf 10134610055) (lf 10134610055)) (node (lf 101716168335525) (lf 117657408552976) (lf 101716168335525) (lf 101716168335525)) (node (lf 118210990497927) (lf 828747552714588168) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 130852890460196) (lf 6778560549) (lf 6778560549))) (node (node (lf 25839664226315) (lf 3482023) (lf 25839664226315) (lf 25839664226315)) (node (lf 16040452239) (lf 94568469331996) (lf 16040452239) (lf 16040452239)) (node (lf 16040845511) (lf 828753601303609382) (lf 16040845511) (lf 16040845511)) (node (lf 7315693613) (lf 6789149506826970382372) (lf 7315693613) (lf 7315693613))) (node (node (lf 17044108140563) (lf 963856087935901724) (lf 17044108140563) (lf 17044108140563)) (node (lf 1499191) (lf 94569274638376) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 8560172030501967134728) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547861) (lf 1044942872669454404) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606218043535) (lf 524323) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548349) (lf 8265105211006091182126) (lf 1548349) (lf 1548349)) (node (lf 1843421) (lf 140747018862606) (lf 1843421) (lf 1843421)) (lf 3211535))))) (node (node (node (node (node (lf 90119) (lf 3457297) (lf 90119) (lf 90119)) (node (lf 8191210140077751713934) (lf 13422362691) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 8264961099116549947444) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 7969732108252646506510) (lf 1826911) (lf 1826911))) (node (node (lf 13356032135) (lf 3260741) (lf 13356032135) (lf 13356032135)) (node (lf 15637749927) (lf 783712100156669976) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 1071941932593037320) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 107763280150566) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448981879765196810) (lf 3309941) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 11745468561) (lf 810733699129049116) (lf 11745468561) (lf 11745468561)) (node (lf 122059348295822) (lf 1107986671322202139) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175177957) (lf 8707610890496253411364) (lf 16175177957) (lf 16175177957))) (node (node (lf 47832447000599) (lf 10469531676) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633258023) (lf 810740296198815784) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748119) (lf 9002902895471056437256) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896983) (lf 972886377069412422) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 1335435) (lf 3522845) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 756683904919994384) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 12214337590) (lf 4228243487) (lf 4228243487)) (node (lf 106390194929471084095537232) (lf 140747421515796) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 79791760605869320014209030) (lf 3375445) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15772000427) (lf 963864884028997656) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 738675560569667598) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 135252279214136) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 8265096193911231774748) (lf 3691421747) (lf 3691421747)) (node (lf 102158438002440724053245970) (lf 1099009161364930670) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943791) (lf 9002893903664964468772) (lf 16040943791) (lf 16040943791))) (node (node (lf 963870385950048390) (lf 900812289283219496) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 8265105207707556298792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348761) (lf 675616915288408076) (lf 53332287348761) (lf 53332287348761)) (lf 17248919741))) (node (node (node (lf 78582687194285503361908741) (lf 3260711) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 88859811120685952419553314) (lf 6198817656675055681552) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 680003) (lf 14227767360) (lf 680003) (lf 680003)) (node (lf 843843) (lf 129752439291926) (lf 843843) (lf 843843))) (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 11611234445) (lf 12214255640) (lf 11611234445) (lf 11611234445)) (node (lf 972888033719779464) (lf 972862741730230294) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 108807456308923179341512744) (lf 134153707094086) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5570224147) (lf 92363473354776) (lf 5570224147) (lf 5570224147)) (node (lf 31339638464533) (lf 94568603549726) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974708232082422267924) (lf 108860778528776) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175194349) (lf 9076861023945032040484) (lf 16175194349) (lf 16175194349))) (node (node (lf 10330573028832560971784) (lf 13087637548) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11511025036863824265240) (lf 963864884029161516) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123159866671304) (lf 7231862344203410636812) (lf 123159866671304) (lf 123159866671304)) (lf 8657969217))) (node (node (node (lf 4764803079) (lf 3178809) (lf 4764803079) (lf 4764803079)) (node (lf 31338833174565) (lf 7822230214356251344912) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026937276495052932) (lf 8855446079352376918102) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990819) (lf 828744800177422358) (lf 1990819) (lf 1990819))) (node (node (lf 86321394720901) (lf 3342697) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142112669538808283150) (lf 6346436651858344083484) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7315529741) (lf 15972810779) (lf 7315529741) (lf 7315529741)) (node (lf 7449976939) (lf 130857453863016) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136283283) (lf 711654507528044572) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025317) (lf 1080950779504230430) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406084) (lf 747672310303211528) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880275) (lf 1107986671322398776) (lf 16577880275) (lf 16577880275))) (node (node (lf 990878240020267148) (lf 13087703092) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564861) (lf 8264961095818015064110) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 82472901722126) (lf 1728667) (lf 1728667)) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3277077) (lf 548883) (lf 548883)) (node (lf 417827) (lf 14227767363) (lf 417827) (lf 417827)) (node (lf 1548469) (lf 1080962874132135988) (lf 1548469) (lf 1548469)) (node (lf 778327) (lf 675621313334919188) (lf 778327) (lf 778327))) (node (node (lf 22541129293831) (lf 3211591) (lf 22541129293831) (lf 22541129293831)) (node (lf 11342749833) (lf 10469212184) (lf 11342749833) (lf 11342749833)) (node (lf 40136939708425) (lf 698139315498287116) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 129753513033766) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365063) (lf 3252619) (lf 87420906365063) (lf 87420906365063)) (node (lf 16174669969) (lf 7379517370382741323804) (lf 16174669969) (lf 16174669969)) (node (lf 1071978770662473870) (lf 1044942876092203076) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1080994218402152620) (lf 7305739405685070168100) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 84023517546404981246148614) (lf 783715955963707422) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957911) (lf 819747495453573160) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 1071931485487497224) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 1107994367903793222) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 79169132363792) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292319) (lf 109963377180726) (lf 12819292319) (lf 12819292319)) (node (lf 12987084341976450662480) (lf 8560027921910960783380) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 92918464454789) (lf 3359063) (lf 92918464454789) (lf 92918464454789)) (node (lf 8633859947400709554314) (lf 963865983540641816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 1098963530759962638) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 118760409858116) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361882121) (lf 900809545336029200) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031301390908245950482) (lf 8855401011470265925660) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309215443) (lf 7305541231908302716936) (lf 16309215443) (lf 16309215443)) (node (lf 70926084202605) (lf 8707755005684329529380) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 31337759301653) (lf 11275624488) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 131952670539816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972287513) (lf 107761535320076) (lf 48933972287513) (lf 48933972287513)) (lf 140753864851644))) (node (node (node (lf 13221568645) (lf 3391789) (lf 13221568645) (lf 13221568645)) (node (lf 100617059377319) (lf 6420223621556246741008) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728707) (lf 1080987063388209216) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 6125057705276382412822) (lf 1925349) (lf 1925349))) (node (node (lf 13624270987) (lf 3473761) (lf 13624270987) (lf 13624270987)) (node (lf 12684992677) (lf 524312) (lf 12684992677) (lf 12684992677)) (node (lf 1663051) (lf 11007123492) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 15570108496) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12013723795) (lf 107214463729688) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 95668115193886) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 129751499767816) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419347177) (lf 8707691956389057855526) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1286299) (lf 1008913530592428078) (lf 1286299) (lf 1286299)) (node (lf 12416630964) (lf 109962706092076) (lf 12416630964) (lf 12416630964)) (node (lf 778315) (lf 8707601870102859120652) (lf 778315) (lf 778315)) (lf 17248944352))) (node (node (node (lf 2617434119) (lf 3473723) (lf 2617434119) (lf 2617434119)) (node (lf 57728185999399) (lf 100065222246416) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736542807803314182) (lf 698134917183275016) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 101166076067876) (lf 7852597349) (lf 7852597349))) (node (node (lf 6346382602072256233604) (lf 3162479) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452175) (lf 7822176177757792567324) (lf 11745452175) (lf 11745452175)) (node (lf 12249124497688330010636) (lf 16510050422) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 1071986469458493610) (lf 135255768875116) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117110136283269) (lf 810737553593761820) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322458773) (lf 8265096195010743402526) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 828737103596027912) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 8707908139066776682552) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 12215148598) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 1008901980485582894) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 107761669537806) (lf 6510321749) (lf 6510321749)) (lf 3178761)))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 14362894422) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 116560312827956) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 107762072190996) (lf 1843423) (lf 1843423))) (node (node (lf 22541666230281) (lf 3342663) (lf 22541666230281) (lf 22541666230281)) (node (lf 15637881001) (lf 810740295393411096) (lf 15637881001) (lf 15637881001)) (node (lf 57730333745223) (lf 882790748511567884) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986815079) (lf 140748629475366) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745239183) (lf 3449251) (lf 11745239183) (lf 11745239183)) (node (lf 16174620817) (lf 954848888547180572) (lf 16174620817) (lf 16174620817)) (node (lf 7584096337) (lf 1044943975603830854) (lf 7584096337) (lf 7584096337)) (node (lf 7584211047) (lf 8781478931584518651940) (lf 7584211047) (lf 7584211047))) (node (node (lf 118209782145171) (lf 1080953531370700830) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505339063) (lf 1008898681950699560) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061571222) (lf 8707908112678497615880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805928259798) (lf 9445840970003470270552) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 2483101701) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 1080943082922508304) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806492703664705601592) (lf 8855401025763917086774) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564942040) (lf 9445705824631253565460) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 756683911430455428) (lf 3539287) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59927477723173) (lf 98960341893144) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668906183) (lf 972862741596012564) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 134153572876356) (lf 16577781959) (lf 16577781959))) (node (node (lf 1225023080250834952) (lf 1080971122617221136) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12282388627) (lf 131951865233436) (lf 12282388627) (lf 12282388627)) (node (lf 48933972369477) (lf 666607517010395144) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129722695761) (lf 9445624768634053771300) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 48932092846103) (lf 94568939257900) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772813337) (lf 810742495222071340) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509781) (lf 127552744914956) (lf 123709622509781) (lf 123709622509781)) (lf 8658018415))) (node (node (node (lf 11074183301) (lf 3359023) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 8264898028930557345808) (lf 127005875364007) (lf 127005875364007)) (node (lf 5704818693) (lf 116561655005256) (lf 5704818693) (lf 5704818693)) (node (lf 1925351) (lf 7969732112650693017622) (lf 1925351) (lf 1925351))) (node (node (lf 24740957921293) (lf 3162467) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906218125) (lf 14227767320) (lf 15906218125) (lf 15906218125)) (node (lf 1663115) (lf 13153894427) (lf 1663115) (lf 1663115)) (node (lf 128108474212521) (lf 16509747280) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 15944596496403) (lf 116559171977240) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973740197) (lf 819741997895434270) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237781) (lf 140746616209416) (lf 121510599237781) (lf 121510599237781)) (node (lf 1153054011731837160) (lf 8560262118987189125158) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1286173) (lf 13087653934) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 131952938975276) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 8560117989505461846028) (lf 1827037) (lf 1827037)) (lf 3219847))) (node (node (node (lf 10134560903) (lf 3408193) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 8855337954478412857360) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503794375) (lf 10402988040) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 118758262374436) (lf 7315693605) (lf 7315693605))) (node (node (lf 774704907278172292) (lf 3375473) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040452263) (lf 92369446043676) (lf 16040452263) (lf 16040452263)) (node (lf 16040681671) (lf 882795697320525860) (lf 16040681671) (lf 16040681671)) (node (lf 7315742765) (lf 140753461313646) (lf 7315742765) (lf 7315742765))) (node (node (lf 954862087049461892) (lf 900805692213452828) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002839869819446395028) (lf 123155906297886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 7305793433487435923464) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662549) (lf 7969885260326791331908) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960982613777399822) (lf 123151745310784) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466523) (lf 109962840309806) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 129751902421006) (lf 6241820701) (lf 6241820701)) (lf 3293449)))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 1204359) (lf 1204359)) (node (lf 29140078338053) (lf 16107044899) (lf 29140078338053) (lf 29140078338053)) (node (lf 532543) (lf 131953475846196) (lf 532543) (lf 532543)) (node (lf 1826975) (lf 127553281785876) (lf 1826975) (lf 1826975))) (node (node (lf 79790579942186610048679940) (lf 3539277) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154485291) (lf 1008898681950502936) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 1098963530625744908) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 118759604551736) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911367) (lf 3359103) (lf 96217938911367) (lf 96217938911367)) (node (lf 131953073684624) (lf 10469507100) (lf 131953073684624) (lf 131953073684624)) (node (lf 62128917192721) (lf 1071975468972752984) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503521126143666995246) (lf 7969876235535350530084) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782145159) (lf 774711505823563816) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968418967) (lf 8265042157312772997160) (lf 135801968418967) (lf 135801968418967)) (node (lf 1777753) (lf 6789068428839538032652) (lf 1777753) (lf 1777753)) (lf 135805122822326))) (node (node (node (lf 4630618117) (lf 3326245) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 6641530507245635469328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441222253865304120) (lf 1080973869248479296) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 140752589652184) (lf 108861718052886) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 900812294115631238) (lf 3391835) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11068532857727317475340) (lf 12080021528) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119310502109321) (lf 1107970730417373204) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 118760544075846) (lf 1908841) (lf 1908841))) (node (node (lf 9731940489) (lf 89620666875928) (lf 9731940489) (lf 9731940489)) (node (lf 31339638579237) (lf 92369580261406) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 90169080578056) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577380161132323209296) (lf 9076770951952484466724) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 48932092846089) (lf 1008913530458210348) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953542185) (lf 7896026213243641315372) (lf 35737953542185) (lf 35737953542185)) (node (lf 1008925627905638600) (lf 135249326424076) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 1720445433782452286))) (node (node (node (lf 1105927) (lf 3424565) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 6715398548333900709904) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026937276696404162) (lf 8855401042256591503444) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1990891) (lf 9002749780780306956310) (lf 1990891) (lf 1990891))) (node (node (lf 3020136461) (lf 3178857) (lf 3020136461) (lf 3020136461)) (node (lf 1433647) (lf 16107044888) (lf 1433647) (lf 1433647)) (node (lf 5436432397) (lf 14496235547) (lf 5436432397) (lf 5436432397)) (node (lf 8855486620552901755048) (lf 130856380121176) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 46732801187861) (lf 1335320) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573461) (lf 900806791725056030) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007206597) (lf 8560027915313891016712) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986896947) (lf 9445615772429915291704) (lf 7986896947) (lf 7986896947))) (node (node (lf 10478164998020038606860) (lf 954862087988478004) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516139) (lf 98967723868206) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 972854491232206860) (lf 1827027) (lf 1827027)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 3522881) (lf 11208351879) (lf 11208351879)) (node (lf 92919941079177) (lf 123154966773776) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503909063) (lf 882790748243132424) (lf 15503909063) (lf 15503909063)) (node (lf 15906709733) (lf 134151425392676) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603766799) (lf 3539313) (lf 25840603766799) (lf 25840603766799)) (node (lf 96218744414351) (lf 783712101364776988) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966907023) (lf 1044926383417786406) (lf 14966907023) (lf 14966907023)) (node (lf 13429734148749317144620) (lf 7231871364596804927524) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 30238247673875) (lf 1008895937198424092) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339772796967) (lf 7379481348182792060968) (lf 31339772796967) (lf 31339772796967)) (node (lf 103366625961301253300994070) (lf 9002893888271801679880) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443547829) (lf 1071964470836330564) (lf 16443547829) (lf 16443547829))) (node (node (lf 855771350710796430) (lf 1335360) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575925) (lf 117659421818926) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 6125057700878335901710) (lf 15101304989) (lf 15101304989)) (lf 3244303))))) (node (node (node (node (node (lf 286727) (lf 3490065) (lf 286727) (lf 286727)) (node (lf 303139) (lf 13423370312) (lf 303139) (lf 303139)) (node (lf 4094009373) (lf 100067638165556) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 9002749776382260445198) (lf 6510338135) (lf 6510338135))) (node (node (lf 7305658333200028598407) (lf 3293509) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 85766202163224) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453701) (lf 1098963530357309448) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 11140726822) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961448981879765196806) (lf 3162487) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16174669997) (lf 7379508363183486566428) (lf 16174669997) (lf 16174669997)) (node (lf 130855441318030) (lf 107757508788251) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057823917) (lf 9002758795676143108132) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 30238650327059) (lf 13087506460) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633159703) (lf 7822230227550390878248) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 972852292208951304) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986896951) (lf 1062958370958999622) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1597579) (lf 3359007) (lf 1597579) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 774698303697911824) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516143) (lf 7822320307239519846454) (lf 516143) (lf 516143)) (node (lf 12986944728738600517712) (lf 6125057704176870785044) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79791760605869320014209028) (lf 3391829) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11745452171) (lf 1080958476085461016) (lf 11745452171) (lf 11745452171)) (node (lf 57730333810761) (lf 882790748645785614) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040927463) (lf 140749837434936) (lf 16040927463) (lf 16040927463))) (node (node (lf 9346855575561) (lf 3506559) (lf 9346855575561) (lf 9346855575561)) (node (lf 3557187603) (lf 8855392004271011168284) (lf 3557187603) (lf 3557187603)) (node (lf 14430150867) (lf 1108016360619688046) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317913796782) (lf 9076680879959936892964) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 963870386419851398) (lf 954855490918711336) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651925142) (lf 8855401018067335692328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106505241) (lf 90169349013516) (lf 48934106505241) (lf 48934106505241)) (lf 17248788669))) (node (node (node (lf 9463472261) (lf 3309863) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 6715326490739862650896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 1008923970718318656) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 130851950936086) (lf 942147) (lf 942147))) (node (node (lf 11476770955) (lf 3375457) (lf 11476770955) (lf 11476770955)) (node (lf 15906218155) (lf 109955995140120) (lf 15906218155) (lf 15906218155)) (node (lf 1044945627757707400) (lf 1044920335768289302) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282128667113555558440) (lf 135253218738246) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10134659219) (lf 94568939094040) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864357) (lf 783713200876404766) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400518164) (lf 9127460872) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303419363561) (lf 828753596270444582) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269787) (lf 810743601377476654) (lf 1269787) (lf 1269787)) (node (lf 101717107974313) (lf 1008900880973955116) (lf 101717107974313) (lf 101717107974313)) (node (lf 778333) (lf 7305649320498383061004) (lf 778333) (lf 778333)) (lf 8657838145))) (node (node (node (lf 1543626759) (lf 3211577) (lf 1543626759) (lf 1543626759)) (node (lf 22542605918217) (lf 98965710602256) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 123159664394326) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 7969822184643240591382) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743109) (lf 3178861) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142328850567594852390) (lf 6641584557038233780252) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7315431437) (lf 15973179502) (lf 7315431437) (lf 7315431437)) (node (lf 16040960235) (lf 135255500439656) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 756694358065217564) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025301) (lf 10603724830) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 7969741112153366380552) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880243) (lf 1153022668267192376) (lf 16577880243) (lf 16577880243))) (node (node (lf 990895282651873428) (lf 100066497396790) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548467) (lf 100067235512366) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 90169483231246) (lf 1663131) (lf 1663131)) (lf 3490053)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 14228676692) (lf 1351843) (lf 1351843)) (node (lf 12684992669) (lf 12080119860) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 90169885884436) (lf 6376054815) (lf 6376054815))) (node (node (lf 40133315338247) (lf 3227975) (lf 40133315338247) (lf 40133315338247)) (node (lf 15637749925) (lf 774706000279355416) (lf 15637749925) (lf 15637749925)) (node (lf 48933703852103) (lf 9395462156) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369543845) (lf 130853024677926) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956871) (lf 3277175) (lf 9731956871) (lf 9731956871)) (node (lf 11611218065) (lf 8264961085922410414108) (lf 11611218065) (lf 11611218065)) (node (lf 6510223433) (lf 1071964473856475204) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 7969822192339821985828) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279781031942) (lf 810737553727979550) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669491) (lf 8264961092519480180776) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 1098953083654373384) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798700558169410289718) (lf 1044953867785797712) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1089541) (lf 3490079) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 900799095143333904) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 8265096208204882935862) (lf 12819226783) (lf 12819226783)) (node (lf 12987084341976316444752) (lf 9076536755975767752724) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 110510650499205) (lf 3408215) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417261) (lf 1008901980485435416) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 698140415546802196) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577847527) (lf 127556503011396) (lf 16577847527) (lf 16577847527))) (node (node (lf 1224988445433233416) (lf 900799095143686160) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12282405043) (lf 117658213859356) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 8559919828922833928200) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946257) (lf 8781541981979301953572) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 48929945346069) (lf 783720904101576748) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515577) (lf 7895990184446622285868) (lf 1515577) (lf 1515577)) (node (lf 53332287234073) (lf 108861046964236) (lf 53332287234073) (lf 53332287234073)) (lf 140753864720572))) (node (node (node (lf 10000375941) (lf 3440941) (lf 10000375941) (lf 10000375941)) (node (lf 100616656707719) (lf 6715371526736136437776) (lf 100616656707719) (lf 100616656707719)) (node (lf 1613893) (lf 15033172032) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 6789140491931134230550) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611185293) (lf 954873077803057176) (lf 11611185293) (lf 11611185293)) (node (lf 876619) (lf 11141341222) (lf 876619) (lf 876619)) (node (lf 132506789404841) (lf 15838576720) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14161207443) (lf 100066497314840) (lf 14161207443) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 810734798640676894) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 117112149942421) (lf 130851011411976) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175177961) (lf 882796791798988838) (lf 16175177961) (lf 16175177961))) (node (node (lf 1302683) (lf 1080959579020197934) (lf 1302683) (lf 1302683)) (node (lf 101717040857256) (lf 116559775957036) (lf 101717040857256) (lf 101717040857256)) (node (lf 778267) (lf 8781388846397831544844) (lf 778267) (lf 778267)) (lf 3162371))) (node (node (node (lf 4764917767) (lf 3506491) (lf 4764917767) (lf 4764917767)) (node (lf 57727112241161) (lf 900799095143661584) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 698136016694919176) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 107763145932836) (lf 7047258181) (lf 7047258181))) (node (node (lf 702640716170477700) (lf 3244399) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452267) (lf 7895963154052764991516) (lf 16040452267) (lf 16040452267)) (node (lf 12249124504285802479628) (lf 17181139072) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1941613) (lf 140753327095916) (lf 1941613) (lf 1941613))) (node (node (lf 810733704834072708) (lf 819740898585133084) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 6936804533563976614036) (lf 116558836432926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834291348) (lf 7969822176946659196936) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1675403390463279188) (lf 9003056044246666379320) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 34636696838159) (lf 12214362166) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564843) (lf 11677466670) (lf 1564843) (lf 1564843)) (node (lf 794717) (lf 9530114062) (lf 794717) (lf 794717)) (lf 3211529)))) (node (node (node (node (lf 1335429) (lf 3424537) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 15033720928) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 8265105214304626065460) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 108861583835156) (lf 15101321375) (lf 15101321375))) (node (node (lf 40133852274697) (lf 3375437) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637749897) (lf 819747494782369816) (lf 15637749897) (lf 15637749897)) (node (lf 48933166964745) (lf 85221547048972) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274567) (lf 107764488110136) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911371) (lf 3187075) (lf 96217938911371) (lf 96217938911371)) (node (lf 95669055717520) (lf 963856087936139292) (lf 95669055717520) (lf 95669055717520)) (node (lf 6510223377) (lf 127550328799259) (lf 6510223377) (lf 6510223377)) (node (lf 7584210991) (lf 9002839860469435924516) (lf 7584210991) (lf 7584210991))) (node (node (lf 100615985488007) (lf 10940039198) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 1080956277062369320) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 78074720927756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 135805928259766))) (node (node (node (lf 4630585349) (lf 3227941) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113757855906) (lf 9663873040) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806492703664705601592) (lf 117659958689846) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123709958095064) (lf 90170020102166) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 900799099506311300) (lf 3178841) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926403915789) (lf 900818886352863256) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125705) (lf 1044920335634071572) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 135253084520516) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724190736521) (lf 10939924496) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308953267) (lf 756691603112132638) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 6124994647185017716744) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926084153425) (lf 8560262117887677497380) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 31337759285257) (lf 900814488306475052) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558569) (lf 7822230229749414133804) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441764553) (lf 129751768203276) (lf 119311441764553) (lf 119311441764553)) (lf 7986864191))) (node (node (node (lf 13221666949) (lf 3457327) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298439) (lf 8855193839290336739344) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115941660810297348) (lf 117661166649416) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 8560027923010472411158) (lf 1990887) (lf 1990887))) (node (node (lf 1946296333) (lf 3195235) (lf 1946296333) (lf 1946296333)) (node (lf 130304812884133) (lf 1080981565829988376) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 13154607172) (lf 15772246155) (lf 15772246155)) (node (lf 132506789159081) (lf 17180917840) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 29139004497941) (lf 116553870237720) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740181) (lf 8264961087021922041886) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771141) (lf 6125057697579801018376) (lf 134704738771141) (lf 134704738771141)) (node (lf 1990771) (lf 882806687403638840) (lf 1990771) (lf 1990771))) (node (node (lf 10478020865789331144716) (lf 819754099167117364) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499763) (lf 810743594733699118) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 9076626823570268815372) (lf 1810643) (lf 1810643)) (lf 3227907))) (node (node (node (lf 11208302727) (lf 3440961) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999369) (lf 109960827043856) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512007) (lf 738675560167014408) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 127554355527716) (lf 7852564549) (lf 7852564549))) (node (node (lf 774704907479523460) (lf 3408241) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12819226767) (lf 7895981168451274506268) (lf 12819226767) (lf 12819226767)) (node (lf 13624729743) (lf 1044925283906158628) (lf 13624729743) (lf 13624729743)) (node (lf 7584194661) (lf 135256305746036) (lf 7584194661) (lf 7584194661))) (node (node (lf 954862087519248516) (lf 954852741669879836) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002857884217955877012) (lf 131951999451166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 882780299124572168) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662517) (lf 9002902928456405270596) (lf 16443662517) (lf 16443662517))) (node (node (lf 86441664369572064459407374) (lf 131952334995520) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1400987) (lf 8265096203806836424750) (lf 1400987) (lf 1400987)) (node (lf 761885) (lf 130851414065166) (lf 761885) (lf 761885)) (lf 3326217)))) (node (node (node (node (lf 1335431) (lf 3440925) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 16107462768) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228309039) (lf 963870381587300406) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 129752305074196) (lf 1843297) (lf 1843297))) (node (node (lf 79791760533807327459983364) (lf 3178833) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3020251147) (lf 11274616856) (lf 3020251147) (lf 3020251147)) (node (lf 44535120437257) (lf 1107970729880502284) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 127555697705016) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671480967) (lf 3383707) (lf 10671480967) (lf 10671480967)) (node (lf 131953073651856) (lf 7822320292945868685340) (lf 131953073651856) (lf 131953073651856)) (node (lf 12396716473473078722576) (lf 1098997066737025112) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194347) (lf 8560172045895129923620) (lf 16175194347) (lf 16175194347))) (node (node (lf 819742003734659206) (lf 783718705078321192) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642742935) (lf 8855337967672552390696) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 7231790286609372577804) (lf 53332287348821) (lf 53332287348821)) (lf 17248985325))) (node (node (node (lf 2483200005) (lf 3162407) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 7379400270195359711248) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 13422362688) (lf 565315) (lf 565315)) (node (lf 843877) (lf 10066984982) (lf 843877) (lf 843877))) (node (node (lf 900812294115631236) (lf 3440987) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11068532865973856059404) (lf 100059853537304) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595131529) (lf 10403102742) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 127556637229126) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 79724123619464) (lf 86865915133976) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638579221) (lf 6641602572536254922782) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 91268592222216) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577380161132188991568) (lf 8781695104366632828964) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10330573011789929414664) (lf 1080958479508570156) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953542169) (lf 8264961094718503436332) (lf 35737953542169) (lf 35737953542169)) (node (lf 123159866687700) (lf 140746884644876) (lf 123159866687700) (lf 123159866687700)) (lf 1720439936224313406))) (node (node (node (lf 1006706695) (lf 3359031) (lf 1006706695) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 7379481334988652527632) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 954873085387358340) (lf 117661971955796) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925315) (lf 9076536757075279380502) (lf 1925315) (lf 1925315))) (node (node (lf 86321394720907) (lf 3211625) (lf 86321394720907) (lf 86321394720907)) (node (lf 25841409253391) (lf 711654507326717980) (lf 25841409253391) (lf 25841409253391)) (node (lf 5033730061) (lf 14496784472) (lf 5033730061) (lf 5033730061)) (node (lf 1049465172316979368) (lf 135254426697816) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 83418980840614172431630340) (lf 548888) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 954849988058808350) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510330671253) (lf 8707601867903835865096) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896691) (lf 891813886658396216) (lf 16577896691) (lf 16577896691))) (node (node (lf 103914386137229) (lf 1008905283517022260) (lf 103914386137229) (lf 103914386137229)) (node (lf 516123) (lf 819750793988456494) (lf 516123) (lf 516123)) (node (lf 1827019) (lf 1044912086343876620) (lf 1827019) (lf 1827019)) (lf 3326211))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402149) (lf 131951059927056) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430036103) (lf 891797947497889800) (lf 14430036103) (lf 14430036103)) (node (lf 16443580645) (lf 135250937036836) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603750411) (lf 3178869) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384938639) (lf 7895990175650529263644) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040648847) (lf 1071947981182058534) (lf 16040648847) (lf 16040648847)) (node (lf 16175177963) (lf 7305658340891777351716) (lf 16175177963) (lf 16175177963))) (node (node (lf 17044108140551) (lf 1008892084880957468) (lf 17044108140551) (lf 17044108140551)) (node (lf 31339772698647) (lf 8264925063722461151272) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 891787498379329544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443416757) (lf 1098986069003206724) (lf 16443416757) (lf 16443416757))) (node (node (lf 999886538786652302) (lf 548928) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575917) (lf 123156980039726) (lf 4362575917) (lf 4362575917)) (node (lf 1810645) (lf 6789140487533087719438) (lf 1810645) (lf 1810645)) (lf 3375377))))))
set_option maxRecDepth 524288 in
private def p30663 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x430e33586c6a1831b1c85fd03b11b9077e16981df20f1166621f86770a6e115a2cbc5970bba166285ec5270b2942ee3af868b0ccd42e629c8456a16f171423985bea0871a2c2ab90429f7f111c7df50b5870e2112472c87111ca1b0a859c6a10af611ba858d07b00ca238c857c0a30feb23143fa50ad80ea02ea1d5c6b500f2120a1d4c3a907da0eaa855c047026e1e72854c67f0dbd40c61039030908b082442250a784120e04136824920921b22852c843214724343fe50a18cc6195c84fc58b0905427600a8011033d426e00881a0a133199432b82f300fa0972422c69900da0922408c209028606b41bf8249031a21141bcc8f110210dd61bc83e706e9425e0e5860908521eec7d481f2a12b18642398590a12717e430986369fc302147f050918c2a18e20d3c047016a006c07841a3834e00740d1508f877a421a846d08d211e39dc1388e9ea11f09d413b8e6ca11b352c6a082731a7935466998d51069a34f2845c20f00a208d2844c41b0c16408255fc3c107660ef455f5087957a0f0c6075085828e05ba841c5f90b7618da840c5fb0f9618e2428c8fb10a141fe0f281471f8141f62858503019a048a429c87f10a541ee34b86c68a9f153c2f45079818a03b2101c3eb07ca185c1015077823200b21c7c395071e0fe2130c42d085e098283ac42b074541ce0a381a0a0e3192c32687269f6f3edc174506790e22392426d06710990896103803b056e0892837c14702e941b60b58372a0d7031409150698c3217a23cec0c501e11e663cc86570f39419e48d8920a0c3058c83050658d6e098248ac5d50bb2140a31ec4470bf21192100c61d040118ee31e85d50c75218e1c48923122a218a831c4470d161194300856303cd418630081e69fd710bc7f541e9839a07a282fc6170c6d417606280ee8a5314a43b549019232240282dc213054600b2823c065208d41661c082488fa31fb43e8888b08d9415e00f8666a0ab1a94236c44108d90be617c8726a0a71104038846e920723c44815051865e0fe2827cfbb0fd916160a785850a61413630a8504906b20d4825c9190fdd41267dd88dca08f110423680a1208b222c48b87ec915324544545043888e12f40268462a0831a9c36d503f801e20cc48b87cea07b106421a4d9f8076010c6cf4469888211a281dc917111540e61038224a06f01d405b5035858e0fe2819c6150c6d1d863b085e8a0630d14338803f044d40be33784a10d8d21961e2883f122e2192816c2a10196048a815c77f0f5d03de0a3817081e703cc00980f6a053145c0985021a04218a2813c1cb084206040f950258ef61dd433350238c56408621c901f919e234443d44f3839e0802276c4ed0b9613ca80ec57f02ef1f8c41541738f5e1ec43af86850ccd02fe0b9801502ed02f605f801101791f5602b845e8fa7003c3ea87d2a03718ac804c7bd1fdb3e9c4634817922a205a3f9c68108b91f8610883970512097a047c8b90fe5001e032812d000e3aea046c6710449001e09680611c7e04b4032805f000e37bc7f68ed0800f1124096808d011e018c02f805d000e00046f78e8705e6084435c90191fd20974766839704f21a4c74d8e730ce21f843638eab11be1f5441a8227044a0d141a382b71c323b4c76780570ac640222aec55b0b7d15362a6855d0bd1406610886ad050a097217ec0cb05fa048a7f9c00900023fca80bc33707f1405619783a490cf400c4335013922e2372808c43d01b22bea807c14703494036223820f00b200b2805c68708b940263438464920b402436348ed922e23b23eec7dd1209402680188dea00f1a3c02c8460a00b23144435003923220d2800c75f0f353ffe1d88a949ffb05241fc483d80aa0db40ba47e18d2619bc00380010d8e0364472822505e31f8441e40cf83a6033a175c2f105d60fe27f9c66f0d8e3f6c22b48b991e222e23f5c8310c561fac46948279fe6209a7fdc6b704bd3fe610882609fef05340cf4ff5828e067a7cfc5fd1f3d3fce48f88c69fe305a40b1802c9fdf1d9c3cd4fed89fe3aea7f5c61d039e04841014fe984221ae41304fe7910a2036478880c91d324344744fe58bf610343d84fe39232220a7f0c6b904bd22b648f88ac9fbf20744644fdd92362132459c6d7099522c646888b28fc71f8c4584fd9839a3f6242ec85d122a207a7ecc6031fb13f6e441891911bd3f6620981e891f323e439d4fd78d521b62371c64b0f2d1b86370864b0dc52476357879691f3247448f88f48fcb1f9447c4fd5875a0fcc1804fd3842608541fc4fd18fca20140984fcf90ea207648d881c900f21ec09887e98fd2201a7e6c3511f9721d442dc91b10b53f26225844d0bd13f1e290857e9f8b0cbc7e1c2a108120fe27e0c1e903ca102c0ba4be18832105c5f04fbf8d16118a7dec8331f77245c41f4fa19f4210ea7dcc929086a21f63f5887c91ab1f4446a86489f6f1ef4492885791f6215a42ac91f10a93ed60a3802c9f67073c1014fb18a4e15a27d7c1cb083610e40fa8fad90e63eae48f88269f53249c417c8d1105d3e9e48f891c9f4b192446e891711a93e8e21c8fa1923a247c4394f9f881e07a27cec7e9104510f606e80d714b5079e0e681e6887710f41ea843a9f3707242f8840103b518be0e5860b083607ca316c62f0b8e18b27ccc3b9082e10ea1fbc6ed07ee17a27cbc4d30a05) (ReplayFast.packedGroup 6 0x455246cc69d21b523460389116919f011c8bd48c580e645d2461c4952271142e353850a918319f487941df8272077a45fc447217522f603890b290ff1d2c17c408d840e02320edc1c903b507c60e581f083eb072c0fa4223840e088a114c207045108861038220844f081c11341dd839207720ebc1c903ad07660e481d883ef072c0fb41f3839607ca125c2090495090e104824288df110423742478412091a122c209048911c62208470906321fc418482590fe2092404c87f101121ae468886a808b2344022487191a2233a40cc8d110311f7e43887de8fef21c43fb4525918a14923edc8c50fb5224e4628892913723ec44d480591f6201242cc91b10b11f6648d87d89133246c44c486d923e21b242fc91f10bd22ee478890e91432434450432d92320cb23e7c9170f9d192646d86489147236432445d39186174a437c8bf0ba521b645d85d290d723042e94859917a174a292c8a30a490f8e43783e28fcf21b41f147d990d60f8a196c859065901163f38044801f1f6400747d78fae003a3e7c7cf001d1f6e3ed800e8fbf1f7c0075113839a444a87ec06b21f9460e2fe905ea12716d484950a18106428286fc07121bd0eae22483aaa1ef125c87b426184220982112c675044916162268584a0ab01c482a4d9f807e367a818c27320611f5622387d4a017111c80547f3888e1fca17ec07d05f93e7e0e68f9e82a307440a842ad84260ab212ec21104b9096e108825a83c707340f141e5839a07920f5c1cd03d508f6107823c8477083c11d4237841e08da11cc20f04710966108825888bf111c22f4465888e1192241c44909050ce610a83388a6311342984235841e08d20ffc1cf03fd08160e7820483fb073c0fe4461888e118222ec44708b93fee0408ffa8b1f1ad42c747e181021f82880c07d22013fa60428fe8a00f111c80351818d3242e28bfc21104b2066c091517d8a4e16428bdc29322f304f405a50b9894242e2124c6990412454c12451778bb214228bac29322e704ec05a51718e3a1904361516f827643428b6c16f004603b285ac69522a642d28b5c4b7089216241d55169809a130a8b3c5d520271764282483f8d2e20fc809907aa2cb1a1c8854fc588563f12411c82307c623444375163867605d2424c8711091443614983d2911709b4886483f8412110441f888b049211bc1bd8571034945861c583f88ffb24343fe8100a2bf048c18b906b063e032c8aec75105b5456e3578794a2b341243625157809a12f485650b9808240bc7ed90b8908b09b4422515584da029c8a9d0490d8d3fee10883a11ff542fe85f86c4a2a3178c2cd425f8422097c12e838b05d543b610890eca29f2324453c91b114d42e621f866f217145361408fe0a26f018c3639137227d44f67e784328abf110489e454f8abe153a22bc43f08ad452e33686c6a2930824124510d84121a648865147881a0fe286dc20921fa0b8c86d47d18d2e1f428a2c127014141960408211074241928a1c69708d9450632086c49fc308447f0513f806606e4051513d8aea11ba7f0c3971fc144ee06485e8a27319b483d50ed8d6e43b2833c7f720ce1b1289bd0670fed427e041909e8a97152c2f4513589fa17a22c7c4490106163c241481180da2042285c2970a1543a614b90e8a267002c081501b8c12406a898c5a915a9142e3a486dc8a0f141c2ef850aa25f19dc29e87728ff3245c3fc48ef921a23ba896c049017544ae2ab85c091e7212443888f2a1bb1a042ac90dc90d3247c43483e2a1df1aac8775129828606bc29c804102bd16ce0dc853b0b65449e32a86da8c6b185431a51258ebe1e52890d121013d445e2ba9116902721c440951238cfa1b9c3a0870ca2431fdc438889508d7110423551178882445a88fc40d06dd445e13586a5222e0dfc86f511d809202da45bc88b122e22dc2d950d780e2435c86f456f84223f822b5c56b0bae15ba86ac07121a9435e86b8848a2371f743b951198cfe1d1c8204463888e118a88bd0c908dd445623681032146223a889c60103c9444635486daa21f178c2ef8590901f245c407510d86fe0922885c44700a611821b0c36107a544262c6839b0345441e1b3855b0f0144161ac82ed07f10d5e1b0835707f1435686a90c9014f08240534201840241aa881c1430319427e3558449096a427a880c2f3203143fe32c865b005942ce22083872166437c864d0c9112543be34090eea1fb1a7423650fb8bf640ca87cc06508d943de03290d4a1eb1d8c1fc50f3850a1d3c36d503589621b721c6c38d07260fe246bc91911ae19223d4c70d0f5240d2443c21104bd1f763ee8886920f245c48350f18d5612c434086dea1b3220c04f5059a1b2027a053c6a320b102960528001014d43be25886d8a1db0e6412f50eb887e00dc22b50dd888e4372874c7490dc1439e40e8828a0970aa41fc4883a096220a872c0370b31438e10486a3070e092286ec05721b9438635682850ea61b6a86fc2090d4a09223f0c6ad0fc1437625d8462923b1a941048441123a1e6432e85710e4e11bc16e90db9126432412350d98fee435e438889520a9435622086a10ae611ba869c2f52031434614980bc91cb238c363486591ca2122422c37f0692219442250cf80220084345855708c5433616982c507f1432e7f1888ca193231442350c78cba1c9a862c2d501e1)) (q (ReplayFast.packedGroup 6 0xb4c079414b8046052c2f481e101dd053e1498349015602cc0588263090a1ff46e38e271dfa33dc7958f031e2201ac82a88d92316435c44a8f3f06f60e0442481a503463d041238023029e1abc7844efd84c63c1c77f8efd00d63cb634b846d0cde4302783c2631ce6462c7838f0d1e16415486b903b06f623740d2919100461cd48628f129e0f01a41318f07034a0dec79691489e0f01a4131802303a2053c7969149048e029c1bd81a305c6098c783905520762374363866d0cde3c947938f2fa1d23c8a783c2dd1e663cbc3578f069e5b211c7dd889311ba415478d8f298cde1b1a713cdc70ffa0a4c1a480ab016602c41318485097a389c67b8f2b1e063c4479b806b21aa415446c918b21ae3d0444a8f3f06f61abc42481a50346091c011814f1e130b74783d1670c3a17a407886eb06221c9a713c293015602cc0588263090a39cc7138f0d1df61a5c82a90d720760dec46e81a5004643147948f129c4f12f413184851ce6389c77f8f0100d61a5c236903b11ba230c36490c31e0e1cdc782879f1e11389e8c58e269e5319ac39a86c49c4f02ac13184851ce637441bd8e270349374603482492292374433688471f76224c46e90550d923cc439b879f1e69389e03480b30162098c2428023218a37441bd83811ce2415446c903b11ba1b2486187291e8a24647a14dd180d209248a4866b108e3cb444990549b8f1ff41a480ab016602c424284b70966371a6e4cf110d3246e26e3c2631ce639dc73580691b8e3c748d3837b034a008c27080f105aa3ce26e3c69900d239bc8d390b906f606940a38e0e8ffb0a4c1a48263090a39cc8dd91c71e521ff46e08dc909c63bf26e0cdc71b82371482a866f2076237483d4dc9a38a138c78d47fd890a098c8e380ab016612f46e48dd103761ff46e38dc11b36051c8ad90d68ffb04a406191c91dfe389c035869708da41cc44781ed0ff947268e28e709e533c3477d91c51b8537267948f01238a37228e3cf2b1e0647146e54dd1a38e371c6e0806b21aa1a5c82a88d921ae374c81d8dcf06f61abc46e81a51186430c0148dd11b9a1b9c45f51c7825228da8e2c069018604a482a90d7111e0dec85181a303da04028ddc3491ce64606259907e9c5347048dd8efb1e22460471451c189c637228ddc1bb2363138c6cd51a78cde09228cccf1f1dfa37140348699229204a40619198a2b70dec0d251419c1e39b40dd8e7486930d2403b914122b546366e184e31e15456e80990baa2830a0c1a4416582ca0542874c75f22b52f6e33b845686930d248d390e88757061423743499bce39ac5ed83ab231a02f40928349027a39c4569806720aa223c851914117b6060c62b5141a28204021a4c3491c6d46361d58bdb06920a4c1318e371ce239ac8dd8e6c875739cc03c83ab01760134023907ea283030c6d3507fa362369a487c7fb02050eae5ed8079231e0eac149890f1ce5396e72b8e4d1cb601a41718731048e210c7dd88ef11ba450438e47d78fae040a5edd18d17b641fc2e185c10bf247028e1c7230a0d47068d49090a31b0a5c5ed518b8d321a947954bdb9ce62f6c03c8fc10906192c739918d009a118283fce7320fe01e47e0918aa1d343a428351bf80ee0a0c05c51bd885a07f28ddc37f21ad243e4878e6ca3733c2c7148f1121723c3a8dbc33102a146d63a386d8a3671aa489251b189c639ba3ebd0a30fad397e2ef863691b70a0c03b90b28d97395c7278e511cbe3934337806911b51b26365863f0d9146be30b81fea35b01a41048e0f1b4e38dc0a1803901861f4a8d5ce711cea15d471b4fbf8ac63efa8d4c7530dc1469e03c8fc0a34b1a9c2835195809a4652285c50b0a0d3f562158fd4a34718740ff51a186fe0e0472f519f8fb6211a8cec4e31b4d0d2603a8349002a429a8cdcde70252369a8bfd17f1e56127478d51998ffa210a8cbd1910cde010446f8fe308ad46563408460a327135428451918cde1b128c7c6b10905463673b849d1cdd0d261a480751cda0a4c05d518b9cee129c73a5187a192437a8bfc491090e3c7a1a4c07501760a5c1a45117a22e41521a4c34900ea39cc05b917f230d46263438460a30f01d4141813d1bce429c7388e6b1b4e01ac0a081470882082482a80c31c1e22348c2c0390fa545fe03a84830b1e404c3588de7121f39dc7358e7f121e39ea8bdc147214d246e2ee85e30a090d26739891b00ea0d2405b4bdb9cee12447384349875e01d414b8283062a0c246f38e771cd6429c248849d028e39c47378e0f0906410c35883751cfa39ec1a4873105c62f6a48dc91b1ce541fe73a848f1ce1246e1318075052e0a0c83f858f1236129c73b517581be00b28b8c6171f6545562fe840b03d144e62fe81e4a14b040c8528246a0ff41fc79484911e6d445e44a8849048d43ce3a386e0a1b740cc30a9176a177141c859c2f50d660972858c5f921213cf6406800e921f01a4398890e9237381479b8f011e7a01a448d80a6a14f06840d28f3b885a18747d9491b8d3201a4423889312363ca4248846c92373eec46e884311de1a6424186b112363cea83fc4a7091e3caa809c6b909053f063558482923f03fc3e9491da0661854809491b8e620b8c8b849198d5e24723d4c6850f51245e040917e84bf0a0412f490f8d32429a486c499216123ee0e6907e91e307347e048db8d32) (ReplayFast.packedGroup 6 0x1dc05d4e2f80820d141134e2d80da0dfc8a4486f915221ba715cdc711bd38a634182389c4f149c83445dd8bba18da705c0430cf638141a28e0791120bc41134e058a72115a2b0c5610d89380e35391b49c031ab43418dff910e097411d8fc5047137f634782389bcf236c2834dd3859e08e245bc1af0abe15d445b4dd180ea02d26e7c6991b9b40c433889049b97010421f81431e7a44a26e4c077050602d26e3d003044d371630e84f29b87203441c4dc1809a12fc05c4da3808619c436288df200640e415790aa9b3719c43634c939126238c560c6991e5128960218457044e14cc8b149458d3209bc12348f38fb22186430838891db187c3e648d980c609bc89f455594f629f42cf8a7885ff0bfc3598ff88a9715542a5418b828606b40c5455f80de157a45dc7590b321e3c45d888485970b2c3cdc6e90f3522e642887e6913f18a442c88c891230cbc1b7488b8f8e42223fec5a514f5041e1548666820b17742f18508800b041c00281048f5717842f385048693158c232403d86921eac01e80772166119c28347ab850600f2320c6930c811e6e06382ac869300f4141803d00ee06d4739879b0691190644f88a111da238438e86410d811e6e8c08e708e832b742d28c68829f1a9c33e87410db5052e479824a807b00f40a58e730692053c3cd813d23391e6e7398349029e138c2708da71cf20e3616a81a686c319f436d414f897e39ba01ecde706c200f40a583491ce61e6c7358485231639c482a903b11ba1ff40a78125233639dc73788bd0cde39e436082d50e520c820a7c4852316110482a888d112a223c851903b11ba0e3473b848520aa40ec46e888f214601a48c588bd20fe04f40a7810705ba0b8c3d5866f0d821ca418f47ab9e423c8c16a87450635053e09e8a37029e38da1c6c84900d2082403a81b523361eac45e888b020e040416e82e30186324c6e68dcf0e8a0f4c18c840907a20b1c1c6488b80d208240f681a1034641cc0a0837b049603fc3e9888b1b8a01046cd488b89c600e471547fd912239dc82a88951092462c73680690ffa222c7284891a0aa223c8518895088201a41048075036a466c8c687ab04da47146e047fd8cde09b436388dd0ffa138c03a81b51b811e6e25e8e7486c3379c7358349007a1674261814b23161e6c1b08e768f5701d40da8dcb018604040f681a120e6050471680390fbd16c62fd87aa86c30d242428e7306c20134092919b016a39c400d9055218a40ec73c88dd11790d867398349090a2514026859d06c239c482a888f1122228445c851f0e6a46ac73c88d90b610d861d7859d069212147398e710c4646ac2209055111a28940a98a7b06c2312c8b3813d03d210ec5978875103a3e6a512ce371c1e46b40d7813d1465251603a81b5233639c42209055111a223c85180690412369c061810103da06848398141230a383a48cc3e903d12366343853308c91e6e3cd8e76917b19ac39a86c08f3700f43cd47fd80d23eec81d888b20aa394a3cdc349090a01a47388e6d20aa09b481d88d921aa237473d8e7f118643a473e403d9cd600f46f346cb80da222a01ec03d00f239cc36588cf23391d961b385648d970d242598e6e836b011c8bc403d9cee00f41368e6c807b0d242598079096e1214739803d119e06d48e08f1c836b01e446781b51cde39dc034866f04920dec2718da30ffa1e646e941b580f2233c0348e6f036a138c6e541b58d3219bc85c824906f6403c8d8403d869212dc73a8e73069212142598069096e052c01e81b50d9604f473b86990f3623747dd91490eca138c6d1837f1b851d96728837f1e151b2e0da803d00f201a405a80491cee1a643b290490f3506d603c917b22822a7a01ec03d0d960ea40da8f0b1e323c443fec66f216906d68d081b5152d00f603c806904121ff409e917b1b92450445e89451e3e3d046e590a7014e030c01e8141233d22f634c80691b9245044a290a7028222f48d390b9070238ba45ec06904123c9c7158dc5014e030c01c919e8ffb01a403c80b5002a011c02481a1034a07b41bd9199234e38a46e5812914491d9634c8dc91116394485c8e0a82970a5c0a5414f830629ea0a5ce77029e0a4c1318349090a052c6fe8dff00da1a64445837f108e224c12484850cda19bc7038e01208612cc702855f1c05052e0a783491ce6052c73544fb88da1cc485f414b85261d943fe82931e1619bc679869900ce02cc0588263090a1b1c12490b511ba0dec78c8fbb2076138c12390551b860b8c7868f15096e372435a84f509f6052a3fec69900ce098c242888b06fe211c7dd889311ba415445e87fd096e469c78d48bd82f206d4817879b07523c9c2bb8ac08ffb469c78e479b8d8e1b24336866f0e623cbc792476580ce0a4c1318485096612f43b28f0d1e1e22f482a88d921ae3c6481d8f1506f61abc46e88c320023c5a3b2c69906fe37420a7c14f1bcd158646e82d3a07641520a7c29304c60d242428e73029e395c7268e4f00d21a641698e5320aa435c72d903b06f6468446e85611ca2464439489188ac3121425e8e5511861b248618e5d0e6e39643cf8e6085a7395c726869900d20a4c66080b30162098c24284b7096639543658e510d6a469c85c837b1c16396c27184f509f6368c0a5c14b0ac217a47f782d28ac31d943cd42d383c205c40b7856106e2))) (q (q (ReplayFast.packedGroup 6 0x12ac031826f1e42494c334866d199a488c6744641a49e1d443a787450e5207340e981cf111629546778c9119ce33846678cdb18ea337c3118073094e048c16e83070c8248a428f8ccd01b2035c1348ae494ab176c2f0863919de32446708ccf19b6337c137812d0c462952445c5db0bc218e42ce925b18ea32446708ccf19b609bc096888aa4b7179c2f080bd096e140a528ca7d14771f1c538488b839a073c5228a3b14a2295420085f1111549667d68436a4af12942568d0a9ca30214728525590ea10ca929c4ab0ce209d4790525190a221e221ec43d1485493e3a285e70bc214226e1c4931b851b7633e86dc91a3125c468524d836615d4237524b8ca2194c01652498892140a914c04b2451491e0e881d3088e013401652458bce1784921c14f0a05490635686daa47f343c65c8d030a7a488c6924cb999f2340c1488cb8a1f31a7487c523d8a7a439465a523b8d3a411a91cc67d0e1a195436c51eb80aa47aa91bc2630db544560359114a46b015c842476583a207342ed85e502e21d940b7523383a2073c2c581a0a45f0194138922ea46309ac917c1bd014543fe0e881d321fd48b6423889308e133d667a8059009a31da67acc7d009633d2915c60b23f5440e2b8837b00c206ac881522983a2074c11c820f0ca200b2684c41b086d325e64b84e509c2325264bcc9709ce3422913c697208d489680188df0d8540ae2ff840d205537fe35c80851bfd488e1b28236a44303740ee521f8b5229da8e1c4730242470a375c6eb0bd1487630080cd0bd1486e2f890fca4333f6402791e2a42f064c0cc802ca42b18240e485f110b1484e2cb859b0a4e1712908c5270b6e159a8f5c36d23d5483e38286ff0ccd48363bb877d0ccd482e04a81349f4b1bec37a8fa4a41310b430d819b09e5481e32b864b0f0148167ec86030826079c027846520c61c143d952038be247ca900c42d032e07f28ffc62d0262202640488d2a3fb178c2ef8594a3f707d4160c8270c510af616083d9057947e67d38fab0852475c0fa870f23ef03e428651518c32454428651f58a4e186423985b7212a164c84bc78302f2425a8f9c40701aa07728f8c10f08fe141a7d2cfa50d8947be20987ae8a8714842d08542a38b180c8e251e38c06478a8f6c3ff238d47ae346823c89b3174426c8540a3d3034409f51e78ec214c28f2c7c12121478e20981e6a35b17ec8d651e18d6e096a8efc52f02a1477603e8258a3b717ec84851d98e2e475e21486110f79475626a80cea3a71a2411c4f458d0a3d1438650c78cae431a8e8c5fd2065473e434884b057547360408258a39717f484851c98d1a1a243d951c7853a0afa8e2c4130f6146e67ee885b2371470639181150a1146ee3098638a3730afc1f08350a35b1f2c848514789aa46b2383c25320e91c0638387010ccd22c620e87ba8aff22c42bf48f791f21cec2e6914711ed46462089190a363039c8d851b58e2e1ef28d8c0e1005946b608580cea3570cbc1b951a18d0e118a8cfc78302f20ea2127c24f074546462fd9190a33b1acc12d518b881e462a8cdc335233314ac0a851918f96456a8c6c7cb0c75462e2fe9068a30b3f6430182d50f6146061158370a2f7149c2c940e981d23f628bcc47d0ccd458e38b88f8a2b71c243d848f991f21ef28a3c89909dd42e621790b8a28b10a43dd8fa903e945063b08780a26b1e3463450fd82ae076a874c16b03cd435645887bea1831e343dd50bf864a21a2854d0a909d542e60889170a16b1ab412d50a991362082458c8b1124d41a607481e8a0cf15a42b28057231108d602a8234a09f05e43c183a6a05317f40f44e6381b203f40fa90291ac720144164d39885645841804d379cc634e4038806f1a6d34e67318d6300da34e2731c06100c60194731446f80c6125c35280a3208a11ba81ac68120694126784834707893ed603d8fb497b71e04197914685ff01f417f47e78ce200d43f787ed20063eec0468227128a100c14e87e690af186c27940078146001c05247e78d32018c4a29149064a107c17488570fcd14f629e8bdaa00304948234ff98fea238c7f7c6990d8d3efe34c902e9e8b19743c04f438066128c702491f80a208e20c5c7ed101e3eec3f782091c5a0dfc0a186450486247c0c54f238d1e3c8a7a0c835044d0a4602a8290944b19ec51247638ec60ce26ffc68f00b237fa79fc05506d208d420790849e7b0154346836d04753ce6029845e9e6b00cc0db890c9e671a3c02c84649e630ab41fc4f2f806e028a326c65d0c9a1e02795c03100be4512793c58b095e404a792c28b06ca08ea791c05908c53c860188693025a3c7e3988587a0ce02822c1c5870b0617a20afc15f044d23963fa88e49e3b15643ea44fb8d2613ea78dd0391e330abc3ce4f1780b2380278ac0571f7d380613f8e009ca71a047294f0f89ee44d2148c2910d063c361b1823a9e130d1c7844f0b8cfe1b6272dc69f0062049c72d4f098cf2089a6e1c69d006204b482348678d561b721e2c8670789057e6e1815e9e0f051c2794eff85a61fb277ec68109761b7a730c6ab096242a272ec69f00c604ac72dc2e30142413c1234e598d5612d436f4e578102380272ac2cd04be192c11d823906aa0b0c17583f907220962166c2cd06be08d2729c4b108c1394635c825c9c9f0b0c1fc4e4d80be43f4822809e9c6f) (ReplayFast.packedGroup 6 0x10c33d90388b6709fc0e340218042415a2b5c537036e42bc41d45398d4a445a29bc67b1c5d0fd61fa8a2902b228f21fac15d02b6288a1f8c833101e06321cdc15b044d071e028926e811f338c047839b0bc20fc435581c70e1e179c28143f18e9e19f491b439b8e9e19f41319110838f098c0a7839b038e19f4320826319fe33e468e8d2704ce09ac8e982d103de340c65c802f046e343c911833b094634942d9923e8737098c33e874f2481071e3a7867d04c6490487f81c718e631e43208c810e9e19f413185e107e20fd42f291110b2a0eb464483870aee30da0e3d0ff18f2098c0e3839b19e201548e9439b8c821d3c33e826303a217842f281cf222214dc1cd87650022068492f859087370dec87f82630cfa444464486a3052231dc64081d1039a015c1cd817102de321c299833b0cf21d643b988ff120e1e3c877857318fd14de2f085e5039e3fd40d180830b21071e87f86411902098c1f585db07ea179463881c703de31dc1cd8377190e15a429d834d18290e6e13185e70bc2398492141ef80b2474a0e3d0ff0e9e31f40e390ff0cfa098c8888c89029e32143cf87b51915071e0e390ff0c823204638853900821d3c33e8263190e19dc2cc88851206444464487590edd071e87f86411902098c242848910ce31fa047cce30c8243fc13181d1039e31ec3fc82170d12474c16880552446004401782370676023c9148cf5190632046388c870cde12847028885101a240c894912f18e61d64644839b033d023e67187f90d12098c1688237067631ec911864123a6016402a856b005e0044028821721fe17842f28cf3111643b42ca880b03de023c6558ca9194232b46539257038e43920f7ccc7198632bc6628ccb199219bc7a185390eb2446a047c05f011e346c6858c99196a347c92b81270356436491e408f811e15dc6918d13197a19bc7a181c79fce44a2047c1c7039a073c047820b041a26e44bd8993080e07bc8e7408f8a6e32f40478c9e8a6f017c2b581cf0fba32dc65d8cb3191a495c34a90e50a6e22ec21f80c311122dac0c387de8fbb023c64d8c9d192a495c87285b38eb21f72047c1b300be049c0618dcb1a1a344492b85b3011e027a405c5e10bca16540178cf5190231c46368c7318de322421f91290a72050c06180670aee202c50487ce8ff31fe467d4ca580fa49d23fcd0ff19fa33343fc801100fa32946608125024e491464d4cc184c6190463d90ff19fa33cc6608ccd1a361fe40428d150aea125c67b80350366018489047f984c6190463d90ff19fa33cc6608ccd19ee00d468d81b300c217842f290ed1a46165468087f90fda027c2428497202634523fcc57703660184131903b0ff2203c87b8d151ca215bc16e82f306f63294899818c9a0343fc67e8ccd024a49d4652812b1a3133ce0e885e10bca073c0408ffb072e3f842c881a8999b09d46664c7ba1fe33cc63d92791a0131ee63d927b190533ce87f826323a633cc13180112501190687f82630c8249dc34482d1224e33cc445926499e733cc6418c7904da31ea932c5e724ee098c8e980110bc2499293bc64121fe098c2f385e119e2222c93e8c7b24f649dc641527d84c643fc3208cf11116179c2f0927d24ee340293ec26321fe1904678888b0bce178493c9277a4ee12d42824cf199e231dc63c826518f5190687f82630bce1784320927f24fa19f4942527f84c60fac2ed868905a2488c3d792718ea20c82922c1cd03a649c2320c263248a4a0c16a82630c8200448e990ff24fe33f2922c67d1cb2491267cccff04ce33e2941c2630c8200448e990ff039a074c07a927f19fa19f4893527f80fa04fa320d0ff04c649fc8e982d100a2190418c8115027d449e3a79127249549fe93f82630bce178494192859cb2490a941c26321fe33f4940d0b30bc2179c4458508a4ff43fc33e868924f933f667e927f190549f69418c748fbb1f748974ca5995609d46524cc1998e09d46604cfba1fe31d2679d27d250133c6679827104d633c2679ccfb04ce33ca941cccd04ea3382680cd0104ea33ca93cc27724f133f69418cfd04ce33da941c26f04ea33c2940cd0104de33ea93fcc7904d231da93ec27704d633f293dc27304ee31da93ccc8304e233da93bc74f0d5a1b7293ac1d3039e0bcc091527185aa03b2937c68905b208e287fd27121fe333c460c6ad118143fe87f8cd304c609949375273a4e609cc1368cf0a4e733cc1348cfaa4e343fc1318cd319c209cc937cccd0096474a87fd0ff008e013466bcc9119ae138c66d524b8e9e19f438648678e9e19f443350ff84c649bc93981b5016a43fc93a864124961c3418286db04c643fc12e92711999492e0e881d3249549d60e881d30cbe1984016527380f223143d55271999e09a4670526f84c6474e16891d29107220c89f4f258d1a3c920afc679069a057a41ac835206149b67de9038a4d712342365269809e03b2933c5570f0149968598508a4c7179c2f081d3039e048c17d8502a4c30734079525f8d561b6a445c2f300fa42cc445525d84ce0282923c079009a491c259865308c1496e1cb8258a14b0b8c34f90a4a49f18440fa5229999e09bc6704ce98d6a120a52ac66b04de1b12445c5e70bc2222a320c5e70bc21d14927864105e6222e72885028c83493c3a787450c820c4c09d8c751922339c6708ccf19b6)) (q (ReplayFast.packedGroup 6 0x11d428347018e02407433351278852184489391d6a56313cc03d8fb2a55f10240b380eb03c54ab605a92a90092078a955cfa719294aa602380b4a54f41dc0fe4233881208ca952c4732547186428152a1808e02da7fdc6191ff508ce119867f06e14a7e04a83bb1a81090661c8125194a2dd47418241155e02540c08d411c7201d47fb90fca52338e46f5807b1fee4a420c4c60f085232540c491269f5310947d4529da53a09c41358e6aa53b34fc1328d3ca5374a6c136826b1a954a6e74582771a7d49de1ad83f89bd341dc19883f8994b0eec56d42fd97da2d8c07e8b950812049456480951bd208fc6529277065e4a5c17e8d30a4ef2e5461083bb21ed37a656484091bd20cbc1d190fd1a6231d41fc807b0546048a87ec40900ea49dc05a4de9972a2fb461090fd1bd14a661398e6aa52f10246e49277846249da94ac4090462059c1b74ca5994a328a6f2c07d01023792863c6af218e1e5a949c7830f7d0bf617e83f8a523334c6f583f900f640b2947c0150349221e03b8886a51b006c0774fa98e2e3c9c7d491d6849f065c127528b8c1a33e2944c42f1f853f1e2d08fc6a50f05e427952858a263162941cc590b5a31820f5c60103d549e68ce9278a5031844813527f8102454293ec01104b149ee48d8592a4f33fa48ee8506973b04945618b9d017a025c6a0527780920dba561cac307860ee45c74ac395860edc54e5275812a3502937c331028e0dba935c07108e1499656d83c31755497e439843a95f310041ff8af8a4af0fb41989249a0ee3eca922c3af248710748da523fa27a075a91ec3070f9948de3e68ea6a4671f1463551b5966610048da4d25881234941b752318df23b3a917c43907fe2f4a914c7b3241a0aa6154901c9ff73fec2c951eda4a247b2912c4730989488e85283e2a443014c07647a18f423f24906521d845a0dba905c21706e147ce7508e6d056e36aa8f7c81d22c5473e7508ea30e563a7a8dad13d07c5469e20482db0f3e0dd28cac417230146161f782daa30310046545159887221d440e9158a2c710041f1515987c62cca8a2cb7f01fa2cea899c2a707f144be2398506a253326c893cfa903e5413e64d904f03e5446e10b8374a22f08548094f278c223c9a1c2c38505cd3f463f48132905b3f444165077823e41da08ec42503e9045e08e8116a1fb2fb46108b9523ba0eec87650f79bd6477474150ed84823a0a874d1ed21cb214441050d9a0d600443ce50c981020972862c5a118c143060b08167005942be61c83b915b542967e78438a0db102c83650759f5a07d2834c3f307d20dc208bc1170059415e199876aa06b0dc41b98055047126f64dd89bd0ccd206640c887aa03b134c3765013866200b2807c1c706ed1fa63f4887a9ff7178c2814fed9d9a39cc1348e86820f3f4c08383f89fcf106c20b8b569c5301447144be588322f927f0c04f01e13efe0f481e7009e1e727decfcf08753e9613a8e729bd309046f44be5882e2f92796c33307f13c9e07e81f49e432ffc07e8b749cc70ccc1bb4e619a4a0dda72dc8e9106d395e22592489cab49648134e4f9f5a10ca717c40906aa393a716c05308c9381e01181a49c0b3ef41134dfd80ee0962065c0cb055907ae0b581ea993f180464f4dd3844e3ef48a44dcb885a0fe26b1c0511ba532f62058cbc9a4f0f0c21d4d2587e60b6a691c2db05420c7a68fc71f0e42199a68ec40b03cd346e07c8d198c32142268ac0d92415344e2398596831701b40c54d11884a398a687c42722c534362558f2084f709ec72a488b8d4a222a685c0692149295634c8a548b97073490e44d98b961362681c0632461340624b922e89f7124427d427f84fe395a67fc0691cb525ee250897a99fb122c7964cfb8d16117267cc4272369221633c888499ef01949354cf58c224512679c411230933c620290fc800f00c40034ccd84da3efa665c4092301236625688d89993014c8624525888a1492196c20d065921160d68844998f101c6554c9b8c22326a64ac4231929203603e880c998b020c919453d8d5640d2020c0410a79330e03a90729983103c8344cbd8c0243a2166c28b059932ee0418f2683bf013c0ef4c878c3a321a16cc68905b126e61ae89b886931a2c1a44cb980b237f265bc60323dd32d625f9194996702148094caf88523eac7d38611193607cc3c181790b2932b62f785150c5532ae2fb9220995317dc89e9220994f17dc21b8fcf244132860f4921901e1327e0f381e9018a3fc264ec16903d5326e21487ba9933093483a4c958c1a4302646c3ff0865322e37c8fa4991317d48f943e38bee0f8a643c42f02420812642c7c7190718243144c81830218ba63fc19b237931f680e81f2870b3e9c3de87b90b9e0e144344c7b876e10ea63cc1f51ac604ca63bc60f030607ca639c113027d31c630e81131f6531be3148c6d9fda1eea60ad01f0c552c4e06b8b1296d7146409843e381ae07721bec417053a10cc1f1837d05c928f6025828d23a50b6602882d90479288e13084f2941300d4338890c937305243b1494580c625124c9cfe3200628921a4c057069112e625c919492f709b48d348bb80ea403a445c55f219238b2442c34d044d203693a83151115202e91282268ff3456412347dd8e6e1b221bfc37f04911d9633d80430ec914e603885388ecb14f41a68e068c83) (q (ReplayFast.packedGroup 6 0x3b40e983f8a59f184421481f2a59310343bf85ff0f6546fe02391bea49f10a492752c7a58e2b6a962c6cd08ea131a95cc9450ce200d47025283a5062b6a857d0af189d4a1609280f3101636aa93dc4371f5a4a02932cf2d0ccd495e20b8432a45f186493d521d9f721ef28f6c2a723a937162698e268f7f1e343df4d3f8e1e475a0cbc197032200b2346c3f3054e03b4027921c804f090409280270d1a0f1c18b4d3d9a9634fc1348d3c9ad317643cdc4d519411a360138241024a1a34131831d05020a54149828b1ad21ca4120833b101636a46da8d290f36369a6b4c12504820c7420680271ad21d445ce8c889ad327340794c898482049407949cd9b8a32da405c0d917a51e6e34c8671006a202a346c3d1004d0e9e8f68bb08647149c2b685690b6e4592013c9cd0646180c20581cd0482478c7ec921902c2009c197842d24123f4c1fc879b018e1ecc15687770cbe19540168795032e0e9a013cd6906463f6406891e32432009c3e689cd0c061f042058bff084e0a7462783ff176242bc43a8cd119121d2c3bb877d02c2073450b861d1f9248bc83b868d2493372c283522f8c3641dc8274bf18a5e17a25a5c61d1f9249224e6c9cd0482009c5a58b7497630ffc21c4b4b884e1f047938fab10e648bc62749cd824a0c8c7ec82410c06009c3e081cd139627345d88b4b17da10a430883ff08722abc43991e3197a48647d58fa702c22fdc9278c7703e61eec8eb80f917f605e43c1870f22a211cc23f8bf1016e00b404b85ad0192160c6a4506d8efe41b2905c82b22f3205c0e050d98eda054c2a1504f8a12141c26991788d9f18343c68c950b4214840c2857e84a3094448f836e8d1b058483b81fe86e718442148fab1f4e413a128c36f0d1a0dca013c241024a0c746278323196e1ddc8e286030482102c0e6812504a2478c7ec921919420d743cd879d004a009c1fc920f085a42bc3a28e9b25664a12218c7830b350946191840b196e1ddc8e286030482073409291e31fb2486465091eb06ba43643cd801b004a009c1fc920f08620c5c09286cf04a20a643a292b3016d446e21683a4a06b187492b4dcb81060692127c42d049d32a61978dca99133f7465487d893eb0dc43449034865716b4228853f0ba213a2191cb3306562ffc0e4840d1ad2101c06a829d13ea3224191842710d13e7620e84389e77439415f4385884e21541c2419f80f6067a4fac4071036212c0eb89f505713226203837106e6085c0a98c889e430a7415c4ca98646482c15c4c89a4ca075a4fac15322351c6e03980b486570cac599437da466313a195c77f06762ffc6b4837d01aa101c0e48c61065632221becbff01f2313c20c8f211e76101c8578ca88657109c14e881b104220747ce885510d22014428887505d20b94106812f057e0ae438d871900c6099c33a8035044e20cc7dd914906560df44fa88d4a53f109c38b82e8a537146c09a5297811206fa948ce510a0d4a367ce8926a4cb439415c4d6984822f4a6b0c0cd09a63cc26abcd611aae09cc6b44823853a208a922d29b1d3e43dc1378d40a28b4a6c6a08e8304de3a7a120d1450482102456151b58f9a33ca8a2c241228a1e7c6795145a48a09043e691c49b8b0d9c8f14241966609041818c4f080245141209163103a21d48da8ccb065e37128fbc899100a13bc09884cd23ed46d61e38dc4a28b09041818241189e45141d783c717ca46d2922c3110481469e7e78436a28b313c120831118d62ccc3bf876d048208ac204840122c6208440f881d100a22a443a8dc5065e0dbc0a98adb18c217dc06b85190a8604c463392091e4137168578be5086531f6290860f18f923de28c84270e2e23da120c2411b8a3fde20491e306ce2b0a7e1c5f5259137161209245189d334e835801120b93296954804725192e7630191e306ce1eca470c0f90261090612090fd11c2334c7e28b9d05aa3f6461c841723692e7612090fd11c2334c1838b9d1f8637147f58ca49b8b10248f1835d1585329612090fd19a63f144708fe723692e763e691c525712b0e3018fd905aa1eca470c2411fd6090487e8cd31f8a308494f8ac916c6469c0c08e3900ea3fda120c409024a0c7c38492970482073c470832f07f2433496282c306e243f475091451b552386092831f0e121ca415782fd1d422b0c5ca8b7f153a2e745f28485194a1d2c3a98ea31d3e1b9438d866b0dfa1b1447488e09587049418f82fd04824a5c5618be5194a1d4c6e28e9b1a82423409682cf1b55329638491c523692b0e5f6929f184237f487642fd958632945ca4241a52e049418f870908120bf49328cd31d42090419783f9219a4b141618dab06e245162738b8f86923a5a120c125252e0bf4932840904822e3c54e9145167606049484241a4f20902966c5f508024b260ac81daa52f2eac092831f189e49941f6870908124b2430191e319e61ecc1b68753211a39b474f9297259709a474152c9989e499495cc41523694a7e5ca8ac9253e30828d3c125172a2b2461092b916c543f69328c4e9b8b371487e807507e64aa405a82310092469a963cc6102b22cca962c40907f20b0c1b74ca5994a30e2961c6b30e4d4b06204877d0e161eb295fc2d106e14af600d8258a2531e0c0bc9128a577035c0ec52b9812a06041dd8e3921fa350295bc0e3019d4ad683b91a2a567) (ReplayFast.packedGroup 6 0x28e2997c50f14ed4cb62d78a3680b708b402d532b9966168c75e8d491d963b746e18db286632d046638ade82cb0cc40b25329883610e2993ce991a823a8c6e18daa8ef3351c2528eaa8a531de429445a38b4616942d78c56845f08bc73653259d763a1c7f68538a647004c00881228ffb1ff451b4d599ab22bac06b8a52a64318a4989c8c9103a490e5e58cc716393d5640e8cc69e973b646a4930104de3a2264bcc9719c53cde6718ce719b633846678c75192219ac031826f1a1938b63438e2c9e2337ac74d81291b553c0e20c92fc9a6334c47818db1024e351a781c129025634a2780c079009602e277dc82703e534c66f78d97025a34c26b8cedb1d9613946d942c18c160b040f94d67a62a10ec305841b20e9357665c9243099535669898a529aaf35746b38d5904d209d46ab4d679aba09dc1368d569ab335641378efa9abb35746b3826504e2355a6b3cf4b04ce35c26aecf111e0609ac6ae4d5b9e6e356c13482751acd356e6ad826f1e013cde79b8d9304ce3d5298fca9f0b5e2e826f4c1cf08123f4c16182311bd13986204805300ae3982980d31f1b65167e9808ad90b3e2b5298fced91d963b747448edb1a9219ac0318d0ca63b3ab46d984e31d954c6e1f983e906ed4c169828c4aa4bf3eac92f53198b5616bc62a4a5f8a1e297a809cfd320260fe298bc8710c5515562aa8473243f487c53c45558c3e155298aca930b562dba989c51723fd4c46305841b261f18ac41381f4a61b31142d48c3e948b145c522530b959a16ac6225309884a48aa983c69f10214c162cf8c44a607182c20d91fa949f0f0c1dc8a4e8b472b642d18ad2a60316942d58c5e9fa33f4421d52ff8b4a312a703c01b1c0d33063008cc0a5fb331c7e78bb0909b471c4268cf8a5f710b46384cab81ba1be465552f98d0a1c32943c5ff204a1eba2b5c0370ad54a1630081e8833f45e40cf439d8c02159a0a6c39d0299490e02580b4a2f3008c00e81228ecf13fc261414d829a1d9c19c50ed84322e527dcc219175521762ff856487973ee464a433d8c3a4a1a180c027183645e4679885d06fa45e4013812521da0c7c1508411067a3a9c18083ca871747f468c43019d4e33bc21583f90716490c58c8b63080a0c04942433d867a0ef46274c9d8c02103c0758c9ca1db049442e8feb063d3c9e2138f26964b055c59243b3876643b285ec61b217945e68bc837d17a621740138bab043203646df908b1d0146e66d5908b1cd9217613191b9004e217460d51b9867a33cc8dc52f787fa0d428dcc0271836313c1fe837d087621d419e91c50dde32dc3b68fd923c603440a991b917a54bd630c8caea5e70b5418e50398cf240e2978c6011c4d4bbe96892a0a5db144c09a52eb82b6150a974c29d08061f62973c013004605d2894d1e3243205d23afc0f90ebd3266215824d0852184464c912907494b967ee87d906860aea971c41107f14b86012801f02454b7e6a0812d1d350e261da8388a5bb107c85f47698ed214bc19c433d867a2eaa93dc153069d4876214927aa2ef17548bb4863883a48723dfc4230f7e1e340c28862a2b3008c077433d867a0c0c8ac52db876a0d3a3dfc60d0f7d45668ac8baaa4471004911515997fe0cf459980271836109c2028c4f22b20c449194b2582b62c92965cfcf0e594b1e1df91a719e14a1640d83e29913011c07748b9830a322219ecbd317560cf418587cd11710c067d58fa7249e475c07c8300900f201c21d48b997562ccc19e830b01aa0494079837d1b7d217662783bf15b51d7e0bc87830e1e3f52180c70f06010d063af8796867f21740eb433d97a62ccc5ff9179084e313c14e834110ea035420381c908660cf419f434181aa0d0219fc0d5080e07240eb8345067e22e415c433d88060cf2655d1c721ca32aa938c75f240e1e5a8bcc02718350d0620381c9103a3f743ec81d706820ae28b6c24d1fa932364398c8ca26745e440f4851809e45b219ec81b104221a442883e1067a0ae2644c4230f1a218c64a4c4d8d0608ea405cfab249d1cb620285f502ba076a128c417086d0906024816e834f005400e80b48297009400b80ee804f04941208027081a069c197842b029607343019132845f4b2c74f414b824a069c0a583c724e1052e0a587cd004e069c644812504821034197842b04a2052c4058c911b7e412c1fc82ef1b721cb411787ac8e5b32443d492331b6e1cb462652718482052c1904c898482052c346c1250641094664480ed0d1a074c1284c8980a2013c1b7414b804e069c215832f06f610341208125258e4a141e38c8910161ca416e8c9107f249c43a9874b05d60bb46db8db51b7236a46cb86990dca01a40a5871ca5b33b2c6a4812b1be14b1e01381a708560cbc2068241024a03cc4058c9120964a141e382eb1b5240ac20692c7175636641b383630f5a369c92582691b694a161208027250a0c2c87e52b998721e3463341a78482069c19d802705ba42bc4058dab07a20a2c14082950526098c6d38da91b6a4ae469452d7a1ce331a0d3cc89215e069c3e689cd06fa3a9a0d3c1a70616009a0d3c24105fa32241e89219024a069c3ce8e9b1a8204ac6f5513387f20a9c6504251a266094296ac3ff05754a3e968928f01e14b4e1ff82bea4d300440b84251a4d20942968c01b002203c2117d04b06e208bc386468d8d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e86038883e8ef318448fc45a38816430488b837681df03bc18985a3075e03bc3e087290c3e1d2c3a88753062a0c34804832f081a4b243bc80f90226043c09c87a1148a359c9854a459e96337c1c8825f07f2195406547a1a59210341978d690b8a16fc48a84c70c324a945228f970bce35848098395072229223bcc61f2592141c8bb8d691ca249141b287790b3e1e8468c8395072647f23bcc33b0ef14026077831507a2168a744c42317bd35c62008d708b4703bc189874b0b45203630490090c511bb62c586ec8b471d4496480ef061a0c543a987c10e52168c40685070992131c07c81130b3a32e484685ef1d11203619d861f1ca235a423984cb0b3e32e43bc45a3a5920c3418a87290676187c2e285a30a0e45dc09f8e51248a45143be931f123e1de22d1d2c90c3e17141868315021e04e42d191452601168e964861f0b8a203484c8e5123ba097448a864b0caa49140658bdb073e3fec2d1932b1db2352413b8e9c9b2735e424e8d929db72aa42d28bd09d13182459e842923f539d620a83f88f431864206850722ee346423e85e709a63f4c3d04e63985a1e3462b4d71a34e0772155d25f249d03be30f80ef05561d2c3a885071ad34b2485b4d5d8d161192686c0fd26110db620d8c76823b03f408e42ab85560c1c188874b01de141c72887530ea20db4394833b228a343498f892d08e6167a686cf4b059e1de21b6c2ab0e9603bc2838449060e0c4472891770ea61d44394833b125a49141b2877d0eee1de42cf861908e60db48274cff8e8e141a5cec6190b251bb604184828aab3bec31542ab85564c5c0778b9d055632f4376855519fe14a22aac0ef25b2352476587530aa91bb6283847308ee1bb43fe8cff81e634c2376c4851a9237c474e8ecb1dba017c3768ed904ee03cc6d9925319fe39d474482791ab91bb636b90f085571d2c15545559db212ac53b42ab855603bc2cf85070aaa11f42398d3101e6102c8bb81e90a0e35a49688d1909050aae3a98b9d01de3b646a48df11d3a3b2c255812b04ee24dc53b8df11a92017c7658ed90a0e11248bb92b308ee132c155879f1cc50aae76e840d248a3b6c906866b09a61bb468682ab1b660bb49104b9d99521d2c07787510a0e10345ce80f31ae234c42aa4e63a566398c265532d85561bb2992c23108bd1c0633382a50e014c763049022a62f1d0c96451e78bc617642b44e63881a479c799801700ae398c90752639fd60c5a922c40d0f6548a698b892698db31b4315521f87da3eca7fbc4d50a093e961f683e506e11e8620687a10f6537a6011801501e103be3a580ee9ab7180c3d94d59883a406a077c0ef19531d449644ca78c32395a0f5c40b03d514ae6db8db109c236b2294d32d14ed0596295816486670ccc2944a4988ea1aea4a1c1cf195124c62038ca6925b1c2496447799ab635621b6cde9128624b428b8fec85db43040f340ef8c3e03bc3e082ed0b8a03e42f7836d126248a21b6ca491d950bb6176830706221d4c30f80ef0f82171430e8e57023e04641b687791bd224c498f8ecd1f4a351a6f4cd491db23b2c73a827526491de607c8f231bd210b41e891dd248a4c7c3bc436d88123fdc56191e321820db41088d571359396e72d86fc9ccf10040ee49318a2e487a496c92d0b5224c26accecb1a923b642558e669493145c2878a49260629ba67ec06519f91de68a293251ab21de476642ed81de0bb43a8861f0b8a499493180f3263a487c28b93319d563b3c2738db0a6034c7c98053258a1e145c5295265a00e11743ea868b06e9498e20586031f7d0bb630f80ef0b8a1f041d782ed0ea21d4c14089a70bde03cc7a5930d243e10ec43d887124c3145c79bc6090c550bb63a8875307a20c5c206832f05ee0bb417983f924c23cda914d30d26224c52902c40d1739269e7ec92190f3903be0778311134d3d263c68c4a934f03bc20687511e9224543d9877d0dae13242ce84c70f8211944d3915f8bde457c3049320a2bf182420e902122bb10041ff8afaa20b182420e90209e93187c85b8f48a05b2ec45e84f4981de11cc3a886d70996167c7658edb09ca48140798db29ccf3b646a48edb1d1239d43358a55006a38aa730ce671ed20e1c7a4423180b23982077c23101de24543a984c7148b10348f387b30efa1192118c0ef0c3e004452284090462457c26384c900a6015c8ae83f3205a0dbc2df920907a129160778017002200648af84c708b6015c02c848501f21f04206910506de0dd41f983330f3e4074333831705ba048417991450d764c943c18cf51489441620689150ea2498c18b87b305ee44128afc0ef122a1d34366915f0552404a8afc915264618747cb9013802e0064637c40d241a1eca4d3c91502ce34724a1c9430b56269a077c61f216e03ba511c60918dd03be224807f0ea21d4c5118473081a48a480980ef0995404e08d82f7060e0bb417990791e6e404a077c40d00fe3944799915f0ea61d4408c859f01de3d2a914c4750892187c91490b7099548a600b840d00a6116c02c9229062e0bdc17682f305523cdc9325229881a014c73082db054a4832511c40b0ea211cc23a84fd09ee11243018a230f6600a490692290dda0a9418b51e78e0a1192878c74d21e23b6c2708eac94470734511860323ce1eca511c1cd0c0617a235bc6b720ca288a51cca5b198e) (ReplayFast.packedGroup 6 0x3e644f88fc513aa3c9c9b7899a8057006450785ed220900660028987083a19442b589e507fa10dc43d88710bde3212002c1d5194e00642258004803316740158019268a21743bf816e8897395c65388c9103a112c4a98a4513b64d340a98d66889717c4464881d11a621f4653840103b6054c21d934d0ad500162f880050892112c5034e57841a24ea653c961194e05645074ca794024cfc2f880050892112c7cd881d1192281e9b186288ca305ac9a645b387fa16ca2e1cfab1f4e18bc94e92288b670efc21b44478bfa4792106c447140e111c98b820d0b86001465344c588024cf2223c447000a112409d8506888f4c5c50d8935098a112422386511cae3ae47648d55006e001477a8485024a112422384c71dae48ec271826b04e236fc2708e951d0216cc7774e57898a4c5c328856b1436196607787cc8ca3286c49a8449088e3a5c75387cd098e3a6c3a684e11d4115ae4b08a01077e2792280c2710ad51316002936107a614042628e5701de286a262c00508964a949b083d3088e112426280051cae40ac2df4501a6c219643288500a6c30a549b051f98f8647e29b9c7c326e54dd63048cf8a6e7109c8fc53719d263bcc1718df88aab06042aa46df94361b7c50a85ab1336281c8fa8a0ea6df0014224844b0c3a140a9b6c8090c4d4dae2148c76a6874d0c74053699b7239ec15b8eeaa6c71814281533f92c216ac5075317800a395a4fcc7c123b500164fc8a1b000a1f2c4fc91db14351366290815909b221b24fcc935262e27e26acc7c71ab14c5e98b933f133624d4304870f0892112c8eb8429124e20bc0fa80f90a0a186450a85ef10194c5e28b893a9c9f393c1b64d759ec23d5c2458f5e9907145c76b49f98e1e28042f78d58926b1f1c500479589c613846db466388362ec232fccb70ab6478a280c6db26c111b620c843885f74c5c44a40058cb2001424286510db235d4002c65f0cb20bec30a8a1b0a02186439382dd26c6167438784490cc627e449a81250bde4da46fd8c831d92231c0358fa70f2a3be4350846d111e428c8eb8004a6d30bec30a87cc926b0bec30a8a1b13f224d49b3c7cd1dad0bee32c865f0e4e112422582fb0a094d960ac8d669957101c65549358a2a145c49a5363841a19643288449088e281c26284c3052e1b6a9b0c449088e131a9afc40108713dce1b68fad1a1135d66ba8449088e3aac7b98ebaa6bb17c420091eca1e343c43964a758a2a29d2413c5a5104e0db29adc3c719954d6680f84369eab3d544644827904e189a50ac9610b4a2852226c0e908994d5e65b87510f654d563018413269e47129a9c4110e121eb28adc41122b54d4620c8432a69f1c24650444d8e1a47121cec447089a0e729a6c447089a1dfc2ff856ca6973a646a084991d3d4d262468d4aa68f1f341805345888e11342ff85669f9307343018fc89f9f3f3c0ed53439aaa099c74a529d82f21e0c2cb4f13a53a3c4a7c2c51720453dd630492289c8315cc72046df943616bc4b0420d841a1b7c224848909363aea36fc449088e0834755848f1d51083610684470dbe3e1414b8f749f0b112475e46df88923af424286590ca21b7c2238f759eea3de42458f8e9eeb12442438f829b0319e41a38d799072240c3b849f98f861f1c4fc420d841a35e242ec447089a21726bcc449088e3dd46bc8d81090e361a7bac449088e3e14249849f1ee93e1622484471ef212347c245558c1610842aa4e578c2a395a7b9c48b1d9935d622484471aea3aa42488eae9aeb121c24e8ebe841b083422484471ee635d42478d769ee7126c2448d7e841b128c7b9420b841608343ec50a981ae42a299fc4490896187499f5341903e22a42a0533f8226141299ec41d086d4cee2728eb09ee7112422384a9092e3dca8b0c39122c12e1e32586550e192bb60ad815715d92a565c38ae702b22a5299cc07722594cde02f812b095602822bac0610ae90eae7dd903b0756452281fc735173d38f633886c48aeb00d40d88271014515ce2b98e3d0aee3b1a2b9c5750ae63922817c143207d3f6e02184568b3316647ed902ea66b01ac8a1486f8a4221bc2a14cf78d2e33da999c065006606dc0514f0d80aa3c32995c881263f40ec67b53179092092a984c06103623cba980c8df0d9143ae33784a521d54b6641281d882fb05f43e9513f9dfe44fa965cc2d077230fa8c3d1871e994aee02882cf24d304e43ce525d806204b40504f2f894a3cba914c7c711614886337848b20f5486e341828f05a208da3fcc6990ff147f669e827504de39aa8fdc7c7190a407c128513382b244cc7e151f98e2e406a8f6c41b0c16408a445c265111546fe03a912c8ee7190c3b9514f80e602da714c28f1c51414e01a925c99730b3c65c4e29859e38a27a6c6a520a5221e1bd88869e2739b474182671a813c1602182289ad748a44584aa7a59610ca53ac5170a1e29d2545caa701ba2a2a6afcf051abe35cc1328d6a9e0b3c4c138826b1e093c4e78982671e9931b63048c6ca22f007493450f19fbe189a84cc5ed0c0e150c8a78626a027060421082c09f6317e42da8fb0a0130c9445c4f4b884e288a6b4c87d08752b0e2088ac29acf17dc95d4d618f8e48ca504c2751411340601a8d0099bf04f48df4885807e2212522c40524351c9608d91ec85531c94154483f806a39ca3f3c26f0fcd)) (q (ReplayFast.packedGroup 6 0x436a4d8c61709e525de08990a692ab10048d392cc92a30ff41ff89b0870b0a7438b8384927b254449e895492a325444bb89dc929f180c0f2436b86d6275c4f383bf129d18d62dd8634931f098c4a5c65b0ca61b6a49ec94b02ba24f24bbc15712ed25ee108801f005208540d0911b034925b68fe8d3d1d16099c73b4933926603f44e743898f1a0e224a8c15902b625b2423c60f030646c23c0c017004a464407845378fb249521d2c405258d0dae1b583b5076225421b5c94b07722762076c215041e1e04076876d06d610341b8436b93c203b43c08d3b024a005c107802501e20daa1d1c42d1fa50dae6d383471b5503b63c08e0d1a760dec4c7836b085a10ac09292e107ca098c1d18537074a158c0768485108e0a5c18e87291b3e25ec2614d9f8422005c014820f1cd63a2c7428993260125ee39485630a66049400b802512f601a46cf80f11b69367e107869922923eec46e86c51c7a454a4bdcdeb1be237cc6f6869912f5211e108820f108d03b609280ed002e007c05b43a587ca0e941d140ed824a084400b820f004a0a6418e874f0ea634c48e280ec908f0a6436b831c874b00940928017074914de0928017004a156c1d2c0f1002e00a47ec8170874704949708017042a083c012836f23c603b46d38dab1b2e36641a2884686d7263c3c08e0d04c634ec09286530422005c1098665042a083c012837b074a0e8c4e380ed1b4e36a46488dab17b614cc1b5855b0aae36646d68d9f0cf614dc419883b1f76401486f84571b5e12142c7436b9a76049400b8025131e271c0768c9104261e0410a821107460fe46d58db306d636640dd895c86d70dac84243c5868a40c40dd83c492f73fcc4bd49c7839a084c10a841307f1263e0928017004a34ec0788dba908f263c07e89c68f03049400b802506f634ec70683c701e23f641088da9041e369c1318653002e00a4332816f1b3200fc4a38dd3069a40546dd893d0f02057414a82931b6a34a434c8063229221044238fe30fea43ac46c8dad0aae36ca6e9c2111b52083c6d38263052a0a4c6da8d290ce21a640318dd2a02b08446d4820f1b4e098c10f834d02ae056c6dd8977052a0a4c6da8d290d32018c0dc8097229236cc4208557073636b24a3c9b1128e055c4b44e658422083c6d38da904ca36aa706cd3b024a084400f820f1c1a369c6d489ad04d2099c1908db51a5237043a7852a9c1b049400b802501da104c0928017004a03b40e6865b0ca6199410a83170856041a69dc0d11fb227064c180d513810e2619283889a6b093480a41b1836234ec73281b71c1906c692c8d35036238ca92cc1ad035635b244dd25903e51c1e1978706904317dc06b8d708ba317dc0ac81d908a2208440f889b115213ac2e88540a4db17bc28b91eca4b7060c2d282c0a477044c8d14111885e04440fe52358e1e141a8f2c42f23c90cae2f9832a83e305e40f85229a45e141c0bc870f224d487605b8d40a42f15040a98d1ca41f18747d992b1193d0476305811ca41b1f1c2d9517d8f8e45f28eac4731739046e15080e302364752905c4011f9e13122b2c569246a159240cc1c5103210da3f4c7e90269479630b9171000a13ca8d8c41b241607ca8cbc40d0f5d45f620e8a22872f0e5c6fe42d7806a099c031926d22910b2616482d707f1241e78487591066241c3c75175923642528a9c6690cde283c7374ff98cde018c1378ff91e5d4416062804f000943567d990c187ca07a284dc073026e44727edc5fb0c2e104c0f39029243245c427980c5000905ce35787b10dce05ca7dec157077e3ef40eb439b807e3f8c801839b1fb5371e01f86c5232e237c0ad8dc6a0ef06ac4ea505b8dce1ac43334581883a183486a8580a0a73b546fc812b1aa5413e309917c9df7182c77d862684b71acc17a916104b540d60298e2d08ca3ed634587b2800b00147da42ed800a0bb22d1c0050b451c06002870098df00146375025800a4a1a7f8c0052181065e00281969f93001495a4e57800a413a68fc0051a3d38ae00292a69c03001481a4dff800a41da08bc005022d041e0028106993f001464f4d67800a485a653c005241d311e002920c988300147f84aed800a46c2564c00520b52a56002902482e700140b94667800a199a016c0050059291634c80630ce209c401a8a4522922a5405183b51c563fba54ac67111c9291634c867104e2454a50dc2d524d1285603187e712c1283e02684b308c11dce33687732295281e09590469403015470049f1810207e41cf8ff493cb09e46ff488391063d0a4edc04d08bd275601a8061014527160a380491325266e1d88250930f0ee490e496180c6414a4a9d03b08d12536179925a8ff30b8c03487f8928304f4868493b8d2e38f249ac41b080217c40eed0a503b921761df8f7283b305640ec46df88fa4542328c3f307d20dba302c219057915ee00280e522e915ae71c8d410356384a225ca9f17160efc5cc444995da2a52106d30504190e7600a909a841b310462385a1159100ae2bd8ebc80331c343d94005800a4c5c49a8a1a800b001498b8a1a800b00144c380190b3a00ac99f816b073900ae00c861f142a15ac7e486050c361b7c50080190b3a11244a6894107fa34242e1887280332804002820d130e24ec4b081cd0032283c2f68c85118e234c7d5887d00560ff41ff89e5138a) (ReplayFast.packedGroup 6 0x19c4039813b009a3bc476384911e6a12f476f88c51d4a222c6e68e491c46051c3d04f35809a02da782cef71c9221147114ef1809a12cc27291891dd9396e27f8df89caf45947764e0b89523b52700c49f1da937de2488ed49be7162c76f4cb99d4a09cc73f8a3d1dda32e425e8db59d6e138476a4cb984e639fc51e8eed050636d465c8df19daa13946de4db58d7a3adc2618db51da937b62708eec9b6b01e413184e3036a36f2666c2731cfd27163378293051a0a0c7528e7f1d260dfc7058ccd1c92388c4e288de9b53138c2808dbd1b4f44147114d9780f601fc2b94d5b837206cc71191051c9134f62098d5a9a2307fc0fe85d52181339e00a8011034906360a18383035a0632672c04b1c6d333e20d85b2969709dc79a437f80da0dfa42ec3fd10b907662fa81d8943f073c94449e784ee4c224ecc3b52011273e3058d1093831f0c9ba46358bf218d24ddc0491ba126562da904e9303271c7ed4287850e4ce24b4c4912669254633d8f0491eb100c97247e7839e2d2a1bfc26d06fd1dae703928e8e73186472b43a788320e9a380d00b26490bb620582ec866f347c38042f9842a380217bc3370ed50ba629385b723a90b7e9ac86288567084474a820f1d020b8c6fd8313062a04ec09c8d551b7e3b5c133806324a6267477482b70e9e3bba076c6610cb60be43c0882d1dea202c0768d4f027a36e41598ed0856b083c9b489bf133a0a5c6f642b38cc2194c15a40ed905a3bd43c0880b07ca19843298017004a23d44fe80d11fb21e044168963041e39ec77a880b05d2099c16f80ed19ca105415942e9905a3bd43c0880b0cc2194c6fb81391da236e415ac4e512d10ace159893710d10ace1078e7b006a20b44b182671dea0acc07688550f02202c20a83e507c20f5c21c88790fca1f9c6fb82e905ee04e44e789af1b720adc15a873910663eec4a247e78cc2194c00b80250fce23d66dc8ed10e1a03d4775860323c61ecc1a484e11d651f9e07c808923d21e02159c6750cf20acc77542df85620b7c4ce8309135d0ad611282271dd60d0c159c79f1de103b63c0882d1dea202c1078e7b12c610541f2884b10e623d415982b5087227dc4da86f919ca083c73d8ef501da3bac39c82bf0e761e7c13480d100763bc44d189511d460a4c6a7813f00c612ac07c87e70141254610a820f075e0d1c1b889d8856b083c73d86610ca625444da82b512d31c347754951905a19843298215041e24dc21d895123c60ebc1b883490e1a3b4475984e11dd50ace47a887307b210e44fb89b5053a0acc4e48739061209a44d149638cc2196c1088e9510fe3a3a4a3c20f128e0f348f9493787fe10044b44933a5fa26ba416ca1f13f911363c086610ca611323e4cfa123b11e0607689368ce7104c301934e81db03b44dd414b87620c9497b40ed81da104c3018125004a052c65083070a2e052c39480ed0826180c0928211002e083c0128ca1055e33cc38487b320c61d4c3a583111d563fb47688e731d9e19cc320899f0e32396a0a5c0ed0f0246d407684130c0604940128ca081db052c7f5878101da37cc4c189fd137603b406b8935132904a6200841b0c164d7421c812920e9052e4dd80ed1382052c4b889f70a3a035c416414b824a270497089bb01da258c3e4814b1266260406b8d9692c727044dd80ed13ce10644dd89c10f0203b44f38ccf2446258a667c12525c203f43e68dfa93cf25ac4e78d3d131926564ca89630a3a27aa4e0c9c1039e26ec0768ccf082a10747e9841113cd333e28b85f113d637c44e449eb8be2277e200895c938326ec3c080ed0cc2196c4b889810f921c9c6dd87cd1de926ee3c08a1681db04940a58781199e03b44e08ce713e625f401389bb13d610744ef83b12301339e28b8db0999f084c10784110e120b6a651c211041e369c6d48d971b6a36e41718269133d26466678ca305c6339a416c9c9105a26426f9c7c106021f0c3e389f6926724cc4ca49ed8826180c9ab495d883a25724f3c971136a27dc90186090f8620744648cac87c710141f14997842a083c88f495d8f8e4c723c0c125004a17ec6f984130f024644650478193fa37cc4e38781085e10ac4f38a1f12ba265c21d88731f564a044f64d138b72344a7f9c47322e927462dc90328f0337cc3c089d09f7b0d9c1e64e75881a250a2c2c5490b0937ce8ed87c11be646b47de840d1306035c73a89f70a3236c27dec7c11f7939d6109821501ae488c6488e749f7b260c4ae89fd13c2035c2008fbc9c1b27dc38b89c8943f1f1450f4df3824a052a3c0c125082640a43c08a1f0a32287c32d866105ba1c9c38b8ed09be327dc6e9c51d23f134f628e935c905b047407e882c9017198432d887f07ca084c107830f060a202c16d813d1ba526a64d189ab1312259c69e89a89ba7196c3298211041e1b6c6e98ded12da26aa6f6ceeb1da21cd47724dd38cb6194c36d8211041e25b44d58717133d36ee4b587171301202e16a880b061e198432d887f027e36ce8bb8507002e007c05d84b720661f326d7cd991c32138c70a41db880217dc0ed4d9f8e2e449a69ec51526b934ee8d1801f005204fc28381a5002e007c23980ba9a6b17ec82f480b861e105409d80e901f2044c4c189fd08021f0432d86530422083c36d843912da21cc405898893cf25741dc89ec93bb0f1c69a49d78226))) (q (q (ReplayFast.packedGroup 6 0x39fc13487d10fe2354c031846300a636f431f88b71ded18fe23180531b7a08240cf8e7f013a3b9c13487d10fe2354c03188a1044b027477386710fde1fd480188e3044a18fc36248b7910a20ec3fa88a1a4ba3b52231c209033e39fc04e8ee704d21f443f88d530ce2388c2318ef7120a2212231c09d1dce09a4711803f078a1a2c2ab8463095e3b54763888b097e37e23f8ce23007e0f1402684bd20860a4c8b79157017625044d28ef71bf2392402e8dbd110a030c81747d1813a3b9c39b8d53009a0a4c2584737813a0d14773419f813a3b9c02c828b033e12c429dc3451aa512c624280bb00f23b542488ec6833f0f1404e8ee7033e09bc6a984bd200d067e02c868f051608e4676823b1c5e474c7768d631b7a3c9477b83c5013a3b9c711819f1aa612f48688313207e3b520cfc66d00c600e4363824911ba238c1bd8fbb0fea091c05180a11e560b740d581251bf239240fc819e878b02747738e2319da3b7c2588d53095a14ec76383c51d4a1b0439b8e7f00b23c944f28ef71d2619b413791368e6f0274773853b1d8e0f1475286c11dbe12c46a984ad1c4619c413a8737226e3a4a39bc09d1dce12c46a982750ce214ec76383c51d4a1b047118edf095a00cc8a68085050239248598e5100c23bcc1798ed520a63c7a360c6990d263a4c77980850d3f0a0485943c58a763b1c04e8ee71dbe12c46a984ad1c4609dc34f8e7f148a37341e28e930d260dec77982f51fd11a7e04e8ee71dbe12c46a982770a763b1c2568e2319da2794749869911b21fd4471914b21861b2477b863f9dda3b5439b879f1df114ee7118edf0962354c04e8ee7095a019429d8ea504ee14f63e893328a77027477386971c463b7c2588d53037212b40198ced0a7a39fc02c8f251dee19b429d890d116e09bc7248e93010209ea29ec1b9141112c676f84b11cfe1a7c763809d1dce1a5c29e86711c4618fc3f8889311c61b1c36082691d26236c433cef310231cc476a47f1813a3b9c34b804d0abe39246e8813b1daa25a46fc463f84c60a4c31f469f9dbe12c473f853d013a3b9c711869f04c60a0c1498e931b9e3a9234fc04d096601e405d463f9b9a3a9229ec09d1dce142e2538ed4896328f4776868f051a358c6f843a38aae3c8a1a2c4ab1da9062e24c893a82bf13dc73f409d82be1a0425884bb013a354c25c850a813b388c0af84b11daa37e404e818b234a3bf2142ce4d1de5062e3408e58813b04ac019805f04c60a5414782851d4a39fc74983a3068a02743f7818b20063924113909f0c7e3b1c25fc493140d12c60af84b11aa612e434084bf0a1512c676f815f1bf2388c044805f006606e434f851f04c60a541478ea51cfe0d1476a90530952027c40887ef1d8e400c2588227145e19d472b813e8a3f37e402f80891daa414c254809f0fe222844088ec70a7a1ca43a9851f0c463be2408c05f013e1fb481d90551c9a3a4c8698ef28d3f388c76f81b90066057c6fc805f01121a7c724808301023b1c749849720a6416234fce231dbe06e4019815f1bf2017c04481790d3e098c14a82851d4a3a4c0c5905301391a7e0448edf03be39fc2a68e93010e099c2588e0b153515366fc805f01120214763857320a6125c89041df8022022476f8df91c5236f40938e530b2e15cc09f8a3282bf388c0ef807b00e601fc03e8e491aa63b1c74981ab0066057c73f88111dbe365c24b854d208a3d320efc1df1cfe1a7c76f88118976401a34fcced03be39fc27b8ec71e2e3a4c7118cb51aa600cc0dc84971dfe15367148dbd00c6027c0968ed489ef016472941df9c46077c8808e9283bf23146a982670a9a3b1c2588fc109fe15c47798ed50d3e077c09c8dbd09ca3bb443382951d4a13dc40884a91be639222a6c03f1daa13f635288c51aa6099c0ef84932001057e4628d5304ce00d4340801100f601fc7248ec7249a3b7c25d90dd219e118c7118ef70a6606ac0a1815e83bf222c77388c51aa6099c0ef82951d4a13f4242849309523b1c76f8fc109fe43742c585711de6388c9838e4889fb222c77388c51aa6077c14a8ea50746099c01a806301461fbc3f690031e123bdc2a68e231e2a12c427e454d91163b9c0ef82951d4a23146a9803500c6099c1d180a30fda1fbc8018345044e19d4776874f21de13f61698ec689ef23146a9803504ce018c1d180a30fde400c7848ef70fda40ec3408ced0ae23d3476384b109fa13dc2a6845c874706f40db8edf21ba388a0efc88b1dce23146a98267006a1a0450a8a53096212ec7638edf249a392452a8e2300ae077c2b8918706f63fd430d85910a4e11920efc88b1dce23146a98267006a294c2588ec709763b7c9268e49142a2954711814700c633b46e087ed24ba028c6de8d5b03be41cc1d181a49b83222c77388c51aa6294c2588ec7142a0b4a52ac88b1dce23146a982671dbe018c89f4a5391163b9c4628d5304ce28543408a53025a442c6de4a158d02124c2548ec71cb23b7a462c07302760a5c6e0488b911636f402980c5027233247768735118a354c0398a15090a129c05c8edf0526410c81b909b1e0a3a9250ac0730272014c13486990ce21b1446e82d31d8e12cc05b48c5911636f409c80c519923bb439a805304d200d42558a5511be400c78c808c911703e4675888b1aa6018c255812d24a62852445c2690d32) (ReplayFast.packedGroup 6 0x1f4724827f1d2609ac0a390dd1dbe06f4107849702be37e403d9105000a36f40668031000e11bc3f685711f76437c1bd81a903f6153c799415f82fa39fc0528ee719da00cc02b807d1c9209fc74986a505223a941358e291b7a3b5401884be80fb00cc0528ee721ba3b7c0be8e7f05223a940de8ced02f2057c76388d11d26280403e81de82bf0294773815f02fb00d401980a51dce437476f80571ca63b1c76a817d1d26099c92686a51c9212fc6fc807b09f905f601980a51dce437476f80571ca63b1c1a48ef702fa3a9401a82890fc239240d991010a9a147a0bec679006a34041a382711e8102960528e93033e027435e808900663b54264817d0ab23ccc73f417d814a3a4c0cf8ec70d2e09d401a84bf1bf201f410040a5814a1fd4471826f013a121401983491dee19b47f740a5813a121404480a51cfe258476a888b20a50296052817d006502961378699013a12140198ea5148a39fc107825b044a36f416791eb1dee19b48a5837f11ba392481d9105090a02248299055014a3b1c0de84af1dbd096e34c809d090a00cc3fa88e32296049a112c063090a22820cfc085033d0806019805719da080413b82751d4a09ec73f4201833e3b1c34b8211013a12140198ced044a3bcc35982f5216609e473f80351daa12fc6fc825b024a04b46de910504020984835425b806a489a112c19f1d8e022404e86bd0992019401985591daa13ec6e1866b1b7a38b4776419f84220274242803319da12bc76f8ed5033e3bcc349873113ca39fc13a80351c7a238c3fa93371bf20bcc72882811d4a06f42ba80071c9244146de419f833e098c859419f833e1a7c752419f813a12bc76f803319da06f44f282f51cfe3fa401a837b2092049e1a48ef6813b00cc02b8f151dee0274093819f1aa6401c73f80351e12400c46f822523423bb41a286c904931cd476a4225a00e39fc09380331e2a3bdc04e819f1aa600d4784900311be20e448183470a6615643b984ad1dbd067e0cf803300ae01dc1128e7f04fa02ea112c2251dbe067c093809d00663c5477b8347049214cc12d88392006240c46f850b0ee5096e0198f151dee3c2401d8cdf1b7909263ea8032844b3c74019419f80663c7476f850b024e00cc78a8e930d323bdc04e866d00ae452c1bf8ba111be3924801819f1aa601d405b828d027a39fc6de803b1e11067e76f81bd15a5049e0198ea5024e39fc0bec28b007d049e752817d1d260a04093417d9d4a067c093809d00663c5477b866d19d61a641498d53006a018c0be8edf1fde092446f88dd11c6400c7dd87f5011a089c12380a306860d2c20f829d036623ca0bec1270526067c01980570ab246840be8eec833f049c149853a824f049c6a98345013a2e820becd5300c61a6401a809d00663c5477b866d1daa222c39a90530b0d049e103809d0066015c14390ad225a3a4c724805d00e601e405e8df91d8e110409e8ed51b7a12444b480c300762a6c446817d21ad02760198263024e3a9401f8e7f04ea09a46a982871d2500fe3478f0c8067027477380331d4a067c01f812784c609dc139826d1aa639fc6728e92807f00fc763819f024e3924037822500663a9404e8ee71c46096c77b8b4b108a354c74988db1de613ec76a425b833e00fc76380331d4a0f1404e8ee71c46410c2ab8d531e46126499988351cfd067e01f8ec700663a941e2809d1dce388c24284bd1aa609dc032853c824f00cc752809d1dce08940cf8ccd024d08961e2809d1dce19c43368e7f07463bda093c03f1d8e00cc75283c5013a3b9c711819f1cfe40c441d87f5024e3bdc8218d5309324cca093c0331d4a02747738e23033e39fc818900311be00fc76381271bee452a0cfc03f1d8e00cc75283c5013a3b9c7118b4b1aa60a348ab403f824e00cc75283c5013a3b9c7118ced095e00fc73f89e51e463a4c2ab85530a9209b477b866d108a392437686b11e1e3bcc9b88df900d23b54123873110c900fe1e284af024e00cc752809d1dce388c01f8671206209cc80188df033e354c8218ef70d8608947248845035a3a4c82486b90506221a112c6ed0d62219a0cfc0331d4a0274773819f1d261cdc522419f80663a94711809d1dce40c441d87f5078a32ec72483450ae9049e0198ea5078a02747738e2319da1a5c34c86931d8e3a4c77984af13ca32ec65988db05ea39fc72485711aa63fa481880610356050c1bd83f080670274773803300b31a5c3608ec680670f1404e8ee71c4633b40cf8e930502118c6a98225006639fc02c868f059a279413d8d6304723b1c03e80811b7a0b0c24c8df91c92096c09381ab050908961e2819f1d260a042318d53013a3b9c3388275096242cc779863f044a12bc7638ed500ca13ea31fc09d1dce0f1414084630a7508960cf8e9305020f142318d53096242cc779809d1dce09d41128dbd22ca3bb4372872b0ce2388c01f8207134a38f446f900311ae221411387571dee0cec34592668963027477382751c4600fc03e80851bf23b1c25f8ed488c7013425e8e36844b067c7498281078a388c2318ef72086354c39b822520ee3cac7248df91bca2532231c19f1d260a0404e8ee71c462214419880f08c618fc6a9804d096118fe242828109323b1c8a6856f1966440c72444639c46221480188df013a366c773419f813a3b9c7118209033e)) (q (ReplayFast.packedGroup 6 0x392403080631d26084435c82f32192017c13c8ef31cfe1a4c39884e30d8a36f446f9105200640c47114061800e00c4002803f098e132c6a980591d4a3adc77389e71c92162c01b80331daa4cdc6fc80a324ba06dc6de897b1b4d01660038031000a00fc2638ed51d6e354c01b803300b2018403e88e30fea138427180a11dda36f428c814f20a501f6003800500b23adc0198f291dcd017e02f8e5a807f001475b809d1daa28f473f803f1de6236c749809f000e3b9c34c80051d6e010c019803100fa3bdc2cc8edf096e030203ec7450dce1a140028eb709c636f416a870c807f001475b8a3d1cfe00cc0038ee70cde1a4c01f8ed509c636f4023813d1b4637e43fc8dc91d2500fe00388111dcd00ce01f8eed00fa00cc6a9407d80fa3a4c13180071dce33b413b82751d4a03c473f4033807e3bb403e8e93000e3b9c0028eb700ee029473f827300663a92052c03f147a3bb203ec0071dce09bc13480a51aa500ce4678032806301f46a9803101723b52078c68905a2474c11b801300220d7c1aa825f05d61954156916104b102e60028eb709c636f40788dec8063001475b80071dce19bc05c81271d8e00c436086c68063049c76380b9000a3adc03e8d53006e001c77388e30fea00c46de8ed509c24cdc7768df909fe3bcc3498731029f001475b80071dce19bc03092bb14363cbc73f804f1b8e388a018c00500623ada093c0051d6e01f46a9800719fa3b9a05cc07d1aa6001c77380051d6e02e40938cfd1d8d02e676a80051d6e01f46a980071dce19bc3f687f51f76238c2708fef0d8e1b247768e930d261ca477986e701724b0a093ced51d4a001475b807d1aa600dc0038ee70cde4cdc4f38df91c9213fc77986930d8e138c46f8dbd1fc6049c76f8f431a06388c74982112209049e03e8d53000e3b9c0028eb70b161bb4659865b1d2644147fc81b71c4503c60038ee704c609d40e38e7e80c3018c0308e93229a392205cc0071dce0b7417a89451d25016600380591dcd01f603e8e93000a3adc66f8032811b0cd48ef407d800a3adc03e8e7f147a3bb404684e71b7902360038ee7011a09b44a08ea4811b0234776807d014b28f473f408d80fa39fc0028eb709ce36f40468ec7051a04f4780408d800a3adc0038ee70d3219bc2b0800704923b9a03ec0071dce09a403e88df014901f603e8ec700f2001475b8043000e3b9c1348ced200602341578127007e3bb45c384831daa138c6de8047027a03c407980b90192478c0f089c50b063b7a093c0051d6e027439480071dce09a434c80051d6e19bc3a28ef31daa138c3fc8dbd1b4637e2052c00515823ada04fc0051d6e001c7738269192501f60028eb7000e3b9c134807d1126238c910407d800e3b9c0389142800f001c6a9807d000a3adc76a84e11dda138c6de813d071902766f68ed480fb001c14b8d52800f001475b8e01000e3bb401fc0051b69001e01f807d1d4a001c7498063000a3adc01b809d04c6099c73f82910e9e486c1688e2306ca06e477b804111121fdc346809e813b00fc03e8ea5000e3a4c03180051d6e027473f82911c46220c33b8ef706ca486a04eced5007e001c7498063000a3adc33d88831c46138c6de82d5014900fe03e8ea5000e3a4c0028eb7006e3b7c01f8e7f04ce0a5476a84e31b7a02747798e5d1bf204e40938e591d8e14e427082dd1dda1d3c16a831a824f001475b867d1bd9027603e8ea51daa0a540028eb7029e37b203ec07d1cfe00fe0028eb7007e3b5203ec0071d2609ac03180051d6e01f42808e23013a1fbc8018641055e029476a40c1a0aa3b1a052c0051d6e001c749803709c613846de8eed009e448c50d8ef31cba37e204ec0071d26018c0028eb700fa1404711826b075e00dc0448d030aea028476f8e49028e427c7638ed520a636a400b897b132615c44468f4c80fb00147008eb6807f38a42718dbc806736f4018c4e31da9001e76a80051d6e13844608eec800b001c7738005196a354a003c0071d8e00146a98033013a12140188e7f007e01f444790a3014a37e4035812700ea26ec0da81251b7a030c08081ed19863fd42b8837b01823a4c13491868183001c7638697013a12140528df9000a354c01f8033024e26ec0928ed500ea00c473f81b51b7a030c88a82dd00d619c446d83970181049e0028d53000e02940938de71d25049e00380051aa6027425e8edf0ae6392403e889311c62254424803f006239fc2428ec7006609a4365918711863a941bd8ef706ce0f3a060cef3197213ea052c0051aa600fc019805700e645ca03ec03f000a354c04e8ed5097a3b7c24280071d8e1a5c019855f12d239246fc813b137500fe0188e7f000a354c76a80071d8e00fc46e903b12d237e444582831d2500fe13180311cfe19c404e8485000e41ec76340318066049c04e8485000e3b1c34b80051aa612f476f80311c92157c44988e31daa230c45e826303de3bb2018c68f000a354c04e8485000e3b1c34b803300ae33b40a38075201a03040188e9304fa02d411c823b1e7e0494564835b07f20e7c4f88dfd1bf20b7488a4031800a354c04e8033028e00c477b866d00ea12140038ec70f42098c136803f1d4900c62b1883c800f00146a984b9096602747734005814a3b9c0be8e7f000a13dc763400580660294773817d1cfe0a447528ced00ae) (q (ReplayFast.packedGroup 6 0x5c2bd426b802e0bb2130c0170b45097e00b833684b7005c6374249802e409211cc0171fe1065e00b8196846f005c7e44225802e1ce210ac0171a3d084e00b8e2a8423005c3f3420f802e37fa08bc017022d080600b8c9e83f7005c6b341ef802e329a0f0c017188d071e00b8c40837b005c57641b5802e22fa0cfc017152905f600b8666805b005c016406d80da438a0afd0f50f5d053e2d081c0824f0ff44ae40f1884e3eda060c54b0b8102e630b908080b31d4c3a791c4804b409c7d68f98803f0a7494f4017802e007c06089fc802f009400f87c10ca6005c31e9090804b007c3e0805901721e048ed91c50626005c01280f50182067c29540ed8f2a36b2060c7c7142d01663c08059062602e202cc7810cc2194c02c80c10e1901663c08059027a084410780ed017320b400f40598dde1e043308653017204ec386924b061a0c543a28fd900b208441078ca31fda138c108820f1cde3a141348eae81731bbc3c086610ca603c408a80b90e1a0c547ec8059933a267c4b38059134503b63a7896c81731984108820f249625b202cc0dd21d2331a00fc211003e3a5467780b900b21e0422681271fa6105407691db029e044c2178dfb1c1a36ec1718933061e267a0a7c44d0f02053c18789a8829f11341078e810cc2196c32980170cca009438680f51dde1ec46df85eb0bf6067c15b84e5137a24dc8f6898a824f007c02c844d0cc2194c00b802508221c3407a807d9dde36fc2728ed6803f016405c815f00fa007c10881271a7a271c20a814f13460c644ce817d1fd610ac4c489a10cc618444398fab1f4e4b3c3dd83871d19053e32d8661138e21fc20987810ca60844332820f0f9a40a48e891e30272441c2838299096a3c2a093c0590172057c03e87810cc2196c0da8feb0e4e049c0a781c703c227dc0de897083c324dc7ce41c7804a005c07a88731f4e071c4df89c1135d049e0898126838f21d440e86610cb61c9c1078cc71b764da20dac0590172057c3c081b50612268c4ce89670373107497e41b580b202e40af81b5037203b20dec9b5195627220dcce0d126e06f20dac6610cb6016439380250172057c00b80f500fa06d47e983fb037206f476884e51b7106f67068dbb083a10e4499887310ea3e9c40e8cc7137e47644c541b98cc2196c02c8727017201f400f81b90422005c1078ecf1a9a3bac73c8e8d1b86018c76084e324a63ac47298ee28373009400b80f51b6d06d66718c9109ca336a0afc07d0f02198432d821104260854107880b060a0c3c9718411133e0b6c09c8727132101f63c086610ca6084c10a870d10160c1418792e300fa267c4d589a312ce073c20c84011312041e21c802990e63e9c8ec401f80b21e04330865b0ca600a438680e9060a0c3c393801e80531e0409e813b00521eac9238c9680531e0402c8213042a06e43c0813d0276198432d8653002e00a47ec81071fa621fc8bb81050a0e283c00f8293036a265c9648170803f1e0409d80b900b2057c00f89a8836b1e0409e8fd90cb6084400b802901660a4c0b78daf127a159c8b586ed07520dac4a341078f0204f47ec813b01720164330865b0ca6005c20687a70f46041c0be8309016611843938017005205bc082856d127a36ba0bec9ab0df22672083c781017204f409d8059024a198432d82111b6e3a346fa80c31a160ad43938309133a03744b340b9836a1e040be813b0172098c108820f020e176c2f083eb0bce49cc87f85090f664464670410780b2098c05c878102fa06d409e865b0ca6199410a81bd06323f640e38107081a1b6c108820f1cca08bc0cf83bd13c1077e99887952675071e3c0813b04c6198432d887f1b65007e2838017003e436c25b80ba837b1e0410982150373202c97141b581721e040be813b04c60164330865b002e007c3e685fb206602ec1e984b7081a1eac283887f1fa505f602c8211041e263c4b6415f8f023fac638880b063103c609f87808173098c02c8211041e252c74080a59dd209a474a40598f02084410780f100b2029409e9342814b3f6401287810626005c07a80b9014a260a05cc0591b7d02963c08313061a029406e89ae814b016407887810422083c74a8e81056609a477a87491dd1016605280f101721e041898315061a0844107874b0ea21d4c8bb815f027a328c7f6817d033e06d40dc8059126506e620c841b131906d63c0830d12d601662728058833f26d406e897082fb07a41f289c682bf1d4c0788211041e25b20a7c6610cb6194c33289f3137a272c781897c824f48ec00f80290a0e275c2c590a6814b1e0497d8c7101e202e418a820f014a04f469d870f0e961d244b18e8104d23ba2078c78101830c544d640b98f020c544d6878102760296108820f26861d4c4b6409f884e374a04ec69905ad01f60e6840f1fa500ce7d38fab0c2200cc0f940619eb23dbc24e8f6280bf05e421840598422083c73c8e8d1bea09a41718ee30e923baa01fcfab1f4e4b3c019d19f193500c629385b50b29001e03380c30fad00160038ee7000a3adc018849d1da900c60028eb7000e3b9c3378033007e354c01b8ed500b23a9401887ef0fea400c48088e309c2138c3ee8eed1b7a3be43cf8ef71e12452c73f86430ee20cec16c403180b23a940038005007e00c42638ed51d6e354c01b80331dce19bc99b89e71bf2) (ReplayFast.packedGroup 6 0x14b482b438789a61c0c1fb41778832488a001c17700062862066c387002603340c7433d8c3607ec10241639f96052a001c9850006058c19e424d9762093443943a387461b6a050c0a119f6118c4a743a38cfe19f469e416380060e8c4af85af140a16748f18163133247d48f1843f08821f043e18cb7238a28843ba856303de11e475443a3942616944af43878c0206640fd81c707450cf619e895e8687014c831433d8b5628320b4c7bb0f7a1e0c387834282c7186c293816302d2063c2e581fb005a11ec17a418f8c36149c30081cd03fe435489d81fa80ff186c08681ff086a4352001c07f14260e5c4c2807f092e000c4ff40a180ae3c548d08d3c80071f1c304843f088a110c00185ef0c4a231c464886d113213a43778d3d0692341a001c153000500360e68e2723e2002626a81c680071f1c30485ef0a2e143c19e8003125611bc49f40038c121f1c19e8647001a002400186450c5245f41c388cb07720f0c40b878f12261fdc40980a1031e06fa24bd1e3130911be30d844c88b7149c300845b0efe4b240b581eb22ca15b2231ce2d1a790c8e4a78603064634f222dc6030a4e1dfc0b585b70ad11136301811303fe435490c843581be07ea1efc52f032605848db43db9a2204360868109005907f6217811703f90936019824d064101fe03f895e83bf0dfc216860103fa3ecc0c885df04de077c1cf437f821a480219ec4450886072c44f407f86fe060c03f8965030a25bc216833c870f1114221862907be231c1ed886c80ff0dfc0c18387141a26640c2817913de46f420991e3040201fc21a43df888a110c16f83df113d10d621f84411d52156475e437f886a0e5c4c2860724321f0465b8413087e418c66a837f0c423aaa21ac3970c0e1104222857d0fc6232c2f78628873f071c889438782ee0e1c4bf839f0a660fee2098603206a253c02b834908ca1a1c69e439f8a6615c40bb843f0b7e3ab21c3c3870a6615c40bb843f0882337466c839f19a90e1e2f6860d087e11142218387114a231c29f876d113e32143e08cb712e50f163e38436873f12bc2de439782ee2862176c76d05d90e1e22284430c1a21b21c1c0fd16d505de0bb89fe86ff111422083868063184c018436b8aee326a1afc1fb235d0d6e1f2902884e3103c7cf80e303ce03ac138417786b605dc8c6435b86be288218dc37b072d0ab63cc800482ef05dc1af837e82ef167430882ad0f820c6c0bb8a0c8637072c2ce835f087e111422185f310da206c452853f0eda28848c88cb71386331c4c242ad8c22072c20e859d06be10fc222844306d60e7c15685fd063621b443988a512ae15040a981e707f610e2156c36b055a17dc2f98978855b0dac30881cb083a1674222844310da0ab41ad881b10e622944908c9b087e11144c28a0d03b6331c262872d0a7e054c4e183af0706278c3b68409235627ba1cfc36b0b3a0f141cf8984878b0dac30881cb083a0d7c2228443078a0c6c43688730b66278a18dc31b087e17cc50587cb238a402c75c43c586d60f141b58611141a110c22281cb10da22942fe859d087e485a1b5c59d02ed0d7e1b590fb0b3a0d7c0bbc5b512be05dc509435f86be0f162f98a0c86bf10fc221844506d618440e5886d112e0d7c27580d10f8a21cc20d843908023f644c2435f86d61f1430881cb055a24848eb8443088a21b4439841b063614442268bb106be26dc200918b12e90bee03c80b682ef183c17d817706d90dae1b589851fb226644c0842f085a48643948435063a037c91d817903f60f1221ac9990636462c2268fd901c6462c0688981085e10b420a921923c617ec18d8434889b144428c892e886b10d40b0826b046e05e40cc83c4886b1f1449c895f140a278c04b87e90b6510c60ad881886d70c6c1b5851114090dae4cc87c508020dac2fd831b088224e485c841d13a610e44398fa7206648ec9458ebb142611f437643f188020efc89e8cf0878b274c38b83c487d717ec4e8437f86fe26621e7c47312390f16222844113de284c3c6858086ff02e451042798bfa103c7cf827903cd0c6e18d837e87471164908431b863634d21b5c51906d50c6e4ff859d0b760c6c1cfca0d12be10fc22285f502b24d04966431b8b720c6c4cc8a13130a260421689ef072f1e643c68004871b11cc5ce8ffb245e14b429787470ece085422d820e870f0ab4457857c86ff0c6c4cc436b887e110c8b185f721510d7e3998438863717ec18d435b8396111422185d3106207ca1a5c337068b03e40fa8cf5105e1e0c4938d3f068711cc88792a4866f11cc914431ba066257c2dc859d1426183c17d88b510624daa17dc4450882060c2be42f58c3645ea179c09507820712176c5450b92151a175d2c90efe403a16cc32f23560ddc1e3891e859b107414e83ff0a6d0ad6847844a85670a147ef83e2855b110c222885885333a5c74f848b1d310a4614883b50772303a148cabd07622b32145c5fb0f65077e1378919019d03b60ef80ec814f09940534171809e45640b842898c2e065c279428787fe10d2142c5ef24c10a0e1ff895c84ff00b40b7817501c64a120f4c40f03d109f603882fb20a909ee709815d84f609f4544815d159d09f60ab815b163d09ee5838ab702b2304209bc1372551005e00b920e84f3005c8824277802e416a0b9c01702e509c600b91e484df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43842634699946e404c525435d8d2609fc2f78c8511a621f41ae8699241229b234cc41d05220f141fe8a6686bb1a4c13f85ef190a234c43e861f07be1a645368c7f085a083c08f80eb06b91a667cc8a368d2709fc538468f876e28aa346c87d14e2292c51b8ccf14cd1a263448a78875b0cbc1d646898b5628da010c7930f220082333c41d24190d760e6835d129d199620e8659884e3a221aec1670c7e2b241ae92e281c7038c32c46358c6a253a330c62d101204d232dd0bd05ea1ad4124465981d607ea067c5d9019d18f648d863c8cab01244a7465382ea00b4071894e8c933c3c31e4645854a0b6a1c5d0b7071518f65ce859b0b3a17463c1917c8b873c3c2cd458781c6174213fc5870c7a09fc2f792af197a10a4305861f0c8a4c0c3148a23101a0b0407c88c70f061c3c0bc9151216e170a322c59d0b86191213fc5ef0852103c30c86490a4e18048308c9d03ce09fc23f86470b3a288c02f82c08c931864214860b0c3e190c324862914460b04463878302f232bc85b859a8c9318642ce8caf0c8b231c9304335866a4b8a31ec5870852187c31e8cbd255e4c2c2f78a23101a0b0491587830e1e05e407c9151216e11fc2398645016e196231ec5ef0852103c30f863d0a4e18048308c9d03ce09fc8fa861908fe191c2ce8a2305821e0c0bc92128c8f18645ce90970b2118f6214861f2616190c1428a23101a0b0491588c70f061c3c0bc80f90c32454485b8cae8b8718643058caf0b86175c297847f0c79191677083372619190e20785d70a5e07a40f380eb02e9161e3218b670b0e32f498a85ef190a234c43e88cd100a073454985171f322d6c7ec8fc501a22d349b98cf3026a2ddc04480ee8b0f2d9c20e8587152616cc5a9464389ee08dc904861b039a187c30191290a5e064c0ff8f0f0b3649c431fccb71a7a1c243e644f7881e418464e820f09ed045e30d842f1f6613cc0c981168c7b00b407181e88c6b015416d44f7993a063a11bc3df255e08dc107819903f62b2427b411d8c161fac08e4621803a00440ba45e195ae16ac62e41498046052479843798b3e319a108c61d1e0e0842138c379235a09c22b6c77703c2085496292b308ea42ac0398503129e14d626a823889ff0efc0ab923e85e70aa412d427198d229ec1bc8c4b0ada09c420e87c524462cba138cad909fe47143778575039a1854138863507f6146420e8c5f0f8a17cc2f082f284e3146420e8b7318ae18443e28097004a23e42f08c79186e1c3c1388c1901f210ec1fe887310f2226c7d387e502f2326c39f87830d7e45b45d444ff95b21f042ba841d0c2a146427f8c570a6a317c2dd862104e210ec4398fa71f562dcc15592cf2502475c64d80f902f230dc38787831faa4acc284825309aa134c0e3819f23cd18860e685e08a6b15d43e08519039a185429985f307f61884179c271087621dc40b88731f4e3eac5b98c190396184415592cf2502475c64d815b01f205e461b870f0f0614248b684cd17520f4c43682f30a6a3d5a310c5190f8210742f0cb730c22009461b8fc508862f448168ba910f2201468a44ff8a321f042ba80970bc2317c65e827108763f44439887901f23eac7d3880509fe03445b9894f0e4a4b3c94091d71936071c0bc8c370e1e1e0c2f5c2531fa91786242853308a216b41fd85c11ef115d621789808adb31a453d8c4b0ada1f142ba456d98960de42fd84130ada1ec49798fd88adb29ec3e0856d1f522ff22b6c7c116e626042168fd901a22ff438b8799000a284461b878b0f0e2b6428c8f9910f220143f2813509fe15b439d873d012a1bdc861853b11b9147616a8dbe86f3319c1bc851c8bbf167c23d41dd880207722edc5ef07fe3e1228ec51d189629ec142841d11a621f4816451d8a3a312c53d828511a621f456c843b07860c445d445d181d600b228ec51d18cd172e7f58bea8a3b0de46348a7b0a3a4d9a2e4c21d043e15821bcc7c71895003e1bc800e8b7b17bc14143dd87fe14742f780d90df216f465685cd09de227443e885307b916f61ff88c911a63f7443e83dd8b460f745d8455d8aba3b822d1c0d90df20afa2ccc70b0e0605f2127c3c704560cbc12789428b0f407c14245818bde4dca127c651049e4a541518161005915ee8428e128aef054c97b457597fa05dc597456d8e261bc439d45638bde408a2b0c5390a89157e37c83a68aa702f46ab4271877e30620d2c1a50ed6051c89c40078bfa09c2001c003000d153e0018c8a801f000c007454d80061f7a2a4c0030f9d151600188a28a7f000c46b453d8006192229dc00311a914e600187da8a6f000c3e9452b877230da28fc41b08322d22076c0ed2661142e06b85130b5a1742280c09725d913fe04b929a89fb3ce43ea913889f7102c2584017881e005a27bc4d5256d13ae0cb8212897316fc76544b387723952094c129126912c62fe902903ce013c144c42d051203148b84497a5fa1be406e8cc707ba4394969447b8b7e3b8223cc41d1f4633e2231c419204511169a9870925821ddc10a825f0d9a1d52221c32f078e3262220cf55195909de0b982770b210e5e2ce838a800727fc1cb860908c6000c2f88445088648540e4889f0882209443a8401083a10dc7cd81bb12bd118e1cb87c713fd110600183970be2072422284430c12174a21fc7cd205510d629392f487ef) (ReplayFast.packedGroup 6 0xd7219ecc7f257a0cf20afd1c50c06057a3b3c7c315b91d5e07e8dee8eab167440646438b5e2fd22cbc6430b2d057e0af85988e9f17fc713474595624dcc56e43f3975a4dcc5c0415187e6054456446e38c9e1b8a19ecc7f24fa0cf239ec8db25211c9e83085868c8714b43cb45958a4e159c2ca80b68bcf462478a87b28acf013402485668b2b01d403c917a85ef18645ce859508fa1e4412f426d8a5a09b20cac47322cd02360ca808c84db1e4417b42658d5e1c9a117c22f04ca09b494c42659cee099474545e5809a3572139ce730bca09cc1328f528bcb3d841348f4685eb179417a45d583a23ff212ccfe923ba467412c91e124fd16a62c591668673149c32142f58ed20fe203dc61f00f6294403d87c105ea179c8ad92c126a61ddc10a825f08fa245217ac5e7060e0ce42f3807b0f82456c2ff85d90baa4d4c38491c50a2e16a4239850505ea4c8c6698d5d01d916a66078b1d188a30fc30485a88e5b238463f46c585220f346f545a98be216a487844ad895a12846bb468f8b5e3bea2f3c33900f617463e18c5086731f1c03d427d83260ce203dc27d14e201ec641435d8a2a4dca042c5171d9501ee476807b125a09f4538808500f623b413e930b0e7a1ca42b880ef08e61c2428b84851d963aec25e84c11d563b34337869708d2224c47186c501da098c65242ff8e1e346a172c4c3009a132213ec2e506ba01ec13e8cef1f8a0c0c17f435d84fa0c1c476427d8ba201ec1ae844500f609f42e8861f205617122e8c07b04fa0d74384892d01de18642ce85ef0c3e171485b84c1083a2034511870f0f063e5c48a85030a0e0c4412d85e30bce135452489170b850d7603d827d0c3e23b439b84850b6e42dc764835d111a400c18f833b055e098c1158e81044619043388eb909763ba217fc3d11d4e293c3478a5884fb01ec2e8892d0ba2149c172807b0ae2187c3e68737090a11cc84a827d23aa3b2417f9065111a225474a90030fee0c7c19d82af04c608ac74089510446258475c86711aaa32d477445d185ca17bc34485d105ca1a24770872d0e8a01ec30c8473212a443c2eb852d0e12140c922877d04291d1603d873d81de0c4405e472d85ca1a244768ee08e0311cc077916907191b9e9468f748d9b1ad435484c88d931174345870085cb01ec172892d05ca01ec30f843e8c93107491144f783f6477a1ecc3651a450b9617284011f3a0b948f7887485cb02141728285118e3eac364830716063c9c57142e5810a0a14469887d118e21547d3807b1fd613dc3648b03083a11cc30d843907b218243de8f750e1e1e0c2838f97122a03e438482e504b608fc3668a4889ef021430f84f70a2e171476544f7964616a459444598c1235aa1d0cc09160a056455a42f5a4121a3203dc3a105ea19242db808508b2149c03d91d488b316dc29391d508e6066c3a2868d079a0a441c6801308b248942618e9719121d343ca407b8e1217fc20887b30ef61dd403d42f58e5a17bc37382f50c1213dc314472d85ea19241d085170c321c2420885ff0f661dec3ba825f08fa149c03d859b0f261a32373c2f50c920e8430c859d0e1217fc20887b30ef61dd412f847d22f601ee12f847d042a1864112830700f641f217ac2f50c920e8438485ff08221ecc904868d0d660f3414885570c9b3a842708e9685eb14a42ce864907421c242ff84110f661dec3ba825f08fa1cf417a4649810a17bc32486090d121cb43144649810a19342f783a10dce0c1c3aa86490c1218a446388c91f5620743a7464988e617bc30c841d101a1c3c952907d122a141c2f185e700f619223aac6e726161674304841d02d2249c43882848ea7167423993150c16106c1a292288e9f1d3c1f18adf1e4e2bf23a7cb4f1e4e2f5a326c0850c9a02fc1fa9209079a0a447094745a4120f341488ea68c9b4824326473d83361932373c0850dce4c3428b862d1192207439ccc0f07c62c72373c0850bde145c09389df16151b2e28b811c8d8f3aec766848b09323aac0268d46871b11cc30c838d03f604647fb43a18d9623b41d0446b809a46221d0c5270c3e1b1c39b85b704fb11cc764848506f642548ea83a11d2a1a9413e90d705ba1b9a17fc46b20aa11a40358e950d3a37ec17f8ef48b0713d42c1472d9192207453c8a430e5a299a39bca751dad1cce399873709164d2239bcebf094a3512399cea91d5e12646a1472583a22fc237bc8ed1dad1b9e131831e8d97021430f80bf0d920fd43e68e248d93187c3e68c8286bb15c4234846b0d4201bc1ae46c7879a0a4491b46c3a696013414c46938c321a4a1fac3f5148228c40ab8a6488c70ff42314681a00e1a046ab46c1833e0c8a359c3cd05223a7234fc40f03cd1a66305930e8d27246c2cd468d85220f3474d464d85220f3428b8e9a8c7f193469e42918c7e0a446124647a4120f3231fc29104fd06760ce819500590d76002858d1c9509fe56283bf180d095e5f383b915610216301827f039a187c0428527193a18fc12b859d1c4e134c26a819f08fa2e7432381fb1495095e042845b0d2609fc1ae85ef04ad13de34688d286bb13dc042c27f0d1209fc2f7869306ba021412bca6714960ff484440858c3e18fc3be877706ba1a4c13f85ef22fa1e0c1fd8603081e079c0f4816106ce161c34c8a6d033a0ea403b8257010a16642cb91c50b8a)) (q (ReplayFast.packedGroup 6 0x151c27182be87ab471437f87050c06456c65b861908b60fec2b640ef8f820cac5b3842905c900e6007850f187e003c066811d0a1e17bc0778609159a2d9c214832310362c7401c8cf1181d0c8e23986191f563e9c0fa81f301f205e4897891b0e1e4a4c2cd4039881a1114921881b1f5607d40f980f902f2065401c40ef987e1f043048323065603bc2138429168d0cae98591f516cd03be23987c10c3218a44068a23118e2324465870f0f063eac7d3881d102e44bc951816901f2178c2db81f50b362d7c56f81e302f2056494b80ee86472aac548842723ea4c2c172d22b101a03e43b9411d801e145c538800f0a1e30fc0898c7f08de0474066861b039e11cc0ca912f1236456c375872104ee19645f78c25163a303c5e59243039216f213bc40d03c21eba08ec00f019a143c28b85ef14e230fc0898c7f225e1c3c32c811c831b109c08ec7c10eaa0b92066c00f0a2a3142007c00f0f8e2fbc00787c7001e0f5456684250f82187c2e88619023a180c2098cb7238a456c34286ff1796273c52880cd0b3a16bc9858c3f0a4e067c3ba909504ee1b3409d912e819b471437f86ef196e1db420986030bde182c77d862702f2231c4648fab1132229c92780f9007230fc19580cd188904762f7860b0f820474313859d0b5e4c2c61f85270bfe40ac17490950d1a336c2b287931b8a067a08ec8c9103a179492140cd833e1c8400640398c3211cc897891b02e6166a007c5ef00720c8c066841b0c16047431588d310fa16cc5ee800f0be20334305862b11a621f4191841b023a2ec45d9400f801e00e406683230836182c31588c71f5607cc988817908b21e0c6ac870f01f2047430f87cd08b6187c8a88473216e190c7704039823a2ac2007c5ef0ae2047419180cd0836003c305862b118e23244698fab103a21f40f981ad1605003e20d860b12922a142f784590c564c4446388c911a63eac40e887d03e63e6c73384c50286019c0c6803901a6003a066c11d019a2d32191c11d17dd0b8e0e38322835b10047cd81ad1a1104762f783db08321ba4304862b11a621f46938771118e3eac22c87831ab21c3c06683f30ac64c4408e92cf01f20b8c0bc856109ad158e066856300f62d122b1c56316890fce304862b11a621f4693877126e62ddc08e8a7f07e60c3c5ea44d780f6135a1edc5ef07aa1094304862b118e3eac0f981790d3203e408e83db203631b438782e30f0629c42b0d1511d0e0c54728445388aa114c2b042498e420924396c19f0d831d0c69e400d839a180c6e28507001a11f4360470d8efa1ddc10a82248dd317bc56680cd15261d14305862b11a621f43b88aa90be30c4c03d4581a2622b4a2b1c30f167911367cc8b5a87ab03345b343878c1617bc31588c9103a231c7d581d91f86036c1ea869903e605ec0014257a04e30920f1cadf19e22d3a066c1e30f8e0e1c0f18257019a298a12bc61b0226113463f86091606095c2f88c1509890e1e0f187c7070d033690480cc870f0e1c0f1920900f603342f786090832135a1c3c61b089a078c20c838713d62bec30483ff0ac50e1e089861b089a078c4f585810e1217bc4ae8d5907fa1c3c58591770a0e04141c3847d04b516062c08b348d8b0ee45e041e397de078c362861f2412033452846c58d8a078c30d8113089a31fc3e085ef159a2c740e486e920561e1c40d8427184a2f2c607829d080e42fa374c5ef2616182498986268d8b078c2f2c07b062617420f1cbef03c648242f2462d8c061f348e28cb70d0a1c3432e86e91b8a2f6a2f2c0cd14e1078e39686c50c3611340f18b1d0c3611342f2811318fe0a441e6862d1ece16742d782e5187d078e30d844d03c62c722f2c5f10bca331c40e88c91e6d078e30d844d0e5a1b143c5862d0b3a16bc98581e3187d18b6989862c8e5b1b1455185ef0c1218ac46488cd103a20146638a8708de28b406680d90e591b1603d86c5163a0c4c3c5c5f107b51e1e6638cf117691dc620c8bb08e033f7c9664251880209422a2c5250a891b16074807a8cb74dcc58d45e5a6e62f222dec405064a208a1edd37318a10e3637c873a83c71c04815410d87fe40f2067c61b07be033c07280df021a07ec0ff40cf8c360f7c0f183db03f6043406741e38816059c0f142e588e6044c1c68cff05c9033603d85e50d8a16f45e580d90c122fbc4e78b67019a03cc6d840cd839e2b342f78619196e180c8e286850dde1bfc3c38c3f08e6033431388c90ee2226410a84ef099a1d82066c413039e1674985874f019a196a3c3c5af0a0217362f78801100a226446684ef0b9a189a3b8c8c923ee23322dec07b0f8e16f414288d310fa2aa47cc8bc08d8b01ec18e44d7a0460ffc52d40cf9f660fbc06790d485f7135c996423d8caa0bea02ac239129d014611e805500a2253a32ac0470ca9194630c874f2281179603d831d062e1d443a586c50ee203bc855828d00e60a4c9648651122a49142f280ec8ca311cc23e80b700920dd4328901d03c11dc61e6829100f60c743a8877101e61a3475084e51b551dc6362807b134d1b1603d831d0e96141c23e86190a12134c8bb875104b601ec18e874b0a0e3fa48978291079a1b147418e9b1d460b8c28b8a5e8e03149c0778701071a11cc3a387708f0347d4525433da3ba0cf23b9c70f225d1dc648a85668ed3295c526835d8bde) (ReplayFast.packedGroup 6 0x65629b890e823b182c06385ef032a0bfc03d84230c56047403d84292036104c3018fd9134e1c3c0d68ca085ff0654063800d05fe231c7d391d70e1e108428785150b022b42210c1950ded0e1e3929128866f2aa46638a8c85ff182c2f7800d0c5632b4314850f0b3a2b4408a833684930ffc9364195818e17c403d85ef05fe143c1248517032a28ba17fc60b0bde18ac469887d02d32aa43318acc823b234c43e88c9103a047466381298cc62a1a08eca27150604a455140c7823a179c063411d818e12cc0b482ff018e0034185807b068a036428b860b0bde1f1c5cc8d150a021ffc08e8c3e868b1f1c5e542ff818e05a451d42f38f3e3b4a12bc41d1761031e0638257068a188a12bc2ff0a2e23343f28805119222642f7838705e605a403d825716890e1e063825716ed0bfe12b816914950bce06c86f909de04c439d84cd05fd095e46380c702d2187c3e684d70e6d06b60648d18818f05a412b81ad039a05a403d800d119a234c402887d05e6180c2098fd91942031c5258387089a2d9a1c3c51706620e1c68a830b08422cda1c3c38716810bce0b482f303590cc6215905085e7231c7d58fa719361e0c8eb870f259e05e4301807b134e003430f845908b60cc436f82f288b301ec7ec8de923c64864209845902e90cc626490b700bd06b60b481ad04af18242f786290c56145c29441ad82d201ec464881d035a28e4198916315c506b6006825711922074469887d118e3eac31781ad061610ec1e18af484af05a4464881d00f6490a0b4c1690be212ca0b4c00d02d2095c31185ef1e6e143c2b68b6884af234c43e82570cb205a4226463da4f6253a210c43b077e2d4a1c3c667167d095e5b38169870e17bc30585f10cb2095c6568c3b18a210840b442578cb2182c4638fab204e234c43e82570cc618f45e042578cb2182c4638fab04ad19662f88387001a187c316c42b039a0c1431646518c0647145c382768ba30734209842b065e0fe4153904b0c060954129825b03c2015411c82d98e0a0b621c3c5f1070e12ce30f8d610ba10e1e2f8863d070e19442598344870f18f42f883870ca3188c46488d3103a21f4198841d17622d121c3c00d085618f430f85f1024a0b743e68345118e2324469881d10fa1794197902b06120e1c921841b08762ec41e18ae4870f0e1c321c3af06e50e1e66384c5179226cc5e18515070d188e30486228c7b0c1400645e586121792311ccad16ed12ce30588c709663eac58e8c81162117c6186800c8bcf1f1c5b345e587a63a9c2dec44b0b5f0f048434581822a44ba259c8c711923eac40e9027198e2f021a2c60b0bde18a43158345096515b608a8723225d15965628325157911663008fbf08b1158e3da8edc8ac3331c06e8f3a8a8f143c34745018b5e4db4280452d81b2035c57d43458c1247d41a245298a521e0434444d788e6017a109c655016d02360cd808d0425132630c805f195e11f429681ee85c70e2c26a85ff039a371423e847f033e0b8a259c50f0a2a316a23cd0711c050d162ce9315066e10a41a2405f9f4e3eac30c8779259e326c2f1805e88b31e6c68c4445a6321602211c5150a2e28d21f9c3b9226503be38f80ee87b7015c2f343d58f8e1162127c40f049d0f1620e83c487571f1423c439b8f8a1f22175c40d05d5063633d839a80df01bc0c64397881e1c9a1c5c1cd25e10da61b49276863715c418d418b84ea062a057c423015d0e2603d8270826f01cc09b432b88562772191c66f1b8d0b9620d889a831b1a941d540cd8b4a4262057c185071100e63078826801f104438487b2801b00e43e385ef001e145c2878039031a02bc172832b14ee2fd45b48323103a03342ce9319001a10d459188731f3606ec26240cda11203342008b22865702bc2f7800f0a2e00e4195819514950cae01c80af05ca06342f78195083a17bc5a6832b15c600343a98c8511a621f43b885f116890cae2f783a51e062d4c5a2892d0ea60cac5b742e5801e14542878c5b015e003c28a80390bde06545bb41698c16404c25985ab07fa318c22d8c1c815f0b940c6800f0a2e143c01c80af265e17bc089846f18fe2f845918bf5185a10041d28f03077247ec6098bcd125a4c62057c2e50bde003c28b8039015e01ec20e8a6314b618241ff8771204205a443940af8bde02ba172c00f0a2a143c62d85ef001e145428b803914fe044c63f912f083a1c3c86387551fe50636007850f031a2b4a0b4c59d1f4e05a20c6c5ef031a00e45498195883a0b948fa8752815f11cc20e8619022644bc282863d0e1e13540fd880d015e16743a484c8831b003c2878ad3071617bc007851700722ac451b8609083a044c63f8195225e1c3c38f8721031a1ef413b8929052235a21c5c00f0a2a2b72195c701190909461dc82508647182c49088291192326c8eb92cf249e18a43c1870f02f203e41cb42498a2e28b208ec429064500362098603039a3714124841323e2080400640ef8e421cb2066c4270c3e3d2c406922b019a0b0201cc00f0a1e00e461f40cd8e1e03e40bc87830a0e00341c54039823a003c01c8623065500e601c800f023a17bc56680cd01de471437f8603196e073438283d50ca2178c3048bef16ce109c191884b114a0f6c2db819f212a1e4c35943db8c06456c5e58c0f08062fbc14e91c50dde32dc3b68c4502b6))) (q (q (ReplayFast.packedGroup 6 0x234c43e841d1762296a08ec08b0bde06ec2d28c8511a621f420e8105023a2ec42f785a522fa1e345e0411d811606ec2f785a5190a234c43e841d176204140dd85ef023a4bec5a241bb820a031c045800d14f606ec0ec840b083a18242f7861f03b621cc43d8fab1f4e21c43de8c850e1e30dc1bc902708422dca0edc1db17a107660ec8875103a0cda0ecc1d903b70ffc29583c483b32ef41288af68377031c045800d03760b7c045841d001a40b20ddc1bb081617bc30f81d910f621c4642837902d607ac964877f05b10766127830d17f906ee20e85ef05fe06ec439887510f63e9c40e88711eea0834642878303b20f0c59789311db506ee1958bfd165e13141e181bb03b2076c3c186e6865710742f7917d190a1e0c464881d041a0cac2138bb115ed109e2628cc707862de217fc5ef049e21ec4388c85165e3c0c76d424f8ee22f420ecc32b17510416063808b0bde003412781050b4a45f43c681d901d229b20ecc5ef020a169464288c922fa1e3408e81d9084e29ac523851505fd109e2f785a522fa1e34213830517cd109e2f785a522fa1e3464288c903b2231c7d389c1097107664968b1103b230c2082ca7b062603a420e86090bde137c2ce844d10e621d443d8fab1f4e207443887bd195a109c3878c35165a1dfc2ff90271f362dc40a98113020a15a2226c5ef089a14549b9847a89bf321446388d31f4e21f422689c108f70c145f1825115fd113661a82511659093e063808b0bde003422685a5023a321446388d31f4e21f423d84df039a3f1428080e9049e349c3b4450196ee27045a644df8bde11342d28c851192231c7d384db1382169430f87cd205616fc6908fc5160607645fc44db8bde169464288c90973187c3e68b3520560764631447b8bde169464288d310fa047423d80e91496093c6938a5888f724b42f785a5190a232440e831314f24b34521444d889a29ea213c6090bde109a226c31305be17bc25c847b065e1824693844d124e21c465685e1174e1dfc9ad44b9990a231c7d3844d08f7349c5d4830317f911364e08c68884f321465685e085bf18242f7887b10e232140f1ccad0e8106be79980ec818f022c063828511a621f4333800d024a09c42f7851707aa1e34603828511a621f433388c9103a458c2f78517001a049413880391616143c5a940c78116003406381af14ce078c2f785a5190a234c43e841d0bde307428a93731762349c5ee8bbb06062e2a0f1c5a50bde3214469887d083a0c4c5d88bba835f3064063c41d0c1217bc1df83fd0cce0b7c43d85a510e229ec6568c690bde1824333887b10e218ac1fe83bf10c621cc7d38f750d3632b443a885b083a0b7c2d585a50e1e21f41d2861f165e28441bc841306263b6c2108b7303960b940bd81af018e078c194875925ed108697d81132346418492441e390c61a6c0e5898705ca1e3c0bd890b1222149447785d3099e13741d3871c818f1bd437d84db10d61d6c2a2408b801a031c13885a50c3e022c0f187cd205611ea0f1c08b0842003406382710b4a17bc30f87cd14e2145c14288c9103a1e1c226881d0bde047426f81e28117031c21084b90aaa022c00682710c12187c65e83fb0b7e2f2c28b8285119a201468a80d90b4a17bc5cc86610a0202244598c3e8117003406382710aaa1084304808b050a2334402851701f72f2c68a830b1731022e6078285119a20144648fdd0a2e16942f78bcb13f62fbc06c8d150806109c7a5829d1732203415f82b9026a47fc28087850f121c6437d821d011603ec61f854f0a7a1b5c68b854d064e4ba225cc421018e18242f7800d04e2169499041758baa05d200bc42d002d108600680c704e2155414288c71f4e325425c8c25001a17bc28784208aab031c538450f885a084226fc5ef0cb6143a25cc4b9018e187c3e68c8314e112e600680c704e217bc30485a50c3e18a4464881d14e2145c39c892d0971108621082708423180c90c821123c5113665b855d23c511063c6857e87c332f425c438d99ee432c87542ff9fd60bfa0ecc8a7103a16942f7852102b2076490a84df0a810bfe535937314b908365d78cc715fd031e17f80c70bde003430483e10882113428a820d0b4a18944638fa7138232542f8420d8b96145430485ef0c3e270438b8925124e1f94438838d0c4a2f14660820c889b30ec6248c950f1a27640c28923181a1f8c65e8fc71885110630485ef0882145422685a5023a18945aa92ab118d11365b08555183d0f8600692fb0bde113215dc4030782086430282bb01a20f8431e444196ca047462442ff88820bfc06385a50c0e17bc31488c71f4e325497d8c23138217c67f58bde8883031c2f7800d0c1231242f88b1685ff003430480c70bde188c08e82ff16ca110428a937316820c145a346238c1217bc17f8c490be3110428a9373178a0c145f54337866e2cba2b6cfd92432132406f8197022114a67a48c248a1f3fac57e4459a43241bc8f140c7861a003406392ff08b203a42f78c4b0c1218a44638fa7192a3094264cfd901be478c2098603039a10b41bf826f038e09ac0a486ff0c7d11662f7800d089b312c210c11d16cd0cde6638bd085ff2c5c56f811d8852496a063c5ef001a182497f8629119220741899242801b00347f580c7023a2a4a094c129150506b640e8336823b04743e380c71599) (ReplayFast.packedGroup 6 0xadc15888f486eb08d47364345853a1dc492892d4866f0ee417f42eb877e3f3401c420b98d62f4c919820b092e2cca105d23307fe082c85782eb18722dd417f846f18cd0b7e30180cd06fe027c16f420b85d6082a086c3ff02190bae6358bd3066e48cc3e6803306ea42bc175841b07fe46045d88f7310e60d1481583bd09ae17149418f6b06120f421dec98718650d165848345182d0dd66358bd3066e48cc3e682eb083600cc24b8bb110e63eac63b83750c5a2cca1bac42b182e2cac206832f06e90cde91987cd05d6106c01983bd20562f4c1ff8bb110e63eac63b833709ae17149418ee0866f0cdc5fd43bd97b22ee4137c3ff04dd0dd60e6904b0ca10bae175803306761f3491985e480a3104c30191c900a10bae20d803305d60d4e2fb83f085d700cc919885d06760bac580834517f50bae1fe833b03da0cdc1a282eb16610d163e681cd0c0607d48e28cb71b8a4be219bc26f18c90026004854a866b3ee41a9432b821e00b217fc41d0795000e0e5800284174bec5ba41f58f9a0b7a0eec5f703b9000e20087c5083a131443a820b0005050e3088b3308020eac5ff40038c2210042fb841d098a35c4172920b10e6036c0a18fab000607d2175caf9075618445a18cab15c10b7e8e28f45196d0ad61519146854f0dd43cf8d24849f1e34562423988e624544e8421ba15a04fa094c519025104368e39251021908367ec86ef01a24b4a100c201076e3ffa100ca97077a2aca0efc3b7158906e62da8434835b1074852403395b646b401941879ca203e491a416987620c94166411b81b21be408d884c8207142428384d508ee08e2019cadb00662b740818acc8253343c08dc5c711ed040e55481030236077c558411b8206080437c8fd901a20e9c5584103959a046c08182010aea2a4c0b48aa9146e21cc43a88790df2146406c8fab1f4e3f7444c88050fca1cfc15e84ed026a4b3c64d86950ce2129413a88e513a9040e2ba84131fb2080454980d1024a073416e816912b62aa443988750df23eac7ee92d3057a4b3c927829b053e019c08187fb06122a7c302821b157a14dc19881871589046e08d8201083a0b7a08dc2012172046c09481ad10e904a620d935f0251046e54081b9151d00ce56e8acd041a046c01991db0f82462c2088ab1049e28dc28c82a7153e2a4c1db84b11589093e7d48a36841b2b3401991db049e2ac4546840107d60eac3068ad882372b740198acd0402104408d918b041a28dc28c8ab1054e2a4c2588ac505220c6c11b8270854f1c5c8c58411087621cc43a88791f4e216c3f2928b0e7609c43778d3d0eda2a4c258823723c62af42b2857684ab03e48d7420d8236462c1008a371f522ac2055c77702c20734055853109a617a208dc201061e0a9a019cadd06060bfc1758acd000e2a4c2088201054207340f0841d0c22046c195842b1f8a083480b82b5157a10ec1fe887305ca00cc0bc825504a616640dd85870c6a194a195ca9f158a062463d827110e6017c2b78473047a1b848a242ffa3160bae8ed83050f823fac549842905bf2b345469223146d0b6679982da84d71044385867f0f65093e3e0824f15a61444153830f0dc20b62127c7c106060c14370824f04d60b6676686bf153d0a9e5588acd151a05dc51b42859ef63e3c2518d8884df18441d5426b958e2a243248a2e83c30f4c19883d0815707340f0877702c211d43688531098e17a40558534849f144428c8a2e841b0a842158334840b0ad456642018f8a2b320f5cf5d1bb2138c7b341df99562a320ddcc9d038e466c0164197823e0802088cde925a20682085cc95030a1102084c0e90ad900e61df83fd0865008e01c87c7004503ee1ff935080ab206c02a881e8047008c259803881cb0a441e68e38819b0dfc0ef810904020e7c0e383e701ca09bc0cb919880ab22a40e484d88047033401c800d03d6042c1a28c4b25fe1f048e286ef196e180c0e685ef0c3e18240888a510a2e036431385cd11923f7444c84ef099a18742f4876101f640ac2988023003a37a402a40fb81b2303c20180fb238e2fba088cfd924320c6c06f8c25032e0444264410b801a00e43e081eb196e1db48e287050bde187c2f392ff1896060c214936b1df6151c4148517187e229c538810b0b7e06ec622877718fa08542b1410ba38a1bfc3828cb70eea067c10a92b30216043c09c839e83d707ac0068039019a1f042f78609189616949218b1d0c3a206c40f881d0392217c40b88a91192189c28b8a710226081481584d9188908166078157015e3094216820502f207042d78315173107ae0068039019a312c2f3936b21ce490a066c00d0072312c3e0915b0bfe4d4c3b68709238a181c2f78b1d188a07240ac886f019a150c26e92d91155076e28a91ec83b304e47ec41bb981e4bac622416b801a09c208ec32f02d607ac83683c705d5041630f85de818f0a9c198409f9fb2037c135408b865e0f1c115836f21b2332a01cc00d018e041401c812504e2169428b861f07c100e60458105050a232440e91630bde145c1418afb011604140928285119220748b1800d04e217bc28b83d50f1a2c440458105024a0a14464881d22c6003413885ef0a2e00e4063832f013e2b8c50f8b02813f0a14464881d22c6234c43e85ef013e349c26d831115e904160458105037604742f785a5190a)) (q (ReplayFast.packedGroup 6 0x28a2124c20d15522a4c1248a3684ef0ff47ce4235841a061a0edc3b103b5082e13b8b2e83cb0a7496e41e380ea06820edc3fd24ad074e845823503c906460ab815b1629061e0118acd030e074c082860b001a008c2f7820b03b62ae455d8cad118e0c141a281911541076e2f78187001a008c1fe81e303b62b5a0f1c3fd0bde061c214860b03c60d1481041e38bde231c0f1420b861a074e0c384290046082c2198427020a061c2f7835106ba0de41fe9089068a074a105c023159a061c21481050396003401183b7155a2ae44ac83fd0bde47b41898aa50ee20a7410588731f563e9c434862f249e3dd48eb8329064e019c1c443b7830e008c2f7835107e20eda0c3c3a5004600340c3443395560d745654427801a008c556835d15ad061e97d8242807f3eac7d3803f249e061c8eb432b81c20caa031c03500c50b6679c82d885cf10641734423883610ca085c60d0215057e207815e8843108c019408d885a023220fc44525050ad61a88bd881c3038415a41d18c32170a0afc1cd02bd05260e8814881bb167406e408181024062078c71701e1101e6228451187d0fde02c84c682c7058c4cd43f187fe1dc4844834510e50f866638bca878b17bc365438981fe1a6c38c85c886d70c245d643459f563e9c1b592ce8417082c272834486fb404421e42c1863630c213bc78d1621082e3b892510415093e30191c50dfe09da0e9c873087106461ff9088818f074c0634105820a0cec0c88305067606440828023049e0c1c3b3424f86760644082861f049e3f1491e8cee849f04141c4802307890416082820d80461f1c5664105849e0834082424f820a008c19d819106fa00342cf8acd22be17bc20e8a93049e17444068a2324561d7c160424f801a17bc511824f15b1099e21582530759078e303800d03c5090e1e28ad880c7018c1338e0504850f5678984c1045d0f2e2528eac878b15c43cc824f000901de03b80b4877b165c2c9437d86763fac0c84375880e15820f1c1e30c5106460c887c70322008c082837d06a201ec54983bd03122b14496811d06ea2a321dec5710b3e2b542f690891a1a0ffc51b83b786262aa2082c37d0ae2187c2598104874b008c549437d801a008c56c437980462aea16fc799059714a4002407b80f606460118acc80f70bf403d835081d32ff418d8be6819f06440b2407b80f60b7c06780e90596182420083ab00462b7216fc313019d082e1ff8f20819f1f1c30f820b06f21f34815837d019e0b7c0118ad90b3e16fc56287990f1a3e521bec60922ba0eac59a43798416182420083ab03aa10640118a8b03b9082e1ba8023001a2aa45468ad907fe15b4562820b062a2a7a1bac0231e062aa203dc07b06a3008c558407b80f60bf60118abc80f701ec042c023146d01ee3e382fd00f6187c0428105887e1f3408240858c3e24b42df859f01090bf63e38419001a09c430380230bb62aa2165c0231519082e1db82fe8287106c72740fb864a107c974886081b7036c06ec0dd095a0a1206ec49b094e12a46bd40db9b26361a03ec13b22d6141a02ac055060a0154189820b059640ac06d803300aa03a403e837d01b901f606d820b059640ac02a807d01d200cc07d920906fa43f459985bf06a231847b5815906ce38d207dc07d05960154105841112860b1c3d640dda1fa050c07d841f01ba313a0a1cbed16022fdc5f2895481f730845f280fa80fb01f406d82fd00aa0f441658ea706260df207dcb0f12aa30ba06dc30f00a901f602a830500f9029620083aa80fb01541898033059603ec105902b065e01541be830f21fa0dd40a180a507de33bc02a90cd058e01f2052cea719de082c02a832f00661044971838f22c20e4c0028e4b02fe05ec19d8411014a1eb41b383651c4a0b6c0d5813d1aa9029674a8209055e0b4428e8e8101b6034c29b8539108220ec0368951014a4d0c65a8eb882872c640a18b3085970b2c3e6437596c62b845b6841d12a90d4e008816e8417082c182805485b3402c16c42eb864a0baa1a8d0c506f10cd6385877b1a790b2e18980548417313c019805518362ffc20c80e906a62cca084c5f7074903ee074805481bb2ccc4aa8c6080ab2f4c62780fb066a0424019841d00aa42bc06e9181166503768158c6108de1e6495c8c670b7e27342d08f6880ab00cc08480fb066a1034105856d12862ccc66380dd2412207c454881b066a40ac63081590bee0724206820b18ce16fc30685210b42150c02a886d0eda13343d6861d23820b2c6ee410981f604243e0841d25fa2cca084c33504160424067837e81f7313c07d820b061a2ffa106cca9205503ee1058033041a0d4418a90fd01f621d440e837486a3082c19a8cb70efa1ddc18a90fd078a2dd407d88731f560ef2106c41d0f822ec443a881d06ea00cc1058335083a083469e877d0eee0d441e2c603042a47c404f43518f822ec44398fab077a2dd2106c41d0f822ec443a8fdd053a083219acc4f066a0f141e990fd15b62f4c60d8b3306a22eaa19ac3c50416107487e89ed23c62f4c0a9876d07fe10cc7e5833518350f1618a820a877b0db46334361970e0d82078c29d01e203e48f4884c86ff1e6495c800486eb331c599420b8416313a158c41707fe10cc43a81c902ae0c94158435182ae08641ba8e12869f1ddc1fb42b190b620740eb834f06a2) (q (ReplayFast.packedGroup 6 0x401a0c8c4bb235101860c8803318e210541f283ed060a4bec187923b239a044c28080e106260f4402a918b074227e403080d1027a039c16782d503f61e640ee820b1ee20f4431980a71aae07ac9648ae715de276457441eb87420f4407b82cb0711029e8d4826b014d0186189805513f20c3c97d803303220e848c583d118e210541f783e507da0c1491d91cd02261404070813f22ae07ac16f85b50b1607ec1f585470092012c37082db05961e7c224815d04e601848bf8511069a30721d0c3c307722e4216fc7990a8a082c0ee8e970437138c74d4191a4764bec280830f03220b7c10d8ce70b6a015210dc113247601542dd821a85bf4bec91d80e105bd064697d923b01c2064416fc0e703f60b7a165c3d106dd06461658033022648ec97d850101c20c3c0fd8055231616e4194854707a204fc8df819100960a9c1d045478a0248ec07081fb18e20fbc1f292fb061e044c2dc832907a204fc8df82d900960a9c1488e311b3a138c71942cb822648ec97d850106260c3c1828ce7027e42b425b8507218e0b2a2a2cf651bae138c7ad450186260c3c18290fb0a0114e65d4831b172114d616782d101d902965cd8b9316722bac5be860f014914c620892bf051513fe20887030c8913665b28b6116ba2d1c288860d1a1d132651e80ec88ab176472f414f880213fa07dc3cb01f6115461d83b90a6215c40d18b3516ee0db441580e5102e0c9c65e8153029e318a22ac0fb166a2ddc1b68fab10e6106c8f18153037e318c08e8039183906fe1b6882b0fc6205c41488a70306183c29085a11f8e17cc2a0857d108e06fc3c4845108aa0f0c8234447983a056c59340fb94fe4bec53f83cb088e30ec59a8185077229fc85c918b0ae21e646008c6317aa32f43c68c1d079a341407d408b8812022a223c5a10a422cd41e592fb1876111c08542ff8bf6465a03fcc3f25f61f1403f8ad3185a0ee462b82ff07ae22e203fcad3056617ec91d819300fe30fc3e292fb07e610642648875103a424c26c83b91646255462a44d9961a4b34613407fa43201fa264cc2d0f8a0944591446f8bf618da1f9c3f321724bec074443d8c2e420a1f9c3f32172424c5fc43f3a1722ac421e84c909b211bc1f94329865218ea1f9d23b02f2482485c85fb13a20fcc581446f899211bc26cd0b917f90fce2008bf517ce16b41f944c9887a00cc3e285a10a42042c85c92fb17cd10f685c8bee867f168419f434b8b720d2a19fc3bf02b6211a192c157067e0c92040cc4d01023c4a15ac3f109b210f42648095004e0ad40ab83c10483384c6a081a7048114c60c1818516b114ae6588c75035632fa192c32502ae4b6a292c463002e0efc28ec16b0a2f009c28ac05500f5140602a831e8703015c23240a78db64104959400187021d64483878f0002244c42480a6801b00345924055801a0152019c00d00650c06006830089d300348574027801a009a26fc00d1fcd13760068be489b7003453444d9801a2982264c00d155d13160068b0e897f003460244b9801a30a2259c00d184112b60068b56895300345a844a3801a2d8a241c00d177111ee0068c0a88c7003456d4457801a2efa226c00d1685112e0068bc6888b003454e4441801a2e9221fc00d171110f60068b7e8873003459d4435801a2e52219c00d1631109e0068b088843003457843f1801a2c021eec00d17d90f2e0068c6a878b1b8c7eb43b78be613a21a5c61106950e961e9844b071311247094083810601d4263437f9d8a3aa43b28e1686f3386470e84911c2d0d7676987651c310d462dd8f328653184c91d81130b5218e2169c401227a4b32062c0790905028e0068b3280cb350474f84ab1d35014e6a08e6d006a098c74186a500ca3a5c02980a31bd5014e7368d411d361a9401a849320aa411c4468125025a400c6d58053018a332475086751e35028e25f8e9a80cb098c1698deb0d4a4c7c246867b00ca00d43f68833110225840518641044e115c06c82af02b636ac1948e1285a7123433d8065006a0d4422b82d30fda20cc4b080a31e56190411381251b560abc0ad8de91c26013c51242d3891a0b4a1a8c6a526550ca60279268864f17f468e42858f8a125a015c5730056001206ec00d235a015206dc0db01ba0f2c142849f1f050bf60068bc721da302a159c00d18b10a0e9388ac282c70ff40b1420d801a083213bc00d06fd09360068baa8493003461c4243801a2f4a11ac7c5083a0932106d15b060107d60068b74830f00340138a7c82d7003460d415fa35e13cc1f28fbe824f00349a34105801a2ffa042c00d18c101ee0068a7c802f313c006c10505fa08d4006801702d608342b882b30ff9003611a816b002e00342d28a8c802f08340c38016804716fc70d4017841a01ec159820d004618242f7862911a621f400b8a2c80f7003401185ef150e10741fe8609041a408200bc20d04ed00360118acd06a2003403d85ef0a2e0a0c1838aa8801b0d440928421159a041403d800d02be005c04285ef024d02161938aba802f10ac00b808482bf2b3430f87cd238a0d440928fd905aa0922042c61f0f9a32dc0fa92070542057a006c00d048501ee0118ab1004602141a8807b0c1217bc1948acc86a308d451b43298a2e08342314085846a0e94011808506522ac21a2c38b04e10ca610683c4864f08340118aa107ba) (ReplayFast.packedGroup 6 0x145c30d81cf0caa083c38d852f0e4a074426989ed24e210b40468311029105ce28a820b024e084c23986030826145c63f8693225e49c436081728427082c28a812713da107c2e2820b0066149428a81250a2e481c10d920924e2088c0cc82b3012e084c6b742238066082c2928515024a186c64383bd047a3fa46b78e61012e12e210dc5170c8d082e10581270a29082e105851c83cb12cc1ee81e50895082e00b80330a2a049428b8feb241213740ed84c507e2082c1888afb01e605a406c8c8e84170fc426283c90842077612c83b283b7035c0a741bd824e01ea0dac16b154e0212087c5f5021d06be8b184c4821f1004087419187620ff40ed8cd11d063a8c43982e125b9043e7e7846c81cf0e6c00140e18786050a053cf6d1ec213946ea40a587863142040c7c518b501b62eb85dc80cb1aec12d406184022afc55a403b87ca461201bc033006e192c01d830f07a601548c5820b00c2140418983050b7a01b42dd808100ca0974864801d002205bc2b540658dc216f41e9914500ca2e82040c3d3010101b601b803b061e0f4c10580610a020c4c182806d010304ec39e80e120e2141a036c06d007601548c5830f01ce02fc2de80370c960f4c182856b21924512036c03b00aa462c18780e7017e16f401b864b07a6140418983050dc21304341856b21923c4a026c5fb04d500de01d830f07a601548c5820b00c214041898305006e1b8426086db248216ec2dc86a900660ea4073839d010100de01d830f07a601548c58501024a013405380330b7a0294263803700da3a5c74c8d410a660e32052c30f0076015401985bd060a0c4c2808061231601341e98e51021e16ec2da914500ca02945cf410f8b7a0f4c05f80e70ad6355c2c5839d0475039e05f83a4814f0c3c280806100aa462c01d804d07a600cc05385bd0b7616e405f8465073a15aa053c3d300663c7422e84610b7a15ac2da839c809b04f4053804d097a1182070c4b722d601e41d480bb0b160e72053c0330b7a0f4c03ece97043636aa036c0330b7a0f4c74f4037817e1ccc0ae8e151c3a34cc70b80370d2e411c13a81af1c1d00ee01d807d00da0b14076406d8626082c02a81bd046600ec070807d0066140431987c1065e102419d918b061e0abc16d80d1027a04e40738367021e0e3c8b083f9000a10541c980a712da059403686f115e607745cb41659c8a0b2c6a6406d80da39cc2708e6e80db19d41118833106e3eec47486fd02ca3a1c0368e3e82cb138439a8eae82a311fc23b85c0821f1eac662852a81cf102414540e188120d94145407d80aa14040f580550a0208cc319820b065e102403e80e701c20ddc2ab8d5c81c3156481a407d80761024189830505b60a940b28265041606f40b28399061e1404119819100760dec157807d01c23bac73d8ee51d1e353c335809c81c314040b2803b027e043c0da815101c106d62c484af19d1054602a813f021e082c0de816507320c3c2808233032225b403091090076102416d82a50066185409285030bc606d40a88367051506d619d82af005e08c402b8557036a09a43648691090a411c1148ec082cb00ec20482db054a0fbc18785010466064402a8033037a18cc105833b00c20abc96487b304b61b241b390431aba12142dc8475002200bc1ce83ad216603840b2826904523914165c1ab1c3d09a672181ab1c3908a6372866b01ee1bf447388eb20760bc487c82291ce1059672381ab1c4103de39a872b1da103866948d4d09ca351a01dc2d104160cbc20480550a0200ec2dd85b501c23c74895837681c3140402a803b0b6a16ec01982d1058e0b543778313037a08cc3e080f704160cbc20480610b3a03841828cd7071e0fe43cf833307260ddc2cc816502a605b4016832b090204fc28380890e1e071440a88171f4e21dc21d91d709b100ee16382d50466082c19784090f3e0d4401d8cd707f100ee16882330f3e1024105832f06a200f40de833b055e0e441ca800500763a447358e850eb235e44a8403d807a39f433b8e6e807b19ec33c8eb4807708cc10581bd072a00141c9805523160b44204832f0f3e0ddc88b835105aa140419d837b061e0abc1a4813b059644b425b84850b7200f41a68269106608a44a8803b1b5909a67dd903b00da41541348ebe869b38fc71d84e31b410d261a4907f1ce50d2635182d71a52350c2718d468467476c02a41bd81ee082c02a83711d423a6c19784090a624b240d784e1171e224207bc20b065e102402a918b0a020ebc1b891db0a624b240d78891069206f40769117061e0c14073813901ee0d341d441bd86264b248c584091122445c19785310c66185418782330702096c89284d309fe1c940de43818f261abc35a85c1256604ec263437184160cbc204805505a20dc43cf91da86a33ccc1bb8687070108ce1199110869b394485d420b80aa00cc2808313061e082c1e885390b722e641d08e9b174214445d642df87422e62105c30f062614041829279041642c416f83d10b820f540d7c2cf05a206ba16fc5b90dc20f4411782cf05a20b7a105c30f0a02082c16583d1060a49e4117820b0a020c3c182927907a204f4165834d097a13221a6c22f147a0b7e80380ec859713048d4420b861e0f44182927904163c4a139c3c307763092105c30f0a020c1493c83d10a6a06446ab81eb86a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2049658c2d0566106c94091911f5632345e64001839a18542fd823702320e1c19c8f0f09f20002072c7991cc6001206acc9514f5017e394823480b71dfc98d40258c220092006c00d08c5006e00d847b0802109a00dc3fd080a10ca006c51500360f2c072800d0c06017c00b805b077e009c02a83cd134e37aa02dc02702990036072801b0796009c006805b01aa109c24184bf0772465206ac3cb00b603cc262845701aa10740a740f38796016c02a811f15f60efc01380f301b236ac64783c90616052208fc3cb00b60efc158824280b7009c259844b086611ec20181c901aa055c19281d705fa206c18581e4801b009c02a800d096610cc23d83b502ae0c441e4805b08690036013814d004e01541df8311060e0f2487b84dd056a08fc01c8875103a216c006874b04ee064404684ac801b4d4c8ad876d0bfe06bc006814a80bf003c106876d0f82017c25184ad09be478c01381530952052c7e585b281cb006c1e580e50252047c09080270951047e3848129238a1f0469e80f906761db48f1811f02a6128c0b184ac8253009c1e6802700aa0c4418382b5029a09dc04684ad03ba10e2072c01b01ca009c27483cd0251053602f84a8829305a415883f08253015407c80f31e2103961e589ed0eda0394090c0f9004e047e13b8119a432186c0c7845903fd039622684a3095a137c1ff91e3004e054c17584a880bf023413b401b80aa017c124818103da0f2c0c3852501ca0f3484e816b00de028c9aa91e300363fd2037c1d502ae15ea02fc1ed0f82015403784b309b6137c0138291079a12fc13b85b310e621d440e805f09ae0acc0d78097047a3502037c7c1002e01ec013816b07fa261a02dc0950481015e89a8c3a807717ec02a40198a0e000601d802f00220004216842f082a0f941f6808d0066186c2b8811303f208e402b805b0b6a2454281909103ce178c2cd86b70dc6117400c92cb02320484131811f1c26382470b8e151c220f34037833b045a20cc707867b044d047e01992cb0dc611740ae822d023e0ddc759879f235a3ac43978196824302f41e8856a823f098c11683770f3e0d0434886a9023e3b0c75f8e710e620c8a08fc469111a06342708e788233386475d8ed11d563a6c0ae869d08d20f44116888d04c606347394019922a079c0898033003246b41e285130d8d006648a909102921f0400c8a4312aa29e202dc00103f23fea02bc00103f23fec046800107ca00ec027902900ae012411c81f9022610b421784150066186c2da89150a0642442f187c10b361b8c8d68fd70e664b2c090805b032e2fa458985190e2e3782032ca7f0f8a29c201dc00107da046401d80648233023430d850d09aa0d7a01dc001085a0f94046861b022604640fc820f0a5e2e742cd85b500760f7c2fe8283194100ee30d800103f2083c297859b085a02345ce86e3023e10bc11c8f1d0b6a044c05b84150066417405f85fb235a3f5c399909125961f04090831d063e065c115803b0dde016c5f48b130251048651f8a7305a629ba032c11909ee083a000c00100ca0232065c0f306fa36c2032cc711fd60fa41f381cf25c646b418e4053983a055c223404188ba402c7da400190ae066c000808d0066186c28389150a063e5c0898119024211540658053047205f4849804100ca02f419e83d102e61ccc78e8f230d920534224837882e70b0c0a68ba080cb023400088570336064c0cc861b1f2e141c11c891502fa424c02087c10242032c089811900a6083c0b981d10336245430d8f970a0e0484065808d0a0611542c682c7050201941e641d1858e0c448e78a7f0d8607420b9c3af00660c4414892cb24ca05cc88e87328083141c0898121019600cc8d482c322020a5c14a804102924b2c28980971a8d07465908c3d02ee2fca0cbcc2b164230f4629841705a505f6848808c80a717f413c8ca08083014c74c4019808229c2000cfeb011a073c1fc80190472000487d85b524ca402c1ac828a80b710744108b2280832c742858c44800300640e783f905f202348d682390c364ac42798c71128626042fd85712066424c8dd8f970b1a000402d80410a26144453f4041800a0c7c131804106ae05c488e9326808300bc19d8263045a01041ac879f0c99010601e817d1cde39c473e86a108d240ec7078881008105f61bf82270d42254c419405b87f2016c74d8eab07a20d541ab835904c60d74739405b9e5a00cc0cb805b017a0a5c1498d7480b700bc19d87330dc2098c02d822d01e639cc157826b044205f441986910d5a40ec0e88d7f24d635920e8c09108e23aea0cbc357223a3d5c7af848d1ad90006019827302924b2c04b851302e60da44dc911d1ce649143998d911afe363c46086a1000235920b9c03302924b2c2898097075e351c950804b054e0c720a6c2630aa5052653883b914d900660e783f9029202342fd861b241213cc8d6819302e61d8c327865d003105260cb808d1302186c0a480bf2322215c0cd814d02e60a441e682f50c9e16442dc82d90db20a6413d41978c36195c2798173833609f20a4c5b5132a05348bd408d84160234171814902e61f34077850682e7082c0468413032d052604681cf0e9e13541058515024a4d54180408d811a082c28b8458811b14541058127042611cc1fd83f702e6145410581270426470c3018413024a) (ReplayFast.packedGroup 6 0x23402a91830bfa00dc059921908263f648f1813d01be051c0fd8dcb04b102ce90480cd0b8101a602a861703a100b67038ce701e9007e02a861721023fac0cb8055087a006430b83eb166a17f4046898108b2478c1fd809f01060a3c12d4019803201544fc803325f600b40dd80370e2e007c362806917a20cdc1eb87be80d300dc97d801f17810066394805507d6006200fc0550e5227e430b846f00664bec0168feb032e098c0dd81ed024a0ffc00583b904fe1be424b801f1622006465e85c0803f015405983eb01e2183461b400b87fe0a7438b8419050e21cc43a8fa710aa0e147ee87b919f2007c17386a30b9e01a410491490fb22104421875d2146040400580c3065a043415c821f0de614fa046c055235e26c409c835a805b0974394811f027e006602a923b032602348498c7107ca044c7f581970c2e11bc2c586330032141402081dd09aa00b408d413f84ba1ca463883e507da4bec089923b1fd6065c0a6813f05260a3445d836f0a521e641488ea4823f1ca402a92fb022648ec7f581970166047c09f814d806e053470380f484bb01548c185fd1fd61ca40cb8617006e478c90c8fd903b2104c4c0813d0512037c8d781fb028e372c12c843d22520fec2638e2904b70a540558fa484b317041ed855b023648e4145425782fa08ec04d8d8b1b122e1c36e421b8472351a0a2d00b0436025c04d83f5089200dc12b8145062a48c402942578136112404b83f502fa0c54029421b88ba192c22f801113b607f411a817d07ea014c18a830d08920f4c12e8680828b051457d41fd93b6351a0fccf911f0e1bb47344115822a36520aec15d163906f60ef821a82af07e40ab8eaf03ca3afa0abc229041e3aa20a4c1570291041608281bd0a4a486428b8d3d08260c2c1e98ea11d3613848318e9683f33aec75581f91d9905d6150842b1f8a05d208bc30703fa045c3b5411f8b720f3a030c061023e2e341da8b84823f2afc08f42559f023e341008d9084733b3411c8eaa849736140f28d8e84931e345c8424387fa10c20d9cd411d3a06cc71c41159b12139469740998132025c22240e1878e41a2001c30d0006314401b830d00062f5420e830d011f4bf459a4003806e000c5e5840d0df20c245cc8b1d011e0cc414d8374800710340018037061a0c2424b86f907fe0cbc215841d15ea023c825833105de03840be86e1048608ec7c988fd0f5227d443e83af050d038608a8feb15c644bc01980e1165d000e197842b1fd60b7401b812515f62d14200800310e64ca2001c6430005090e0be823b0e7d050e2208143087108fe78990b5211908de3f4843a8127024c75f8ed903d23aba0efc1df045208dc76541df9d5a077c755421b9db23abc0cc8ecc8127024c10d82371d51024e75e81f91d59017e049805e84771afc02f4239894a017a11bc4a100bd026604c805e846b144c02f42318a36017a116c49f00bd08a624e805e8123024402f42238b4e017a110c49900bd086e24a805e8427124c02f420f8922017a105c48f00bd0806246805e83f3122c02f41e98912017a0f2c48700bd0786255805e83bf129c02f41dd8e8e11e2038c6a500e1075e3e28256811b0ca404641d1a10201520e4c03b04b506ee1f98054835f00ec92240ab807602aa038c071245a092a0d4c3c3077e0ee45c140618402018454c419d8bfa44e402488f0833731a46258b2f050a2f4200ec01d06a5066624d805e832f0c6401b831e832b16b402f4191a4de0dbc448921f035102b6394800c805700ac7204097812e017a016c0ad015200b205dc015003a02ea0b6c6b90d5a046a06dc0db0996017a02dc16d00b506363e28b6682fb144402f417398c6056459a4169814a2eb20b1cc1d077e31420aec1591889053e23a92b30d4e046a0a6c011002a25dc0d0403b807617ec0c3414b812a09320a4c02702d505160ab8159176d04a62d08c448243048413981df1599048616f8a9e8137026c02f411b898e1ccc02f41198e52143c00640e588a2017a010c335193a18040e68271068a149c1718dc50c3213540ce859b004206ea071c4672099031e38682fe81730bcc7674081818e4b9a033c41d0b6621cc7d383bf0c22217464d806705c901fe18f8007064100d615e82bf006a0a7c0ca406782f21e0c018827080bf0acc5018c3f083a020402f8a7700fe2da40e5861101722f341ff811918b60eac24b8bb10df22fd4591887310ea045430a91d123c63f647d58fa71fba034406f924f259e475c64d92d302f2019c38787150e221e0c14f8509099a038c62a85b5038e17ac07240e3913217cc42c84f1028a148c22940b980fe2da4308805f14ee30fc159918b1646100405c8bf50756464462d40b980be0c1453b407f80be29dc159807f0172316a02fcc3f0102107402f92231645017e159805f235a316a02fcc3f01c6017c5b440e3987e02047f58bf501c62f341ff811a81c70acc61f8ad30bfa020420781e90962034428c80e52596201c0718254823f0eec60140f381e60f0c1e0847a81e710d41df843e80bf017c079803280bf017c040c2b3235a020202fc41b024a046462d92231646073420980331f522fd402f8bcd05420c0c7e28ba1017a07842de927480bf184428c841b024a0abc1ff86f90cc6017c7d788f910ea03e43878fdd1a720a6c2d14119a35a0aca079cc2d004a)) (q (ReplayFast.packedGroup 6 0xc02880330032023c6258ba916e6317c1e1841b05a64744597402980660f0c014400380aa17ec819803f00aa184c019800300520744052400380aa16d42dc805f007601bc3e0802f0526010c886800307a100be02a85b9006e011401d9239005e014e10d80531a8608a46a5406f80aa17ec8dd403b808a017c02a83150ea200ea022c05f008a481404783d280a707840414045808a00bc02f8055007e01bc14a811b0b16162418a85fb0b6a16e40198053079a06bc1a78fbd0efa03b429581390b060892029c3c7017e014c03e406f80aa0f441e98fe50f821f2c001c003032d0116017813d01d900be02a85b90b6a1174805805f00de3c8c78e833b09fa192c334845f005e3ce44ed87f3007e00cc01b809f008a39cc0fe809b012206ac11388332006237c057818b1bbe029c7c940af8b3a07e40538da50b16376a053c207056e2bec06981550a91011602a85b9006601140f0820f014e162c69484e502c9029e69684e51b05011602a85b90066011408a409f80aa16e403ece191c3a0784699406f80aa16e42da84fd08ba1a2c78e8f2313b61fcc01f803307a60c5460e814500de38740f08d5080df051478e8e1880bf01542da85b90066017c3f989db1e3a402c79c80a700fa35b40d8822100dd01f60f08d2b09ca35ca02fc0550b7201f46a0805f1d3501f609e807c807f1ca401f8197011f098c005406f8b163d7a02fc22d1d2d011676682690426162c75f403f80aa16e401f800a8087015409e80bb033900fe39483090dc208ec0be8ecc80770f4c01d91ba801700dc0058b9917960c541848c5117de00fc628871700322d9c212805500a2312c02185b900aa00645b3861118a200dc4fc80b302fa23e201fccab1639002e0058045007e006459e831516ed0116186836a807f002c308841b0066072c0148051006e015403782ab0876009407c887310f63eac7d381f323ae326c0bc817b02fe1a6c3c1803f062a31a450e8bd5180200c468982cd01fe318c3ae82d301ca1e3c59a89091fb2478c29b832d01a2054c10e805f008900fe0288055032e2ea45c8803f07a61f2c063400b8052014400c800b17522dcc184839b17f9002e037808f0052006401b8125013e2d340058b44813f00dc04f839b1765027e21d8873083a01548c081b9087621cc7d3841d0e5201548ec8b0306960fec066408f8052006401b805506122cf45bd87c508360a1c43988751f563e9c44c91d7249e326c967870f01f21e0c0bc85811a3200c42668ba30df205f407283b6805300cc00c8037075e037404f8029061205a409085bd167a2dec215832f0f8a198c1b98872805300cc04f83bf01ba006401b8029183a2eec5a9826f17b900a604f80dd00a2006401b808f17fa2dcc6348bd107fe02bc3e08029265102be028803717a231a402a91cb19562cba047c23300aa0fac02a90930c2a11bc1d792650f82006420e803700aa0334057915501be023c5ea40df8f82037c5a2849715c5037e8ae87c1020d033660080cd17f102be09e80d10b3a0ebc93287c1006600dc0578bd518c61dc41d392fd01ca21d43778b351a86229c69e81b705d902be0688037015e2f3c066c17d0187039475540af8f82157a04fc0dd17320c246288bef00aa00dc5e58051189632ac58e85fd21262744203817d09fa3aaa046c201045a3e22041ceaf045a08e2035c5fd013d016602a9155027a0c543e589ed00b20fec4e6824f1e7a05b46ab405180aa46b400c805116ee063400c805100d62b8c00c8b6716ee00dc24b8b4480d700640288b67006e2d141ff8b77006601547ec81d92432478c068813d01be06340a986f9083a183419b80f116b62d341848615167a0f0c12b8287210621cc43a8b6f07f63e9c7ee885b114e17cc2a1814f11620aec15e876d07461e0c5a9821704c2020c1334051818600cc0c1860f039600dc02a85fb019a2c747ec81d923c602cc09e815300a204a41fd8c450a4217cc035809f011a22942a08543080e1db430a91d102a2040c0d79123098d0236456886d0afa1334071406b819a2c7462285f30a4200cc094842923c6054c7ec80d113f6060c30781cb181e44a407a81411096213c7d588ad10da22a40fb8fc70afa133c26885410f0a1e24035845280a3030c02a80cd163a3f6406f813d01a200dc05991e30ae200cc65e81c7181e014407a884b10be02bc61280fb13f2023207dc03701660c241298b9907a6357c1b08d5681eb00dc5e584030c0a471c5cc830917dd033601980cd10363eac9b540cd806e0f82061c0c300660db47d58873019a10043e29328819b106c019836d1f5621cc01c8037024a033457d8bbb23c632f40a981bf179d0336019836d1f5621cc0eb80c3806600dc0928c5117aa03ec96b836c8167314437c8bca803f007c7c58d8f04023dfa054c6e102ad023601b8c0f18962f2c6288bef0c1e1be420180f080df1f0411940698f3e419a021d1d100a900b6739883f008635da00fc01f1eee084c6be401f845a092a00cc0550c2e0744019801f003200b49048feb0cca00dc6288bd523020ee461d402da5f648ec019801900d2007c673802d011a30740b1806e805b00b40348feb032e0a4c639408d805a01a47f5819718e6015430b813b051a02a445d8203032100b600f81d500aa185c01b8139235e3ecc216802c803f007c00c8069166a) (q (ReplayFast.packedGroup 6 0x1740e681e7134e3284017919280bb017c0654037806600dc02f82af0016010c377879f0b32017403480c51ce6026410d406981723b3471f866d00ba09c465980c5030a3a1c04e8d4680bb16241a7826d0d19010e034805d00d6002c355804280d701a40de405d80ba01a6805806b00da01a2022c74d0056002a021c0450085026e5258b7715c62d9c0c6922280873ab475e81e51d950036021800c80cf019c00640018002003204cc1eb0019024e1a5800c80db01b4006409193f20032047c28900190236258800c810f09e4006403180620032042c9d10019020e8d6800c80ff3ec4006407da052003203dd093001901de318800c80eb16d400640738b760032038c5b9001901be30a800c80d717e400640638f960032030c6390019014631b800c809b18cc00640498bfa0032023c5fb001901160228ebb03d23aaa022c20b03323aa2015c037170d009e0068409006e06bc8c883d8803b16f4102401ba066003200bd0910019004e8e8800c80171b8400586d8801b003428a400f80260044023839e801b003400b8127024a006c2928463001e180400e802707a601440fa8125034e01140158270808b04942b885270b6e159c05a871b00ee01e403a8deb1d063a6471c80fd030201c200ec125002e009c2318525024e006c00683d300a2350404a8e9b087e10d421c812b07fa106c211814310e616dc7d581f1036500360078125002e049c188800c801f04940138463024e013400783d3003a011402480611a620c444284061804e00740938463002e0494026800f07a601140b7830b22f1012600780272219011670c8049024a04ac0968de31b320c4483c401d804e003c1e98463009a049400b812700260044022806101623864699812b003a378a030c12708c6005c013800f07a60114026809700930a4c69940458092013c0088013024a34c400ec30b0245003e231804d0a4a384c007804f00924b7c6d5400f804e049400b852508c60134709801d210a38e40228061001e09c2030c127024a0ba400d4045824a025c90e402b83c6060c71c4021812e08c409a400f830607d2006c413003641847ec860319424b440648729001a006c007838b0341003e007801b1fb2180c209807b0066269c65092d109aa0e2c1a280210f5e471432f83430ef61dd40f782150a0e4acc11e8fc103be025c6a5402181de1d447ec91e3082634f417d83430ab6067c95982350089003e7ec91e30c06104c030800f00360d0c3bd855b0eea15441cb802104be0bdc240802b2366130c049406180f6180c3e6820c80bf05f411a8a7e80bb1d340de40558dc2002c7eb404380ea010a00bc05508c601ec0c3816b002e0174051841d03b5017602a807b0232049a011c15b083a1f142d98875114e17cc2a1401b830e05ac2318085015a061c00d815b00ba02fc90482710b42008a02ec1190037061c00d801700f6478c29292e726aa1f04339810502d610741fe843710e63eac79381f48037005c00d80a3083a14940da4059a1e6002c701405180f602f404c8d40800f014428b800680a3000c003840b20520c9c0b0816709f601fc08b9191062d001e0198fd9000e04940288059012e025402e85fd13a209c412482ac80bb0144216898080b3049402c861701a20174216917109e6460c07c81790b3a04bc40188170b7a070a02ec3c91a8206a40304051800e04947ec803301e601441e4824d012a350409b92a900ea07fc30d827680a300cc0798007024a3f641e9805102963502028c13724024aa2003c0031fb2001c0759262800f01ec02c85fd1fb20a241e4800725a201743ce81a50406063c83781e6800f01ec0288007059e08fa02ec5fd0c2e057a02cc05900ea26ec954913880b3185c8d784f300e60f949564051a3162962026c1490145010e2fc80b719ce16d42ca400b808619f433f85b1001501160928033012e088c7c88f791b0e139c9778ddc80170a5400585251d35010e33e800b1d9e0a5400586830cfa19fc36980431ce61f3402681af00a2011474d40518df22eea021c043052a002c74d40438da619f433f80430cfe1a0c0058e73008b0d1c7694043835e307201fc0291d5500d601a8d8c807b3d5c7af8297007900ee01d8d64807b08046b6403b9e9e08047a84035811a3df2017c4f50b060302014cd4704023aea005c6d30daa002c11a800314fd00666a182131d51002e36a817c80130734004400380a2000c0058b2f007600640018051005e0c3428f804300524602017c03700a2000c0cd800b807600a47ec80d1005e32f40018051006e2f4460c800b04c608641e991b8805f00ec001805100322dcc022803f005e01542fe8d1d00a2000c18a8059175100be0478055007e01148aa813d02720344205806b0bfa347401981cd005e000c0288037024a17040148bd1032e054c2ce83ff084621d443b8fdd102e07040e2817902f6060401a8ba7186a094c383808706c612d44b6403582f20ffc16e805d067600d4129870704ce021c1b18367071e12d4257803d05360bbc15c92d301ee018c745403587a227a46f586f90069011600180511832010c0198055007e17f40018051006e0efc04781d307a639b410c8ba88087000c028803717a100fe001805100322dcc01d841b007e00cc028800300520b4c62f403f80a2000c597403b80a2000c625402f80aa) (ReplayFast.packedGroup 5 0xc0c00f80328027020c0018065000229e4019806314ce116c08e8a7b031229b2000c0330106000c53f800114b61f14299849714860fec0eb88731f56010c0098a7b00d20162021c083000601c2000c083000629fc3e2853300d60fec0008a4b00da09c4021807180be030a036c083000601ac0198a7f0f8a000452581cd0d9e0cfc0c18a6d14ce367c7e28a628003000c0198533000201a453d406b8106000c53f87c51486100401981ad259901a604180030826019404686cf14d9018e00183fd00cd017692f836c80b30db4525405780060442024c04911f50106023804080ab020c0cb4053877e090a027c00300f24a82026d02b259200bc002404b881a03844a1404580960114019404b800629b2022c7c5083a1be403780d90a322ec443a8879113220143f284ed026204d4010873b0e7e113c07c80890e1e1af428480db099a01cc27785f31861007e001801e802701c400940438852024a01fc049039a103c0ba869e807b013c04081751fc100ee2ac91e2806f05cc56e400b8106002a00bc047002d006602a8156801700640058052806b000c138402f80e6006a016c3bf1615006600c803e8057188488e402980de140a00fca59078629c200cc019045a07946a24015a6d62d9a005c6ab00150046353800a800b00240318015008a00148c480430056004200ac0052312018c004804300be40dc00a909f043500560028009206e018c02f9189023619f47eb92390dc20954157879f003e1d64131811b051e0a5401e8e731b0200b2002c003000900463768156800b004400a80630012010c02686ef00be336c01486ed2142427c2c5858f1b96463c6598691214e3b342e0800506f63b4474380b91e1e14cc104866d0eb216143b7821b11fe012c8688fbb0a7608bc38c82448053010c004806300be00a42358037017900a675d8d47005208847558ecd0132402c2ab923900161ab473980751da60abc3488e870cf2339c1bd82d68013018c0218009006a11ac001805f005e38fa01ac009006a01140ab4035801200d491c8156806b002405482d1055e098c01a8009006f0a5c0ab40358086017c7398207001201dc08d867d1fae016400586ad04aa140c01a86911a6e00ec3cf85e3003e166c3ac802d0cf220cc178853d1f76091c8a48713226900b601690391ce500be0148d471d563c7470c81ab0065002602180770dde1f04017802b0d6a11f402f827100123fac279842d1c7e001407485791a1e015a004c02f005611f4138805f0f4a010c24086b10d6a01dc02680370066002471f80051da2060c3db809a801300240f340378b82010a017c04300ee013401b87a50006)))) (q (q (ReplayFast.packedGroup 4 0x20c6318037166a31440878c00800f001c017800b0006020c003800f016e01e48a7801b0076055c008850680170004019800700f600d411180971a9200ec00540078006001c04280a1002601f44a7840b0056002a009c003010602840058655229e40dc02780190d25001e0418001000e00d40198c630a32004c5b781831c7e068c1ce804900ae00fc043875717f1004e01a8fd92432023c160400780de001c2e08050800f000c01a801b0b3a004c019852102163f642098007225237a400f876d1585007e041801f011a301c61280231875007e0418b7716ce008c5a940078006020c03783fb08263f648f181cd000e00f418e801f00a9001e041806f07f6478c6128c3b008a2d6c5e0801f000d004e2ce80130069007e0558ac2802700cc30781cb0a42060c9b59127105620c438787e30afa119c01484cd0be6174a000c00314e200cc04180030026000453c801f14ce32f452192c9039e019453f849714b6010c536842d1cea0cbc06782c90546016c27540438106000c0008a79003e299c65e8a430bee1dfc03283b904a2482c43981531f4e01fc06a401f8106000c032800114f2007c536803313b201ec138401f8106000c009841d00ca10b401982110212290a009c083000629fc52580130c22290c20083ab14c6019424b8a5b01ce) (ReplayFast.packedGroup 3 0xaa40e4815d003a0f4c120400d8c920002005c083000201bc001800b005e00cc04b800700be3fac0078b1d1606004443c8805026603e40ff8fb3085a00346a340119a4e10ec2368f9915ea00b48ae8b1104561dfc025400f8006020c000809700be17dc06b8135100220748b18cf1181e4b24002902a8017000c000800f1fd6001c019800b0a32035c6d881711c3205640ae817717f1003e0418001000e2cd428c8b1d1fd62c0c20c8b29001e02140198097032a030c0298cfb201606bc585400f800e2ca401a80030106001c7f58b1d166a2c0c2f9803300aa0c74306831b25160eac588892107fa229c0458b0a8017)) (q (ReplayFast.packedGroup 2 0x2c44215832f08862bd404a8d27078621cc02e823706e609c4068852d010a00140134009800200cc0068009103a4d941f18c45009a303a004c0830002000c0058007006600346288b6701ae2484400882907062fbc00a9281259e475c9278c9b04e230940bc870f01f21e0c042801700121b7c018916d012e) (q (ReplayFast.packedGroup 1 0x2c2c42e803907fa09c443c8085100a0084296841100ce2ca402080c2800b01bc0308083000600040048007163a2cd40058ae30a3200cc7d480251606) (ReplayFast.packedGroup 0 0x488047010600040018007001600cc0048b35163a2b8c28c841b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30663 : (runProg 6 (evenMask 217) (s30663,get4 s30663 0) p30663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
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
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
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
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h16 h38 h60 h63 h76 h80 h88 h96 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s30663 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3393,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z773 u80 80),(R (R (R Z4544 u60 60) u96 96) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5581 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z7085,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z128 65),Z3632,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1020 88),(R Z4904 u76 76),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u103 Z1810 103),Z6002,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2551 113),(R (R Z7410 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3843,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1200,Z5110,Z1200,Z1200⟩,⟨(R u103 Z2023 103),Z6510,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2764,Z7494,Z2764,Z2764⟩⟩,⟨⟨Z518,Z4174,Z518,Z518⟩,⟨Z1369,(R (R Z5337 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2215,Z6849,Z2215,Z2215⟩,⟨(R Z2996 u124 124),(R Z7746 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3455,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z904,(R (R Z4711 u60 60) u124 124),Z904,Z904⟩,⟨(R u29 Z1565 29),(R Z5658 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2449,(R (R Z7198 u16 16) u80 80),Z2449,Z2449⟩⟩,⟨⟨Z164,Z3691,Z164,Z164⟩,⟨(R u93 Z1070 93),(R Z4953 u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1832,Z6102,Z1832,Z1832⟩,⟨(R u49 Z2589 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3882,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R u88 Z1253 88) u96 96),Z5153,(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨(R u45 Z2084 45),Z6650,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2819 103),Z7526,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z560 u76 76),Z4266,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1406,(R (R Z5379 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2246,(R (R Z6917 u16 16) u80 80),Z2246,Z2246⟩,(R u126 Z3196 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,Z4761,Z941,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5733 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2491 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z194,Z3739,Z194,Z194⟩,⟨(R Z1121 u24 24),(R Z4996 u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1864,Z6238,Z1864,Z1864⟩,⟨(R Z2649 u60 60),(R (R Z7456 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z406,(R Z4056 u76 76),Z406,Z406⟩,⟨Z1315,(R Z5211 u96 96),Z1315,Z1315⟩,⟨Z2158,(R (R Z6782 u16 16) u80 80),Z2158,Z2158⟩,⟨Z2867,Z7555,Z2867,Z2867⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4358 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1427,(R (R Z5451 u60 60) u124 124),Z1427,Z1427⟩,⟨(R (R Z2292 u76 76) u124 124),Z6946,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3574,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z988,Z4821,Z988,Z988⟩,⟨(R Z1761 u102 102),(R (R Z5844 u60 60) u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2517 113),Z7319,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z276,Z3795,Z276,Z276⟩,⟨Z1161,Z5068,Z1161,Z1161⟩,⟨(R u38 Z1936 38),(R (R Z6326 u16 16) u80 80),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2679 u124 124),(R (R Z7473 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z491,(R (R (R Z4112 u60 60) u76 76) u124 124),Z491,Z491⟩,⟨Z1345,(R Z5262 u96 96),Z1345,Z1345⟩,⟨Z2181,Z6807,Z2181,Z2181⟩,⟨(R u113 Z2927 113),(R Z7706 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z715,(R (R Z4458 u60 60) u124 124),Z715,Z715⟩,⟨(R u29 Z1477 29),Z5522,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),(R Z7012 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3399,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4649,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),(R Z5601 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7173 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z141,Z3641,Z141,Z141⟩,⟨Z1024,(R Z4911 u76 76),Z1024,Z1024⟩,⟨Z1820,Z6022,Z1820,Z1820⟩,⟨(R u113 Z2555 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z328,Z3852,Z328,Z328⟩,⟨(R u88 Z1233 88),Z5122,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6538 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u126 Z2775 126),Z7500,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z531,Z4190,Z531,Z531⟩,⟨Z1383,Z5347,Z1383,Z1383⟩,⟨Z2223,(R Z6857 u104 104),Z2223,Z2223⟩,⟨(R u63 Z3016 63),(R Z7772 u104 104),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3462,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,(R Z4738 u76 76),Z908,Z908⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5667,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R Z2458 u16 16),Z7204,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z173,Z3710,Z173,Z173⟩,⟨(R u93 Z1083 93),(R (R (R Z4963 u60 60) u76 76) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1836,Z6142,Z1836,Z1836⟩,⟨(R u113 Z2603 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z357,Z3886,Z357,Z357⟩,⟨(R u29 Z1261 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2115 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2840,Z7532,Z2840,Z2840⟩⟩,⟨⟨Z564,Z4294,Z564,Z564⟩,⟨Z1410,(R (R Z5405 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2253,(R (R Z6933 u16 16) u80 80),Z2253,Z2253⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z960,Z4774,Z960,Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5739 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1128,(R (R Z5007 u76 76) u96 96),Z1128,Z1128⟩,⟨(R Z1869 u104 104),Z6282,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2653 u60 60),(R (R Z7460 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4065 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1323,Z5229,Z1323,Z1323⟩,⟨Z2164,(R (R Z6786 u16 16) u80 80),Z2164,Z2164⟩,⟨(R u88 Z2873 88),Z7581,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4378 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5460 u96 96),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 Z2298 45),Z6952,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3284⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z993,Z4844,Z993,Z993⟩,⟨(R Z1786 u39 39),(R (R Z5857 u60 60) u124 124),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2522,(R Z7372 u104 104),Z2522,Z2522⟩⟩,⟨⟨Z287,Z3813,Z287,Z287⟩,⟨(R Z1172 u24 24),Z5076,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u38 Z1945 38),(R (R Z6338 u16 16) u80 80),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u113 Z2714 113),(R (R Z7478 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z503,Z4130,Z503,Z503⟩,⟨Z1350,(R (R Z5274 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2185,Z6812,Z2185,Z2185⟩,⟨(R u113 Z2939 113),Z7716,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z721 u80 80),Z4489,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5532 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7069 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3427,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4681 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5610,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7189 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z150,Z3647,Z150,Z150⟩,⟨Z1030,(R (R Z4926 u76 76) u96 96),Z1030,Z1030⟩,⟨Z1824,(R (R Z6042 u16 16) u80 80),Z1824,Z1824⟩,⟨Z2575,(R (R Z7420 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z334,Z3856,Z334,Z334⟩,⟨(R u88 Z1240 88),(R (R Z5135 u60 60) u124 124),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u38 Z2042 38),Z6558,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u63 Z2789 63),Z7516,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z550,(R Z4210 u96 96),Z550,Z550⟩,⟨Z1391,(R (R Z5360 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2236,(R Z6861 u104 104),Z2236,Z2236⟩,⟨Z3041,(R Z7798 u104 104),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3467,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R Z4744 u76 76),Z926,Z926⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5690 u60 60) u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2467,Z7238,Z2467,Z2467⟩⟩,⟨⟨Z183,Z3719,Z183,Z183⟩,⟨Z1101,(R (R (R Z4976 u60 60) u76 76) u124 124),Z1101,Z1101⟩,⟨Z1847,(R (R Z6174 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4022,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1286 93),Z5183,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,(R (R Z6733 u16 16) u80 80),Z2133,Z2133⟩,⟨Z2846,Z7536,Z2846,Z2846⟩⟩,⟨⟨Z573,Z4318,Z573,Z573⟩,⟨Z1414,Z5426,Z1414,Z1414⟩,⟨(R Z2263 u60 60),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z2263 u60 60),(R Z2263 u60 60)⟩,(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R Z4788 u96 96),Z971,Z971⟩,⟨(R u38 Z1723 38),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2509 113),Z7310,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨(R u88 Z1134 88),(R Z5017 u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u45 (R u38 Z1880 38) 45),(R (R Z6305 u16 16) u80 80),(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨Z2664,(R (R (R Z7464 u16 16) u80 80) u104 104),Z2664,Z2664⟩⟩,⟨⟨Z455,(R (R Z4078 u76 76) u96 96),Z455,Z455⟩,⟨Z1330,Z5242,Z1330,Z1330⟩,⟨Z2172,(R (R Z6790 u16 16) u80 80),Z2172,Z2172⟩,⟨(R u88 Z2881 88),(R Z7597 u104 104),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4410 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R Z5496 u60 60) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2306 45),Z6956,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1003,(R (R (R Z4856 u60 60) u96 96) u124 124),Z1003,Z1003⟩,⟨(R Z1791 u39 39),Z5962,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2526 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3823,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u88 Z1179 88),Z5083,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u38 Z1949 38),Z6350,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u38 Z2737 38),(R (R Z7483 u16 16) u80 80),(R u38 Z2737 38),(R u38 Z2737 38)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4146 u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1355,Z5299,Z1355,Z1355⟩,⟨Z2189,Z6833,Z2189,Z2189⟩,⟨(R (R Z2968 u60 60) u62 62),Z7732,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4504 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1491 93),Z5546,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,(R (R Z4699 u60 60) u124 124),Z894,Z894⟩,⟨(R u29 Z1555 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z160,Z3672,Z160,Z160⟩,⟨Z1039,(R (R Z4941 u76 76) u96 96),Z1039,Z1039⟩,⟨Z1828,Z6074,Z1828,Z1828⟩,⟨(R u49 Z2579 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3868,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R u88 Z1249 88) u96 96),(R Z5143 u96 96),(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨(R u38 Z2046 38),(R Z6606 u104 104),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z2802 63),Z7520,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z556,(R (R Z4243 u60 60) u124 124),Z556,Z556⟩,⟨Z1395,(R (R (R Z5370 u60 60) u96 96) u124 124),Z1395,Z1395⟩,⟨Z2240,(R (R Z6902 u16 16) u80 80),Z2240,Z2240⟩,(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,Z4751,Z932,Z932⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z5699 u60 60) u124 124),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7296 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z190,Z3729,Z190,Z190⟩,⟨(R Z1116 u24 24),(R Z4985 u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1854,Z6218,Z1854,Z1854⟩,⟨(R u113 Z2617 113),(R (R Z7452 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4039 u60 60) u124 124),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1304,Z5198,Z1304,Z1304⟩,⟨Z2151,Z6770,Z2151,Z2151⟩,⟨(R Z2862 u24 24),Z7547,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨Z580,Z4345,Z580,Z580⟩,⟨Z1419,Z5438,Z1419,Z1419⟩,⟨Z2273,(R (R Z6942 u16 16) u80 80),Z2273,Z2273⟩,(R u63 (R Z3233 u61 61) 63)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3555,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z983,(R (R Z4796 u60 60) u124 124),Z983,Z983⟩,⟨Z1753,(R (R Z5780 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u113 Z2513 113),Z7315,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3773,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1140,(R (R (R Z5044 u60 60) u76 76) u124 124),Z1140,Z1140⟩,⟨(R u38 Z1925 38),(R (R Z6313 u16 16) u80 80),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2675 u124 124),(R (R Z7468 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z472,(R Z4097 u76 76),Z472,Z472⟩,⟨Z1337,Z5254,Z1337,Z1337⟩,⟨Z2177,Z6795,Z2177,Z2177⟩,⟨(R u49 Z2895 49),Z7694,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4426 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1470 29),Z5516,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z6991,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1016 88),(R (R Z4886 u60 60) u124 124),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1799,Z5978,Z1799,Z1799⟩,⟨(R u49 Z2531 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,⟨(R u88 Z1183 88),Z5097,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u103 Z2019 103),Z6386,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u38 Z2750 38),(R (R Z7488 u16 16) u80 80),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨Z512,Z4163,Z512,Z512⟩,⟨Z1359,Z5321,Z1359,Z1359⟩,⟨Z2208,Z6841,Z2208,Z2208⟩,⟨Z2982,(R Z7741 u104 104),Z2982,Z2982⟩⟩,⟨⟨Z767,(R Z4540 u96 96),Z767,Z767⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5569 u60 60) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2356 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3394,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z774 u80 80),(R (R Z4577 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5587 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z7086,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u65 Z129 65),Z3633,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1021 88),(R Z4906 u76 76),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1815,Z6006,Z1815,Z1815⟩,⟨(R u113 Z2552 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3847,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1228 88),(R (R Z5112 u60 60) u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6518,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u126 Z2769 126),Z7495,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z519,(R (R Z4178 u60 60) u124 124),Z519,Z519⟩,⟨Z1370,Z5340,Z1370,Z1370⟩,⟨Z2217,Z6851,Z2217,Z2217⟩,⟨Z2999,Z7748,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3456,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z905,(R Z4733 u76 76),Z905,Z905⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5659 u96 96),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2452,(R (R Z7200 u16 16) u80 80),Z2452,Z2452⟩⟩,⟨⟨Z165,Z3704,Z165,Z165⟩,⟨(R u93 Z1076 93),(R (R Z4955 u76 76) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1833,(R (R Z6110 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u49 Z2590 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z347,Z3883,Z347,Z347⟩,⟨Z1254,(R (R Z5154 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u45 Z2089 45),Z6666,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u103 Z2823 103),Z7527,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4270 u96 96),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1407,(R (R Z5400 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2247,Z6918,Z2247,Z2247⟩,(R u126 Z3197 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z957,(R (R Z4765 u60 60) u124 124),Z957,Z957⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5734 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2496 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3741,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1122 88),(R Z4997 u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1865 u104 104),Z6254,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2650 u60 60),(R (R Z7457 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4058 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1316,Z5217,Z1316,Z1316⟩,⟨Z2159,(R (R Z6783 u16 16) u80 80),Z2159,Z2159⟩,⟨Z2868,Z7557,Z2868,Z2868⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4359 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1430,(R Z5457 u96 96),Z1430,Z1430⟩,⟨(R (R Z2293 u76 76) u124 124),Z6948,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z989,(R (R Z4823 u60 60) u124 124),Z989,Z989⟩,⟨Z1762,(R (R Z5847 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u113 Z2518 113),Z7323,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z281,Z3799,Z281,Z281⟩,⟨Z1167,(R (R Z5070 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u38 Z1937 38),(R (R Z6330 u16 16) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2680 u124 124),(R (R Z7474 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z492,Z4122,Z492,Z492⟩,⟨Z1347,(R Z5263 u96 96),Z1347,Z1347⟩,⟨Z2182,Z6809,Z2182,Z2182⟩,⟨(R u113 Z2928 113),(R Z7709 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4459 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5526,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2322 109),(R (R Z7038 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4659,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1532 93),(R Z5603 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2386 45),Z7174,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z146,Z3642,Z146,Z146⟩,⟨(R u88 Z1026 88),(R Z4917 u76 76),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1821,Z6026,Z1821,Z1821⟩,⟨(R u113 Z2556 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3853,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u88 Z1234 88),(R (R Z5124 u60 60) u124 124),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6542,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u126 Z2778 126),Z7512,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z533,Z4194,Z533,Z533⟩,⟨Z1388,(R (R Z5349 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2224,(R Z6858 u104 104),Z2224,Z2224⟩,⟨(R u63 Z3017 63),(R Z7773 u104 104),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z920,(R Z4739 u76 76),Z920,Z920⟩,⟨(R u93 Z1590 93),Z5668,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2459 u16 16),Z7205,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z177,Z3715,Z177,Z177⟩,⟨(R u93 Z1088 93),(R (R Z4968 u76 76) u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1837,Z6146,Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z360,(R Z3975 u76 76),Z360,Z360⟩,⟨(R u29 Z1267 29),Z5178,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2116 109),Z6720,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2841,Z7533,Z2841,Z2841⟩⟩,⟨⟨Z567,Z4298,Z567,Z567⟩,⟨Z1411,(R (R Z5409 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2255,(R (R Z6935 u16 16) u80 80),Z2255,Z2255⟩,(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3527,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z962,(R (R Z4781 u60 60) u124 124),Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z7306 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,(R (R Z5008 u76 76) u96 96),Z1131,Z1131⟩,⟨(R Z1870 u104 104),Z6286,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2654 u60 60),(R (R (R Z7461 u16 16) u80 80) u104 104),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4070 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1325,Z5230,Z1325,Z1325⟩,⟨Z2166,(R (R Z6787 u16 16) u80 80),Z2166,Z2166⟩,⟨(R u88 Z2875 88),Z7582,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4402,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R (R Z5461 u60 60) u96 96) u124 124),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u45 Z2299 45),Z6953,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z997,Z4845,Z997,Z997⟩,⟨(R Z1787 u39 39),(R (R Z5863 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2523 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z290,Z3817,Z290,Z290⟩,⟨(R u88 Z1175 88),Z5078,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u38 Z1946 38),(R (R Z6341 u16 16) u80 80),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u113 Z2719 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z504,Z4134,Z504,Z504⟩,⟨Z1352,Z5292,Z1352,Z1352⟩,⟨Z2186,Z6813,Z2186,Z2186⟩,⟨(R Z2942 u125 125),Z7717,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z722,Z4494,Z722,Z722⟩,⟨(R u93 Z1487 93),(R Z5536 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,(R (R Z7071 u16 16) u80 80),Z2329,Z2329⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3430,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4683 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5614 u60 60) u124 124),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2409 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z156,Z3649,Z156,Z156⟩,⟨(R u88 Z1032 88),(R (R (R Z4934 u60 60) u76 76) u124 124),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1825,Z6046,Z1825,Z1825⟩,⟨(R u49 Z2576 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3857,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u88 Z1243 88),(R Z5138 u96 96),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u38 Z2043 38),Z6562,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2791,Z7517,Z2791,Z2791⟩⟩,⟨⟨Z551,Z4229,Z551,Z551⟩,⟨Z1392,(R Z5363 u96 96),Z1392,Z1392⟩,⟨Z2237,Z6863,Z2237,Z2237⟩,⟨Z3045,(R Z7803 u104 104),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,(R Z4745 u76 76),Z927,Z927⟩,⟨(R (R Z1627 u16 16) u24 24),Z5693,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2473,(R Z7240 u104 104),Z2473,Z2473⟩⟩,⟨⟨Z186,Z3722,Z186,Z186⟩,⟨Z1102,(R Z4979 u76 76),Z1102,Z1102⟩,⟨Z1848,Z6194,Z1848,Z1848⟩,⟨(R u113 Z2614 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4034,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,(R (R Z6749 u16 16) u80 80),Z2136,Z2136⟩,⟨Z2848,Z7537,Z2848,Z2848⟩⟩,⟨⟨Z574,(R Z4325 u96 96),Z574,Z574⟩,⟨Z1415,(R (R Z5428 u60 60) u124 124),Z1415,Z1415⟩,⟨(R Z2266 u60 60),(R (R Z6939 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3534,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z979,Z4789,Z979,Z979⟩,⟨(R u38 Z1729 38),Z5770,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2510 113),Z7311,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3764,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u88 Z1135 88),(R (R (R Z5018 u60 60) u76 76) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6306 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2667,(R (R (R Z7465 u16 16) u80 80) u104 104),Z2667,Z2667⟩⟩,⟨⟨Z459,(R (R Z4080 u76 76) u96 96),Z459,Z459⟩,⟨Z1333,(R (R Z5244 u60 60) u124 124),Z1333,Z1333⟩,⟨Z2173,(R (R Z6791 u16 16) u80 80),Z2173,Z2173⟩,⟨(R u88 Z2884 88),(R Z7606 u104 104),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4411 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R Z5500 u60 60) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6957,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1004,Z4861,Z1004,Z1004⟩,⟨(R u103 Z1796 103),Z5966,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2528 49),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3825,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u88 Z1180 88),Z5084,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u38 Z1950 38),Z6358,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2738,(R (R Z7484 u16 16) u80 80),Z2738,Z2738⟩⟩,⟨⟨(R Z508 u76 76),(R Z4147 u96 96),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1356,(R (R Z5300 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2197,Z6834,Z2197,Z2197⟩,⟨(R Z2970 u60 60),(R Z7733 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4534 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),Z5547,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z7076 u16 16) u80 80),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z895,(R (R Z4700 u60 60) u124 124),Z895,Z895⟩,⟨(R u29 Z1556 29),(R (R Z5644 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z161,Z3675,Z161,Z161⟩,⟨Z1042,(R Z4942 u76 76),Z1042,Z1042⟩,⟨Z1829,Z6078,Z1829,Z1829⟩,⟨(R u49 Z2586 49),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3875,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1250 88),(R Z5144 u96 96),(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨Z2049,Z6630,Z2049,Z2049⟩,⟨(R u63 Z2805 63),Z7522,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z557,(R (R Z4244 u60 60) u124 124),Z557,Z557⟩,⟨Z1396,Z5376,Z1396,Z1396⟩,⟨Z2241,Z6903,Z2241,Z2241⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z933,Z4752,Z933,Z933⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z5702 u60 60) u124 124),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7297 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R Z191 u76 76),Z3733,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1117 u24 24),(R Z4987 u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1858,Z6222,Z1858,Z1858⟩,⟨Z2626,(R (R (R Z7453 u16 16) u80 80) u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4040 u60 60) u124 124),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1307,Z5203,Z1307,Z1307⟩,⟨Z2152,(R Z6771 u104 104),Z2152,Z2152⟩,⟨(R Z2864 u24 24),Z7548,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z581,Z4350,Z581,Z581⟩,⟨Z1421,(R (R Z5440 u60 60) u124 124),Z1421,Z1421⟩,⟨Z2279,(R (R Z6943 u16 16) u80 80),Z2279,Z2279⟩,(R u63 (R Z3234 u61 61) 63)⟩⟩,⟨⟨⟨Z87,Z3564,Z87,Z87⟩,⟨Z984,(R (R Z4810 u60 60) u124 124),Z984,Z984⟩,⟨Z1754,(R (R Z5783 u60 60) u124 124),Z1754,Z1754⟩,⟨(R u113 Z2514 113),Z7316,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u38 Z265 38),Z3774,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1146,(R (R (R Z5048 u60 60) u76 76) u124 124),Z1146,Z1146⟩,⟨(R u38 Z1927 38),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2676 u124 124),(R (R Z7469 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z475,(R (R (R Z4109 u60 60) u76 76) u124 124),Z475,Z475⟩,⟨Z1341,(R (R Z5255 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2178,Z6799,Z2178,Z2178⟩,⟨(R u49 Z2907 49),Z7695,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4428 u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1471 29),Z5517,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),(R Z7001 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3618,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1017,(R (R Z4891 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1800,Z5986,Z1800,Z1800⟩,⟨(R u49 Z2532 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z303,Z3830,Z303,Z303⟩,⟨(R u88 Z1184 88),(R (R Z5099 u60 60) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 Z2020 103),Z6406,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u38 Z2753 38),Z7490,(R u38 Z2753 38),(R u38 Z2753 38)⟩⟩,⟨⟨Z513,Z4165,Z513,Z513⟩,⟨Z1360,(R (R Z5324 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2209,Z6842,Z2209,Z2209⟩,⟨(R u126 Z2989 126),(R Z7742 u104 104),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z768,(R (R (R Z4541 u60 60) u96 96) u124 124),Z768,Z768⟩,⟨Z1500,Z5572,Z1500,Z1500⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7081 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3395,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z776,(R (R Z4579 u60 60) u124 124),Z776,Z776⟩,⟨(R u29 Z1506 29),Z5593,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,Z7088,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z130 65),Z3637,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1022 88),(R Z4907 u76 76),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1818,Z6014,Z1818,Z1818⟩,⟨(R u113 Z2553 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3848,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u88 Z1230 88),(R Z5116 u96 96),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6525,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u126 Z2771 126),Z7496,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z522,(R (R Z4179 u60 60) u124 124),Z522,Z522⟩,⟨Z1375,(R Z5341 u96 96),Z1375,Z1375⟩,⟨Z2219,Z6853,Z2219,Z2219⟩,⟨(R u63 Z3011 63),(R Z7769 u104 104),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z906,(R Z4735 u76 76),Z906,Z906⟩,⟨(R u29 Z1567 29),(R (R (R Z5660 u60 60) u96 96) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2456,(R (R Z7201 u16 16) u80 80),Z2456,Z2456⟩⟩,⟨⟨Z166,Z3707,Z166,Z166⟩,⟨(R u93 Z1077 93),(R Z4960 u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,Z6114,Z1834,Z1834⟩,⟨(R u49 Z2591 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z353,Z3884,Z353,Z353⟩,⟨(R u29 Z1255 29),Z5173,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2107,Z6690,Z2107,Z2107⟩,⟨(R u103 Z2829 103),Z7528,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z562 u76 76),Z4275,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1408,Z5403,Z1408,Z1408⟩,⟨Z2249,(R Z6924 u104 104),Z2249,Z2249⟩,(R u126 Z3199 126)⟩⟩,⟨⟨⟨Z61,Z3503,Z61,Z61⟩,⟨Z958,Z4768,Z958,Z958⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2497 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1124 88),(R (R (R Z4999 u60 60) u76 76) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1866 u104 104),Z6266,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2651,(R (R Z7458 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z421 1),(R Z4059 u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1321,(R (R Z5219 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2160,(R (R Z6784 u16 16) u80 80),Z2160,Z2160⟩,⟨(R u88 Z2870 88),Z7559,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4360 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1437 u60 60),(R Z5458 u96 96),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6949,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3581,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z991,Z4831,Z991,Z991⟩,⟨(R Z1763 u102 102),Z5853,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2519 113),(R Z7345 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z284,Z3800,Z284,Z284⟩,⟨(R Z1169 u24 24),Z5073,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u38 Z1940 38),(R (R Z6333 u16 16) u80 80),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2682 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z495,Z4123,Z495,Z495⟩,⟨Z1348,(R Z5264 u96 96),Z1348,Z1348⟩,⟨Z2183,(R Z6810 u104 104),Z2183,Z2183⟩,⟨(R u113 Z2933 113),(R Z7710 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4460 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1484 93),Z5527,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3417,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4663 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5604 u96 96),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7180 u104 104),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z147,Z3644,Z147,Z147⟩,⟨(R u88 Z1027 88),(R (R (R Z4918 u60 60) u76 76) u124 124),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1822,Z6034,Z1822,Z1822⟩,⟨(R u113 Z2557 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z331,Z3854,Z331,Z331⟩,⟨(R u88 Z1237 88),Z5128,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u103 Z2029 103),Z6546,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2783 u102 102),Z7513,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z536,Z4198,Z536,Z536⟩,⟨Z1389,(R Z5352 u96 96),Z1389,Z1389⟩,⟨Z2225,(R Z6859 u104 104),Z2225,Z2225⟩,⟨(R u63 Z3018 63),(R Z7774 u104 104),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z923,(R (R Z4740 u76 76) u96 96),Z923,Z923⟩,⟨(R u93 Z1591 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2460 u16 16),Z7209,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z179,Z3716,Z179,Z179⟩,⟨Z1091,(R Z4973 u76 76),Z1091,Z1091⟩,⟨Z1838,Z6158,Z1838,Z1838⟩,⟨(R u113 Z2605 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z366,Z4010,Z366,Z366⟩,⟨Z1278,Z5179,Z1278,Z1278⟩,⟨(R u109 Z2121 109),Z6722,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2842,Z7534,Z2842,Z2842⟩⟩,⟨⟨Z568,(R (R Z4302 u60 60) u124 124),Z568,Z568⟩,⟨Z1412,(R (R Z5412 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2257,(R (R Z6936 u16 16) u80 80),Z2257,Z2257⟩,(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3528,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z967,Z4785,Z967,Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5743 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z7307,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1132 88),(R (R (R (R Z5009 u60 60) u76 76) u96 96) u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1871,(R (R Z6294 u16 16) u80 80),Z1871,Z1871⟩,⟨Z2660,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z446 65),(R Z4072 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,(R (R Z5232 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2170,(R (R Z6788 u16 16) u80 80),Z2170,Z2170⟩,⟨Z2877,Z7583,Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4404,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R Z5470 u60 60) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2303 45),Z6954,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R (R Z3315 u96 96) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3594,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z998,(R (R Z4846 u60 60) u124 124),Z998,Z998⟩,⟨(R Z1788 u39 39),Z5954,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z294,Z3818,Z294,Z294⟩,⟨(R u88 Z1177 88),Z5081,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u38 Z1947 38),(R (R Z6342 u16 16) u80 80),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R Z2731 u125 125),(R (R Z7481 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z505,Z4138,Z505,Z505⟩,⟨Z1353,Z5293,Z1353,Z1353⟩,⟨Z2187,(R Z6831 u104 104),Z2187,Z2187⟩,⟨Z2946,Z7718,Z2946,Z2946⟩⟩,⟨⟨Z724,(R (R Z4502 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1489 93),(R Z5537 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4684 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,(R (R Z5635 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7192 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z158,Z3651,Z158,Z158⟩,⟨(R u88 Z1033 88),(R Z4939 u76 76),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1826,Z6062,Z1826,Z1826⟩,⟨(R u49 Z2577 49),(R (R Z7422 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3861,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1246 88),(R Z5141 u96 96),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u38 Z2044 38),Z6578,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z2792 63),Z7518,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z554,Z4238,Z554,Z554⟩,⟨Z1393,(R Z5368 u96 96),Z1393,Z1393⟩,⟨Z2238,Z6869,Z2238,Z2238⟩,⟨(R (R Z3046 u124 124) u127 127),Z7832,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z930,(R Z4747 u76 76),Z930,Z930⟩,⟨(R Z1628 u24 24),Z5694,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2482 u104 104),Z7277,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R Z188 u76 76),Z3724,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1113,(R (R Z4980 u76 76) u96 96),Z1113,Z1113⟩,⟨Z1852,Z6206,Z1852,Z1852⟩,⟨(R u113 Z2615 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4036,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1292 93),(R (R Z5187 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2138,(R Z6756 u104 104),Z2138,Z2138⟩,⟨Z2852,Z7538,Z2852,Z2852⟩⟩,⟨⟨Z575,(R Z4326 u96 96),Z575,Z575⟩,⟨Z1416,(R Z5432 u96 96),Z1416,Z1416⟩,⟨Z2269,(R (R Z6940 u16 16) u80 80),Z2269,Z2269⟩,(R u63 Z3216 63)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3536,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,Z4794,Z980,Z980⟩,⟨(R u38 Z1730 38),(R (R Z5771 u60 60) u124 124),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2511 113),Z7313,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z261,Z3765,Z261,Z261⟩,⟨(R u88 Z1137 88),(R (R (R Z5039 u60 60) u76 76) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6309 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2670,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2670,Z2670⟩⟩,⟨⟨Z460,(R Z4094 u76 76),Z460,Z460⟩,⟨Z1335,(R Z5247 u96 96),Z1335,Z1335⟩,⟨Z2175,(R (R Z6792 u16 16) u80 80),Z2175,Z2175⟩,⟨(R Z2887 u104 104),Z7612,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z671,(R (R Z4412 u60 60) u124 124),Z671,Z671⟩,⟨(R u29 Z1468 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z6986,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,Z4864,Z1005,Z1005⟩,⟨(R u103 Z1797 103),(R (R Z5970 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2529 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3826,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u88 Z1181 88),(R (R Z5085 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 Z2015 103),Z6362,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u38 Z2744 38),(R (R Z7485 u16 16) u80 80),(R u38 Z2744 38),(R u38 Z2744 38)⟩⟩,⟨⟨(R Z509 u76 76),Z4151,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1357,(R (R Z5304 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2198,Z6839,Z2198,Z2198⟩,⟨(R u126 Z2978 126),Z7734,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4535 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),(R (R Z7077 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z900,(R (R Z4709 u60 60) u124 124),Z900,Z900⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5647 u60 60) u124 124),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7196 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z162,Z3679,Z162,Z162⟩,⟨(R u29 Z1044 29),(R Z4947 u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,Z6090,Z1830,Z1830⟩,⟨(R u49 Z2587 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z343,Z3880,Z343,Z343⟩,⟨(R (R u88 Z1251 88) u96 96),(R (R (R Z5145 u60 60) u96 96) u124 124),(R (R u88 Z1251 88) u96 96),(R (R u88 Z1251 88) u96 96)⟩,⟨Z2050,Z6638,Z2050,Z2050⟩,⟨(R Z2810 u39 39),Z7524,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z558,Z4254,Z558,Z558⟩,⟨Z1402,Z5377,Z1402,Z1402⟩,⟨Z2242,Z6906,Z2242,Z2242⟩,(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,Z4755,Z934,Z934⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z5713 u96 96),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7298 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R Z192 u76 76),Z3735,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1118 u24 24),(R (R (R Z4988 u60 60) u76 76) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1859,Z6226,Z1859,Z1859⟩,⟨Z2628,(R (R Z7454 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u88 Z391 88),(R Z4050 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1309,(R (R Z5205 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2156,(R (R Z6779 u16 16) u80 80),Z2156,Z2156⟩,⟨(R Z2865 u24 24),Z7550,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z585,Z4352,Z585,Z585⟩,⟨Z1424,Z5448,Z1424,Z1424⟩,⟨(R Z2290 u76 76),(R (R Z6944 u16 16) u80 80),(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u63 (R Z3235 u61 61) 63)⟩⟩,⟨⟨⟨Z88,Z3566,Z88,Z88⟩,⟨Z985,Z4814,Z985,Z985⟩,⟨(R Z1759 u102 102),Z5839,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2515 113),Z7317,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3793,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1148,(R (R (R Z5051 u60 60) u76 76) u124 124),Z1148,Z1148⟩,⟨(R u38 Z1928 38),(R (R Z6321 u16 16) u80 80),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2677,(R (R Z7470 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z478,(R (R (R Z4110 u60 60) u76 76) u124 124),Z478,Z478⟩,⟨Z1343,(R Z5258 u96 96),Z1343,Z1343⟩,⟨Z2179,Z6800,Z2179,Z2179⟩,⟨(R u49 Z2908 49),Z7696,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z695 u16 16),Z4442,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),(R Z7009 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1018,(R (R Z4895 u60 60) u124 124),Z1018,Z1018⟩,⟨(R u103 Z1808 103),Z5990,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2549 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z308,Z3832,Z308,Z308⟩,⟨Z1186,(R Z5104 u96 96),Z1186,Z1186⟩,⟨(R u103 Z2021 103),Z6426,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2756 u62 62),Z7491,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z515,Z4170,Z515,Z515⟩,⟨Z1362,Z5330,Z1362,Z1362⟩,⟨Z2211,Z6845,Z2211,Z2211⟩,⟨(R u126 Z2990 126),(R Z7744 u104 104),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4542 u60 60) u96 96) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z7082,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3397,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4580 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1508 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z7092,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z139,Z3639,Z139,Z139⟩,⟨Z1023,(R (R Z4910 u76 76) u96 96),Z1023,Z1023⟩,⟨Z1819,Z6018,Z1819,Z1819⟩,⟨(R u113 Z2554 113),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3850,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u88 Z1231 88),Z5117,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6537 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2773,Z7498,Z2773,Z2773⟩⟩,⟨⟨Z524,(R (R Z4180 u60 60) u124 124),Z524,Z524⟩,⟨Z1380,Z5345,Z1380,Z1380⟩,⟨Z2220,(R Z6856 u104 104),Z2220,Z2220⟩,⟨(R u63 Z3012 63),(R Z7771 u104 104),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z907,(R Z4736 u76 76),Z907,Z907⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5665,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2457 u16 16),Z7202,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z167,Z3708,Z167,Z167⟩,⟨(R u93 Z1082 93),(R Z4962 u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1835,Z6130,Z1835,Z1835⟩,⟨(R u113 Z2602 113),(R (R Z7443 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z354,Z3885,Z354,Z354⟩,⟨(R u29 Z1260 29),Z5174,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2110 109),Z6694,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2835 u127 127),Z7529,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z563 u76 76),Z4286,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1409,Z5404,Z1409,Z1409⟩,⟨Z2251,(R (R Z6932 u16 16) u80 80),Z2251,Z2251⟩,(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z959,Z4772,Z959,Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5738 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2502 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1125 88),(R (R Z5002 u76 76) u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1867 u104 104),Z6270,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2652 u60 60),(R (R Z7459 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4062 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1322,(R Z5224 u96 96),Z1322,Z1322⟩,⟨Z2162,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2162,Z2162⟩,⟨Z2871,(R Z7580 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z618,Z4370,Z618,Z618⟩,⟨Z1441,(R Z5459 u96 96),Z1441,Z1441⟩,⟨(R u45 Z2297 45),Z6950,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3582,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z992,(R (R Z4835 u60 60) u124 124),Z992,Z992⟩,⟨Z1765,(R (R Z5854 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z7346,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z285,Z3810,Z285,Z285⟩,⟨(R Z1170 u24 24),Z5075,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u38 Z1943 38),(R (R Z6334 u16 16) u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2708 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,Z4126,Z502,Z502⟩,⟨Z1349,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1349,Z1349⟩,⟨Z2184,Z6811,Z2184,Z2184⟩,⟨(R u113 Z2934 113),(R Z7711 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4470 u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3336⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3422,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4664 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2395 45),(R (R Z7188 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z148,Z3645,Z148,Z148⟩,⟨(R u88 Z1028 88),(R Z4922 u76 76),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1823,(R (R Z6041 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u113 Z2558 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3855,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u88 Z1239 88),Z5133,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u38 Z2041 38),Z6554,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2787,Z7515,Z2787,Z2787⟩⟩,⟨⟨Z538,Z4202,Z538,Z538⟩,⟨Z1390,Z5358,Z1390,Z1390⟩,⟨Z2235,(R Z6860 u104 104),Z2235,Z2235⟩,⟨(R Z3023 u60 60),(R Z7797 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z3465,Z35,Z35⟩,⟨Z924,(R Z4741 u76 76),Z924,Z924⟩,⟨(R u93 Z1593 93),Z5688,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2461 u16 16),Z7213,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z180,Z3718,Z180,Z180⟩,⟨Z1095,(R Z4974 u76 76),Z1095,Z1095⟩,⟨Z1846,Z6170,Z1846,Z1846⟩,⟨(R u113 Z2612 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4011,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z6725,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2843,Z7535,Z2843,Z2843⟩⟩,⟨⟨Z569,Z4314,Z569,Z569⟩,⟨Z1413,Z5425,Z1413,Z1413⟩,⟨Z2260,(R (R Z6937 u16 16) u80 80),Z2260,Z2260⟩,(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3530,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z970,Z4787,Z970,Z970⟩,⟨Z1712,(R (R (R Z5744 u60 60) u96 96) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z7309,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z3762,Z244,Z244⟩,⟨(R u88 Z1133 88),(R Z5014 u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u45 (R u38 Z1879 38) 45),(R (R Z6298 u16 16) u80 80),(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨Z2661,(R (R (R Z7463 u16 16) u80 80) u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z447 65),(R Z4074 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1328,(R Z5236 u96 96),Z1328,Z1328⟩,⟨Z2171,(R (R Z6789 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u88 Z2879 88),(R Z7589 u104 104),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4406,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5491 u60 60) u124 124),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2305 45),Z6955,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3595,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z999,(R Z4849 u96 96),Z999,Z999⟩,⟨Z1789,Z5958,Z1789,Z1789⟩,⟨(R u49 Z2525 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3821,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 Z1178 88),Z5082,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u38 Z1948 38),(R (R Z6346 u16 16) u80 80),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2734,(R (R Z7482 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z506 u76 76),Z4143,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1354,(R (R Z5295 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2188,Z6832,Z2188,Z2188⟩,⟨(R (R Z2967 u60 60) u62 62),Z7720,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z741,(R (R Z4503 u60 60) u124 124),Z741,Z741⟩,⟨(R u93 Z1490 93),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3434,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,(R (R Z4698 u60 60) u124 124),Z883,Z883⟩,⟨(R u29 Z1554 29),Z5638,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),(R (R Z7193 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z159,Z3671,Z159,Z159⟩,⟨(R u88 Z1034 88),(R Z4940 u76 76),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1827,(R Z6070 u104 104),Z1827,Z1827⟩,⟨(R u49 Z2578 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z340,Z3866,Z340,Z340⟩,⟨(R (R u88 Z1248 88) u96 96),(R Z5142 u96 96),(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨(R u38 Z2045 38),(R Z6605 u104 104),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z2796 63),Z7519,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z555,(R (R Z4242 u60 60) u124 124),Z555,Z555⟩,⟨Z1394,(R Z5369 u96 96),Z1394,Z1394⟩,⟨Z2239,(R (R Z6886 u16 16) u80 80),Z2239,Z2239⟩,(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z931,(R (R (R Z4748 u60 60) u76 76) u124 124),Z931,Z931⟩,⟨(R Z1629 u16 16),(R (R Z5695 u60 60) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7293 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R Z189 u76 76),Z3725,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1114,(R Z4981 u76 76),Z1114,Z1114⟩,⟨Z1853,Z6210,Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z380,(R (R Z4038 u60 60) u124 124),Z380,Z380⟩,⟨(R u93 Z1293 93),(R Z5197 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z6766,Z2150,Z2150⟩,⟨Z2857,Z7546,Z2857,Z2857⟩⟩,⟨⟨Z579,Z4331,Z579,Z579⟩,⟨Z1418,Z5436,Z1418,Z1418⟩,⟨Z2270,(R (R Z6941 u16 16) u80 80),Z2270,Z2270⟩,(R u63 Z3229 63)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z982,Z4795,Z982,Z982⟩,⟨Z1736,(R (R Z5776 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2512 113),Z7314,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3767,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1139,(R Z5043 u76 76),Z1139,Z1139⟩,⟨(R u109 Z1917 109),(R (R Z6310 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2673,(R (R (R Z7467 u16 16) u80 80) u104 104),Z2673,Z2673⟩⟩,⟨⟨Z471,(R Z4095 u76 76),Z471,Z471⟩,⟨Z1336,Z5253,Z1336,Z1336⟩,⟨Z2176,Z6793,Z2176,Z2176⟩,⟨Z2893,(R Z7689 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z692 u16 16),Z4422,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1469 29),(R Z5510 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z6990,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1009,(R (R Z4865 u60 60) u124 124),Z1009,Z1009⟩,⟨(R u103 Z1798 103),Z5974,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2530 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3827,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u88 Z1182 88),Z5096,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u103 Z2016 103),Z6378,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u38 Z2746 38),(R (R Z7486 u16 16) u80 80),(R u38 Z2746 38),(R u38 Z2746 38)⟩⟩,⟨⟨(R Z511 u76 76),Z4162,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1358,(R (R Z5307 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2199,(R Z6840 u104 104),Z2199,Z2199⟩,⟨(R u126 Z2979 126),Z7738,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z750,(R Z4538 u96 96),Z750,Z750⟩,⟨(R u93 Z1496 93),Z5567,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z7078 u16 16) u80 80),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3454,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z901,(R (R Z4710 u60 60) u124 124),Z901,Z901⟩,⟨(R u29 Z1564 29),(R Z5657 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,(R (R Z7197 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z163,Z3689,Z163,Z163⟩,⟨(R u29 Z1050 29),(R (R (R Z4949 u60 60) u76 76) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1831,Z6094,Z1831,Z1831⟩,⟨(R u49 Z2588 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3881,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R (R u88 Z1252 88) u96 96),Z5150,(R (R u88 Z1252 88) u96 96),(R (R u88 Z1252 88) u96 96)⟩,⟨(R Z2055 u39 39),Z6642,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2816 103),Z7525,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z559 u76 76),Z4258,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1403,Z5378,Z1403,Z1403⟩,⟨Z2243,Z6907,Z2243,Z2243⟩,(R u126 Z3195 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,Z4758,Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3737,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1119 u24 24),(R (R Z4991 u76 76) u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1860,(R (R Z6234 u16 16) u80 80),Z1860,Z1860⟩,⟨Z2647,(R (R Z7455 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4055 u76 76),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1310,Z5209,Z1310,Z1310⟩,⟨Z2157,(R (R Z6780 u16 16) u80 80),Z2157,Z2157⟩,⟨(R Z2866 u24 24),Z7553,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R Z587 u16 16),Z4354,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1425,Z5449,Z1425,Z1425⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z6945 u16 16) u80 80),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z986,Z4816,Z986,Z986⟩,⟨(R Z1760 u102 102),(R (R Z5840 u60 60) u124 124),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2516 113),Z7318,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z275,Z3794,Z275,Z275⟩,⟨Z1160,(R Z5062 u96 96),Z1160,Z1160⟩,⟨(R u38 Z1931 38),(R (R Z6322 u16 16) u80 80),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2678 u124 124),(R (R Z7472 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z483,(R (R (R Z4111 u60 60) u76 76) u124 124),Z483,Z483⟩,⟨Z1344,(R Z5261 u96 96),Z1344,Z1344⟩,⟨Z2180,Z6801,Z2180,Z2180⟩,⟨(R u113 Z2921 113),(R Z7697 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z714,Z4450,Z714,Z714⟩,⟨(R u29 Z1475 29),(R Z5521 u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2319 109),(R Z7010 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1019,(R (R Z4898 u60 60) u124 124),Z1019,Z1019⟩,⟨(R u103 Z1809 103),Z5994,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2550 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z314,Z3842,Z314,Z314⟩,⟨Z1193,Z5109,Z1193,Z1193⟩,⟨(R u103 Z2022 103),Z6434,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u126 Z2762 126),Z7492,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z517,Z4171,Z517,Z517⟩,⟨Z1368,Z5335,Z1368,Z1368⟩,⟨Z2212,(R Z6848 u104 104),Z2212,Z2212⟩,⟨(R u126 Z2991 126),(R Z7745 u104 104),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4543 u60 60) u96 96) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7084,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3392⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30663 ok30663)
