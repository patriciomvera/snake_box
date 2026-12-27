import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s40687 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905775554745) (lf 12349243412) (lf 57349)) (node (lf 128104447385737) (lf 15033172003) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453641) (lf 136353133035596) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925315) (lf 1144052852273938510) (lf 1925315) (lf 1925315))) (node (node (lf 1122313) (lf 3326217) (lf 108862657576996) (lf 1122313)) (node (lf 7583834157) (lf 1080971124496269356) (lf 7583834157) (lf 7583834157)) (node (lf 114912724033677) (lf 9371864809538799108124) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751488355205487591464) (lf 1130538756467507222) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1220629) (lf 3293511) (lf 1044953874094161990) (lf 1220629)) (node (lf 9076626847213796245654) (lf 1117004870861127756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832672917) (lf 9297978762848117375020) (lf 14832672917) (lf 14832672917)) (node (lf 9298240007368015970476) (lf 1130533264412213352) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1351717) (lf 3252619) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 105564659515436) (lf 8523358271) (lf 8523358271)) (node (lf 2056413) (lf 9371864822732938641460) (lf 2056413) (lf 2056413)) (node (lf 68727329300533) (lf 130851011411976) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 1335435) (lf 1040507) (lf 7231862349700968775702) (lf 1335435)) (node (lf 15772016811) (lf 17047249022) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 138553498501216) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778560549) (lf 1130537656016338952) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885804043) (lf 3490077) (lf 7674728331454972461094) (lf 2885804043)) (node (lf 8929043885775664726162) (lf 1080959575597277230) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100948774286038799349235726) (lf 7527136365566029725736) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136904835670185) (lf 1130537658029604902) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5838659603) (lf 3277139) (lf 8781713142954398154832) (lf 5838659603)) (node (lf 1116998273120780456) (lf 1144031961552699459) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 12618104422856248573974) (lf 9150666019036560490540) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 132507192090799) (lf 8707502788712033533960) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 125906229436549) (lf 3506557) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575609) (lf 117659421818926) (lf 12953575609) (lf 12953575609)) (node (lf 15101305037) (lf 1144014369366589494) (lf 15101305037) (lf 15101305037)) (node (lf 16980549861) (lf 90169349013516) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 9463472261) (lf 1139548160517701820) (lf 108861718052886) (lf 9463472261)) (node (lf 130303739076749) (lf 774711505823563816) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769480) (lf 7527046286976412385308) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 1130534357749841932) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049483) (lf 3211569) (lf 13289062470) (lf 95118293049483)) (node (lf 134702859493557) (lf 918834390481076278) (lf 134702859493557) (lf 134702859493557)) (node (lf 12396716473473078771784) (lf 9371864816135868874792) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1941613) (lf 1130533261996294212) (lf 1941613) (lf 1941613))) (node (node (lf 221203) (lf 3440993) (lf 130857453863016) (lf 221203)) (node (lf 1564851) (lf 92369446043676) (lf 1564851) (lf 1564851)) (node (lf 9076798002144061571222) (lf 7527172397661583638574) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 62129856913489) (lf 8707610875103090622472) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 96218610196615) (lf 13087604776) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953940559313576148996) (lf 139650057355316) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101321431) (lf 9372062987713613070400) (lf 15101321431) (lf 15101321431)) (node (lf 69826975162423) (lf 81373390077966) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 8781397866791225835556) (lf 2617368583)) (node (lf 131404458746023) (lf 1134999476013858856) (lf 131404458746023) (lf 131404458746023)) (node (lf 59929625468997) (lf 7527091322972686172188) (lf 59929625468997) (lf 59929625468997)) (node (lf 15503777959) (lf 16845488142) (lf 15503777959) (lf 15503777959))) (node (node (lf 1215997189164187654) (lf 3350935) (lf 972891881875308612) (lf 1215997189164187654)) (node (lf 11437512784544503578646) (lf 1144021520621748288) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990867) (lf 783720898397323308) (lf 1990867) (lf 1990867)) (node (lf 139104127639757) (lf 1130531063778312272) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14966513807) (lf 3391851) (lf 14966513807) (lf 14966513807)) (node (lf 8389107757) (lf 95668786282536) (lf 8389107757) (lf 8389107757)) (node (lf 761939) (lf 9298276001523035996206) (lf 761939) (lf 761939)) (node (lf 132507124957392) (lf 8707754990291166740488) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 57727112241189) (lf 13087801408) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217785703672605851654) (lf 131954281152576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101305041) (lf 963882476215320652) (lf 15101305041) (lf 15101305041)) (node (lf 140204310323415) (lf 114358739402766) (lf 140204310323415) (lf 140204310323415))))) (node (node (node (node (lf 155659) (lf 136905641238745) (lf 8560181044298291658772) (lf 155659)) (node (lf 1044928033423917192) (lf 16107462768) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 15033172046) (lf 57729259970569) (lf 57729259970569)) (node (lf 1597603) (lf 1130484879457419272) (lf 1597603) (lf 1597603))) (node (node (lf 9740205152082650513412) (lf 3162383) (lf 1071975469576732708) (lf 9740205152082650513412)) (node (lf 1369155863667130408) (lf 1135014320024813612) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 130305886822541) (lf 1144000075715428380) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789404841) (lf 1130512369127571492) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3557007381) (lf 3391821) (lf 127556637229126) (lf 3557007381)) (node (lf 101717107974313) (lf 117660831105102) (lf 101717107974313) (lf 101717107974313)) (node (lf 1098999269854691476) (lf 9298023798844391161900) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 69826572574799) (lf 16846225512) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 88255274378863047984037892) (lf 3424633) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575607) (lf 117659287601196) (lf 12953575607) (lf 12953575607)) (node (lf 1728715) (lf 7527136373262611120182) (lf 1728715) (lf 1728715)) (node (lf 139104933028083) (lf 828743704692031500) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 7158066364012550996100) (lf 2056435) (lf 90170020102166) (lf 7158066364012550996100)) (node (lf 3020251173) (lf 878297595318222876) (lf 3020251173) (lf 3020251173)) (node (lf 114912455598217) (lf 139654083887216) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 666609718919331852) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3227941) (lf 108862791794726) (lf 11476787339)) (node (lf 11363464594523139899412) (lf 1144021519413788718) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 44535523156041) (lf 7896107275837910876200) (lf 44535523156041) (lf 44535523156041)) (node (lf 9150634525732254580904) (lf 138001998348358) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14429642899) (lf 3408215) (lf 135253889826896) (lf 14429642899)) (node (lf 499739) (lf 1117024662070427760) (lf 499739) (lf 499739)) (node (lf 119311441748119) (lf 7379517380278345973806) (lf 119311441748119) (lf 119311441748119)) (node (lf 140203773485231) (lf 7674512142180183867400) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8412526037914533249156) (lf 3408255) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 138550143057966) (lf 565315) (lf 565315)) (node (lf 2072797) (lf 9298059838636526469184) (lf 2072797) (lf 2072797)) (node (lf 9298276040563618513076) (lf 107761535320076) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 10000375941) (lf 14093884496544902398014) (lf 1108004265656238102) (lf 10000375941)) (node (lf 1062952877763674252) (lf 900812295390167080) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7181279307) (lf 7527055294175667142684) (lf 7181279307) (lf 7181279307)) (node (lf 7986798663) (lf 1130485979371716622) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479093893) (lf 3391797) (lf 13960151120) (lf 112710479093893)) (node (lf 103915996881045) (lf 1144014371850010678) (lf 103915996881045) (lf 103915996881045)) (node (lf 132506252353741) (lf 8265105207707556298792) (lf 132506252353741) (lf 132506252353741)) (node (lf 68726792478765) (lf 13154345028) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10478164980977407000588) (lf 3539297) (lf 135255768875116) (lf 10478164980977407000588)) (node (lf 2056371) (lf 100066027552796) (lf 2056371) (lf 2056371)) (node (lf 15101272279) (lf 918829986730311726) (lf 15101272279) (lf 15101272279)) (node (lf 7584194665) (lf 1044936277747367944) (lf 7584194665) (lf 7584194665))) (node (node (lf 100617059360903) (lf 11678277678) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 12214452278) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827031) (lf 8855355999663247949896) (lf 1827031) (lf 1827031)) (node (lf 140204444672243) (lf 828752500919402510) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 4765048839) (lf 3326211) (lf 1044936279626416164) (lf 4765048839)) (node (lf 1071952929991475342) (lf 878300894926897196) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827885064449117683724) (lf 7527136358968959959068) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66527500754985) (lf 1130531059751780372) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11745222795) (lf 3506497) (lf 114362363281476) (lf 11745222795)) (node (lf 101717107957911) (lf 963880284506996808) (lf 101717107957911) (lf 101717107957911)) (node (lf 16309182611) (lf 6715425585324827770924) (lf 16309182611) (lf 16309182611)) (node (lf 132507057823949) (lf 1130538760359821392) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1843393) (lf 3309933) (lf 1843393) (lf 1843393)) (node (lf 12953559197) (lf 109962437656616) (lf 12953559197) (lf 12953559197)) (node (lf 778323) (lf 7379562419573154644020) (lf 778323) (lf 778323)) (node (lf 7852679251) (lf 8707800026287440527368) (lf 7852679251) (lf 7852679251))) (node (node (lf 2751766537) (lf 13690830883) (lf 2751766537) (lf 2751766537)) (node (lf 118210990497927) (lf 112163608428616) (lf 118210990497927) (lf 118210990497927)) (node (lf 876647) (lf 1144026463994495052) (lf 876647) (lf 876647)) (node (lf 9372063017957968363734) (lf 127552879132686) (lf 9372063017957968363734) (lf 9372063017957968363734))))) (node (node (node (node (lf 1204357) (lf 1121531563521933528) (lf 1062968269248233492) (lf 1204357)) (node (lf 3154485291) (lf 16643981379) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614661) (lf 17046683726) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852597349) (lf 138001058430984) (lf 7852597349) (lf 7852597349))) (node (node (lf 109960357789828) (lf 3375385) (lf 9076843009546522525732) (lf 109960357789828)) (node (lf 7717969971) (lf 810743601377476654) (lf 7717969971) (lf 7717969971)) (node (lf 8707854109071898132620) (lf 7527046293573482151976) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803301) (lf 138001058676774) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12147925139) (lf 3359055) (lf 1044953874765250640) (lf 12147925139)) (node (lf 136901614297257) (lf 138551552344142) (lf 136901614297257) (lf 136901614297257)) (node (lf 1761367) (lf 8855355984270085161004) (lf 1761367) (lf 1761367)) (node (lf 69826438324271) (lf 1130537662861443182) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95119098552453) (lf 3539321) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292335) (lf 138550008840236) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 918834384776822838) (lf 1810525) (lf 1810525)) (node (lf 139104664576181) (lf 6051207673089068548108) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2483101701) (lf 14020088513050675347516) (lf 936849887629803542) (lf 2483101701)) (node (lf 7315234829) (lf 900827138327379996) (lf 7315234829) (lf 7315234829)) (node (lf 128107668971721) (lf 6641584557038233780252) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547845) (lf 1130494775330652172) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3211559) (lf 1108004266729979942) (lf 1155085)) (node (lf 101716973740197) (lf 918841538447507508) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843434569) (lf 9298059825442386935848) (lf 62127843434569) (lf 62127843434569)) (node (lf 109412288176133265261412394) (lf 138004682702958) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14429905047) (lf 3539287) (lf 1099008065946943596) (lf 14429905047)) (node (lf 1007679) (lf 1144046255204073539) (lf 1007679) (lf 1007679)) (node (lf 119311441649815) (lf 8855256906177794457646) (lf 119311441649815) (lf 119311441649815)) (node (lf 1080995317913796782) (lf 7305649318299359805448) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 56628540153895) (lf 3539327) (lf 56628540153895) (lf 56628540153895)) (node (lf 1614019) (lf 109963242962996) (lf 1614019) (lf 1614019)) (node (lf 16980353181) (lf 9150503900445091135552) (lf 16980353181) (lf 16980353181)) (node (lf 66528440377399) (lf 108861046964236) (lf 66528440377399) (lf 66528440377399)))) (node (node (node (lf 13221666949) (lf 1148555360443678942) (lf 9003074039953478221846) (lf 13221666949)) (node (lf 3154436111) (lf 918841537642201128) (lf 3154436111) (lf 3154436111)) (node (lf 15772246155) (lf 9150368772665060474908) (lf 15772246155) (lf 15772246155)) (node (lf 16577798375) (lf 1130512367651176462) (lf 16577798375) (lf 16577798375))) (node (node (lf 918820095354028164) (lf 3424567) (lf 15570763880) (lf 918820095354028164)) (node (lf 9002857885867424759956) (lf 105558351282211) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131956429430988) (lf 9371954888128416448552) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129722466349) (lf 138003206422598) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10537312397) (lf 3260771) (lf 10537312397) (lf 10537312397)) (node (lf 4362575925) (lf 10469621788) (lf 4362575925) (lf 4362575925)) (node (lf 136904298930391) (lf 1080959575597367342) (lf 136904298930391) (lf 136904298930391)) (node (lf 132507192107241) (lf 7674728314962298044424) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6715398561535624495238) (lf 12080144436) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15369609413) (lf 136351656640566) (lf 15369609413) (lf 15369609413)) (node (lf 1585320401457348688) (lf 1080973869248528456) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204444672215) (lf 8560027918612425900046) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 7305793448880598712356) (lf 13355786375)) (node (lf 3154485289) (lf 864785697394393132) (lf 3154485289) (lf 3154485289)) (node (lf 114912724082885) (lf 9371810766343270563868) (lf 114912724082885) (lf 114912724082885)) (node (lf 57731139051561) (lf 16845537300) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 3422724115) (lf 3195205) (lf 14497120324) (lf 3422724115)) (node (lf 101717107859607) (lf 1117002671837872200) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443400389) (lf 7896017206044386557996) (lf 16443400389) (lf 16443400389)) (node (lf 132507057627309) (lf 138004280311912) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 303139) (lf 3457393) (lf 303139) (lf 303139)) (node (lf 16980091061) (lf 123156577386536) (lf 16980091061) (lf 16980091061)) (node (lf 680011) (lf 9298023803242437673012) (lf 680011) (lf 680011)) (node (lf 16577880275) (lf 1062968268442927112) (lf 16577880275) (lf 16577880275))) (node (node (lf 101716168335525) (lf 639011) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035937878814244998) (lf 131954818023496) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990885) (lf 9371909871923351961676) (lf 1990885) (lf 1990885)) (node (lf 9372063017957162926262) (lf 82473304375316) (lf 9372063017957162926262) (lf 9372063017957162926262))))) (node (node (node (node (lf 1204359) (lf 1121531562716496056) (lf 127553281785876) (lf 1204359)) (node (lf 11745468587) (lf 16912449603) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013063) (lf 138552827412566) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315693637) (lf 138003205914632) (lf 7315693637) (lf 7315693637))) (node (node (lf 109962438189188) (lf 3375389) (lf 118759605190694) (lf 109962438189188)) (node (lf 16308936883) (lf 864786796906020910) (lf 16308936883) (lf 16308936883)) (node (lf 44535523106831) (lf 9297969753449839362088) (lf 44535523106831) (lf 44535523106831)) (node (lf 128108474212521) (lf 138003206160422) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12147925125) (lf 3244369) (lf 14497218640) (lf 12147925125)) (node (lf 136902151184553) (lf 1117010366271782998) (lf 136902151184553) (lf 136902151184553)) (node (lf 12618104422856248672326) (lf 1080958476085739564) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 61029808201775) (lf 16846323828) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 125905424130181) (lf 3391869) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325167) (lf 105564793733166) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 9298077847537477845046) (lf 8389369933) (lf 8389369933)) (node (lf 139104933028021) (lf 7231862344203410636812) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 4630618117) (lf 139104664527037) (lf 7305793441184017317910) (lf 4630618117)) (node (lf 130303739125925) (lf 1080971123422527516) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769540) (lf 6420241642551826022428) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892455) (lf 1130517865075179532) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3309867) (lf 936856486981271620) (lf 42334217805837)) (node (lf 134702322573477) (lf 1144013269854871604) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192781) (lf 8265060171711282511912) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943819) (lf 1130512371275055172) (lf 16040943819) (lf 16040943819))) (node (node (lf 18790662164) (lf 3539291) (lf 16376332404) (lf 18790662164)) (node (lf 1564861) (lf 1144050653250650179) (lf 1564861) (lf 1564861)) (node (lf 135804653068487) (lf 7527136368864564609070) (lf 135804653068487) (lf 135804653068487)) (node (lf 1974385) (lf 828753600028393480) (lf 1974385) (lf 1974385))) (node (node (lf 88859811084653856798556166) (lf 10940022812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 123157382692916) (lf 1613893) (lf 1613893)) (node (lf 8523620447) (lf 1135012667535769664) (lf 8523620447) (lf 8523620447)) (node (lf 66528440148023) (lf 1108004264985149452) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 1006706695) (lf 9408965512754617893054) (lf 7231871364596804927524) (lf 1006706695)) (node (lf 91277957943849737030778894) (lf 1080956277062172707) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928551710789) (lf 7527082315773431414812) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911047) (lf 1130533258372415502) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828892453707908) (lf 3359035) (lf 7674737355146901635140) (lf 918828892453707908)) (node (lf 1499191) (lf 1116999922857476160) (lf 1499191) (lf 1499191)) (node (lf 7718232147) (lf 9372080988917983051816) (lf 7718232147) (lf 7718232147)) (node (lf 110016382146554406048989228) (lf 1130537660177088582) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1564823) (lf 3211625) (lf 1564823) (lf 1564823)) (node (lf 4094074925) (lf 136349911810076) (lf 4094074925) (lf 4094074925)) (node (lf 16711885001) (lf 9298122879135705120814) (lf 16711885001) (lf 16711885001)) (node (lf 1085498367919587536) (lf 107761266884616) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 8486322024707295297670) (lf 12214362166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834058006599) (lf 112163071557696) (lf 47834058006599) (lf 47834058006599)) (node (lf 193520556802128) (lf 9150666034429723279432) (lf 193520556802128) (lf 193520556802128)) (node (lf 136905775308983) (lf 90169483231246) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 11208417415) (lf 3178761) (lf 972886382169604132) (lf 11208417415)) (node (lf 7583686697) (lf 94568939372588) (lf 7583686697) (lf 7583686697)) (node (lf 112713566560397) (lf 7896125283639350624284) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807751488355205487820872) (lf 138003206029334) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 14161191059) (lf 3342661) (lf 8560226107782356140102) (lf 14161191059)) (node (lf 135801968320663) (lf 112155421147203) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443449541) (lf 7527091331768779194412) (lf 16443449541) (lf 16443449541)) (node (lf 139104127393965) (lf 138005219836022) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1351843) (lf 3228021) (lf 1351843) (lf 1351843)) (node (lf 9298023808193998979228) (lf 139649252048936) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 104576584825608356753915930) (lf 7896125296833490157620) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2007157) (lf 127552476479496) (lf 2007157) (lf 2007157))) (node (node (lf 128105521160359) (lf 14362001443) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453701) (lf 13690847308) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990887) (lf 9372062994310682837068) (lf 1990887) (lf 1990887)) (node (lf 206716307161204) (lf 972867689397911572) (lf 206716307161204) (lf 206716307161204)))))) (node (node (node (node (node (lf 90117) (lf 136905775456473) (lf 7305793440084505690132) (lf 90117)) (node (lf 128105521160329) (lf 15033720928) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 138552156323916) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 2056219) (lf 1925283) (lf 1925283))) (node (node (lf 4899020807) (lf 3195149) (lf 114360215797796) (lf 4899020807)) (node (lf 7583834153) (lf 1116987276527599660) (lf 7583834153) (lf 7583834153)) (node (lf 130306155323533) (lf 1080949679992717340) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807751488355205353373736) (lf 16845553686) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1946329107) (lf 3342663) (lf 1108004268877463622) (lf 1946329107)) (node (lf 9076653869361651826838) (lf 1135019269370642508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443285653) (lf 7527136367765052981292) (lf 16443285653) (lf 16443285653)) (node (lf 9298226494919463764140) (lf 1130534363923857512) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 29140078370853) (lf 3342711) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309039) (lf 109962706092076) (lf 4228309039) (lf 4228309039)) (node (lf 1827027) (lf 1144013269854961716) (lf 1827027) (lf 1827027)) (node (lf 13724936103172250681444) (lf 134149546344456) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 1597579) (lf 1007723) (lf 7305649325995941199894) (lf 1597579)) (node (lf 15771984011) (lf 756690503801831452) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147913) (lf 139653010145376) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 1130538755527983112) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 3522845) (lf 8560172046994641551398) (lf 9597722763)) (node (lf 1482805) (lf 1116988376039227438) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465358) (lf 8855301938875533361192) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579048063176) (lf 1130538757541249062) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5838659591) (lf 3293523) (lf 129756331606096) (lf 5838659591)) (node (lf 1116998273120764072) (lf 1135030259721961539) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 103367511432038389123694614) (lf 9298276000423524368428) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140203907735783) (lf 6124985639985762959368) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6641602578041397330052) (lf 3539325) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559225) (lf 123156980039726) (lf 12953559225) (lf 12953559225)) (node (lf 16980386013) (lf 7527172407557188288576) (lf 16980386013) (lf 16980386013)) (node (lf 139104664461493) (lf 1062950676525318156) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 10000343173) (lf 9335178535360133824700) (lf 972891878788300822) (lf 10000343173)) (node (lf 846771849111306380) (lf 774711499381112872) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262142083443753096) (lf 6715398554930970476572) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986864231) (lf 1130537656284774412) (lf 7986864231) (lf 7986864231))) (node (node (lf 112710479093899) (lf 3244337) (lf 118761215950928) (lf 112710479093899)) (node (lf 101716973625493) (lf 963870386754863158) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716473473078755400) (lf 963862685006020648) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 68727060930667) (lf 1130534361507938372) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 221195) (lf 3473761) (lf 134155988795496) (lf 221195)) (node (lf 1564843) (lf 94568469331996) (lf 1564843) (lf 1564843)) (node (lf 9076770979996205891734) (lf 900815588220796974) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7584211049) (lf 91268592222216) (lf 7584211049) (lf 7584211049))) (node (node (lf 127005338443943) (lf 11544059948) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940561512599404548) (lf 105565330604086) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 17114603743) (lf 9372081002112122585152) (lf 17114603743) (lf 17114603743)) (node (lf 69826975031351) (lf 6051207674188580175886) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4764852231) (lf 3260675) (lf 91270471270436) (lf 4764852231)) (node (lf 131403384938639) (lf 1144006675268616232) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 819740899323330588) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 1130493676355878932) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1216014781350232070) (lf 3375425) (lf 8560226106682844512324) (lf 1216014781350232070)) (node (lf 11437512780695877238806) (lf 918844280247222339) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728659) (lf 8855220876281263800364) (lf 1728659) (lf 1728659)) (node (lf 139104127639725) (lf 1130533262801600592) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 122058542596238) (lf 3457387) (lf 122058542596238) (lf 122058542596238)) (node (lf 8389107741) (lf 98967321215016) (lf 8389107741) (lf 8389107741)) (node (lf 761931) (lf 9372080992216517935150) (lf 761931) (lf 761931)) (node (lf 132506990739664) (lf 108860778528776) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 2751782921) (lf 13422362659) (lf 2751782921) (lf 2751782921)) (node (lf 98531217821732469624815622) (lf 136352327729216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101272273) (lf 1080976068271784012) (lf 15101272273) (lf 15101272273)) (node (lf 140204310323383) (lf 1062968268845580302) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136905641238713) (lf 108861583835156) (lf 77978150488493595035746308)) (node (lf 1044936279962468488) (lf 16107044931) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874249) (lf 16107044942) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 1130485978969063432) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261111943) (lf 3211535) (lf 1098997067341004836) (lf 110512261111943)) (node (lf 1369155863667114024) (lf 1144008874291871788) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 8707854109071898132676) (lf 9298275991627431346204) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835915977) (lf 1130531060825522212) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10182836931262867980292) (lf 3457357) (lf 129755660517446) (lf 10182836931262867980292)) (node (lf 136901614297269) (lf 131948912164899) (lf 136901614297269) (lf 136901614297269)) (node (lf 1098997070428668052) (lf 9371810775139363586092) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 69826572574767) (lf 1130534364192292972) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 88255274414891845003001860) (lf 3449251) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 123156845821996) (lf 12953575599) (lf 12953575599)) (node (lf 2056403) (lf 864791189248278582) (lf 2056403) (lf 2056403)) (node (lf 16712114419) (lf 7231790286609372577804) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 1089541) (lf 2056427) (lf 828753600967917590) (lf 1089541)) (node (lf 7315234859) (lf 878300893853155356) (lf 7315234859) (lf 7315234859)) (node (lf 128107668906181) (lf 138555109113976) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 1130484879725854732) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3309861) (lf 8560226090190170095654) (lf 13624270987)) (node (lf 11363716799950764785700) (lf 878307492533633076) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 53331750412365) (lf 8265042157312772997160) (lf 53331750412365) (lf 53331750412365)) (node (lf 9150666052579047833768) (lf 16846094520) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 118209782145171) (lf 3424599) (lf 1062977069904658536) (lf 118209782145171)) (node (lf 1007677) (lf 1135039058432458864) (lf 1007677) (lf 1007677)) (node (lf 122610110881991) (lf 7527091332868290822190) (lf 122610110881991) (lf 122610110881991)) (node (lf 140203773452463) (lf 8707538817509052563464) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8412526040113556504708) (lf 3441023) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 139649654702126) (lf 581699) (lf 581699)) (node (lf 1810589) (lf 918839882334961728) (lf 1810589) (lf 1810589)) (node (lf 2023543) (lf 972886380558991372) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074117765) (lf 14093884496544365527102) (lf 14496743446) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 900827139132686376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99740291179273090748661770) (lf 783712102304301084) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798631) (lf 1130494775464869902) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552835717) (lf 3424565) (lf 135254427238518) (lf 112711552835717)) (node (lf 134702322458773) (lf 1144014369366499382) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353737) (lf 9150548923247225389096) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722662989) (lf 16845930564) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10478164998020038606868) (lf 3162467) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056363) (lf 105563585773596) (lf 2056363) (lf 2056363)) (node (lf 14564384969) (lf 8855355985369596788782) (lf 14564384969) (lf 14564384969)) (node (lf 7584194641) (lf 1062950676256882696) (lf 7584194641) (lf 7584194641))) (node (node (lf 127005875364007) (lf 11677491246) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369576645) (lf 117659958689846) (lf 15369576645) (lf 15369576645)) (node (lf 2089183) (lf 9150503904843137646664) (lf 2089183) (lf 2089183)) (node (lf 136905775538391) (lf 7231862345302922264590) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 1062950678135930916) (lf 9597689991)) (node (lf 1071961176664260750) (lf 819749701120606252) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939109294114947084) (lf 864776895597117468) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642341) (lf 1130533258775068692) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11745222791) (lf 3522881) (lf 1044953873959944260) (lf 11745222791)) (node (lf 135802102669491) (lf 1080973869248479267) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564352197) (lf 7084360466799689891884) (lf 14564352197) (lf 14564352197)) (node (lf 132507057823917) (lf 13959299099) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 15101075613) (lf 3162479) (lf 15101075613) (lf 15101075613)) (node (lf 16980123837) (lf 112161460944936) (lf 16980123837) (lf 16980123837)) (node (lf 778315) (lf 7527136372163099492404) (lf 778315) (lf 778315)) (node (lf 7986896979) (lf 8781587002582412951560) (lf 7986896979) (lf 7986896979))) (node (node (lf 7046766629) (lf 13691543628) (lf 7046766629) (lf 7046766629)) (node (lf 127008023044231) (lf 13422411848) (lf 127008023044231) (lf 127008023044231)) (node (lf 106994141370981130044981282) (lf 8855401037858544992332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9372063017957968363702) (lf 129751902421006) (lf 9372063017957968363702) (lf 9372063017957968363702))))) (node (node (node (node (lf 1335429) (lf 1121531563521933496) (lf 1108004265522020372) (lf 1335429)) (node (lf 3154468875) (lf 16644595832) (lf 3154468875) (lf 3154468875)) (node (lf 119310502125765) (lf 123159664394326) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258181) (lf 1130511267736879112) (lf 7047258181) (lf 7047258181))) (node (node (lf 900812293645844612) (lf 3408153) (lf 127554355527716) (lf 900812293645844612)) (node (lf 92487031301390908245950482) (lf 878300895061114926) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854107422429315212) (lf 9371720700947792756776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789388489) (lf 1130511269750145062) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 99516339626117) (lf 3457359) (lf 1062968273274765392) (lf 99516339626117)) (node (lf 106115288703145) (lf 139646433083459) (lf 106115288703145) (lf 106115288703145)) (node (lf 65426781003847) (lf 9298077842039919706156) (lf 65426781003847) (lf 65426781003847)) (node (lf 61030076637231) (lf 1130538762373087342) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 125905692598437) (lf 3187075) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564855) (lf 139649520484396) (lf 1564855) (lf 1564855)) (node (lf 6510321741) (lf 7896125297933001785398) (lf 6510321741) (lf 6510321741)) (node (lf 16443662517) (lf 82472767504396) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4630585349) (lf 14020088513050675216444) (lf 118759605059606) (lf 4630585349)) (node (lf 59926403915789) (lf 918841536836894748) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013001) (lf 7379454319987958022172) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547813) (lf 138001058463756) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957888523) (lf 3227943) (lf 14496874534) (lf 24740957888523)) (node (lf 101716973740181) (lf 963877534721294388) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192783) (lf 9371846801737359360040) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040960235) (lf 138005085356148) (lf 16040960235) (lf 16040960235))) (node (node (lf 963870385950048390) (lf 3359067) (lf 15839461484) (lf 963870385950048390)) (node (lf 417835) (lf 1144046259834699888) (lf 417835) (lf 417835)) (node (lf 135804250415255) (lf 9150404811357684154414) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144046262788374702) (lf 972867688592605192) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 30239724199943) (lf 112163272884259) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630403) (lf 112162266251316) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 9298077853035035983936) (lf 1826911) (lf 1826911)) (node (lf 69827109511255) (lf 114358605185036) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 13221798021) (lf 1148555360443678910) (lf 129752439291926) (lf 13221798021)) (node (lf 7449468967) (lf 963862690173468712) (lf 7449468967) (lf 7449468967)) (node (lf 1053954476615417994) (lf 9297942725255005323292) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257863) (lf 1130517865209397262) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891447050372) (lf 3473719) (lf 15839199340) (lf 918828891447050372)) (node (lf 9002839869819446395028) (lf 107215269249088) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131956429430984) (lf 9150666016837537234984) (lf 131956429430984) (lf 131956429430984)) (node (lf 68726792429645) (lf 1130531063107223622) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14832345229) (lf 3309923) (lf 14832345229) (lf 14832345229)) (node (lf 4362575917) (lf 117658213859356) (lf 4362575917) (lf 4362575917)) (node (lf 136903762043081) (lf 1116988373153202222) (lf 136903762043081) (lf 136903762043081)) (node (lf 132507192107217) (lf 972885280778911752) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8486322024707362447522) (lf 13087703092) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13758931077) (lf 138550679928886) (lf 13758931077) (lf 13758931077)) (node (lf 193520556818524) (lf 1135017065582280776) (lf 193520556818524) (lf 193520556818524)) (node (lf 140204444672183) (lf 8781388847497343172622) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 972885282657959972) (lf 10134610055)) (node (lf 4362461229) (lf 878307491996762156) (lf 4362461229) (lf 4362461229)) (node (lf 130306155323595) (lf 7527172387765978988572) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528037642313) (lf 1130494776001740822) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5570207763) (lf 3227973) (lf 127556503011396) (lf 5570207763)) (node (lf 135802102669479) (lf 1135017070347386952) (lf 135802102669479) (lf 135802102669479)) (node (lf 14161584277) (lf 9297969755648862617644) (lf 14161584277) (lf 14161584277)) (node (lf 139104127590605) (lf 138004548747372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 319523) (lf 3482023) (lf 319523) (lf 319523)) (node (lf 12684992669) (lf 131952670539816) (lf 12684992669) (lf 12684992669)) (node (lf 1007699) (lf 7527172400960118521908) (lf 1007699) (lf 1007699)) (node (lf 16577880243) (lf 1108004264716713992) (lf 16577880243) (lf 16577880243))) (node (node (lf 92919941079177) (lf 1335374) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 136352864600136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876163) (lf 9150666036628746534988) (lf 1876163) (lf 1876163)) (node (lf 9372058511608756486326) (lf 828752501322055700) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1335431) (lf 1121530463204868280) (lf 9003074038853966594068) (lf 1335431)) (node (lf 11611234443) (lf 16913031292) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 139652339056726) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693605) (lf 1130531058946473992) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 3391773) (lf 1044936279760633894) (lf 1006739467)) (node (lf 12282388627) (lf 900815593925050414) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806735) (lf 7379517376979811090472) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905372803273) (lf 1130531060959739942) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 810733704834072708) (lf 3293521) (lf 8707908152260916215888) (lf 810733704834072708)) (node (lf 864792845495992488) (lf 1135024764781297750) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12617996332616565440534) (lf 1135001672419491884) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 69826438094895) (lf 16846340214) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 99517413499013) (lf 3416479) (lf 99517413499013) (lf 99517413499013)) (node (lf 2089151) (lf 109962840309806) (lf 2089151) (lf 2089151)) (node (lf 6241755165) (lf 9371864823832450269238) (lf 6241755165) (lf 6241755165)) (node (lf 16712114405) (lf 7305649320498383061004) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 2483200005) (lf 1139548161054703836) (lf 7674728322658879438870) (lf 2483200005)) (node (lf 130303739125901) (lf 1116999920441557020) (lf 130303739125901) (lf 130303739125901)) (node (lf 7969930299079227113608) (lf 6641602571436743295004) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 138003205947404) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887652997285959254020) (lf 3457325) (lf 1044942878038360132) (lf 9887652997285959254020)) (node (lf 134702322573461) (lf 1144021519816441908) (lf 134702322573461) (lf 134702322573461)) (node (lf 62128917192777) (lf 8855355982071061905448) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943787) (lf 1130517868833275972) (lf 16040943787) (lf 16040943787))) (node (node (lf 18790662152) (lf 3318163) (lf 16510550134) (lf 18790662152)) (node (lf 1548467) (lf 1144050657881211000) (lf 1548467) (lf 1548467)) (node (lf 135804116066455) (lf 864786791201767470) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129856946281) (lf 7674593206973476683784) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88859811120682653817520134) (lf 10469531676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940561512800755778) (lf 131953475846196) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6376054863) (lf 1144019866924728384) (lf 6376054863) (lf 6376054863)) (node (lf 69826975260759) (lf 14496661516) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1543577607) (lf 3162371) (lf 7305658340891777351716) (lf 1543577607)) (node (lf 96218744414351) (lf 1080971124227833896) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 9297969746852769595420) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911015) (lf 1130534357884059662) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3391803) (lf 972886384317087812) (lf 1171471)) (node (lf 65424633159703) (lf 1135012667535679552) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151123) (lf 6641611587432091074604) (lf 5839151123) (lf 5839151123)) (node (lf 139104396091627) (lf 1130538759688732742) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1826967) (lf 3228009) (lf 1826967) (lf 1826967)) (node (lf 4094074909) (lf 138548935098396) (lf 4094074909) (lf 4094074909)) (node (lf 136904298930377) (lf 9150666020136072118318) (lf 136904298930377) (lf 136904298930377)) (node (lf 132507124990184) (lf 7674737322161552801800) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1384489) (lf 13087719478) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 12885540928) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101321433) (lf 9372026963314640552008) (lf 15101321433) (lf 15101321433)) (node (lf 140204310421719) (lf 91268994875406) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13355901063) (lf 3211529) (lf 8560181053094384680996) (lf 13355901063)) (node (lf 7583834159) (lf 107213927071788) (lf 7583834159) (lf 7583834159)) (node (lf 130305886871693) (lf 8855355975473992138780) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807751488355205487820840) (lf 1130533258909286422) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 12013723795) (lf 3162439) (lf 8707800060372300988486) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 112163272900684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564237461) (lf 819749695416352812) (lf 14564237461) (lf 14564237461)) (node (lf 9298240007368016167116) (lf 1769499) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1368227) (lf 3277173) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 95669054717996) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 8855355988668131672116) (lf 1827037) (lf 1827037)) (node (lf 68727597867123) (lf 8781713103371979554824) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 128104447402121) (lf 14362632278) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 117661435084876) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 9372081008709192351820) (lf 1892547) (lf 1892547)) (node (lf 206716307161192) (lf 90169885884436) (lf 206716307161192) (lf 206716307161192)))))) (node (node (node (node (node (lf 286725) (lf 136905775456441) (lf 7674728321559367811092) (lf 286725)) (node (lf 828755251310133384) (lf 15033172035) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874309) (lf 139651667968076) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990851) (lf 1130480481410842632) (lf 1990851) (lf 1990851))) (node (node (lf 4899020805) (lf 3244301) (lf 1044953871812460580) (lf 4899020805)) (node (lf 1369129474180087848) (lf 1116999921515298860) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 130306960629957) (lf 1116978477548552220) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905372803303) (lf 1130494776941264932) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3556941843) (lf 3457353) (lf 14497136710) (lf 3556941843)) (node (lf 9076653868811560468630) (lf 1144026463994478659) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269854691524) (lf 864785691690139692) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9298240007367613317292) (lf 1130537662458789992) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88253503491431971867082756) (lf 3375481) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341879) (lf 112161729380396) (lf 8523341879) (lf 8523341879)) (node (lf 1827019) (lf 9372062981116543303732) (lf 1827019) (lf 1827019)) (node (lf 13724918087124272316468) (lf 135249057988616) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 1335443) (lf 2072827) (lf 8560027923010472411158) (lf 1335443)) (node (lf 8633859947400709554314) (lf 774708756574732316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013061) (lf 136355548954736) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443580645) (lf 16845438984) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3178789) (lf 107763280150566) (lf 11476770955)) (node (lf 64324987412517) (lf 1135002774548742190) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644900102929432590) (lf 7527172394363048755240) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052579048063144) (lf 16845684774) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5838921751) (lf 3342675) (lf 130855843250256) (lf 5838921751)) (node (lf 516157) (lf 1144037459110920259) (lf 516157) (lf 516157)) (node (lf 119311441748167) (lf 9372062976718496792620) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192058031) (lf 7231790284410349322248) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8412526040113757855906) (lf 3359103) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115624304824) (lf 131953073193006) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101304989) (lf 900825483825446976) (lf 15101304989) (lf 15101304989)) (node (lf 16980549813) (lf 12349177868) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 11074084997) (lf 2089087) (lf 114359276273686) (lf 11074084997)) (node (lf 1062952877763674276) (lf 810740302842593320) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 7084333436405832597532) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 1130538755796418572) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835723) (lf 3277107) (lf 1044949475108126800) (lf 112711552835723)) (node (lf 134702591025317) (lf 1080963977066709046) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 1116985074618318888) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722712141) (lf 1130537660042870852) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1286173) (lf 3490145) (lf 135255500439656) (lf 1286173)) (node (lf 2056383) (lf 95667980976156) (lf 2056383) (lf 2056383)) (node (lf 9076798002144061472918) (lf 8855337970971087274030) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7584211025) (lf 882806691161735176) (lf 7584211025) (lf 7584211025))) (node (node (lf 100616656707719) (lf 11543273516) (lf 100616656707719) (lf 100616656707719)) (node (lf 13758963909) (lf 109963377180726) (lf 13758963909) (lf 13758963909)) (node (lf 1843423) (lf 918844280381472840) (lf 1843423) (lf 1843423)) (node (lf 113038991888536552793096246) (lf 82472901722126) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 2617434119) (lf 3293443) (lf 891813892295540772) (lf 2617434119)) (node (lf 855780147877691534) (lf 783720904101576748) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114947140) (lf 9297978754052024352796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 1130494775867523092) (lf 1908841) (lf 1908841))) (node (node (lf 9961593105863866925062) (lf 3408193) (lf 8707800059272789360708) (lf 9961593105863866925062)) (node (lf 11437512784544503480342) (lf 918844288233209928) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16309215443) (lf 9297942734051098345516) (lf 16309215443) (lf 16309215443)) (node (lf 130307900154029) (lf 1130534362313244752) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1581213) (lf 3195245) (lf 1581213) (lf 1581213)) (node (lf 12953559221) (lf 100066832859176) (lf 12953559221) (lf 12953559221)) (node (lf 1007709) (lf 7527091336166825705524) (lf 1007709) (lf 1007709)) (node (lf 1990771) (lf 972891877848776712) (lf 1990771) (lf 1990771))) (node (node (lf 7046766631) (lf 13422362691) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821735768159698950) (lf 138551351017536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1013431976714764496) (lf 1117004865827618892) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 140204310192311) (lf 1108004265119367182) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 1106053) (lf 136905641107641) (lf 972891878654083092) (lf 1106053)) (node (lf 1044936279962452104) (lf 16107724912) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12101532530700077023300) (lf 16643981390) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1876069) (lf 1130493675550572552) (lf 1876069) (lf 1876069))) (node (node (lf 110512261111941) (lf 3244303) (lf 1108004266595762212) (lf 110512261111941)) (node (lf 1466419) (lf 1144008871808360492) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 9372080982320913285148) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835915945) (lf 1130533259848810532) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 99516339626131) (lf 3490125) (lf 134153707094086) (lf 99516339626131)) (node (lf 106115288719529) (lf 131954482479182) (lf 106115288719529) (lf 106115288719529)) (node (lf 1098999269451923604) (lf 7527172396562072010796) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 62129856700463) (lf 1130537662727225452) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 88255274414894044026257412) (lf 3473785) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581247) (lf 131952938975276) (lf 1581247) (lf 1581247)) (node (lf 2056395) (lf 9298059833138968330294) (lf 2056395) (lf 2056395)) (node (lf 136905641320629) (lf 7305577262904345001996) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 872488965) (lf 2072701) (lf 9076545764274534137878) (lf 872488965)) (node (lf 3020201997) (lf 878301993364799516) (lf 3020201997) (lf 3020201997)) (node (lf 119310502109321) (lf 139654620758136) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676933) (lf 1130485979237498892) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 3326245) (lf 114360350015526) (lf 13624500363)) (node (lf 11363716799950764785684) (lf 900827139937992756) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 62127843434573) (lf 8855337967672552390696) (lf 62127843434573) (lf 62127843434573)) (node (lf 9150666052578913616040) (lf 138004280049768) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12282159239) (lf 3473751) (lf 15571026024) (lf 12282159239)) (node (lf 516147) (lf 1135039060579942512) (lf 516147) (lf 516147)) (node (lf 122610110881943) (lf 819750794927980590) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144046262788374758) (lf 82472499068936) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1368103) (lf 3473791) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 100067638165556) (lf 614467) (lf 614467)) (node (lf 16980353229) (lf 7896125303430559924288) (lf 16980353229) (lf 16980353229)) (node (lf 69827109511283) (lf 8560181039900245147660) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 13221601413) (lf 115457101795695841518534718) (lf 8707908120375079010326) (lf 13221601413)) (node (lf 1062952877763625100) (lf 918826688060915747) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772262603) (lf 7895990175650529263644) (lf 15772262603) (lf 15772262603)) (node (lf 6912794663) (lf 138001058480142) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552966797) (lf 3359031) (lf 1769656) (lf 112711552966797)) (node (lf 6936804533563976614036) (lf 1144021519950659638) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734856) (lf 9371909852132142661672) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727060930637) (lf 1130517868967493702) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10478164998020038606860) (lf 3195235) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1126004373065187498) (lf 109961632350236) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16711885015) (lf 9298077843139431333934) (lf 16711885015) (lf 16711885015)) (node (lf 7584161873) (lf 12349145096) (lf 7584161873) (lf 7584161873))) (node (node (lf 127005338427527) (lf 13087653934) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490495621) (lf 123157516910646) (lf 13490495621) (lf 13490495621)) (node (lf 1843297) (lf 9298077857433082495048) (lf 1843297) (lf 1843297)) (node (lf 136905775538359) (lf 7305649321597894688782) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 1107986674409717796) (lf 10134560903)) (node (lf 1071961176664227982) (lf 819749694678155308) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939107644646129676) (lf 9150449837458353291292) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454227529) (lf 1130534358286712852) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 95667109314694) (lf 3547567) (lf 1062968272469459012) (lf 95667109314694)) (node (lf 105015777091751) (lf 1080973874818842696) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443449555) (lf 7527082324569524437036) (lf 16443449555) (lf 16443449555)) (node (lf 139104396091597) (lf 13959651408) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 15033958556) (lf 3285391) (lf 15033958556) (lf 15033958556)) (node (lf 12685058221) (lf 11274928168) (lf 12685058221) (lf 12685058221)) (node (lf 1007711) (lf 864790089736650804) (lf 1007711) (lf 1007711)) (node (lf 16577896691) (lf 114358336749576) (lf 16577896691) (lf 16577896691))) (node (node (lf 57727112224777) (lf 13690830915) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575462789314) (lf 117661166649416) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892581) (lf 9150548943038434689100) (lf 1892581) (lf 1892581)) (node (lf 9372063017957968232630) (lf 130851414065166) (lf 9372063017957968232630) (lf 9372063017957968232630))))) (node (node (node (node (lf 1597573) (lf 1121531563521802424) (lf 14496727060) (lf 1597573)) (node (lf 7181033515) (lf 16912449571) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147973) (lf 131955757547606) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 1130512367248523272) (lf 7047258149) (lf 7047258149))) (node (node (lf 900812293645844612) (lf 3424537) (lf 9003074047650059616292) (lf 900812293645844612)) (node (lf 12282405043) (lf 819750800632234030) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 7379481348182792060968) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789388457) (lf 1130512369261789222) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10537312389) (lf 3178833) (lf 1098997070293794896) (lf 10537312389)) (node (lf 136902151184565) (lf 139651063988302) (lf 136902151184565) (lf 136902151184565)) (node (lf 52232641372183) (lf 9371864818334892130348) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438291535) (lf 16846274670) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 99517145063557) (lf 3219847) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325175) (lf 98967723868206) (lf 17114325175) (lf 17114325175)) (node (lf 8389402717) (lf 8855355989767643299894) (lf 8389402717) (lf 8389402717)) (node (lf 139104933028069) (lf 6125057699778824273932) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 1409392645) (lf 14020088513050138345532) (lf 1107986673470193686) (lf 1409392645)) (node (lf 90673421238057828838834188) (lf 107212853329948) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107132035209) (lf 7527028272577902870556) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 1130511268005314572) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143932939) (lf 3309863) (lf 127554489745446) (lf 42333143932939)) (node (lf 134702591025331) (lf 1116999922052169780) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750395977) (lf 918826688195428392) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726091) (lf 138005219573878) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675913) (lf 3391835) (lf 1108016364713328750) (lf 1543675913)) (node (lf 1007667) (lf 1135043456478969976) (lf 1007667) (lf 1007667)) (node (lf 135804116164807) (lf 9297978763947629002798) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144046262788341934) (lf 8707601867903835865096) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 56628540203047) (lf 131954482479139) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663171) (lf 12080234548) (lf 1663171) (lf 1663171)) (node (lf 6510338135) (lf 9371864829330008408128) (lf 6510338135) (lf 6510338135)) (node (lf 69827109511223) (lf 1044953870201847820) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 7231862348606289805445) (lf 1148555360443547838) (lf 130851950936086) (lf 7231862348606289805445)) (node (lf 7449468943) (lf 1008898686447255592) (lf 7449468943) (lf 7449468943)) (node (lf 1679437) (lf 9371729701549977747484) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 138003205963790) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828892453707914) (lf 3506487) (lf 15973417070) (lf 918828892453707914)) (node (lf 9002857884217955877012) (lf 963877535526600768) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1080987069898653896) (lf 9372026945722454507560) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 68726792429613) (lf 1130533262130511942) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 990895282651824268) (lf 3342691) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4362575901) (lf 123155772080156) (lf 4362575901) (lf 4362575901)) (node (lf 15101272265) (lf 1135002771931119662) (lf 15101272265) (lf 15101272265)) (node (lf 132507192074449) (lf 8560172030501967134728) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8486285992611741450374) (lf 12214255651) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 139650191573046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457348688) (lf 1144024264971239496) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775440087) (lf 9002749776382260445198) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 8560172045895129923620) (lf 11208351879)) (node (lf 7583686701) (lf 900827139401121836) (lf 7583686701) (lf 7583686701)) (node (lf 114912724082829) (lf 9298059818845317169180) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642281) (lf 1130511268676403222) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10134659219) (lf 3260741) (lf 129755526299716) (lf 10134659219)) (node (lf 135802102669463) (lf 1144024267454660680) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443482329) (lf 9371756731943835041836) (lf 16443482329) (lf 16443482329)) (node (lf 139104127590573) (lf 138004682965102) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 352291) (lf 3178869) (lf 352291) (lf 352291)) (node (lf 16980091053) (lf 136350717116456) (lf 16980091053) (lf 16980091053)) (node (lf 1007691) (lf 900818886755680308) (lf 1007691) (lf 1007691)) (node (lf 16309182643) (lf 14496628744) (lf 16309182643) (lf 16309182643))) (node (node (lf 128104447402149) (lf 639043) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575395639430) (lf 138551887888456) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876131) (lf 9298239989218691383372) (lf 1876131) (lf 1876131)) (node (lf 2039929) (lf 7231862348601457147924) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1597575) (lf 2056315) (lf 129752305074196) (lf 1597575)) (node (lf 15772000427) (lf 17046986878) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 131956428636256) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564549) (lf 1130533257969762312) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885787659) (lf 3440925) (lf 12349390886) (lf 2885787659)) (node (lf 16308953267) (lf 1008901984982138926) (lf 16308953267) (lf 16308953267)) (node (lf 61028197523471) (lf 7527091329569755938856) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905372803241) (lf 1130533259983028262) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1237015) (lf 3162451) (lf 8781695128555888640080) (lf 1237015)) (node (lf 1116998273120780468) (lf 1135024762163740739) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12618104422856248672278) (lf 1144008871808450604) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 110621361578709332567834670) (lf 76974940848136) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 125906229502117) (lf 3441021) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 112161863598126) (lf 1581121) (lf 1581121)) (node (lf 8389369885) (lf 963870381587415094) (lf 8389369885) (lf 8389369885)) (node (lf 136905641205941) (lf 972867688861040652) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 4630683653) (lf 1139548161054703804) (lf 107762206408726) (lf 4630683653)) (node (lf 103915460010125) (lf 1135014318951071772) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560226109437932765320) (lf 6715389547731715719196) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986815079) (lf 1130531059214909452) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887797112474035109892) (lf 3457327) (lf 13154844740) (lf 9887797112474035109892)) (node (lf 103916265447589) (lf 878307492667850806) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396644407632502292552) (lf 9150503887250951602216) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 15772246187) (lf 138003206406212) (lf 15772246187) (lf 15772246187))) (node (node (lf 18790645768) (lf 3375457) (lf 8781713156148537688168) (lf 18790645768)) (node (lf 1548459) (lf 1144052854756982908) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061571270) (lf 9298023799943902789678) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 62129856946257) (lf 972868788104249352) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 88859811120685952352403462) (lf 13087506460) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953832472922519257092) (lf 136351522422836) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8523604055) (lf 9371909865326282195008) (lf 8523604055) (lf 8523604055)) (node (lf 69826975260727) (lf 9003074034455920082956) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 972868789983297572) (lf 2617319431)) (node (lf 131403384971431) (lf 1116985077504344104) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388872717) (lf 9371756723147742019612) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781959) (lf 1130537656418992142) (lf 16577781959) (lf 16577781959))) (node (node (lf 43433863536651) (lf 3506491) (lf 8560181070686570725444) (lf 43433863536651)) (node (lf 11437260579116744491030) (lf 1135014321366990912) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12470512451469747699730) (lf 6715398563727063498796) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 132507057873101) (lf 16845946950) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1564815) (lf 3309929) (lf 1564815) (lf 1564815)) (node (lf 8389107765) (lf 139648446742556) (lf 8389107765) (lf 8389107765)) (node (lf 1117015867454570696) (lf 9298239972726016966702) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1085498367919587536) (lf 972886380290555912) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2751782949) (lf 12886237248) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 117660629778496) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101321425) (lf 9372062992111659581512) (lf 15101321425) (lf 15101321425)) (node (lf 140204310421687) (lf 107761669537806) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13356032135) (lf 3227913) (lf 8707755005684329529380) (lf 13356032135)) (node (lf 4362444841) (lf 1008900885470511148) (lf 4362444841) (lf 4362444841)) (node (lf 121510062301381) (lf 9150503880653881835548) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807456308923179341512744) (lf 1130534358420930582) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161207443) (lf 3211591) (lf 8781587036667273412678) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 963882483530252364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443449493) (lf 7896026213243641315372) (lf 16443449493) (lf 16443449493)) (node (lf 9298240007368016167084) (lf 1769595) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1400995) (lf 3309941) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 98967589650476) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 9150503893848021368884) (lf 1810643) (lf 1810643)) (node (lf 68727597867109) (lf 9003074032256896827400) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 101716168319113) (lf 14362001475) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 123158993305676) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 1135024762163740750) (lf 1892515) (lf 1892515)) (node (lf 206716307144808) (lf 91269397528596) (lf 206716307144808) (lf 206716307144808)))))) (node (node (node (node (node (lf 90119) (lf 136905775325369) (lf 7674737328758622568468) (lf 90119)) (node (lf 1044936279962468516) (lf 15033983072) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120437257) (lf 14362001486) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990819) (lf 1130481580922486792) (lf 1990819) (lf 1990819))) (node (node (lf 4899282953) (lf 3293453) (lf 1062968270321975332) (lf 4899282953)) (node (lf 1369155862459154472) (lf 1135001675037114412) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 121509793800333) (lf 1134992876326469660) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789404873) (lf 1130511269615927332) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1946329093) (lf 3244363) (lf 9003056051943247773766) (lf 1946329093)) (node (lf 106115288719541) (lf 1144026468625399884) (lf 106115288719541) (lf 106115288719541)) (node (lf 990910679371776148) (lf 9150449846254446313516) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1957999) (lf 1130538761970434152) (lf 1957999) (lf 1957999))) (node (node (lf 88255274414894044227608610) (lf 3408249) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341871) (lf 11543363628) (lf 8523341871) (lf 8523341871)) (node (lf 2056415) (lf 9372080995515052818484) (lf 2056415) (lf 2056415)) (node (lf 13724936101522781798452) (lf 6051171644292049518604) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1597587) (lf 2089211) (lf 9076536757075279380502) (lf 1597587)) (node (lf 1417261) (lf 878296495806578716) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 138554572243056) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 1130481581190922252) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3195173) (lf 7674737338654227218470) (lf 13624254603)) (node (lf 64324987297813) (lf 1144009973803499566) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 900812289685913640) (lf 1712209) (lf 1712209)) (node (lf 8855486620552901755048) (lf 138001864130628) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12282159251) (lf 3359063) (lf 134154378182736) (lf 12282159251)) (node (lf 499763) (lf 1117024657037197347) (lf 499763) (lf 499763)) (node (lf 135804250415315) (lf 7527082325669036064814) (lf 135804250415315) (lf 135804250415315)) (node (lf 140203907735727) (lf 7305577260705321746440) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8412490009117514285188) (lf 3383707) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1597507) (lf 136351119769646) (lf 1597507) (lf 1597507)) (node (lf 1810637) (lf 8855337980866691924032) (lf 1810637) (lf 1810637)) (node (lf 16443547829) (lf 972885281047347212) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13221568645) (lf 14093884496544902529118) (lf 1062968269382451222) (lf 13221568645)) (node (lf 1062944631225090188) (lf 819747502097350696) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302231115) (lf 7379481341585722294300) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 16845471756) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049477) (lf 3326259) (lf 1062963873617641552) (lf 95118293049477)) (node (lf 134702591025301) (lf 1135007172595253302) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178579145) (lf 1144006672785195048) (lf 132505178579145) (lf 132505178579145)) (node (lf 68726792478797) (lf 1130538759554515012) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10478020865789331144716) (lf 3514795) (lf 130857722298476) (lf 10478020865789331144716)) (node (lf 1466539) (lf 98966515908636) (lf 1466539) (lf 1466539)) (node (lf 9076798001593970114710) (lf 9371846805035894243374) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129722695761) (lf 936849886690279432) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 127005875314855) (lf 13087637548) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840344261) (lf 112162400469046) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587351) (lf 8265060189303468556360) (lf 17114587351) (lf 17114587351)) (node (lf 113039213249465437307715638) (lf 6125057700878335901710) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 118759605174308) (lf 4764917767)) (node (lf 1071961176664260774) (lf 810742501865848876) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344237589254090412032012) (lf 7379562406379015110684) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642343) (lf 1130512368053829652) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1216014783430647814) (lf 3440961) (lf 8781587035567761784900) (lf 1216014783430647814)) (node (lf 101717107957927) (lf 109964249645128) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134419) (lf 9371729710346070769708) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091621) (lf 1130537660848177232) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1843357) (lf 3244397) (lf 1843357) (lf 1843357)) (node (lf 12953559213) (lf 105564391079976) (lf 12953559213) (lf 12953559213)) (node (lf 761883) (lf 9297978767246163886132) (lf 761883) (lf 761883)) (node (lf 7986913395) (lf 8560226073697495678984) (lf 7986913395) (lf 7986913395))) (node (node (lf 57727112241161) (lf 13423370312) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023060679) (lf 139650862661696) (lf 127008023060679) (lf 127008023060679)) (node (lf 843877) (lf 1135019264605536332) (lf 843877) (lf 843877)) (node (lf 135805189939383) (lf 14496677902) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1138821) (lf 136904835801273) (lf 114359142055956) (lf 1138821)) (node (lf 1400875) (lf 16644333688) (lf 1400875) (lf 1400875)) (node (lf 12101424440460528091144) (lf 16912449614) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7315726437) (lf 1130494775062216712) (lf 7315726437) (lf 7315726437))) (node (node (lf 92368171745412) (lf 3195157) (lf 14496858148) (lf 92368171745412)) (node (lf 3691421747) (lf 1144021519279570988) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 7084324435803647606824) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108608430249) (lf 16845668388) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10537312403) (lf 3539277) (lf 135253218738246) (lf 10537312403)) (node (lf 136902151184567) (lf 138546787237955) (lf 136902151184567) (lf 136902151184567)) (node (lf 1098999269854576788) (lf 900814488709169196) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 69826438324303) (lf 16846258284) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 99517413531813) (lf 3506553) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 136350985551916) (lf 17114341567) (lf 17114341567)) (node (lf 1126021967398977738) (lf 9371846809433940754486) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 16980549875) (lf 7674512144379207122956) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1409359877) (lf 14020088513050675347548) (lf 91269531746326) (lf 1409359877)) (node (lf 7315234853) (lf 878307490923020316) (lf 7315234853) (lf 7315234853)) (node (lf 128106595131529) (lf 139654889193596) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 1130493675819008012) (lf 15906676901) (lf 15906676901))) (node (node (lf 909820592747806859) (lf 3162407) (lf 1062968270456193062) (lf 909820592747806859)) (node (lf 11363716799950764670996) (lf 918833285130903604) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 53331750412361) (lf 9150485872852442087464) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449976939) (lf 138004548485228) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429642887) (lf 3490135) (lf 1071986468182671468) (lf 14429642887)) (node (lf 516123) (lf 1144046257687216240) (lf 516123) (lf 516123)) (node (lf 135804250415303) (lf 7896026214343152943150) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372026984762366017710) (lf 828752500516749320) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 30239724216359) (lf 3506559) (lf 30239724216359) (lf 30239724216359)) (node (lf 680003) (lf 105565196386356) (lf 680003) (lf 680003)) (node (lf 14832738461) (lf 8855355995265201438784) (lf 14832738461) (lf 14832738461)) (node (lf 66528440377431) (lf 8707754992490189996044) (lf 66528440377431) (lf 66528440377431)))) (node (node (node (lf 11074183301) (lf 140204310388927) (lf 127553416003606) (lf 11074183301)) (node (lf 1433647) (lf 918826693899681832) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 8855220867485170778140) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 1130511268139532302) (lf 16040927463) (lf 16040927463))) (node (node (lf 774704907278172292) (lf 3408183) (lf 1062977067757174888) (lf 774704907278172292)) (node (lf 9002857885867424759972) (lf 918841539252813888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131955422757064) (lf 9150593959243499175976) (lf 131955422757064) (lf 131955422757064)) (node (lf 68727060930605) (lf 118760544362566) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 85837127663780156267462668) (lf 3228003) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 112160655638556) (lf 1548349) (lf 1548349)) (node (lf 123709622509769) (lf 9371864819434403758126) (lf 123709622509769) (lf 123709622509769)) (node (lf 13577312605488510992464) (lf 7305793433487435923464) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 127005875298439) (lf 12080930868) (lf 127005875298439) (lf 127005875298439)) (node (lf 125907571875973) (lf 131953610063926) (lf 125907571875973) (lf 125907571875973)) (node (lf 1585320401457348688) (lf 9371864833728054919240) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204444672231) (lf 972867688995258382) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 12349374500) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 864785690750451747) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 9298023790048298139676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500738633) (lf 1130538756333289492) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1543675923) (lf 3178821) (lf 1108004268743245892) (lf 1543675923)) (node (lf 135802505339063) (lf 1117002669690388552) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564352149) (lf 810742496161595436) (lf 14564352149) (lf 14564352149)) (node (lf 139104396091565) (lf 16846028880) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1335331) (lf 3441009) (lf 1335331) (lf 1335331)) (node (lf 12685058205) (lf 117659019165736) (lf 12685058205) (lf 12685058205)) (node (lf 778267) (lf 8855301945472603127860) (lf 778267) (lf 778267)) (node (lf 16443662515) (lf 1044953869933412360) (lf 16443662515) (lf 16443662515))) (node (node (lf 7046766601) (lf 13691805772) (lf 7046766601) (lf 7046766601)) (node (lf 963880284776317062) (lf 123158724870216) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925349) (lf 9298122895628379537484) (lf 1925349) (lf 1925349)) (node (lf 9150697582724241866934) (lf 135249460641806) (lf 9150697582724241866934) (lf 9150697582724241866934))))) (node (node (node (node (lf 1138823) (lf 9187586568371679461560) (lf 8707908119275567382548) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 16912769148) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 136353804124246) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 1130517864806744072) (lf 7852630117) (lf 7852630117))) (node (node (lf 109962438189190) (lf 3490073) (lf 936849888703545382) (lf 109962438189190)) (node (lf 12148170899) (lf 864786790262095907) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806791) (lf 7527055300772736909352) (lf 61028331806791) (lf 61028331806791)) (node (lf 136904835899561) (lf 1130517866820010022) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12147990677) (lf 3211601) (lf 1108004269548552272) (lf 12147990677)) (node (lf 136901614280873) (lf 1080981571400237142) (lf 136901614280873) (lf 136901614280873)) (node (lf 65426780905495) (lf 963864884029276204) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826438291503) (lf 1130538762775740532) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 125906229469349) (lf 3375485) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564847) (lf 100067235512366) (lf 1564847) (lf 1564847)) (node (lf 6510321693) (lf 9150503894947532996662) (lf 6510321693) (lf 6510321693)) (node (lf 16980582645) (lf 828752500785184780) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 2483134469) (lf 114852565098911132447113276) (lf 12349259798) (lf 2483134469)) (node (lf 95119232770189) (lf 963877533110681628) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906121) (lf 8855193845887406506012) (lf 128107668906121) (lf 128107668906121)) (node (lf 9003074085041038983332) (lf 1130512367516958732) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42333143932933) (lf 3326247) (lf 130853024677926) (lf 42333143932933)) (node (lf 99517816152213) (lf 1135014320561684532) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843418185) (lf 7896125290236420390952) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906726059) (lf 2056376) (lf 15906726059) (lf 15906726059))) (node (node (lf 153933104447496) (lf 3473755) (lf 15973679214) (lf 153933104447496)) (node (lf 94905178124558540946620442) (lf 1135043458626453624) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 118211661586583) (lf 9371765740242601426990) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144045712696983726) (lf 90169080578056) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 88858040197222780681601030) (lf 136350381572163) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728707) (lf 117659824472116) (lf 1728707) (lf 1728707)) (node (lf 6510338127) (lf 1116998268757852224) (lf 6510338127) (lf 6510338127)) (node (lf 66528440279127) (lf 1062968268711362572) (lf 66528440279127) (lf 66528440279127)))) (node (node (node (lf 1105927) (lf 1148555359906676926) (lf 828753601907441700) (lf 1105927)) (node (lf 61026049777679) (lf 1008913530189774888) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921925) (lf 6715425576528734748700) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577847527) (lf 1130531059349127182) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980775231620) (lf 3522871) (lf 16376070260) (lf 7527046286980775231620)) (node (lf 9002857885867424645268) (lf 1080969474624847936) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 9372062974519473537064) (lf 1728595) (lf 1728595)) (node (lf 68726792233005) (lf 1130534361642156102) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237135) (lf 3178857) (lf 1237135) (lf 1237135)) (node (lf 8389140541) (lf 131951865233436) (lf 8389140541) (lf 8389140541)) (node (lf 16711950553) (lf 1144009971320078382) (lf 16711950553) (lf 16711950553)) (node (lf 132507057856721) (lf 8707745983091911983112) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8486322021408760414342) (lf 12215148598) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 109964048269376) (lf 1630279) (lf 1630279)) (node (lf 193520556818512) (lf 8855401035659521736776) (lf 193520556818512) (lf 193520556818512)) (node (lf 136905775440055) (lf 9076536752677232869390) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 107763145932836) (lf 13355835527)) (node (lf 4362461225) (lf 918841537910636588) (lf 4362461225) (lf 4362461225)) (node (lf 130305886871749) (lf 918820091125661724) (lf 130305886871749) (lf 130305886871749)) (node (lf 66527500509225) (lf 1130512368188047382) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013707411) (lf 3293509) (lf 972891882009526342) (lf 12013707411)) (node (lf 135801968418967) (lf 1144024269602144328) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832836757) (lf 7084369473998944649260) (lf 14832836757) (lf 14832836757)) (node (lf 130307497500845) (lf 138005085618292) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 417827) (lf 3195253) (lf 417827) (lf 417827)) (node (lf 16980091037) (lf 138549740404776) (lf 16980091037) (lf 16980091037)) (node (lf 614427) (lf 918833285265195060) (lf 614427) (lf 614427)) (node (lf 9224480056519836713138) (lf 8707908112678497615880) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101716168335497) (lf 1597518) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 139651399532616) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 9298276018015710412876) (lf 1925351) (lf 1925351)) (node (lf 66528440393833) (lf 7305649324896429572116) (lf 66528440393833) (lf 66528440393833))))) (node (node (node (node (lf 1204363) (lf 1024123) (lf 130851816718356) (lf 1204363)) (node (lf 11745452171) (lf 17046683715) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 136354475212896) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564517) (lf 1130534357481406472) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033271307) (lf 3473693) (lf 7305793449980110340134) (lf 5033271307)) (node (lf 16308920467) (lf 1080959579020197934) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644900102929465414) (lf 7896026211044618059816) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132506789159081) (lf 1130534359494672422) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3691175955) (lf 3195219) (lf 127557308317776) (lf 3691175955)) (node (lf 1116994424628740264) (lf 1144031964036055126) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 12618104419007622332438) (lf 9298122878036193493036) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140203907735787) (lf 6051171642093026263048) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 125905692565637) (lf 3473789) (lf 125905692565637) (lf 125905692565637)) (node (lf 175926223028284) (lf 11677581358) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843421) (lf 1116992771199713334) (lf 1843421) (lf 1843421)) (node (lf 16712114357) (lf 9076536751577721241612) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 4630814725) (lf 1139548161054572732) (lf 7674737329858134196246) (lf 4630814725)) (node (lf 130304812884133) (lf 1144021518205829148) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262138234951729288) (lf 7084324429206577840156) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274567) (lf 1130533258238197772) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797121270128132100) (lf 3178801) (lf 118760544862278) (lf 9887797121270128132100)) (node (lf 103916265447573) (lf 900827140072210486) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716465226540220488) (lf 9298077839840896450600) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 9224444023324234301610) (lf 1130531062973005892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 237595) (lf 3408225) (lf 129757942218856) (lf 237595)) (node (lf 2056381) (lf 1144052856904466556) (lf 2056381) (lf 2056381)) (node (lf 8191327264458147414166) (lf 9371810776238875213870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7584211053) (lf 8560036922513145774088) (lf 7584211053) (lf 7584211053))) (node (node (lf 100617059377319) (lf 11275624488) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681079912863791333380) (lf 138550545711156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523604047) (lf 9150666030031676768320) (lf 8523604047) (lf 8523604047)) (node (lf 69826975162455) (lf 129751768203276) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 4764803079) (lf 3195139) (lf 8560036937906308562980) (lf 4764803079)) (node (lf 131403384971407) (lf 1116999921246863400) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162573) (lf 7084369465202851627036) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 1130538755930636302) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863536647) (lf 3522875) (lf 108864805060676) (lf 43433863536647)) (node (lf 11437512784544503578662) (lf 1144019866924638272) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761491) (lf 7084333445201925619756) (lf 1761491) (lf 1761491)) (node (lf 132507057873069) (lf 138003206504528) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1826959) (lf 3342697) (lf 1826959) (lf 1826959)) (node (lf 4094009373) (lf 94569274638376) (lf 4094009373) (lf 4094009373)) (node (lf 778333) (lf 9372026949020989390894) (lf 778333) (lf 778333)) (node (lf 132507124990160) (lf 8560181037701221892104) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 22542605918217) (lf 12885450816) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834057990151) (lf 123158187999296) (lf 47834057990151) (lf 47834057990151)) (node (lf 15101305049) (lf 9372081006510169096264) (lf 15101305049) (lf 15101305049)) (node (lf 135805995245751) (lf 108861181181966) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 7305658333200028598407) (lf 3293449) (lf 9002902910864219226148) (lf 7305658333200028598407)) (node (lf 7583670313) (lf 1080958479508570156) (lf 7583670313) (lf 7583670313)) (node (lf 130306155323589) (lf 9298077833243826683932) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751456828358694338600) (lf 1130537656955863062) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 945853788350218387) (lf 3227975) (lf 114362497499206) (lf 945853788350218387)) (node (lf 9076653869361651925142) (lf 1080976073842098252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443482309) (lf 9150404810258172526636) (lf 16443482309) (lf 16443482309)) (node (lf 8855504637150434525356) (lf 2056408) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1466531) (lf 3211639) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 100067101294636) (lf 4362592303) (lf 4362592303)) (node (lf 1810635) (lf 9298077846437966217268) (lf 1810635) (lf 1810635)) (node (lf 68727597867061) (lf 129751499767816) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 128105521160357) (lf 14362894422) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874311) (lf 131955086458956) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990891) (lf 1144031961552699470) (lf 1990891) (lf 1990891)) (node (lf 136905775554793) (lf 936849887495585812) (lf 136905775554793) (lf 136905775554793)))))))
set_option maxRecDepth 524288 in
private def p40687 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x480632a9200a587240495f81b892bf257c45b52c1a36a23f295fc93b11694ae648092b90cf14af62c2848aa57717fc397452d8bfe1cda294c52d0a52163a95cc93b12b94ade9158956a56b094c0dc52b3875218741e052b18fd61ca43054545981a30943848c2c8a87150c2c18544a3ab01f48ea52af89be1502956c76d0c62182a955c04902a24982954c2db2529257e470895f0cf54a9e324851707c521fe49d887ea54b01b404a43038cba01c41f9430186020d0418152a38c4a202435452a18c4a202c354529582e64a5294fc24f0e654a7642a8736a53705cc12881b925330384459c8b3111b260444652978a620fca94ac64100ca06ea949c76d10021fba1f6c3b307d94a461018437012d4a3e03b83f085af065408c82d385ae0cec16951b380fa46ca946c5c90a814a2e29783eca513109c31386a299e70d5c1a8835319e54a1e3e984fea50b05e402581a28e0b03d408d47018e0a17bc3805283867e0ce442b48bb92e622ea940c63f0cfd49fe31a81aa89e713cc2c7527d8146033a93dc76d0f5149e63b692778c621ea2177c2ef05d60d3293ac39105f549ce2f685ef0e5d49c6470895ea4df0aec08d418982e200dc1198188a4db045c16847f18146034a3f6c7ed0bf21fc20ecc65f03b149ae1c591c6a4d303b410d80a30495237e19b88ed11bd499e1709265935623464c588d0a4c70914126821b01a1498605180d0a4bf13843bb4977932a25da92ec17d043600a291fc05f247d496e1278730a4b3006c30552578c9a0f861d583e0a4ab0eac03483e292f725b44bd5253852a0d32928c17b0cb6182a927c73510f148ce2009232a49b07dc32d806f03a9229e04488a72497265443d524992b6230e4c088c2a48f19f4922c1b924871cd44ab491b9276246a91ec993117d48ce919923d011149069158914a47f0eac1f0808911f648f64c98878a477102c1ff8e14a4730864132523789662db291ac60b10521dc42c75233875605cc45788fb03761ee41f1499988561a8a0c6c17123560632436c99910da48c649f85d2931326743fc886f90de2622917c35710610efe1d483bea45b2294915c99311f548a60b881889063207c418522780da0242912c64f0d45488e1d48613080a0efa910c73104320d3290fc7a5107d03662e5839b10ad035606a800f01b148762d383c50919486e41385c70fca215290cc69b098e1d8a90bc38f104e1f2442a52158f421e3c305521390421ecc423456386c21b5c41a446f928a251c474446988d2158c2375211904a16a43cb8842a41f209c1c78856908316b4420520d8966482e384912490c3209441f88410eda18ac305409982f2011431982c503fa06a204bc099001a025a42fc00b10c2217a904c6b908a50fd603d83f4a40f17544259205934a24f244ac98b11290fd61d9853b0cba0fd2901c39910b148060bd82f103f2075a8ffc7430c761a028fec615031113fe1ca885289e313c427f858ea3f70a741a651f98b4e12428fbc29505f947d64c98956a3e703d40994859904e21621f7c3b307dd47c61d8817900a600a24bec4df0b1d223e4ca888e92d7264c4b5486790ce25f28f7c5370b1d47b68f38958a3d718d402983d4a3d324ec47b51e7932a229a1f7c53108320fba8f2c41b23c7194c8ef48ad81ee0d32435c86b115947861d983eea3bf0ecc1f851dd8cb2198413351d5876647528edc1910051455e31786fe905f207c4174913a2ae244a8ecc6b30e59475e41381d90cb6197c42c51d58cc20fc28e9c65f03ad47460bd81d8a39f05140b651cd822a043c01451cb8ee61fba8e4c5ff0f51471e10c826aa38b169c28351c387660fd28e0d1ad0ba946fe1d9866107e946f60bd866103b146ee1b383a4a373137c286488593022212488c9a71221259e4c08966a36f209442051b5932a23c28d9c66103ad46c64b3898111e5249e4d38926a35f226c49f487190e2244a8d6d153127d24be4a3892e925721bc49551ab91ee24ec45551a986ce460a8d3c8cb13162272429c82710a54696478899512b1468e13d8b9aa3431dfc1ae8832a33f1acc37e519d9196262c4ce519b8432099a8ccc6510d451ab610c86f703260912355c6ab0bda1ab28cbc5f90bfe1cb28cac5ed0bde1cb28c9c8731341464605886c12305463e32b87ea92e321c44b8516b86be45aa8c6c9a5132d462e41085bf0e12211a8bdc35b22f5462619382e0a30f0c141a3826ea30b05f40bf834ca30320842df83810e1246041cf5183843209228c0c8a1109545868b08bf0a2ff0cf4133517d904a0dd437c88429297207c4a5487790ee2334170517b903e16743bf8832a2f3457c1cf517791ca226e4cd889aa2eb063c1b682429193266c4645173876a0edc2c751718562459a8b7c1010ef214228b6c3b30cb201ec1f8516b8b3a1b3c41a5169852a459a63ac35706aa31d28b3c21906da0d328b2c13f0b3a052a8b1c101027145861408b82a2bf454c472515d89ae163a8adc877124e1472694c37f06fa34a28acc28f05c1252e2ce883291d7229439ac993115d1cce39985f70e6921d643a88ea90bb21744a585eaa2af25cc4d648bd92e622f28aac4df0a11454e4cd8998934b269c4d2515186da0912450c9a5134e238a439c8731141453e5c780b91801453625985b70ba9452e09f859706aa052a2ecc44d0915175e2ec855f0bad) (q (ReplayFast.packedGroup 6 0x2f6015907b1f3641c47fb809b08ba4a9c4798885017a04245d8830920c94d5e03691e0a6ab46949a05353a3c241d683a907b080a41c29a8d3410c2600f49a7c959236a0f029a6c63f07c14d2e03082510c8206e29a1c64d2585246e48d895ca683184c33e53358cb20fca983cfd107fe3f32971cfd1080a3f2a260d24109814b0e0308251037222cc07352b1a57e4b12956c0e1116606da953c45d244541d61ff83f920e94a6e9a18fcf20ba49be326825123af475c92b52478c5a0f52922d3490c9a09448eb5233a32e1fa2912d1952449487e4d491531269484e07288b3037147f683c83ff2109475e48188af0371468632d81d4a2d71d3483d49a78cc20fca4cdc65307e526663259232932b195c958499380c24a6a4c5c04926692606320924692e71904922496d8c8a4b0a4b1c17b23ad25861d8934092ab1cfc983495387624ab24a8c06925c5253e1d592a6928f03dc937494582e247f22b1c81f0ac524ee412921e927316f490949378c4e26620a5c13f029520de40f8836830f05c40c3418582e206120c5c1710315053609f814c829f04fc0a74147827e051a0a4c13f02910eee1d483ba877b0ea41de43c387520f0a0dec173037906de0b981b687c70eac1f141b982e606e2426c821109921264108848908f20844234935903e45aa476c81f234120ce40f883287cb0eac1f24835903e20d2425c8211095235e47688d6914723b4451490d928e2512470c9471219225e4a3889685272384149486991c221a2440c8e11101231e49d88c690cb24ec432490192762402443c93b110d1ac64b986b0921725cc485490592e62412465c98b119524ce4cd8932920f266c48348b9933622e2484c99b121124764d3891c919b269c46648c592da2312431c96d10c5112e4c0844a9233260448c48dd932a2372441c9951105236e4c988da90b7264c42d46b192c61ac2499c9610d6117ae4aa85ea924b254c2f5492392a217aa490c94f0bd515e649c8578923f24dc2bc491d926615e2483c9350af1137649284dc91bb247c26e48db923a1372463c92309b9231649084dc8897241c225433791ba0cda45cc8db066d0a4e463829290c7231414942179172085a005c8630015216e42d800a90cb2194005486990d2002a9a4c64d00d212641f053478cb20fb297dc06325f54d1603692eaa58b01a4962430387660c0a947c3b3251d49fe0bc927ea49b05ec926525f9052497a0c4c61b0311495e0349256a507170c9415209876a4822420c82510810fbe03d83ee8eef20a43bb422582fa0892428c82710a12156413885490af209c42b41d582f607520e9c17b03a5114e1da8452835705e40d541a982f206a20d2c1790349069e0bc81a683a305ec0e846bf90561afa41fc825107d20f6412883c9077209441d43f387660fca150c17f0541068e0bc81a290872094421494b86c6252a1eac3b107a90be603c82f88a77197429d520180f2480290dc3952435036641380d8a37b01f48de51eb876247aa8bec5ad22f94d0e03180691f8d4d0624083d4a67f0d1c1a182fca67b00a42fd81d4849b22244774247848e0cf4126533b882e477a99cc73b0cf14cde03891dea66b054408d801f019d491e0f29246a66701c4970c65923bd4b2e35986faa3eb4b041f041bb8c7e06ec8fa9280a2d318b497048fb80da023a130c39122d1075e0fb806f02f6493432d825d04c2075a45bc06f03ee4a2a457c8e1116d06ee0b983ab115e23ec0dd92cb07c5075e0eb933185ce0d32922c1e502e647fc1299244a65f01ac048532d811e4cae00780eca48f05cc1298743248d4ca6921867ca64f011c21692a4a3a704cc008808e85f305ec17c91d2a56f4adc33e532585e6201c19052d382f60bcc32f81d2a51705ec96945018cba4a2a279c50109e50f061d483c0a64705cc0dd52c382e64bec12b92c283b301e40bd82f903b14c7e0bd931ea643167c2f252b582e64ad28d9c17b05e646ca98fc2f123654c7603b91c2a637184c31d87430cf94b4e32f92d2a6331ad42c7531784760d3298ac07d237d4c4e2e48546a4e32204938867c8a7349c444045358a7214d2988c8b70bd623844aa529780f64a5a277c4ef0b1d14ee1d9807b0a760fca987c5a70a114c362d5858ea40f16e49034965932a2592985c04703f60252984c61d0f0922264c98888a60f08c430c846325c94c1691e8286a607093c14352e982e64ba2980c043012923664d388d9066d4b5632992d4a5ff1db43f452fd83b6025a97dc645093a0f8297cc5ff0e61260e021809087e30ecc329842307e11f160bd91b28a1f1f144c188b68a17142c2be850ea5ef080c04b52f58086023a979c0e525e3223447f52ef8bde1cc2976c5890b0a14f2975c041011d4ba60dc8289247b48f445752e780820242970c3b1009a4b82159c2bf05660d32972c6af0db14a5e32983b3083e4a5a971c3ab05b64a9c96292bfa57e2402970c48907a9121e24384790b1d4b5631392d48a6b14d42c752df849e03b296ec1510092034296dc7c90c15260e4708982929b26544a685ea91ef05ec0eb486790ce23da96cc653082a189c35452d78d661bfa96ac4150d454b4e17981d6a5a30ea401983c0a59f1acc39852cd8ea2193c39852cb8a220b6409952c98ea24762925c221069923c692588f0a58f05cc32582db03754b160b9864d0375) (ReplayFast.packedGroup 6 0x7c498f5271a4e20222292c52b0a4a163a9cec4710b1d4e6e161811aa56f18ec3a08497256d4e66313842712c301344b052b588d6242c48f509183ea424220ac6270829191e32392b4a72f054493e53958092033a9c9c1ff0c524e4616181a8a71f01ec8f1538d8c420efa9bdc65326f54e2e322802d092e48fa9c4c44d0d7d4e1e14a82fea70b01cc446538387ee45aa9c0c5e309a54dfe044924fa49e06e29bec80f08621aaa9bdc41b251d4dce329880f083e1aa220ac41507a94d9633081d4a3430af48d0532ba65602429afc74d07fe19f29acc06111d60c0a9abc5110bc6157295bd2b707c14d561df91a50cf900de01b822d24514d4e21b804504024a929a4c633035147b601f83fb031647b49405249850e49242f353438af6150299ac5ed23bd4c2e0228094a60f17b40d352f386da460a971c629034d4b7e8f389590cf94b0647c886b03154ae61018094a55b01a432692b4a49b0184128864125d1468611e81a2a2d7188491491ab0781424632a862911ee07540d48261034d422631a81a8a0e70d0c12450658866025a812c635034d0fc603883f09feb01140474f9f807e0f0224ac64103ce06e2247c48f0afe12527c3c64d00d2094c24b91d6911b1934034873525be06e2341c6f10eb913de13184ef8cb64742274c263234109369aa8fd281df0e4c17f40e789d21dcc07f40e389ee13ba05ecfd9049a038c0fd806f25d619540ea824f017a10bc21b83f72106039c24c806320e63e7404d845d007245aa073cff501c7093403780bd07ee420c7c3849900c641bc0fb88b701c6424432483e111fe223407390250a2e301a071c0bd07ee420c7c3849900c618fc1f088ff049a41bc47e888d00de07dc0739065085a0f5c9758683116e4bd460389f10a2e03bc0718f9ea0cb420c24c806307ee18fc1f088ff111a01bc0fb92eb1f3a026c83280e52112093c92652a787120e9294dc03908ba4212919c5d3120e24fa842c4bf122e24548da922b2559419603192fb04aa4bca7e5c29505993e1e05e8f87049a3f2c0fb806f017a42140474fcb9f964192909c2210c1546fe4ac8678a10b011c8df843881cf0bc407381d0a0bf4ae41f0505984aa2e7a7fbc5f70df53f2e126806f237d09361268fd89f87195c919424d849a418a7cac79f0a09093605e83f7049a420c9a488ff111a018c24c9352849b3f0c05e83f721063f2c82d842300e2105c126905f25d641643a68ff71f2a12fc3408fd29f97420c05e8fc321020184210842300e24bac7ce90851f96026c32081e5242541e632786230ea21a92833c6230d493fd605e842321013e668da83ba81df46d403183ab1fea3e64077809b20ce217a7e5d07900e23f2a937c071011d491622d9222a3fb17142f2507f872a0d32833cfd3006a3fd2830c5a310754176307874725713f5e31686fa9fab183c3a386789fa322844254fcf8cb2470a7e5c49b2386196484440e7849e039a071c09b01c63f4a7e1c0bd07ee076c7e1842320c63f648418fcb21013f0e7e190929f9b167c2834fcb80c249127e4c59f0b1d3f0e7ec9083017a3f0c0ed83f71f92416c3a6849900c618fc1f0922b12ae4d0482c842d25353f26841864103b64dca7e1c1db07ee108420b905d1f9e190483986130e9a19f44ab873526953e1e210908092bf1684245424d8936470c32c9060817b420c05e824d12be01bc4d3907f1f863f3403391fd012a00ac023804100863f2c7c3845d24de3f4432a906725463f247ea88b70c3a3f5c1e192c1129d49be03393650a2e3f5c9458fc8a3fb07dc7e450678caa07ec83392a10a1545ae9ab80e4a0ff420c126895f00de269c9ac9080a0e3044407f4fd380724a9a4afcfd912be0934841809703b63f4c24c906300c649ba7e9d35f2101257e4af8fd89f8f04941f1495f812e4d84126908303b62fac24c907b20b645ac320934b0e6a255c9a0867d20e2184483f84f920f10c0e12881b8849b420c9a183031f8e01bc4d3824d26164c1a181c097017a4d0c7e1908323fa0c0c1018fc886074c1c7e892e300e20c0c99a8641008e13e47eb8fd3012a3f5416d87f70e82076c308895f25294d0e9a1937b03f6025a9bdd34300de269c841908107fe424a9a1d343012d4de619c8304a6ef011c9bac62707a94d0e831908326c2076c8408499268642029b9d2c3093242029b8c295059d484e1289212a3fb420c833936125ee47f29b7c651100a1aa29b6c04700e202429b5c03d25654da605380d0a6cf0a5c07f52ff8ca21ffc97f5069a0d2079482b5365807218fc95391f5a5820f8a810c5071f23162424646839f22409481190210c7e1264031803923ea4a9a340c91911e5179e34185e70d014d8e4ab8678a6c301c48f0535f80e2266a9aec5cb02c54d6e22780aea30f0e448c340bd817a025a9abc88b111a46d447f92ad877e179c1f040bd80da489c008813305b202f44cd80412106076c0fd820326ae4ab424c8fc8a55b3f347cd92ad20b54d5e5f5806d017a266c9138047210642041fc90769013202428652ad8136018412892ac849b3f341fc8fca817b02f404b40e3849a038a9a9c25101cd02f69138041008e00ac036908303b64d4c9ab80bd1fa23f347c38fcb0c7e4a9c8da89590e9a4d0205ed357210601b49138047008200440999353008602f49acc49917d53fde7ca845d20b1))) (q (ReplayFast.packedGroup 6 0x4f2e1c893caa773172c9dc553b8f3220f2a9cc3470676063c122540384ce09ac0519402aa6f16740a6553586860ce4a99c6f1049154c637c8840aa5f0e643938852a5b71f3c96d552d8736172c06c88550e464b6aa95c27b17e14d761cd935c890b012c12081aa88ef11dc242858ea69f18aca6942e580664d3a171c2e5065a0b8a38ec6af0e3903de07b876e892b017424a5529883a53f299cc60f267147ce03691f2aa4f1acca92c6590e59548e31e87f70cfd5486153818aaa3f01a495b551d801a477a994d3290371546e23f86faaa33188401f9518a3af01a48eb496d80d225b2a8cd2b3054e4b0292dc64d00d21cd492d81b8aa2f00fc3109228a99f1bc40685259803a4962213c427299d539624b94e4a3af19348eb55158df6032c37e537383f24dcaa89c04b019d544602e89809f8f1cd49158fc72589543e22a950d8c260efaa85c411299d54262089502aa0f470441a5505a35a20d2a81c47f23d54c26025950290cf219c98455038c5e09040d355018cae1cc29bec75726f953fe4759228a9fb010404954fb80820342453c621007e229c91454f98d020efaa7bc60f03ce19f2a7ac59d06c620d29b2c07d26c953ce2ce8834a9e3453c5ac54efa74652ec143538b88024e2a982c253260a191a8d5c03f0c4246ac01b54cb8c5a011c21494caa35746ac1df54ed892e001e22e8006a59b1acc966529b97d22d3405c8b82a47f078c326923e800f0fe401c84bf2536245c0038883017d53ae3a28497097d53a647883bc83eb07d435247898f1220faa73d4e729d22e0413a8be0a9d309cc13d8b8ca393472437e54e7974a2dec1408b98a9cb191491f54e3901607e435254e186160b42a6fc8eb037153760f48036a92b013ca4a54db81722dea96bc62d25ad53660348980a74707ac9d154d780a21c1296bc47f25ad535602f83e2a9a71acc92854d187620ecc21f54cf8c5a532aa66c62d084a532e23f83d4a9931e5c41f54c78c461d5c21886a2a98b10ac40786a8a9871d5426754c1813602faa5fc05f0e92183c0f784030c7e49c2a5ec8f1011125a64b491e9077d52ee8f388c0a973100c93854b784aa0a1aa5ac22d138d24ee2d4837112751ba605c814c8dbb1b74374860aa9670edc1d9853ea96312ac2c980b9029a4f84a4754af8c5a18ac28254ad8b2a52ae8bc8834a95317243ec81310a81529e1bb85b128ee46dc3c4948ca94b234447354a39056528635c858ea93f165c9fd549d825204bc0145485898e1bb42d684df0a960f14a4285050bb24852a4dc5b9104204fc2cb8906a933137c2a3549789be152c2835495859651caa49c21f04d552461d883b50915523e2c9846aa91b1b9c36d860a8f231e443d1860aa91716e49f292050ba536f62da85b91b7924b6438892ca9131bb424953e5870a4f92a43d1af0ba9521634383e70871520e0648154a1c7134c2474f67a1c63d9c1fe90f8a5af1d4c96b5481880e10147bc547fa1d23d6420590f2a8fb16ac3cb9476a8f706fc13454798d6a114aa3bc377107d51d69d0858ea88b16c4a2254738c6606aaa38c39928df1f44136c5c710a909a6136834304d1158e2c991c10ac551b6376848aa8d706fc18054698e4e5192a33c5c328cb0e6442b54638cbe074aa30c59511d9517e27380fea8bb0dac8db545b80ea0742a2cc58d0699515e31781a6a8170404a0552bb8bf24aeaa2ac5991069514e0e081c9063d51463b993bea89f26244a5544d8ff24fbc424544b80f207420d2c62f034951263e98854a88f06fc13353e58b724f92a22c377236d510e4d29412a88316642b142ab865a0aaa235c44708d550fe3cc883ea87b072493a543b90ca2492a1cc7dd0fc650de37586df0c1550d61c094118b7a5042a19c3811091504e2df9412a8634f7c28e54198b460dd42e18395236e215442b86e3283150061ba9400a85f0f5c29e542d8e16212aa15c29505a1509e3cb9426a853071417d542786ea50962d1883ea8472384232526585c249944245421888e11928cec35d233a20caa00c5a32801507e31883d4a83b196c0e9541b929a23f2a0cc65710c1505e4d2884aa82b21d44c854138e12212aa08c7b31091503e0c782cea81b137c29f540b8ef20b42a04c1af05bd501e22384a2a80b0404169540380ea00a2a00c6ef236d4ffe32e83ec9227244c24f53fd8e36212a9fdc10902954fe60928520a33b467415653f79352454c47653f585aa0d1c12253f38162053a9f8c7f927df21bc4d544ed89da163a9f6c3d90a414fae3e18848a7d3049417053e7870a4f963da8848854b0a3c46c4235854a08d29f1d3d7026d4f86485889ea7bf24bc4d748e191c226829eec63303494f6e229858ea7b3267c485846aa7af226c44953d584864f4e10e86faa7a3142428293cf80a2491a9ddc04f27754f3602781a2a79706fc13253c98c5206929e3c07b23c100de3108036a78b18a402281a6a78703d48f853c18c9a06e29dfc0f705414ef63fa85e689ef01d427b53bb81f2046a9dcc39b10a94ede2e18854a76b01dc97053b38eaa1a9a48fc871123d4ec631a842512c113a603a84e8a5f317e497c53af8096069a9d6c87f01114e4e0279392a75718847cf53a9869a1dbe3b782a0a74f01e417888f6a74b013c31982cb03514e8e30a8036a743029c904539f8d76089296fc6150c761d0c96f8036a63f) (q (ReplayFast.packedGroup 6 0x1cb2b4cc5c9025e058a0e8c01703a15a5e0f781e321355a561b19164ad27045c16a54658b8e5192b48c435012d5a3e35995aca8870e14a21568d87f63d6ab45c31307495a267a181e51ef15a1e14a82faab7301b4adc564986c65922b38c0b12ce158961b1859d2c4920de4d18836ac4f16741b18347048a589c121568584720d32a67d4cf0485589e3609626ad071a2430556818ca22162b26d64d1e8559fe1a6858d015d59f632f807503a959ee08082ccacf319443f55677870e50429f1c36327c64592b3ac2b7069959ce4668898ace321cca9b566f86da066c08982cca65b01ac996566d835e3ce2b35c06d0265588e1b19622acd30e2c1d256678caa099ab32c06b02c5474e03691d2acc7004409956618396099ab2fc06f11ed59761c683a489df01bc2775429825a50a2abdc5af2af5596e1cb9166aac71bacab15659818e090ab2bc7d92cab04c417f55a38b56568ab29c59908be20d29b1c85d26c5594600681d08a87518c8de81d100f2150ab27c1af024a0b8ab26cf3703c23de2b1dc2952c3e0984414963aac970df41cf5649a2ca252caf0c1012bc1591e09287c305c513de2e5839b09ed59161a382d4ac870d5c41956418fca2162b1fc79928ed58f6377953aac770a541308391105655b2b1cc18f048d58de3788246aa5b036438f952cac6b18bc16a5633a2e62182b18c1950599258e1cc872b04ce197cad344f792c613dcad3562f8dda2102b16c6f104894ff62df93fca9bf0194a6f562bab2e26c2b14c57d0b12124aaf6c17f2bd954be10c83990e4e54bcaee865f2335589e0589625906a464ca9b5623a2a6226c1b6859d281654dc41a961d868e02c4b0e5621905608741a6561f86da06743ce82ceabcb0334af2561d8d820922b0dc7ab2771586634e818f040d585e14b9166ac2716741b19613029557d607595f4ac2b044ca415345a68a058ab09d1931295584606d935c90cf1d9c3fb8866ac1f0674125547582a60334a3a560d80f20752ae7c4c7243946c68d886d88d271a4c0ce95ceac1704340898028ac131de43fc56078b4e56dab02c3c5091d580e812850aa4db0dbc93656018d660912affc36d068e0adc12155fd822e05b24b1c1d912c601d49ae52ef8bda4bba27bc4f712c601e40b155fb824a04e2ab8c79f2ae157e61a3833d242557de1a3833d059d57d60748028abe70a643bb486790ce4daaaf8c2cf05a2013c0d355ef8926109424855ed852e00a2af5c7290e560e64413836d22ce461414c860aabd3169c1e2957f0a09579e3498762abcb16bc0aa55e3a6120b52af0c77905a9567e3f1959eabbf135c28e55dd84ce575413553f98f724fe2aedc44d089e0892aecc21f04dd575e0268442a4274614909834cabab01d447b55d385320d32ae8c3b1076610e2ae7c3cb0f4e18daae6c5f10bda1fbaab4d56905a9572e1a69185043a182aae4c19d048d571e8b9925cab03045cac055c5803e04caae1c7710c15570624184d0ab7f110c21c8071238556f603781d0ab7723ec04795b980d64d728b8c21906da45c412155b7878a122aadac0a9044956ce9dc950101b155f62d3957cab63195c10e8730ab5f066c12355ad86da0914ad5c2b1069956a64ba8784ab4f172c42855a58f0a25ec49155a3822e0552ad0c72b0c15567e3ee860aab3b1384282559b843a4e22ab9c5592ae556661be9178ab2f21d41cf5595929604043bc850aab271c9c34f875ca407172c901559186e60334124558f8e524e22ac6c3732b1703348c155898fa64ee2ac3c70701b15616393875aab070e4c1a6558186da063ca9c82d4aaff1624245557d82da55ee1b68117019a0552a2ac6cd28a955e62ac81172ae555de0cb820caaeb087c9e543c7878e18daab9c3c50a1555c62ac881aa9c30dbca70556f822e0b4aab6c60b2ace072c17e556b832e182aab4c3470495559e3e687d70c1503be14a80eeaacb063c106556386da0674ab0c2190489552639087250c15481e4109206aa4716b4ab0517f871645faa8fc3ff2a3d53de32094f6a95b0d5ca5654b186be52c295bc3ff256d47b631091eca49b0794926535f8c7e4d7a126c405049953863cf94e0a85b0e1ca1655218b56552299cc63b2671538e30895228c3f187ca9054c58caa538aa47c4ab291d52262d69488a81f189ca6253fb86b64fea96fc36d281d45ae0f592de91bb00fc8b5430380c20c0a463c3af118d236e1d788da918b0ebc4624823875e237226ec3af09b91ac641186b09267208c499429382ee0a4a431c17710c5085e0ba821688970eb422546e986be1ba29f5c38527d554ee1b8953aaa6f0d8ca9b552980e254a29c6c03f27194f0603493c0a343012c8d0534b83ca4d2a280c3b30a01253e033894e890b18bc24240f7857603da812c053204951de2d89476a78b08049e25377885e4dda4d3c07d134d49fe029927eaac320949ce555f87321cac0e1919aaabb164c25c85d48dd3166c374555b8b360e7c8bb86e8aab3165caabc35b0ba646bca4f5555a3d645a412141c5838a01ac1045553822a0552a70c295022e5382a05c3630b3a226c8a9814b2816252aaa8c1bf24e94fae2de93eaaa9f170c1ca8854aa9b168426485e4aa9716e42e95549822e1e7c284554783861c948cd55458b6a165c2e955438e4e0362aa0ce3b0b1d45fe8bf83a4aa7f174ca9ed2051091) (ReplayFast.packedGroup 6 0x123ac0bc5a9242a20faa79c3631136454ca9b94f32f8302c4be0518da85a4634a2a58158ef220fa173c34d05ce0992bb6c3692ed9604e1fd88dcb02318cc3d4580f861a0c4c150533f862206fc99f93cab01b0da4bdc580b85ee0d32b2cc1912cb160262d58506add30e6c41383772dd15ffe1cd958928de04ca17bc2f72ffd601e9a481a90c5e20f2c02c04124c15dce0079772ab8745ccae1858eb0071dfca2747958dea1e5441e5801abea5402420c827230a2102bffc0fb2ffb1dcc15053efa7de1feaaf2c3732bc9554e2d58373018e554ab7dc3852df55fee2e492aea7bb4f740d2928524fe4f34b8e57f9a7ba069441e57f786d65e561c49794afeb0daca6457f386a20ab2beec29b2fb95fc61ab8834afdf1eac40857eda9960822bf5c7cb0faa50dab92d72525cd48d632e92348a37249c28d57e984220d6445c57e78de256424c1c43313055f962f6862f04195f8e0258154afc3156426657df8bf214b2beec3112aa154c61ba9530afb7592ca5282e2af770644bdd478986ea1e22becc37506995f5e05597c8afab0c4417e57d38326091abe4c5a709265f2424856838d2a5a0abe8c2430d665f3e31786faaf9b02ac22957c78736209c8c297c7236d5f2e00f801901d95e3e3e8978eaf930f1426957c78dc658cabe2c5a70b1e11e428657c383025f063608246854b0e0c15257bf820214328d3d1a727f55ef61ad81092e775cec9fd57bb8196090abdcc38f2ef91dd63ba84e705415ede1c0979caf6b0a7417e57b3837e0e448cd570987025c22bd8cf6d201e04d482257af90520a7c1a657ad8bfa180c39657ab803e004406857a98dde16a48db57a786a25e32b7dc5bd2df55d8e3d987f8a2cb45944a581012ec55e961ae9454af471724bc757a18d42478abcfc3632c555e769eb93faaf375a8c36c579982f205ec1035797871a0c7c1d25795861e0e92a64c5a929915e4e3779764af2306440658246a4cf0494933578f8a9a4ababc6c381073d5e2e376883aaf13238c4d29410a9130ec41da972329115e1e23b8504aef316b4bbc5785898e1a7c3b15473840e51cc10557838e12211abc0c76d0fd55dfe1c5977d86320e92bbdc36b107d5de63798795107559061ca9640aeef194c30557758f2e20eabb9c00d01d95ade1c996b6aee30dac1d2576b913a232cbb5576f871a5db618683a4aed75da43bc82acaed316a441f57678d825d962d4945caec35d849e557638ef25b22bb0c3472aa15b6eb6d889caebf138c27082a08153097c0545473808a51caba6d74d2e8d5d760df933f28d6055c9e55267870a1f0c93393eaaeb708a419b517f85be21340d6870722fd472631591c8aeb304241565757853a1e2c92f57558c4a1a942fc87a8aea718a412357518212051ab02c4c72c095d3eb87858924395d3645189a322f55d2e1e88636ae93221c10b479b8f361e2cad057478b3a4feaba2d16520de0a9c4a5574391ca592a8c8c3630b3a226c8a99190ae83010c08d5191aa6e464441a573f870a504ab9ec0fb054142260299088ae77227446582a8ae73268443993faae6f1e6c30548378b3a0d8c41b9536ae6b0924122973380964d22b98c3b707621412b97c04b00920b32b96c3812825568639495a0acc75c94b3180d2ae570b4402782ceae53195c134572789c2163ab92c017001a034ab91c023002a033ab90c3710f4a20f2b8fc3d302324712b8ec5a709261624286571b87ee4e32b8cc58302c557662fd86572bb200a2b8bc21f01864d6aa02c77928095c561c085bf073e22849f357138bfe17dc3f757118a96137cb87c3c5238950f6096943cae1b18ac37e499191ae26427e8c5bf1fa15a9e34296a6ae1711ec3ad5709ac56212ab83c17d02f6099ab82c5c710b15b5e1b795a3022e5b5ab81c2cd2da6069ab80c62f0df95bfe0e18268adfb1c1c42356fb8f862132b7cc2950f3a1e34ab6524b9056492ab7bc4df0a96169c1e28504adeb04b40938028ade75bbc03c8264ad8b0e2cb6256f18d32134aae9c8292ba55bbe13582652ddb196c47b56eb86e250fa9cfc5a712f902a6054939eadd34614b73c5b1288a58cc35980d8908316b442086e12c655b9608e9610adc756e404856158b5e0dbcb0a56e1a5ea4bac0aa53e98f724fa2b6fc4df0a1a14242a59168adbb4f7c28c563186de044cb18526d8f4a49b2b6dc8950271595e1c99656adb31e7c93656cf8f3e16acb6756d7ada64ebc16656d5932e20d2a24c39528915b4e166863305a15b461c982fc8527236414985eaa8530e4ca145583852a560aab5c11724da0b4c14c956aad9f045cb6455f1859e18bcaf8420d840e083403791d0ad9b576c1a656cb8b5a1bb4421519f8c5e467aa1dc1b5036650eab64c54d22a95b1e035808ead8b0d941d256c38b92058ab60c3652cb95afe2dd8911124e5af625185710a395aee8af894aacab0a54b2a56b98b4e122ab5bc5c90262058ab5ac65d0fd55ace32f87eaad6321cc4d756af871e0e9241bc8a3106d5ab62c585810a0d5aae2e59172ad03193cb4056a98dde5112b53c65f10254f5e8bb839e827b4f5c09e55c782b604b409395c6ad4b1a1c3ae56a392ce256ab50c06b00de0992b19c825277203642e586572c655a7e189965ca62f20941b685b128ee511416382b5262e0552b42c36d05625a12b4ec36d03365962b4dc5fb0c02)))) (q (q (ReplayFast.packedGroup 6 0x3ffac76d8ed109163be0379300b1db26a4c75c89b2d2958aeb1594329007200c40290ccb1d3167c28258e78b1215fc28258e58b3e1414c71c5830bc963865f884b517fd625e2dc9896b1bf169c282418d831a0f0ac6ec4bb17d1636e2d092bd0bc963661b5883ca2ab167c2a49154aad30db40c79568a63352bc37d882b2631499e1479266b1af16e41ab8381319b62642ea58a186ae552cc4cd597129162264c49642b0db1e64c4c57838dda5dd2906c597241a2d2cc44986d2f061bb437c985b16ad5e0e2cb920d16965e0c5ae98a131125c845a3835131a5616e1408b42af07165cc44986d2f0645f45a1920d16961644bc5828116ad5e0e2cb920d169662243d28b4706a21e843c789b9137a5e0c1cf837f168a568406c5783b1426062946d819073d48362cb988930da0dac906884116b94836c3698893042165cbfa8b59241a1734bc184df30b61eac3da8b4909a6152c098928cb0b7165cc44986d30422d5cc2d918b16a1616e4d5886f0b2e5e0c26f98892fea2d64c3698210b2248342e684d3078a152cb048504af07165cc4497f516b261b4c108b573142157c5a987b316a26334bc1582186d658bac0cd82111d148362cb988930da616c9068b590f2e45f45a18b572fea0a045a5520d8b2e2d44c678b4b31120dac2cb985b16ae62844dc89bd30da1644a2e883f0dc24854c0c8b4d0ce6447c3278651224a48343868b5d24062d12c0cc59730da6284c4495311276635c5a38b43168260640c19082b1af6284864988906d6164441f87790b2e15842af830d169244642a58b530f7204943fc851d31ab24bc4c758cf873a60b2c65c65307d9616ec6598cf30b5634e2eb98d188de5e32c2dc597311261b43768b430c725c845a387393142164c2c8883b2232448c27c84fd30b6123c874900f089e186401e83c3019e46d4020804b12b23db4841818316821a2488f84092681633ec44953130d9632ec50986d31121bb42cb8591137a26e4c6598cf09f24462c67d86d0b225e2cc4458cda40a175ac50c597137226f4c44986d0b22129cc508b51096612bc5ab8b4d0dda0f14c65d85b091e17642c4844f242a14348be9394b143165cc44986d31421bb45ab98c989662d42c50d8a1094e165cc44986d16a212cc2578b57169a0f14343985b087a123c22780412a62033ac50c59716a2129c2cb89b9137a6224c368591096612bc5ab8b4d0dda52141e2848f0bb2632432c9215238645f4c5058c98dda123cb1783753142470c3298758a7131b849c458c78de61e8442158c586a20e7ac61c5b50ba563061ad814ab17f1ecc29058bd870e54fabaec30d2eb95b9e1bb96e6ac330c5cb0c55798f3e55e2c42c35531091e561ba8794ab1f0884ac753fd870e4ff230fc03b0c3d531631294c4a93f0d6ca4f58bb8062420a0ddc0690375500eb839402a10b0fe4842499980d22662a83c5952a0d62ae1aa98aab17307ac0ee90aaa82f16e4a0b85d2b16f0e041bf837d1a6d62d67a984051edd62ce1b08832b1630d7c0a658afa88230fac42c35f31094cf60bd933cb15b1ba467b58aba7ae0532c54c4f905a1629e8c99440b14b51045c058a380f60fcac50c017001a033ac4fc6610c15627628485070f4e01341ea587385f214f2111c2230d7d61c6c388f5330e63dbac4dc5890afe1422c4cc3711085625ea9e85d4a82f505c49e58958b7250cac49c27d172562460ee81e91e7561d60bc9874b11f16c4421588d8ab21102c45c381240d62262ca859716b5621e1a382952bb962161b18d08ab470dbcad1507189c641c2c36c5970b262d3ac35c0870275611e14c9846b0ab6214c2a986b30d962165f98bf729162f12c41c40921c1556e1af955ab1031bbcb90587f93de12d44f3587d9c2207bc756587ba81624fac3cc3b70c0a17ec3f58546b0ef0d540a65871b0e243ac1fe9100b0eb05f4122587387f63d72c38c4030812436ac37c62f0e0561b660284b517ed38ee7688e3b1c323bccc138ef0b0d712d4c34d48b178d619ec0e8bd8b0ab61545f95865914250cac31d1ad1065618643787fab0bf522c5a4585d86e21e44421553f8b7254fa64eccc1197a522c64e5697ad2e61740f28f38b0bb5a5c7a4585b8b5a122ac2cc36f2bda0b4416781792c15615e2d7848a83b3076429e583f82f260fac2ac4b51801614e1ea80130c1561464e48273138541c614b9070b09f17d43018702b09b0b1428644f5a3d613d2c25c7a7059d61262ca85970b2631fac23c79324bd61162ca8593180513d628382cb0a0913b627a84ecb0872da45eb82771735572e1b695cab08336c468386e918d960fe0bd8204b07b226c374583ba1ee44442018f64a7eb0db49fa5839872a1f74bda4d0d88c63432c1bc357073d60d6038930aab57567c42c42bd857a56aa83fc827052a41fac19c15701fd60c631d867cb05f0d1c19e82d4ac8b18a43129263048e09140249644b05b17340b6581d973a09cc5c24c8fb03a323ac11c5950b2636cab9bc56317c9323e5cc97373046323a84bc1af212d60ae8a99440b05307949e05827805a52fac12c37d1a6550261c19408b04709c45b35821921a175ac0ed81d16f609f45b0581f86a60d5c5c855c5802e5712c0ec27304ee2d7ac0dc6050bf61fbab9bc27117011e2e3c5973690830e6c42057758b525dd2c05d80b02c5606681281a5250a) (q (ReplayFast.packedGroup 6 0xd142c08f0d1daa65b491a82671e161d6c8a4874304a61fdc6ad4e8180ba183c3088e3b1db23c342059255082645a47214e6f9cde102c3a6867c9cdf20ac2c685870b023b3477392350cb23ba477287f71cdb1d0c33d4e379d6e349433f88b1236a65a4c978ecb111b1024968467f80ba65a475b81ff03b619fc1fb840b0812100c4468d251cde06540cb8317031e0c4c71b8eb90c8e39b271bc05d1c6e394e9a586471ca538de1d8864100ba4c8c16c8495049e20a44138179299a4ec43238d2132da463c76c8edb1daa38dc3fb8231171d3486415858d0b0e16047888ed70eb648d469087f71e2539be9a586471ca6396c75c8e6db2da3b0a72dce5524fd394e7728ecd276a394a72ac05306960cfccb54e4f8e7264fcca98edc9c77183c3088f0d1dce542476c4d2590522094162880d3021223632399508cff65a475b81db1a4a19fc76580331b8119fecb48d250cfe38ec02e81db32d234944ae887f24aa255c323934b092a093c7618e4f1c6a028c72a92a91cea01ccc9e888d1d713956761882b104e64e47634e3bb2d2349433f8959236a64bc968467fb25e076c02e86470c824c8c16c8495049e19f433f87390fea38eca718e55006663cc43d91b525a1395641488271d8e463c7614e3b904e1ccc7884dc18c2620a441282c530221fd41e091a53235349602e99690c823adc0ff81db0c8e38ec6928ee50e9a370416282c31e2239b4308802f1c4f19f429c98f29b830174323934b1cb618d41d8864126460b64415858d0b0e160441381791c4e3c4c91a8ed71c5a495472084851e1653dc4ab922b12d2049473e80731b8138b643c887f245625744b485e70a221fd43f64e2780ba191c9a58e5b326e20a441287ab2552198c73e80771b82390492a887f12ba538c2f38f110fea60426e0c05d090a028c78591f129ee03d44ae8e6d10fe00bc0444d259c7665a49a59937092a093c0ed864100ba4c8c75b8829104a195c72a8f1724aa39bc692997329c6122471384851c7237047214e27905220947718f0d1b831d349de9810891318d44158825058a063c7868e4309121c0a692d96903b63adc320805d26464d2c71d99370cae395424a824f1e2e39bc9549255104e255c91589690f721f0c3998e27062e063c1898d2504e63702713ceb703fe38b40ab8e811c4d38b67168e81890a1d8a737c05d24aa397c7748e450e9a02240178e6f058612148a494f712ae48ac4b4812502ae3a0278bc64110522094413887910fe48ac4ae89690e661ce42f3867d0fea1ee430893851e2d3956c9b86570cb24d2c41488251ca23b6c76692a90e9a39dc72a887f12ba538c2f38ed90fea4e1616298109cab01cc02e9255011238dc01780a32786399a71dc1db00ba191ccb4934b326e65c44ae887f24aa65d432c86571c76394476d92a902ae39da71dd93703b665a4320805d0c8e65c44ab895d10fe4954cba86570cb248ac9918495049e3adc0ff993b06960cfc41389690e661d4c71d84252762391412487b90f8649fc18b8ddc9c774d2c77c8e3b1caa4aa405193851cf165d672093b11de965c60ed805d0c8e64dc02999691d6e07fccb999710cae3c2ca668ef4b2e365cc02e8647326e65d432c9970b2eb64dc33195091e1565ce3a494f6b2e364dc24a824f104e198c39987390ea653dc787596f858649facb6c82b06960d144138659276a099439b596ba762533412459699d6e07fc7845965844e64dc02e86591e06659471e82411e02659e39f9304b2cb64dc32c8f03044e01741a5833f0162092498295090e8a3b82cb1c829104e1fa43f5851105b24ac2c7bc05d093a63dacb0c7b31e35657e57887b5157d4ac69588968aeef20ac41483b32eed6576415858d0b0e16047638eb9076648d2cadc02d005e38aa759c7f71d5613e475959599a8e1c246a2595788c60efacaace971d263a54a848e9cb2a720ac4139524b2a33b4475e8ef50cb264daca7c52f0fe5653620184091d71652e307873b0cf565263848f14b28f3bc42018e18b28b3b74ca1cecb07fa3892ca0ce191da20ff475e4dbf8a624f1a690d93f1a42356c1398dbeb27f1d0c78a593d9056209c32c8736b27707f475b59398cae1cdac9bc82b105205e41d886350c1564d641588271d223a9c320931b26823ac439c9524b2673c2c98d8ec0a3af094c8eb59319da63afc1fe8e1ab25f184c3088ec4a9f3116c30c94f9098564b60fe8096b25707940349328b25308bc914592780c207941289328a977132406a85e31f753e761178f9c851752ec14559258c624552c91c3152cd1648625c86cd2a0d647ec8f8c270dae2ffac8fc6d10d9e300ac8ec64f0cb6082215bc2b7277d646e320867eb2330fe422d861907c200041df47ff8ffe49ea7c8c5a71f221432c8bcb8d16e609f45f053298c824ca2c8ad54b322711bcb255911870262862ca98a0b21f1c2c903590d8de21d7ac85c3610d9e541aad5c3912b5550fe1b885a3287d64261c78854b20f00cc30c83c0831b18840c654fd886653f2c82c1f325d55cce1629732b2070db48b396210e6163f6c7e9104b203115426758ff85b24b12c7dd8fb220963f67ba83fd21e163ee87883f92231416624e9058b1f30b6439a92c4b1ef026c12b80e4b1eb1d2c5f85255805a4952c79c05d24ab078c04449698c9a49524aac463007225a44aa58f1854e) (ReplayFast.packedGroup 6 0x7540f38ea0936b375ca6a84331c410016324867912b246d40028b2715d654342ad845509a1205e32487ab10120f5c1d5826f090a161c2c58ef11d7a14f430989b50c5e18cc7798ef70e761abc3b387f70cf225644ab894d245605cc593894f1d32205c9d38e78936b184c13784851056163441485870b022094413858b02f2182c4da8ef326121becaa0845500721d0c1df8b33162e46d43d991be936b1cec35789b516662c5c3d987bb26c5202640484311ca716042c58505090a4e94b564a4b9d8e45242318e449013394c75984850c522024137882b069620a41a281791d72292c305865504ce39b47524eb99d721954768c1e31d493ae6314826f105620a40bc89e70c153ace242862910123c526eacdd50e1a1c6c6ed4dd59baa1c2c6e84e6d84a63252729c4852d223892337c68b0c1509be1fb866f04de47ac73648098c9e4eca338c4850b1a16042469309091509be337826f328a2024338848527264e94337826f07ee64dc27d86511d66120472988150d553ace75c8ed0901319c431483f7090a202435586a90c9e394c9848eb327321d7a75cce1908023b7a759c66f1cdb09bcca24e53890a16342c08e53204a12343ab8492901319c4337826f090a16042c58e6d21122024ca04e6d867e16041a4858b0f3e142440782d09ca70d2c19f95328ce319c4337826f3262386c7698401328e19b63368ee09c2f653470a83fb1c2519c6137866f0ce2385c70a83fb1c3219b47094e1784de19bc338840908063ae43368ed08ce348ec70b84031d9919be1fb8485012d19b62428e55204909be1fb826f0cda1214c1a4489a3fe05e431a8ea31d36121481281e332c909be922826f07ee102c337848903de19c2244c7f50912394c3fb8eb3116a3c62729c587076605e42c0882b0b1a18d491a8f1a89131fd441488271d7a38ec2448ec69c771fd43fb8ea7116a3b12696c3b3105616342c3858102f23b0c31a923509f23c4c3fb8f108ce30ecc1eb8485105616342c3858102f23b2c8128635211264dc8f582271d4648d415186390cb211543388d2d1dca3bd478984f91e221d9c3c289750e6a4aa41f78e7c9a5b64dc31c8e6d00ba47ac22a8485204a089c4ac895712ca1cd46968d378d5e1cec36c4d2d87ae394c2c383b302f21604415858d0c6a48d4a8491491de64aa41f78e7a8ce3655474f86af0e765e6cca5466f84de0f5c7658485211238ec16284f91d5519b613791ff07ee121470d8e13204a42248f58d2d0ce2183c308866d0cde387471086f10f3e334a696c17904de384c31a8ea31c1e64dc32c8e1f0b0e0ecc2c0882b0b1a48d471183f723fe386c69b8d2d1c2d34dec9b8639090a422415187411c3213e471087f70ece1e144bb895903ca19ea696c485204a18d41a5833f2a122584124426f876620ac1a5858d1052161c1a28581104e0d240bc83a9248a184c20493351d4648d430586390cb24c2c02b807b00ee01c41f58e0b060a09bc7038e0f1c46387c16d825702e634bc6968d37037a1c3c3dd9310a617491420483f71c4a121498553b18e8607940309304a66b491420483f70c6618bc2f6861307520d141a4928f266a015c03d807d00e2382c7078e191c3a3884703864132da387c35782572762388c71b82fb23e14ec60b9876705b617ac45781bca70b121404a52459e1247fe0bc86292eed47c641488270cba653a76dc03324893a8e41588290766627a740c3b31db939ce2ca98d6848320ac41297010df6090422a8e0500725432732c6c7000a253272dc4fb3151121624281f11d6d393e41488270cbe1fa2242c4851d49357e2048e991a4a3a8471b8ea31abe538a71bc829104e201c2444d5f92b246d44464d318b0e0ec40bc86350b0220ac2c692351d46102c74c8d25082613ec7508e6529c600bc4ae887f026a022473980571a61357631a8d5d1d2e10944b095031c62609c74e4d5d9a4a3a84308840300be4d7c4ae887f011200bc27d8e649a6314c48f04d219052209cb5a4aa187f64daa45ac829104a4e1233fc82b104a1ce43a687491c2e546c70e4485b276121471244898cba14bc3f44485b2d219fc45891b51a623adccb4867f116a21fc39a89571542100c690890112d2144402e925532e665a40ed858d0b0e16042c58d5d0912357c77984852a8112263fa993707ae65a475b81ff03b6209c184818f09121fb430887f70cc64d7c8a492d71dd1357e72d8d5f26be184472184851e19357e77184851c713576cb48eb703b64a042f386110e9a3bdc2448e5b1dcd34866928efe954319fc39a8957116246d4cb486411d6e076c41488251542348469883b91ab60b14c0887f51dbe654420591fe9ab764dc31a83b102f239bc3088ef69a433484698cecb111b184c4464d21894e20a44128d210c1e38ec16298110fea393c2f383f72a063bca690c6411052209469082c530221fd4727867a9a433484a848ed09a4334841fb841132e63b52690c63506960cfc2c0858b12c21424124996e954319fc39a8957116a21fc45899690c823adc0ff81db067e16040bc8d251c6e0ec40298635326e3a047378e5b084a3954a6693b106120c5c161831302aa356c3a4867b154265b432b8ed90fee3b6a550c7490c8205cc1a58345104a209c133875b1a42094c3578aa11abe313c6ae8d31129a1ed43bd944e9ab720ac1a5858d0b0e))) (q (ReplayFast.packedGroup 6 0x5f3a003c0050ce23b2c1eb87bd092e09bc242882b10521604412858b02f21ce455093090c5e1c0c003943715ce2bec21e845d1c66013c04c850c800f3b2c24b848526120014338882b104a18bc3818227000e0eec1378cb508ba07bc0f28e331c0a38c40278099008a197c52c8e43035239141518866996b3b2c24b848526120014338882b104a18bc3818227000e184c1eb826f1b8a10f465c83bf236a32d2003c0071c7932e63178485261200f401c8e2b196f013c7194cb5892e1914137848511fa0f8402b8ff4954300143388ecb0f7a1d6252fc45d15f51ef624b882b105205e431487bd0c162bec22d845d19691ef631484971056209432a87bd0df6296c526c34b068a099c5264a5b88b61cf46f14a4d9d3a1d141298d508f7b1954314826f10560d2c414834502f21ce434387bd08b611745508e9d04ce094c6a147bd9bc6371457d86870c151eb60358ff48cdf018c24c934c87770eec76543bd877a296c3378cd2877b1a6c3438a5f0c150eee0028671075609bc242882b105220944138179077600f41de86190f7a18a4599845b194a32fc5288a4d19820efc30588ef0c721a2c32786510d0e32f465d873d0d863c4c3d6885c8f7b0eec08085810b161ef4319850c8f7b0ef430c83bb007a001433883ab04de12144158829104a209c0bc8cb719723b8422d8cbf14a2293466083bf19761b0c30588ef0e7a18e439a8f0310ba494432b8e9b1e0e1ef49624cb9996e0ef40028671090a2ccc22d8747197532de1de86c1000a1d8a1dec0051dde0eec08083bd2d5932d67878aa1890a2c9a1dec3bb02020014338826f090a16042c5850d0c660ef465a8aa1196e32942ac8cbc996f12141378cb5154232ac2558cb6995732e46578557195532e62ac8555199d32de6628559194d32d62a58549194a32ac2558ca695431fd41378485104e2a8465a8cb71952155466484ab198532de41387b31966155466884ab198d32d666087b3196d2a86319826f090a20ac4128aa126121bec3818739044e32d47838e4520f253b47894cb59052209c97f8e4f0fd23a6c32b8f871e052a864138f0125fe45221dec82b104a18fc9a887390df63c3a1ddc0050ce209bc2428581104e162c73893a50a0a2ccc1dd803908ba32945288cc1077a15642a5855511de46d465e8cb719721cd44ac87b31bae3764550863f049a12cc65a4dd9905620a441281790c52182c32886870df645226ebc26f1c16375c550c8271e0e393c3f698ff1d350eee59984851ce24e942c585810a0a0014338826f15423764704845b077646d44ac8f091c1718fc3a393409c1312149d28aa11bb209bc41588271d6e013c16185ed0c5e4f3478082270e9a4d7c4ac895b236a230c1e08001256e3c2c98187369bb7121478693091c853766309861d1e092a8624293a51bae376c5508dd9261218747864ddb890a161c1a2843726a659949804dd984de121455093091c3a017c01994bd25a1375e314826f090a20ac414882702f2116c6528a51198215642a5860b197a32dc3289960966700147774b298072655a593d3091c8d2c5e7c38f0a954318a4137882b104a381471f80330df61d44a728e4094b3121422d845d1cd64c2471549b583de3872172c045090a023a002ceb7000a0b9478d48178b02162cbdf48099052209c32f82f30fd50b9677f8d250b02162c2868807101209bc242804f058617b418f82f320ca0b9470d8e9b03c6658a172ce251d4a079ccb1400590120f5c75b8817000a2c5c21f4005902e3adc00287390c9220241d5826f090a34942198ecb05ca386c71086130fee19e44ac8957236a48ac550894f1c12382c594804e85cb001476588091e121924137861305ca26d240bceb7000a3bfc40b8eca936b1ce41378a590cf1205e40b88090e722c9c24289b51a4a19241d585810b162ca4027850c9653184c13784850bda18bc9d387831c423c3475092d1234a53da3c1c6130ece1fdc33c8959236a25dc44683c107761e0c7328e1c964f3c241378649090a184c52c867912b2255c8da922b129e223404b8e0a828305040a1885a962f16042c580990a092bae72c8ec100c6184c82f49b5808a10cc9524005800a2024137882b104e3c2478a8ecb0c2626d478787490e661cb4127865b32563a9252cca5912d526d6309826f090a20ac4128827261218bc37d97011c8e11541138039077e23bc4798735110a530473084e90e663a941279828800b205c3a180050bda205c77f8a590c922024137848512d664bc33c89591d6e46d40278f191d962a84738404f809e4e4240bc8091e11001640b8005136a29666928eb6936b12140bc88291056182c00a81a924b2202478489b504de1d0c57684331c4926d6404896b090a26d43a18a5b1652079c18588f71d4926d62428809010261f43a18a5a800b202431780051e1e1cec7844005901218cc4b5862f0c1a192413780051e0219e44ab922b129e4bec73d81571cb1001640488170c6625ac3068649075609bc24286af000a3afc76286790ece25644ab894d245605cc5758a59129e3a4c2198e75274e61f2002c809102e18cc4b5826f000a15342a58dd892d73c2438ec7f71e310016319860d102e202413784851e121abc32483ab104e19e44ab922b12d6253c97d800510ba1d9c73f8e5d00e626d43dd8ddb0e3a3354219824f1c42) (q (ReplayFast.packedGroup 6 0x1474e8ef305ca1d74656854b262900160018ec1048247fc7808613000e09bca884003877609048ff83b3000e0004253867104de12144148179261218bc4338005286e3a8c32c800308ba38f47208e310c265442001c179048218bc75191ff000e000c1378ebf083265747498e3b00ba25ca1ddc2410002129c338848506960d140bc83bb1d82106431787071d460b941338e9304a6325a1ddc24123fe0ecc0038001094e19c4137882902f200cc1dd8f010c5e219c00294371d4618e432c8e9b1e061c7612988168777001c0198081048247fc00084a70776110c338826f090a209c309922311de46d439a895905ca330439e88670e3a1ce4c18473d8c260b94120800704de1cf474e864100ba646c99182d90f6a47c48a4473d85ca090413781791d4618cc78694e3229238dc75743bb8002129c338826f090a3294172c24123fe0ecc0038001094e19c4414817903de078c7808e9b10ce00143309436849b1cf497240078006001c8ff8edc800f090400084a70ce212140bc82e5000e0eec70e8e13261218bc433871d1c0a3a8c39c863b049a383a1ddc3bb1ca51c761d98001094e19c4242882b105205e4984862f10ce3a8c30587390c7219647208e9f049b07941264419876620ac41481791d823b0c31786590c150eee0388045090a0eea003c2e507660004253867104de1214415834b10520d142c0858b02f23c0475f8e1b261218bc71e8ea30c16117474d86591e06099c1298d4108423ab4003850485cb1214172804524dd0eee210809485cb0b9436083b30002129c338826f090a20ac41481791c36387c709860f0e8e196422d860b0c66388417983bb1faa3e644ac43bb9c36190431e8e0f1c4601f4945987d0ec632ea179c7f71c46386471b8e1085cb00041728e1308b60ea470d863b0e7a1c1c36084a70ce209bc242834b068a22243ae8d4b19760bcc133987d00ee4a2c0038e230f063882179ccbb0e0e0d2c1a2826b26ca352c12a8a5885cb01c41724039a6725a8c69b4001848249147658eef0002000c76e83bb1c49000612080011dde00e4307841905e63c5233cc1e70cf10bce41588270cb21cdc396824f0e720bcc0f7826f1abe19e602e9328883300047778eab08321eb47584007890a4e9400344958fea22d438e40019dde090400083bb808a01c420e938480033bbc120863b00721cec307826f0002384c0f7867d12ae1cd41dd8e9305e63a9a1ddc25309290bce24285870b1619843e2807d263e0bcc8ef91c308321502000ceef048218ec01c873b0c1e1b04137848512aa3adc45b8e052e66388400091b512b24c6c33c83bb0fea1fdc4048e2280030ea431d826f090a4acc3c180011c4626048d98e0e916f09bc0f7931b12b246d4c834889849e094c9b28e0e8483000c76e4039800600e476e40e591e263ca01cc26f090a20ac4148179076647fc0728ebf1e024c243178e3d1d46182c01c8e9b0c7219647818253102e090470d481783c601749bf40e5876620ac414817901ca1964305862f1e1d1eb68ea996c81cb05e407283bb1d4618bc8ea841d13690eee24281e503de383c120c41d3069039612080e504de1214415882507763c2cb808005098e2da21ddc26f090a4c6c4ac91b507761eb401980391c3a54a471f47ad8c2609bc1e043bb84de1214a2b80050056543a120c00304de12141a5834502f23b04761862f1d46657474982671c76094c4b98c9500ba107470940e5876609bc242882b0b1a161c2c0817901ca64cc98d93090c5e3904751923500723a7cc9a8f131b82538c78840e592ae1cd41d9882b0b1a161c2c0817901ca3c2c3178ea3246a3a7c78992a91cfa0fbc77a40e592b246d4309826f090a1d0c0728cad08321074779862f10ce090422a8033077d03964ac91b50c260ecc1378485069620a419f817901ca1974a1b82492a524b4470e40e592ae1cd407283b3090a0d2c414833f0b0e0d142c5817926ca19843e2807d1d4650dc0cf91d523860924a01841902561502072c34b068a099c13784851d4a094c24a8c95083a3892003cd252d590016415882530dd000e5998ecb07760014338826f090a20ac414882702f2001c07286290c9e4964305801525c612fc396834b067e1ce41248f0f08b6000c73084e91da24bac71244bf905620943a886fa81cb3b2c24280e508b6117425f8f01261238f225fcecb01ca11742428b27000e3b2c0728a4d0c7e116c25f8739077609bc4da8a5b03ca12647578e9d15d622dc04c91490fee3c3225fc0050ce2219c25f8f0081cb001c002867107ae09bc242881710ce222478080e50e9637243d6843c9113205c00384bf949a0396415834b068a209c39687330cb60992001c61900c6126425f9085122e24540018965236a48ac444991901ca17a413886d894b718fc13784851cb2296432d81ef1c0e393445b8099274e397c72e8e490fee41744a74a4d877612142748a4d03de1eb47074a4d83ca0eea40bc0050ec60014338862f000e0eec2428a4d1d4a078c75283bb03ca386c1dd848503ca3ab404c804f102e39a252cce5703ca392a526c82909d2534c57d84991cc1001e0038f148f7b01ac1724007800a3b2c33884970f7a001c52d88671e021d046f180050ce23b2c1eb87bd092e001c1378a5b10ce3c043a08dd1087a117471f8a4d00de6412433c82b104a) (ReplayFast.packedGroup 6 0x2c4b12448987623b2c2ee9172890b131cae8442f90161ea2216c0412bad0bb61769330885717b42fb86fe88330c0c2f486d8877b185433e43bb80ba4954478809885e70d843678595106909be22e91aa8133186459440538462659a01cc507283e1422002c7d50a79000e49f914c80033bfc242800121120cfc1a48e5b00063bbc000800510560ec4414863524a23c540009937000a197c78d826f090a000484482c500a6533421291eb08aa02648128227092a3c647878611007102660009937000a1954001866c800b000c0009937090a409472a80051dc2193c215880f23d664343554005800a000c2428001204a39547749089058a3b9c3b38e97054609bc30881e50fee1064c8d4005890a000484482c5000264dc32b86510cba000c242902504de39547668ee71d2e3b84772861129b1000e0008485000600142168096809f0f9c29e4005800a3aaa016c36322f253d2002c003000218d424285810b1602640024003800218d4242802d0776013c179800309120004c9b863904de3b4c733864f0caa00bc76b871d1d29000e1798485000218d41dd804f21120b1401684a7326e18e48128227076209bc415882902f2000c76c8e670c2200bc0f7874d051239bc74a895b24a2230c76b8287296e04d41278e511cee0bc4a2d400382f2000431a8ea305e60eec0f78d31000264dc32c874d090a422417981ef07760b140168003094e18e48128227077209bc02e8679011221fc4ae8d5b0bce4c1469642f3890a000484483bb058a00b48128227326e18d413781791c2a38848ff8ea30cb2386c707874d1c3e0bcc0f2888924910eee708802d000264dc1dd86611db90eee0168003090a3abc9848ea9000264dc31c826f0cb2183c758871d1d2100b61eb84a7000264dc24290890c6a0ec441588290b02162c016865524a238941dd8441077a61f41628004877b12140009025094e47ac341826f085e1d3465643bb9c4a0004c9b802d10560ec4414863524a219541de987d1d6210bc00084f9077510be00184851e023c0c984938b1c790ef6712882b00020ec44148635005a4944c9b8655090a42241628f0903de3c541ddc05f00064e2c95b86111bb500b600099370c6a0ef4016867f0e8a386c3278e1e805b0ef439c8003000264dc13784850e9a1d142178f031e163a7c1dd865126121cf4789802d247e26642598cab1de910be00099370c7209bc24288270c9e3c0474d93091c7a00b494f8816877b09bc0009937085e19c402f83d70006129c31c8485204a209c1de864f0cae3c0474d8f072612078c3078089102e266443c824f0e6a48ac39992c512d21bc43e191eb311a335a1dec05f000264dc31c826f077a3a6c74f849707c223fc48c94eb08aa3a6421591ea877b000c00099370c6a1214812826f105620a40bc81e31f0e3c2c78193090ca21cf4789802d13320ef48f586f1195919c61a583451c1e386c32782671c3e125c1298d430d0e3542217c26f085e19c47078e1f03ca3e1a338c66507ae0004c9b866300061214137882700be07bc3388747011200b439e9309162d1d1e43c98f91c591cf67c38e408ce3000c2428e9d1d3e4c249c58e30885f000421781ef0ce23a646ae8e908ce307bc001867904de19c4c794679800218d4242802f0c1e4c24735804f1d5d19c600099370cae09bc43c887f0e6a48ac4ae92c5278225a42f3824f0f723c5c75a460f800218d4242802d196e656a217c001326e195c2429089054609bc7078e2303ca38441628e210ece1fdca718611083325644bb87848007000c712848500024094360834b067e09242c383450f7a4d12120c42f012d001e29f87ec80071b040018007094e0004c9b824123fe19643ae4241890a0004c9b826f0482193c32a868717d62da41dd849703c63a521ddc1e31d3d09062428001204a0d2c19f824901620204253993704de209441384410eba47ac39295911de207bc6198ca7192a32c4659859d06c60534b5893fc800f000c04086c1094e12140009025044e64dc00384890e960eec22082408777193c32a8ef51d320b9602e81e332cd0906000863504de12142c685810b1647ac656849130fa5ccc027930e800f1d1c24281ef16e5001602785088007000c3a3848503de09045b9400380020904c9b80050cb6000c2158e9b0e96078c00342418002000c21586c1094e1d8a072cf15092e3b72002c0010006104c253842b01021b04c9b8639090a4094137834b067e09243ae874b000e07bc0f18e9b0cbe61f4b998004800f12145b940059da63c147818f070756017c30b84970d5e1d9c1f08b0b2835000e00086c1094e64dc13780030c9e1d8cc7a4003894e1b043af98f480030904001807d0cc247fc00380810002129c8ea91c30a96110a001c003048247fc003800104de00143a3860f01ca3a4c02e86791302093cc9e8ec281cb0004001826f000e09048ff80050e8e3b6c8da895929ee07bc6af9934800b3afc74d80330c32116c07283be800709048ff8007000209bc0018ec11e0200cc30980051d3a0a260f386410e9a389a002c00302f220a441582410766001478586590c1618cc78680071d8200cc8ff8f01000209bc242936509d2093c1728e590e9a0164044887d10fe230c4ae828929c63bcc1ce9149264a3aba002c003048247fc7808001094e09bc24287070e82))))) (q (q (q (ReplayFast.packedGroup 6 0x32c634d94d0959b0ed41d886f1159932b63bf835711da32ae8ce89a3065a565a235c4ad08d5329e2f986052f261ea2652c6ef28b9325e377956096170e045854c9587620edcc044b3386ee0552594c307254d28f61b28a3c964f16b4b754b1786e20b42586c3b1076e1e942d4850c96170d44bc4978c95e320942d8917295d354e496f4abfa2ee052a55dd0e908c63eca51ec295060e0b42513ca33147a18042f980150762008c06b8703144e510436b89a121ea3efc486845d0bad2ad61ab964a95670a54183838905f51ef64428b030c0217cc00a83b10046035c3818a8901721ba47d48fbf1136116c3de4aad862e063c1694a318dd2253e8d785d691eb28c457280b914e91c4e33a87fa8c3b6344aa541ed83da45ca1d3c3812a7d07b6b9881ed07623b2c0008e8f007e18741d98edd067e209c1a485fb004e007430283b70a1a0e9c15182cf022e1c4c1fb854b1f3e1fa447788f511f23c6c915897b10d61d9c4a7818b0f0a3a0c4b5813305e210dc75281df1c491c4e4128a5107663b741d88ecb003a00541fd994325723c221d3c3a70e26152c5868aac8e27209c55d8ab50bf618143f4996115650e9e0008e8f02e20ec4765861d07663b7441386010bf60e9c013801d0c0a3adc55f83f70a963e7c3f488ef23d23c6c39a922b0c921d9c4a789251d0604cc17882d91d4a01a40de9257049e1c4c39b8f14957f20945868af30efe2bc20f6c3b11d9618740008e8f07663b74413801d002a0edc3fa850d0ab215345858b0d1f3e2bdc5748aad236a256475b9267101e2afc7848311250207b404a8e24961b0ecc76e83b1003a0054048994296171fd40008e8f067e0d2415182cf101e0c5c9808f091c4a07b48f64b09876a0edc78c858e95ff1b5ca584acd8b5e03342494a57ac960e7c1c08acc8cdb48142e7409994ae19b404c4afd84c20c8a575c3b5076251b2550c2010351296e1ad97b68cff168c412867e8133026452d80990b4647f253bc5a311ff170c2f24099813223fc2e1932091ff209c47f46358b4a18d22f3cb0728822a3a04ccaa10bce21e453b86010bf61cb404c8b0316222cfc256920a813302640b389bc954321e457545e790f229dc45b85f30c021bf41d885a1076a12340668a51137a179c50d4a778c0217ec39685f314ee1bec2628aed15ce2bdc3848f1511fd29de47f86010bf61cb453b84c515da2b9cca48af694ef2a8457d8b0d14ee2c42550c6010bf61cb45508aeb965a02640b38a389543652459f8b0714ef1b347874a5b904a23fa52cc8851435295e43c89e694a32bcc4428a30949b293457f86d71501293636686cf14ed26d62e0853e93670e2c91c4285a47a0a124ccc61b3251256e1179516922b08cc4ad487990f224524b9c22d1f6d256e2318a7692af171c2c7495586ca5aba0c6c03f031924561d883b331f923fe1da83b7094123c61ab88dbb226175a461c4b3146922de2d09490916b1abc8d848858132048c244c48907660ed41db88850d06176c2ef83f91dba163a442ceff07660ed41d883b731f612862f085dd0b1d12261d983b10912129cc7d83b10bb6177c7659172824702641d988850246101c1fc88791ec5048e44284a10246281a444c3fd1ed91cf6204968c82470ec42eb893f1136454c091953729ea02c439e488589420ec487483b30762437c04c83f70762100440b8f5890fb02641fb801d002a0254250809910fa3db41d9888507f23d8a442c3b11eb121f6250809907660ec4442887d127e175c203840121bd21f604c83b11136454c43e953729ea02c4360848f010e2942442c099010e295a43ec3b10e3a048c87446798cf25a5243cc3f7102d12862508a0690b7629c37444a1894e0ec442d84a10bad219e1b397b890b702641fb84cc902f007400a80908f7b24fc2eb478391b656a20bac17502ee22e23a3c36532451b662ce942329e91a0e2f185db0bbe3bbc8b9467f8b8a45ca336c3b3003a00541d884cb087610e434f808e8133279c04c85550cd9026604c8a068bd30d9404fc295060e502a04cc6830bae027c04c83b1094324fc44d91532d2a54dc4a594f5020202c43bc85e8813f1b6404f893f0247226c8a9953708c653d204fc6830bad026634185d713661b6434189e70b3a04fc40f83a7076224f449f89411222249c44d915310de5a54a9b894b29ea00f404c861d0e8e19fc47788f31602152c4b388850ef62bf408185b515f6048c05f809b013e1284251891d1a6e144c3fd47478ab219fa36cc6830db20ec41d990df0d06122450389e70e8e10cc21885d71eb243cc49f889b22a65a54a7a802f297d1d1e1d890f089131b642f084888db30ec487445e7898a179a341c9e70d061b642aa8a068db31a0c2ce87470e3a1b623a3c6830b3a1d1c36cc93f0db10f7e1188a76824702cc364885b10ba048c1ef87b70a411d1e25383b1113654dc058915329ea1cf6360848f13dd1b662a5873d0ba51a0e341866d140d179e2d085e68d070ec43a386830db11d1e25383b1076610ec2d9873d2966047404083b1027619fc449473d8b6e16d4584471d86c6226c8a996532a6d1b662ce85d28d0724fc33fc89b22a65654b4a4679a32653d2336c3b1076e167c33685070ce31de408096128cdb0ec41db98e88c6b209c2e191728c1f1de428645e98d825c722f3c3b50762524424686c1092b) (q (ReplayFast.packedGroup 6 0x1754567832f070a24f449f8abd134a24444238ad3088e128c24f890701b6144cb5b8ad483e707cc09186090ea6295c253887d0e0e179c5109207070a276a2f3c365165107ce09186090ea621f40f9839d0bce28fc59f8885156d179e0f985e7024618243a98a57094e16e42ea893f113628a4580816514762ac43748dd1150928a60f981650e0e048c25381f30c121d4c52b92070b72175449e89a5108e24e43d5893f11360e141c383b3002a0edc0118a2901a246a45349559145a28dc2e481310a8d07ce2f381230c12129c43e870703e628ba51fcb070be6005401194451ba2035c51f81ab151e02e47df8aa9845e3e8252bccb1288a331a517cb0115b22b3459d41f38c121d4c253812310fa1c1c2eb893f1136454c51781f3288a37446638a6927f6622c51f4a2f959e2b8455585930b7255644768a2f288a2b72515d09303ca418a2f3c6090ea628acbba81f3873a18243a984a7024621f438385f3002a32c47138357311638ac5839819073e295c1bf8aa9162a16dc22385d5127a24fc48891530946179c06d837304324f2c0f94acd8b26622a55bcae102ca28fa515cacd094e28ac3528885156d28ae5758a2b02ca2aaa575c123159a32c43048755094e21f42e68707004e0054575811b02ca2b74570835d0b72173c49e893f134a454c42388330f561de4bf0881095ff0e149034aeb9962129c5758a3f145e1ef49038367070a5e545164aeb894e0ec41db85ab192a14342a6877902ca2b746de835d238220ca566c609129f1d4cbba46a5929e527a307c60910fa18042fd873683e706a4122412382461154304887d0e7218042fd83b3076a0ec45758de30b5e183cc2b848d21d243fc88f8e3d0c7e184c53990832612076c9aa80331eda07cc39b90ad049e64aa307caeb0b5e18245668123076a0ec43a9849302ca18243a9944510fa286c51086a50b2a0ec41db85b90baa24fc8a9883302a2183a575c6091b9228d2544cf5915123d8a539c613007e07ac9aa41238c120ed41d884a715d6048cc2b8a3595fe286a091c4a70c122bac36086f1024626f40b28a35143616543528834946b182409189bd02ca21f44cb89a514421c1c2dc884b07022782352c35706c229ca091c609094e2bac2e68123143518263528a072d36383c51a86092d36209c2e586a5140e2cb46a88af1149a13448914b2d997a169c65e85a90f791a96b4d8e410d4928d6b4d8609146a32f2544c3fb1ef128d630085f3146a1bfa526ca4d165a2a243688b029ab700541da83b10046033c2494635a4b622944ad46099ab61824b4d8635104e3882304d69b1ab6357430486010bf617ccb7386fb0e625a6c2e58373104e0edca3a91829c8b603c1a64d5b8d4a1a0cb4d86010bf61cc46ad8023002a03440b682190732209c30085f3004e005430283670492090c1a686fb2ee2603c8b881a894b354c452c4e43ab5a0e92720c5df1979292e2fd86050fd20ec451089ef13fe284c3d98a4a944f000412247bd8f7a289a71ec3b3076243a487f83fb223d38eea40947e9c670fdc40b8e179c2e64c2718d4870dd138b61af823102991a963528d5b9ab65a6a352c09909a21a92715cb3f110a28fa713cadd31162cfa711c00106960cfc1224e2189a2172c6a846a58132281c2fd85f307660ec4b4d88c31c4210ec21c86a50406382c8644e2190f22bb404c8a0715ce12cc88c4e1f8966175a6aec3b5076216bc066848c947318042f983b507625c8c246848f146b16b437e48c39aba5fd443e839b197a16446ae95890b96483ca378027003a5ffcc8487ab02ca058c06d8a590e0e28e451b8a2d118616d409285d1127a5afc51a4e1986ae515270ac3512c9527062cb89c09c270c44a354e1186ca34c2707c87d1c17283425989f69c13638425c98dc9c0b0ecc1d88e051ece0fec703c4031ea138161d983b121b21cf487c4de3876a0ec43aa875130ad376e48589429a5b02c4a47487d9a5a21f26ecc37f073d375ec1e893e9ba30dd4bd44dc9aa6252226e0c375236d2cde25585d490fb633c43e4ab19476221459b4a93873651ba534cab114d21ba45154a299452527c5494d5d8b9a05b4696c5ab197932c62ca85931605329e1c7920f10a6171cc0d487d9a5a209c30080270c0a008c4f0838f10fa286c1b58cb12efa5abc189980f069a550c1128ca7196d32c643e8a1b13ee16dc2fd801d1962357447b94690e4e057c1344d5d871e0dac0b28023002a60840688827127618042f98027002a181401181a905420d3411286ef048d32c60b289bd3042331c4aa89d3138317448d7949e90fb27dc2db89c1142632c42e6887d1ab932c62ca8cb10626274c6afd1c111d932c6b57836915ff22144de49c193ee356c4f789c110ce60344e38aff137927064fb8d5b071e51bc4ff85cd0766007400a808f138232c426689e707b2021c7ad4cb1803a00540478559196135760b289bc996321e465889e69ab7169c65e4d518b5e45ca6a0c5a70a1934b66a88d2d1a81354666784a7076a0ec437896b89a83333c4de85af197934c618a83a49a5b333c0a284a71a4b00541da83b10046033c66bc5a70919333e66789ee99a3060c14797bc92ab0c1c4aa4ccf895627da664c1090271331e2cb85931465330e256844727b132f641396aa99731bb4a224cb786ea1bbc41e4cb58cca1ff2575c5ad15d5) (ReplayFast.packedGroup 6 0xf7e13e82831a210ece01994e90111048e00a98392b4103961aa964a81331ecca19401582460ecc00a8a0701320f7c2d284890d06230c57385db01ca45ca461c015140e155404c43df802a0f7c50345fb870216e4c664015802a17ec4f048b58b9252622fdc5fb11ea26f42d58cbd1442644450d8af112da644450d8b0b116a274a2fdc5fb002a27822fdc983118617ec59d48c3918628824c1c3811426260cc508a1a930723d4a3e89bc92db17244ff49158b2e552c23786a691eb173400a91ce916b045c58648859d06145c78d4879870260da40bd1af2a951ef62e188508d4f0d54bc64605872a215a0f6c709226d005609180150c32288200ac169140e1a9c4f785930c0a07b45068015024616e42ea893d134a2444a1689cd24d6036c4fb8709280d1a9e00a816514b226f230cc5cb241d18160f681691c16281a300c6f92e4117ee09180d883570e240d545f3860e47da294c5b9285912761c3990e890b0e2c8cd43b7ac9a177c0f7909283db0edc0f644318cda4f921dbcdd1002b05944de8169140e07b42cb8015127e226ca4f89d3138e0d7c0a5810116190ed6080814a802b05a450380150763129c2eb41ed82ca28d20d5c307270d035e2ca98b2812741a40f581dd2135009e1b5977c80470e3c4294015802a008c0b28a388047008c6928014804700540f68d510b660ed41d898570d8260840b48a07138e245450d401d87fa43fa00ac169140e10c4c3f84310766007400a83b1093a008c87d90e501ae024c01340d78762127401190e5076643ec1db8431024617ec30280d704060c641868f69194e1fac1fe8af732be452206bc49d0046431a013cf6907fa279a011c6010be600543818023090a24ec0d5402382d218042f986ff0e060edc06b869d08620594011887903da009c00a83b504060c4c2ae811b0b5214a4bd844858c0217cc37f85fb0e060dac06b976f0862007424291d1102e081206bc431076e18042f9870302ca008c43c836b0bf61aa4407965c8047005401180d711ea3eca1dbc6010be618641db86fe8c33127421883b3076243ec872911b07f6279a24ec43102461b0430c875913b6127230cc6c102461d7c21885fb0be6293435386a306d628a224eca7515ca1b4457644318c0217cc24e86ff08625d9430085f30dfe2934891449d876e059400a84310be61a7c0d39083002a008c06b94b51f65121609186010be61d7cb34836b0e0510c60b48ccf140d0ede091876083db18042f9882508620edc3818ef302d2281c0f687bd076f289c0f6c82503da18042f986fd0b0228cc0b484d103db10c443c89e7024607b421888250c0217cc24287030eb507b6218887906960d140918027003a0054011849d086a0edc0f6869f04d64cf430c41ed876e127421a888503da531475b41ed8b0e16040f64885886221e430cc00102460ecc7308e251d1e3b7478a8ea503be25b21dbc581104a18042f983b70dfa3c3c5198a4c876f12742188587104e0ecc1db84c70eae1a6c51781570a7e292a24ec4a7086221e40008825104e29d45798af7093a1d5c747822f1e1d12760b48a070b72642c5764431910a12742188a2d110a209430085f307660ec430c86fd098e205c0b28e1714a118665168455110a16041d983b50762124c51b8e3308aa000409183b10c323b0c7438ebf0e7608bc54084c714e918660008123076618644c18ed71d121cec31d8a728c3318640008f031d161cfc9c6822f1169260e00e863f0c3200043a48a7313064d540ed81ef29fa38324c1c001006600f470689831cc528de000812307660ec476a8f0b1d1a3b04780874303d6191401f862107f64d52519c1651ab528b64428a2d0246180441285f30e0612743ad8431867e161c1a2882702d217ec2f983b308620e94407855d0d525dbc0ab9878945f005401180d2945b180441285f30e062934787449d9d0239842c38885094e1604412882702d2281c24e8b15162229ec2dc85950b9e24fc8a998b30ef207b224ec123093a3c52513c3b10b020ed451348858b020ec41da8885144f12340b29722922b16541b088b790da20d2442c123076620940b48a070c0217cc00a83b100461c0c06987bd1daa3c2c7608ee31c7e125c52f47bd802a008c0698001104a0ec43de888521063aec48a8e38910b12ac4f747bd96222bec36b8a7a8c1f0d2c513460987fe102c7a741d7b122420a091c123140e059c0eb41ed83da2c220ebc123140e075c2d08609099222dc37883b1076a5c8c24641d78c1e075c3de45df83d207740f58f3e83af26f43078123140e026430085f3002a008c2ef85db01a22214381917303ae02e44e341d78762075c71f845b1c6922168b9833f069621f600082428f7b28cc4428b028cff415c0f18f2e8c1f048c33f8a0687bf26f4442867f143507ce1c098aa83af02642f180991c72177c2ed91728247048c0eb870710fa28b44f78acd13c1075e3078a2d076607cc87f83b121d23bbc09186090e720054011824f02ca03447d98a2f0f7a0dacb3483df22461d4471e911f11ea184cc95843d03ae42b21efcfb307622aec1ef4a2f871617cc01380150c0a0d9c10c966904860d3415e980f035128b60918cce94530c64b2e4889a1d2222487f49db902e381243ec60910fa28820f9c60910fa28842dc882103e6048c304875314ae129c383988b240e))) (q (ReplayFast.packedGroup 6 0x16c76e8eb724023a940f08ccb0f6a4b1445891e71dfe03d401d8f0900b63b7475b846309274a44ca144638002118c74741e180763c2402d8edd1d6e0004747834b067e0d241018e25328610043138eff1dde13e427d89611e3239c416a8e4704860a9c1168cf082e303d401d8f0900b63b7475b80011d1e14440b88ea505123c6c3e181e11dfe4b1410188b13286479c231c4f909f63c6430f8e70851320a4413826f8ca21fa20f0c05b1dba03d41ec87b3198905c628892011c9e221207ac03b1e123adc41380f50a220ef40b88ea503f2393c6599961195d05c600a8eb700b63b7401d8f0901ea0ef44158829104e05c478a864f03c209bc305828915e90ef64078efe8513144441488270fd26584577426f8c9e0004747882b0c4e188c34a8ecb0c6a3c3a0f0c01500763c240b88f150c9e03d4288805b1dba0004747882b1052209c5248cb30c1618343138ecb097e22c496282d90f861fcc78d417182e21c1c0d6834b068a099c7364171802a1c1c0d6803b1e12016c76e882b069620a41a2882704ce094c8eb8a9b1a8e1c24b418d4481eb00ec784805b1dba3adc0b880f51e2a19140f08903115e06ec9568ea48377161c2c581ba83c325a41f18ea500ce480474140f5802a05c401d8f0900b63b7475b80011d1e20ac41485870b16193c07a8a490c1618343138ecb097e23f44b48ea5037748042a38803101103d600080f51d1d05c601d8f0900b63b7475b80011d1e32a407ac1f904063a9471289690062240c44098f280773bfc02d8edd00023a3c30a86651d6e20a441381e10076201c4048ea501ea38940b883fb07fe3b2c77794cb1e1e1d240dd918f05b24b1445891e708c506ee0008e8f1e1e08bc1a5833f048a3a941a28f1504ce1d6c1298ce282e33adc01d880710123a940f080011d1e185402d8edd32c6195ca6c8f1481eb3adc01d880710123a940f0805b1dba18fc0008e8f0c2a00c420199630bda195c78a951f1dde03d49ab94d481eb0004747882b104a23f448091e712ba25141de82270e721cec37e8f0e8077016c76e803b1c4a100c0008e8f00623c6c0f0863f0c2a19941d58171104a209c0dd8ea501ea4a041de896b05121ce416c826f258a4ac478788b1115e1ecc3d791e70bd6377c36489448513016c76e840300023a3c018863f0c2a209c14486830f72124ca6a922d24511a0e95887b31b1d124e113866512d61fd420180011d1e00c431f8615075605c441287b90f62535447e890123ce25344ae818b0d920ef41518f0f0e724722144c825104e377c3da8d8c84df0004747882b104a5c3411384f911ba3b2a0ddc05b1dba0054201863f00023a3c30a8665105203d494083bd12d61d0c3a48f15269e3c3a07ac40300023a3c02f8031275a257201dcf1b03c23adc144803b03ee025a01dc05b1dba3a94034806d1d6e07840008e8f0c2a20ac1a5833f0d06260478a803b1d9609bc77792e71c8e090c24991ab006e1d4c22a88a50856496a01dc06d00023a3c30a866509f23c644b594e30376256407a91e7007639c2341c05b1dba0fec4ed8eca85133c6c02d8edd00023a3c1a5833f0b0e0d141a4858b1d06151c28b82891d4a0c144a882db07f60ffc7658eef29960914787822f19f90a2602d8edd1d6e07dc0378ca9012a0fec0238eca83c300040f58e8e80b70004747805b05123c240f089cc8513016c4de81db1d6e16042c58653254214342c0858b281e142202dceb71dfe016c1448f090ca64a5c27d940f1d0639c410181351c490a2602d8eff13a63c6c75b80011d1e199430a863d051239c401d91e712b21a0c77784f912d61d3433d46839d6e3bfc02d80011d1e18541448e710076479c4ac88a912ce274c78d87ad1e2a21fc24086831c8d21fe31e80011d1e1854332882b104a13e44b5867b32961ce47eb8f0e8d070004747861508aa11fc78782331a6d118e01d83ef89f639c201dc0011d1e00ec41488250316187c1518f19101a49da144c05b09f63bfa02dceff13a63c6c75b8ecb08c61a0c712828900b63c2443f83ef1d0521fe09a8e7100023a3c31084fd1e323e7c8d294e2897f46d47cf405b80023a3c3299297101e3a0ca63805b1e1e08bc45342898d06389423180011d1e3b2c310803f1dfe0a2478492971d06016c04488a710f608bc8da8f0f077e115477f8eb7101e194c41588250c461a8c9b984bf0e061ce47528f15044e4c12144c6831c4a3bbc23180011d1e3b2c310803f1dfe274c78d863d05121d349a08ea512ba269c43f85310112016c741468388c627843418f0884df0004747826f25ce391a341c07100023a3c99992e71e2a45ac72344639d96000474784631e121024712807126663c549738e47266e1984752874304a61a0a231c0011d1e3b2c310803f1dfe3adc1a5833f0ca64a5c4078e8313c238942038eef298e3c3c122895b115647a409a8e71078611542318e4702a203524f0c6531dfe3adc2c0858b00e2080c98092a30a19276e023922693a73adc71b8efe939b475475249c79052209cb3c49bd83b6000474781e903ba3894c778ea489273b2c78780011d1e0d2c2c6833f0b02391c1258493046634324c1c4df0a92141223cc1550a0e1424026863108f20f524b6c0150492091405191da91eb0e3cb8248c3868e0cf4166468383d608b4a7745a590061aaa244d0752105) (q (ReplayFast.packedGroup 6 0x5a2c04a833f074a02541b48095077b05ec0bc8ea503ba3a3a1b4c30714ba291c30388270bfa1fac53187b51e3506160bd8179077a0614745409582fa05fc04a836b0699025604a817d02fe0e8c1a640958d7e4614554809514fe2a1c1b48a250b3a0d94533817915da2a0c6578a7d1a2224fc8a68a7895db0d942fa86070fea2ca43d490d6812b2bb41b285f50c0e02543d48b2d21ad025634e869b01292bb60bd817915d92aa65549184812b004c00d809495530da46ad8d8f02f208c45544d8f8026008406746bf9ab646141d1983f06ca363c52086bf14cd363ec1f89bf02f605e4117867e9b1b08bc7fd4d5b9ab646126aed06b045a3e8a35fc3a306d20d940bd81790cfe0094009811b02f6060c0ee81e90d7e3c8a6adc36906ca26e450b89cf0b3a5ce4a7a4d5182fa05fc1b3834c9a8f1be41ba98749a870d9c009817d02f20084a6798749a6f05ec00d802502fe5b440994d25a9e65d0a688d15311360d74ba24caf82d232ba686c8e50d4d32be0b38cae999b1f0c8ac4caf995e333450b4cf181220822666c9b9139e0094009811b13ba2a3c50e8ccd2771333e00d80212a8603b2666c1092002201c80a47d982f605fc1c981310fb20c12665c59f0aae1792663ccc71996401c203900299970ff42009004998f3c9c79283f91e5132be2ab8167004a004c08d8cae998b04248004cb1898a1792657ccb10b4617d400987970a1232bc285858307aa32f626585e49963168c2e285e52eea1e5c23f850a995f180c2fa94c92eea0dd437f4ca786b65e7264fc53d0a7e1eac08e9264992b268c43a98c49927171cbc74b3f82fe05e43cf82ce967720941bb9184965b2a0c594ca670efe2a1a35fca67021228922bfc6db0afe215c2bd8585236e0cf435f457f86720d0c8db857f0d7d2c564e384fe96231f8454d4b0d895a501a584c72710b12c1e329931c897712ec5f884b317d512ee25d84af18152c0e0df91f69603307c61187b517992beec8f8b85171a1b345c84af78b2a481a57ad0311ffe04d47a3498184d626041324af38f8a1212578cc1d0956302a577c26b2e0e27da576c20701262902575c017001a0342573d6db2d292b9637c9590894b0f642524ae184424e2256ec80910a92b6627381290a812b5600f8019146d2b4e3f087db0c152b3e1c0941111421a9a566c3770b620454a414abf86aa2afc3534abd9136454c8b24ab7820263aa558c50929ae1412555c4470baa2a866ed84649537171c4284a8f87022a161a8859d2f392a062d185c10bca5dd43cb915513065034028950a94f7226c8a9969522de20ca53ac5c30b462154404885694e71dfcc444a698062077c02e94ff2645297e11c823f0699296641f857b10aa46144ca4a5783c6191a3c4c3750f121e548db86e30c15202632b91b70d662022528c7d32a9d293603b91e094971acc32c860a87930f24064848c9493457c55a4a3f8fde41fc3f44a3b8d6a029c2294015802a56aa51cc01530a528de00a9858946b0054ae54a33802a6172517c0152bd928b600a9800944f0054c0b4a21802a582a3c5c0150f15286e00a96f494270054bf54a0d802a5be2503c0152b411e6e00a879a93ff0054ab549f7802a57d24f7c0152bd5279e00a921293c30054afc49d3802a54b24e6c0152c75271e00a959e937b0054a1c4995802a4b6a4c0c01529a525ae00a934e92d30054a1b4961802a55b24aec0152a91254600a9566928b0054a4e4903802a529a480c015291923f600a94848dbb005436e4791802a1e4245bc015239922a600a9418910b00544ca4881802a497243fc01524a1218600a921490130054430460b802a182a014c01500511ec610286a88d07477c2fb84528cdf479400684148c6b171c3e8885089830ffc260866e8c1f01c499d4581861647da25fc0451541124e2ca85b92a7e174c192986288c716542dc88b6885f01249cb40078b0e209c2c58d21000d0fbe41588250c461bea1dec00103d607947424289806248a20f0d82b11c906ee2ce98aa830b07ac0ee8e9a82e31d24c93405b800205c402d8e8c82e308bc1168e3e81eb00041a5833f048645a4307405b846238ba029cdd532b2350a01dc03b1e123adc02d8053137a076c0008e8f0b02162c0ee8ea50caa4a84286405b80a6076c01d8f091d6e00047478eff281e19540ee8ea480a700ec7848eb7077a05c477f8eb700b63b7401d8f0900a607e4752864d0309014e01d8f091d6e016c76e80f50376189c2c388270b16503c9b786551e363a940298e830a8e145c66641bb80023a3c1a5833f104e3b2cca183f904063bbc77f937d048a3c3c1178c9282e303d401d8f0900b63b7475b85870b1605c43288809138e0a2475282f50c9a14fc0c2846282e303d401d8f0900b63b7475b85870b163c6c3248171037614f42a38ea5030a124c029c069281e4c9c3278e251e2a1004777937d27323c3c0298e46830b016c76e806901ea00ec7848eb700023a3c41382031c4a650c01884010c4e13ec77789611ce2391c1168185114a1cd40dc8647049e3c543aa8732830b00047478829104a187c0c28f19054610ba0b8cf1b01ea00ec784805b1dba3adc0f08e831dfe05c41018e25328604d41f741719d6e016c76e803b1e1203d40b88f1b03c23bfc1a2834919961ed464f83050caa118ea07849283c305c407a803b1e12) (ReplayFast.packedGroup 6 0x90c06686fb0e720e5c133826513ce1d4401d8e8f030a3c2475283f70c2a055c99480651d051afe35f89b8949f0e641a64a3986aa349250ec59b3155283e0ee81eb216919fe33f81dd03d23ce24fdc28f2fe5275e1ba8c9691270e2c6a847d9ac5e0ddc0b646bf872e2cea1bcc5a30bc90da6163831c80430e041bf8aa68027004c01083690d7e351c068436982fa05e41b486bf06ea090a1b4c17d02f20dac121805a857f0d542cd814a804b273c4dc87d9004a2a3ca4f8b1f02df226c49f9544804b1f641c989cf13720e740bd817f0fa6295452e830506f20474012894902de299c472416f8b2e0d540bc839f065a53cc44981092a8a5ef409b81e914a50096451949e8037006c2a4801b13720afc50b802502de05ec0bf817913ae2b0c1b4833905fa1f9459a436982f2275c1b48a6b1592216c1408ac116662b121b4c35506fa592c55b8a0282df0da44fd801a804b0da400d85f5002600943038a0f142e0afc0b789b893f717d400980250c0e283a1b4ca17137232bc15f8b3f06da0ce400d817928de0da44eb8a8a86d326e400d82bf195e2cfc19c836d10b60e742e0946f04fa0da4069954d149d0ef609897fa857f26e400d8a17077a0dec15f85c109be150442a837d070204c456443bd86aa0e7c50188e50ef2226c54c969485831de454c42bf803626e41608caf062e1f4440082bf14c20ef41418b2a877b006c2e083bc857f170415f83bdaa9a0ef215fc2bf165e0a0c53142bf93f60afc8aa42c1942e006c4dc85f50026009430382c1141f1ea408d91548583283c1608a54941f28744fd82c1857e0b048aa43bd8c0617f42fa86070b3e260c55484cb147105be1b68ac2803705bc4dc8a1714aa006cba683bd06da273a1dec9b902de285c00d974d077a2cb45079850898312642604a0f94aa16740bc836d15220dfcc5597c10059006e507816f1606170ca24801b004a333c099935c960705bc1cd8607073a32bc41385f50bfa05fc51a86be958f0c24581436982f605f41b497ad04cd2ade3bc88e5156e0b4a561c17f02f226de1678671059905be0b78caf0bfa181c4db87f306162b0c6578b3f06da2cd2561c179137232bc50b89d787020d542ce8d30936f05bc6578ac3062e009400d89b7026626e40bd817913ae0db458c8ac716362cf453087c3024a409c0ee902c963332bc50e89fb87022c624ebc16f195e26dc4dc89fb166a0e041aa839f11c626949f589d696330d540bf81790b3a280caf08abe958705bc65789b713720d540bc8b3f06da2c6458d8ac3163e16741be8d319406501455f4b1996322cd6545827d01a6298a58cc38106aa05e41cf88e311ca269444d93eb158e29ac0169537046641ba4dbc17b061634da0b7c9b906aa05bc50e83811a6226dc59a8b190b7a2a3c353802d1406238c30b89a5109650cc35787bf0f76569269bcd37060134c650e8acf13f5344643a86a69667170caa64b2d8b8651a2594c36d04952a1e2e2932095070d5cacc883294f346b4c614a679136527a52ec17b02fe0e54bea4a458b2a590a501d6bb073d27ce3dc87f890733dd482581352029034e4f98a4500b627744e188390612275c06989b9165a1e9450b40d3948a20e418489d71386016c4ee89f30ef2034c50b8ab511ca454cc5985951651034e02d8a45107227cc16082c7002600842d8815514ce034a41cc9c300b627cc52285f50c0e20e452e89cf13ba1de41888caf13ae280c1be98c511ca454c06b8797142d29763d4831d07262cea41cc9f3148a26e400989cf1386016c2fa817d004a181c0bf8179023605b40848caf0f520c744128393069a20e46c6901c93e7291402d801302fa009453c8a8715062ca45998a031372273c084831d02360e4c4f9838106fe28744e48aef0e4e40542aa8a5c93e7016c009817d004a614435f8aef13e61c1c3938a1d1fa21a9a599ca8316522a1c5228309138626e44eb8b2d1276285a596c37d005a167411898aa9653059c5014a8396522ccc1b88a8316592cce53c8a4500b60c7459485cd00b60e4c59d816c96532ca45438a79148a016c0bd817f165a285c2ca9911143a29541cd836f063a273c4768a7313421eac4868305318604c44fd4b2d80b660b2594ca79141d2bb62d6978a95af454ca304aa98b8215242f24a9f8b2a174a54cc10122a92a1e02d89dc950705fc0bc969294ff16e44254a79948a0c5c657831100b627744e189d702da280c1be9477142e52b414086c10dae28244f585ab14f129f640393b894f305ec009801b02f21a741048091012a15641e298e694e31e9416a4a67ac5e1afa532c4c90ec529762fe85f502f6004c00d817901221a8c1044a55904e0e6c8c24a478b7e5c22522d83f2f32016c009801b01221a7c35f4a418a661572512c5b1166520761cf94150ff51afe4ee83bd93860a04504436986d2299454c8281153d0da61b48a7104f629fa1b4c27304ea2b5a02dc38d00b5095612a82531fb508a62758486812b131cadb405b812a08a401d81650bea20942c6860300260084067805b0dfa573cc27422986d217d43038095104a08a43d48b2d1e3108a604a86bf063208a41de8a40845302541b48caf0d7e0c6418783bd103a20944138179148a29845318a55148e0d742ca828f070a380c7478229045e2364b6a46bf812a0cfc1d24369812a0cfc6988095067e)))) (q (q (ReplayFast.packedGroup 6 0x16dc59b80a5127e38ae3bc91531489389e5b08b6d06fe38962db801a802b385c2168ddb06de568c08b85ab07260a549258e2532222de483f85cb014a1e9c3c98a07002938961b78393052a492c2168e170b2a53840b28ddb2b46045c2d5828304fa3884ac18261014a2e3cc8b87790f4e1e4c4ae991131122e4c3d588529c4320a400089eb05aa07740f587a71d4a3c2432a860a9c2f376c0b395a307262dc413e827717162e8c06382611c16161c8388e0d93ee058a705ce0d14353816ad1811706de5b5c11b82cc814b02941c9829505aa012c11b90251436375428690710bde160c014822501d6058a216c36f052a045cad18ddb1bc638145bb842d04ee2ea2701cc030956303a66cc7790ff910b61b78295022e568c6ed8de31c0a2ddc0b38c21085a41c470189f7018e3362701c39302c6161c1308cd984fa2e42216c39302ae382c17895a31c1a286c14a811706de012c16a87a70f26383c132834b2496380c0ad8cd9094e182c134845312ba193c276842d1c11383ead18e0d1436031c6ed8165191d383670582f102ae376cad181650726383266cce0b05e2568c70181571c0a0dbc14a81171bb6378c0b283931806164c66c8a1b1c1b03040528265191d33661b781172b46378c02580c705aa323c3d3879304d21c1c503988b31263362705cddb2b460a541b796d72e5e030450d4e03ac2a380a702c36f052a045cad18ddb1bc605945f24ddbab46045c14a836f061258c416680012b0602946ed8a1b20e1380e0618a1a9bc75c843d295e29bb70a541849631285200a26eac29528560b5418493ae9b9357942294d8f84320cec14d82452306012c0144d8d9b1a43cc1fe91089b1b102420190de9ab716ac45b850c962f0a5458b4d5186ce5df26a3d3fb2ce645626a1c35102124f5c0a34d3786c6541a698c5a72c26252c08089a12ce24082667c69b098e110a65ec59527ee4f9259ac03f166932be1c4955128d606fc1a387ab2dfa099a64bc71b240d2c2637891a882f70e3c1b585ad02f5004e0098b0895ab004c56a4aa780262a9a0bdc01302f505f6009817c8bfb004c2fe4b1580262c52525c01314952b4e0098ad29013004c404478980261e2253ac01314e925b6009896c8247004c09140158026005259fc0132eed28ce0098a32945b004c5164b3d8026570a513c013144d28860098a208f17004c3c54a1b8026286a509c0131425273600989cc9387004c4e14a078026281a3cdc0130f3527fe00989fe93ef004c4fb49d38026274a37dc0130df5271e00989c6937b004c4de4995802626524b4c01312d12586009896092bb004c4ae4951802625424a2c0131289240e00989029203004c48048fd802623f236ec0130db91e460098790916f004c45b48a9802622a2442c0131109254e009895290c3004c430460b8026182a014c01300512cee52f81a6966b4eac31092c093bb0194963428b806e08b414540d383d23d0a02dc1e31e6d004e0098b3500b5004e069801304fa27724dfc5c12385034e4df80d3166b089c0094b2fa8fe38ec88f84091ed92a762cf8a9c96570db483f4b1f89be15242a04b1b872e17d258cc1932ac12c262d588b72d912c0e3e2987295bb1d84359876295b31ecc9f7941095ab03ac074802914365f72564c69d040f082c022820682f305e4014821f11024c1c0ea4ac58cb6098c9674ac38536517a19bc211066d2b0603e92e0956f17b41ea4aa9848e2d7a553c5a90f2e5dd437386db107e204419d868524be182a552c599088e15e24c4c5950efe26244764aa386ee623a54ec55519792a661ea847d88fa11c4275858e952b0b149a44a91802200340994a8ba34208dc17748b384ae63dc45993c082df05bca4f4a6b8b7a62fa4e1c30b1385295652a9632812b169c04a4a5f8002297a1e4c5af079102662dc80988e7b101439e4a6780024242531c59f1551295e02e8a5694c3172456c4a5d86ce59a2529c399161128ee0088ad48be70e242f949838b3e260a51cc5ad318d1ffe31287fe8c070d0c3014a1788f628ea25fc629097d2836372959a9413107499949eb80023a3a4f0c36322c9273e0b9943a85cf0e4417349cd8cbe57624b0c39112c12726ae2966293870e4450649b98682621a449c6232fc91cbe00096848df70c2c4e642bd80020af235fc3892ed9181e1ba97c68c070d2c4f045fd8b8e2b4c42a417f895e175a0bec36b071e05ee56e920e82bb0e3ca3740258b2a2dda010c2192fcd006ec4c85d28027270c30185fd02f605f40bf801300360d9cc3a802500421bbc2fa872f1392057412ac2551fda094485b402182ca0082012c17d02fe209c1c7834c8043285c0be817906ce090c05898750d8258944dc401b8026270c0be8179004261d4123915106ea0dcc4ee89cf0162006c1bf89b90376285a00dc01b137205e45528a9d14721674a9b8a95114600944d188ed1545008600989c313ba00841bd86bf0d821bbc3788a170c0e27aa010c0210d7f272413d8a088beb2094bec40218d821bbc37889eb02fa05fc010834d06e617d2010c8270042285c303c3570b3252aa0c2c255240d004e4e186030bfa05ec00984851126209c39681651a85004e4ee89c3073a05e40c281450c0e0dd464b80128c0f06140a2839d0beb006c0b64185849e180c2fe85f502f605f4303817f02f21afc4dc837330ea) (q (ReplayFast.packedGroup 6 0x10ac9674aaf8b5220fc41d833b0de61b844e38b1524be281a2bfc71f0afd2a86c0593b8943f16f4b844a118b9225140b14a0b8696087410d93da93fb3254bf849f58186032401449ed8c4a188c55149e587520eb42c984b9154255724efc5ab025e251445b8e3693774d742c38077015627dc076446586ae16546558a4486530fa42c340939376024c502832902ca11924e8c5ab09be38f2232d91113bd0ca650889fd1376059450c8093140a26ec4f689df065227444e2846511c626944fa972d095e282c47e89e493a327142eb894910ea11961c089d086530e042dc83a9075a0ca450f859308c9287e2eb8949138a21d4c628aae86530e040808329138a2abcc6288e311ce269444a989502721eac08e8af9095e2b8c2a597fa8653164c19444658b9e119449f49ed937628942d888250b92137c2c78a1728890ca62dc8328938b137c2d58e3f0f4a5c8408b95a322d21432049c9bb0126382c4f689c5164527b656d8593143e27b258ec7231621287e58e84df13762b6c2c88e0b14320ddc4128acd1472287c2e3858f089e2c4e2268b0f95a62b7e2e384df07362514ad381632ff6151c2a593b495b726ec7058adf02ca2b6c19485b7161d2b7e4dd816513762c4cb748ade9c7f16c426f87a5022e38f62a5850896270ca42db8e3d16252c7650889bb1c162c8458e8e3dadd226ea71dc37d0035382e502859502ca277c1ab8e0b1c7316dc4fa4e3387361f94b2a4e278b6e2c4a710c4e7025204349b34e17904a137c3cb92110a9a5e1a707c7230c692c96049816c942326ec50281651422277a53cc59514f223b2508ce0f0b2a28641bb94c9164a38cc5084e0f8b6a0ca62e9894910ea0ebc1d68e0f24660cbc194839e9c1f0cc4195839e9c170ebc1d6801b065e0cc49194b25add2287a58fc7792ec505f62d4817c950f172c0bd4a818e4e5eca52dc77928ed28160498a04939706bc17149c5add22c92496c109198d024e0498e1692271eacbfd4519889a182a1d5d6810d45024e543809313c90b068a9889b2d2a0b044a5409393ea244c3fa80930a320eac5058673138914662588a0a8757024c505809312261fd43398a5a81271714049892d02ce27d448983af075615244dd89fd06aa38cc2dd8a1f27722cb43d589cb0a320dfcacb893094b70ea41d5912d220a4b5487849c58bc62712521c3d32dc5288e2e08b1e938b0ea41d590ff21d24b5488f49139226155c5084913938a244a4ecca810f2e2ac24e2c0930b8a24b6aa689ec923f00ec2c7491394162a1c4f28a1113ea12c44898a1f14a227642e283af07560eb41cd8a9310ae4edc4fe87070f5616ec092849f125a148a489c5bf07560eb448944f58b3a3882049c9c50126282a22fc3ed23c217b400683d48127247c52d845f14c64ee43f080d90e3e1f6c305839b0b8651a490d84f702ce209c22a8a870b3e137c2c79209001e007c05696e30126141c4a991548127167c3aa875308aa2a1c08d82b309ea4544abb80932976288c05c8a429bb70f544c1491f94b6170c22f8a870b3e179425393b902ce03649ff870713fa0ebc1d583ad13ea26ec2dd813f0b36127c767891e94db167c2f285830f2e5dd4c7293cf0a11296e5368167127626ec2cd8a5a9a23166c65349d1b18a2742552c65d251d29b60b383af143e28644dd8821027e27d42df8d111549117e5368a1f0b3e376c2e1882708aa2a1c1d483ab01b2382c38f90df0bc613ac87f858f08a64e840078fb1248e117c8854e0b8a024ee26edc9c514151196232944494db155c2a48a111c6627f24e2c9c502ce26ea4e2ca8714da27147058a190b36376c5088a1f14b62b3c55f89fd0202383a6edd43f14b7287c52d89d0938b27145438a6d896e27924e2c39b1c16166c1d483ad143229d46ed837514da243c23380b9138929b61aa887511461ba4b258a6c9c170ea41d686d89bb722a414089c488cb1b042324a87950e382c54384cb098a129c70b839d07520eb44f68ddb143e38e450c83570b32389a71cc3a90b46181c0b389c5137602e4368859b08d2243c45198769bb727d42df8dda9c6f0f34a4b4e33870238ca71ac32727d138ce1d783ab0b7a1eccb6e94109c5f0a54b2b4e278d9a508ca2a4d3184c60c1224ac3c51a621de4af498e70d82125490e4e2187020d5c55f82c114052a1e2aa8a869c2f05a44ef446d921611b2707c7a522a9119648484649c17132c5054ddb87560eb44fa89df1416376c489d72d0e12244a565ca3d159532c62d08cb09bb727d44f684ad14152a2e36694f48db31b3436c4a698ef25bda307c39514e9161e2e4940c885b0d9492942fb8cba183a11bc2db14d1029611b82bc802b0e4c14a836f0b56045cad181651bb600542168e0f191e41c4b1080c7018200a417d8075039e058c2c380a485f70e4c14a8c8f2c420bec1828a8b16ce3884052d583014a1e9c3c9860a9517323c5b382950ca238845078a8b145510b66ed836f052a045cad185ab0726492c2168e212b06029470287a70f260b1430581cb1c16010470b830502ae09a432783b69c2f19441db4e0b86de16ac08b95a31bb60a541c9924b085a3884ac180a50f261e9c30581cb1c1641c418289f72e5110b600a81651bb62d9a00ac42d1c2e16541ab81651bb60dbcad181170b560e4c14a8015191e5884af28e2704ee38845cf8b9d2b06) (ReplayFast.packedGroup 6 0xc6099401171205a45ee83550702168c1498c170d4e239caad970910de2fec38384c90dda20ec3ac877919690a4ea1f8bb7194e166cbc18bfa81f7000c60983af1832207c0018c13027e16741b180fb17ba0a4c5c485b31836209c1cd82178cee305413d8ba113de305cba68bb704c2459c5e5828d01ca0df447188e5005a62ac46c889b0d9a1b0c04e82172d2a221c01a80be93df19dc60a827b174208641cd859d0b8a29445e5885510ae0df43e48ca7005a62ac5038bb70d8202c40ce8b288cef0d8c2ce85c5165a4ee45d087ab06fe329c5db89ef182e00b4c5586c101622a74b1c8bed16de19dc40e49ef8b3a2cb45d0837f194e2edc1b18a5113a62f2c0ce8d248b670e042d98c15180e5e7ca0945b385262e240018c13180e2a3c4f786a7176e2e84472836d0b6527be1b1871b2e110a4e0018c130526306c434ce4b0d932cb41398ba08527024c0018c13180e16741c08281182a216c5fd8363027e207c2e289f9151e0ea460b8b210d4e238c501802d157e5c243be877b0d9208ac081871505250ea62ab954c81f70ea4001cae110d227bc0018b39171232545ee8c15180e2b942c9953117f5037607d80dc992b5ba460d4b3990d22f747258ae193de000cb748c1b2d52000c4f7816517ba2e241a98377180e09cc5d08b390b262fec51c86ed2d961e3c4ae98d315c2129c25788612d4a2fb259cc00302ca2f745c48c0707020d4c59c8003197227be0018c19180e21a45ee835713de305471384b332422e2413d950717f60dcc5d086c12b1527be60c859510d22f746038e0b17f62cdc49f91532fe21b04522877913de2e841bf827716de252443a8c951712000cc629581176d382e4f78ba1192a2e246038003019a1bc470584a7095e123c1e28bec9c1732545c4886917ba0dfc60c85950baa252413b8875048e2dbcc62818f176d27be4f79543183532564348e4693df27bc60c4b3997f62c16c4c8b3693df21a4c888bdc90db21b4476486982ca000a06ec0790265000e58280031832037460d84dd8b52181a1d6c657104a4b3ca8099032a760a54b8940dd960a000c60c953117f60dd4412920d01ba3054603955d127a2694a168ba1043224443848ae52e7e2c345ee8bcb01b60b9c52e40dd800630646e88b0480072c149068b53075a306c06c800317420864aa18c07182a4534259893f1a6e226c36095370162382c5db836d2c1e27ba001c00317ba037426e8c9517f513760018bdd09ba09ec60a44dd960a000c5ee80dd094e1bc460384af17da09dc71f876281bb0dfc5a98363241a6332001c3ad18362c149068b5306ce03745d095432322301c0018c1481bb024c1d68c1b01b21c1c5a9881f027e48344fc8b3917f6301c2558447166e24f449f8911123a226c8a984a32d2a252c06e80df020e040c3b4886909b92ce67278c151672393c1278b53241a175449f889b2a6e02c469b86c1160a0d9c1d68c1b01b24ee4ad882489c9f093c5828367075a306c1cd920d16a617343788e0b2d5e2edc18a895506262f2c27b8b6f0ba606bc49f90b329e6157405296049c9b12ac38d988a9c931c1ca0b4ae589661c24c4543ad96a62b945ee83ad1c7311bc43c4ae5960a48341b3838d074a382c5db83150bce2b9460b4b0596a62e247248bdd160a306c71c8bfb04e628145d09543182938e65828c1b1c922f745c48e391832392c06c93b90cae1bb438f8b22960b39245ee8b8916a60e04582955b17f52c167248bdd17122c14725c28118292c167248bdd07022e2471c8c19241a58bc3768371176e2c144d2884b0e0e392c253875e9c9717544a488752f4d39265c48e39183239247258a871835392e71c8c1906d6608460a920d180e0e34259870904fe2bfc1d28b6f061a2f2a724cb89241a2d4c5fd8dd70dd1391e1398bdc9c830d9414a830730f538e65a9920d1c72174a71fc69f16dd38e649f889b22a62ae2713c4b33215382e5a9920d2aad375e44d9230992b12ac6034b398966301a592c3132cd12c861ab88a1a7ce2284b254b0591c65e9a572d48b17952b2e2ce8899132e2ae671694f4951b08645724a19821e5c3a502cdd72ab916cea009191183111b65968c14875f059c5a943ad8b3a552a1d4c16918250cae32e8a8c8127024c195814516490cd62db992086570cac50c8a050126165c1d783ad103e04fc71c92328657024c5028597027e0ebc1d6832b075205f42d992328657382c50283350b92137c71385a91c1620940498a050b2e04fc1d783ad0ba648ccaac893f06562ae444d814b2e421e94080846d0a1a11dc58243359c165fd459c8093140a165c09f83af075a325459085d32466556449e893f06620cac19a8ab9119a226c0a587a527d204045654e3d8b9605f2404c809149614f2598c5c70672215ca5185fc93cb171c26f85a9104a20ec8db87a1067217f4a50885688db382c50286c108da279459843a98b520ea4bbd8ec909f23bf2705ca050b72024c2cb83af075a208409f923299571e7cb7b4c95940a16d42dc8b2088db024c502859707520eb436086ef08d92c8e2d4886110752a368e183f500ee4d72428c78b10261a44bab860a8eef2094b75953b06e21e642be857b0dce1b6c52c899506821ddc4288723120111b654680b90dd211b444f4af9aeea153455386e70db61f2e3ea87cb0c152b8e10f8a1a95b7))) (q (ReplayFast.packedGroup 6 0x21e45e9407580ea01dc03984df0b561724453803b0b1e02ac34148a78b9201dc0ab95530b56152c74792af01d21dbc45b8e21292e49e44e844bfb18a2ed203ac07500761734039984509be12fc4538a731d1a1eac9894a7394e60e9c5f28be31d362eba539cbe7185e30b45398bc0914f16ac26f803b00e60dcc2e4858f0156114c10e86b5049112fe2d584df2bfa568c0608e8d0b9200542a3858f1cf23722239c29506090fae37b86e50c150d06748802880e701ccaf280cd0b5e0dcc2e496b708e655ec26f9553021e3a64749816306820d0c9ad88b707d612fc2a68ea4897f0c74866852f09fa497c30586f7049111ceaf280cd1d52153403996b72af60c7475590cd00761724af280cd06e6229c00b8019001a04bc07184fb14221dbc1a184732a6a173411387331d4e134c25d806f097e3f8485691252762447a239c5cd04961bc423984bb21913aaeaf280cd0a963aa6aa9810f1d26161a039d5312af601cc2a685c902ae3a943ea92ae9d4b17242d784df015e3a6474b407380e655ec03b95e502ae1724752803b114e477c32e97fa9d4b172403b95e506e6152caa9810f2dee5fec3b7927b0eda1bdcc08926880e7055c75280cd2af657940ab80730b0e172403a803b0b5e229c2e4949900d603ac26f85871d3213ec75386f1091e129c2eb894910ea3aac7568a890c523aa2756c31d1b193aae5eb8bb12f4e2fda754c7e70fbe4962753c5cd0976134c87f8f6d21d20ff4029407382ae01cc752c54d0b0d01ce2e48075007657940ab80730b0e229e071867f889e22da03ac1571d4d01ceabd807300d601d445380eb1d4e0c8c33f8ea4914f579411381db1d522dbc035807300ae229c27d8586914f173425d84d321fe3db487483fd114d3aa60398ea78a96161a752cb7916c22d9c5b68b69004a1c6c257988a914f420c7b688a721d1014e399805322493a8e0009674884b10cc21280549c0f3d9c39e8e0721b13a76882841d1ee93a360608e8c8653137c194989c9c1b0c74866476f872e3832272c4e50a810bde1b98129025e05640ab894505ee2204060967e815f137ca5495530b920dcc9578a610a7a04bc0ac8157128a220474e80c1015e1dbca2c4ea18542588274fc6830b1d363685e8f4d07fa4302544cd8d15113a7640a88112f420c6a74dc77f09253a66a518a0c9d2f137c3c587cb1d2b0f44c6f4e93825e055c4a28e9191024d6a747c5ab09be0dcc03b80ed0156163c4148001007649a42a583e712d24c62746c0c712893a262a38e890a8139f610c8e7c9d1704d480744e789ce172453085471d13154c743d1d5276a466a73fc5c901d239fc4fb4e8580862892740c01f1cff139c9ed4e7d86e6596272dc0c11cb539ee37791829cf317fc2fb87ea9cef08641214e75835e0b7247ad41d28c623d2738d3e50f6a4fc2737c881069939b612182470c464f4a069c0d320c539ae17791ca9cd30bb4667895d04cd399e1d083132751008e4ca87230045399609a900088e711cc2684e63944257fc10d85f49cc325743af4e5f86ea532206ec0dd04c93976b54816c9cb7031c0144e5981b24ee4bbc8e529caf1e5472ac0d92772394e3e48a069433138c50c4e51a6ba393eb8b8a1a9c97165c2c98c7891871bd4371860a821b0c240c782952b06230ca14966f0436043401447f3aabe1c9c1cc869d2b0a214c3e489688cbf197c3f94e47a32e0a824e7c617139d32d63609628939f32d497242df939e0b7a432c865124938fe34e88129c1713142aa95e89b3b185c4bdc78512f6248a667c82923f50ade1b980cd2bca0d3415b824a8753170c1d44cb592ce24820a0c9c72771024e0498140939f024c4e7400b8126002a490c093124124960498924929b024c4a645eb812617aa491c09312452176049885c90cb024c432485f8126217a652c21b143532563da8d9c983719cc3fd4c198c460d9c52e821924d6121436f81f90caa5754305882905d9305e1b39794982b0e5c378836d0432558c97995d31c46032c4ae961715dd23fe2d084c50ab623fa609c4390cba56fa603c5e31ee92fee2f190f097db0f142ac8cce97bb1564af44bcb8de20334b024bb7853627da5d0c38322b11c5638a88470c92127a14bc21906e60e5cab195d32d3a25741358aef021a585c14b858b30652e264fb971696df0334b1b446781620ee42334b538b6e38ea59cc37f194d2ca68d685d695c354dcb4a894b29ea02c408087790d8228feb8e97c913f30f142ae989a93df0c4cab249558b96483c38f80a9044a4d744aa95c4936f574c51f4887ac42602cbe582a090d310ccb71483b86ba6482364c89b22a6502ca9b961d29e919de1c68e108b67464449f456f852a502a2b6c6f1243111b62ca886c855725a46c742938556212210bc5b1194903ee1ba8a748007000c2af829317ba16cc07d82170b46059c3038b53171219dc1bf8ba1050211b210bc5b305262f7407d839b104e000c2b7856d0abe30641ab86c916a620ec10b8b88907716cc1498bdd10d203ea364c16701f519de653893b176d16ce60d80030b7e301a1d7c36d031e0a544db429382d203ee0018c130b6e301a001c003182603ec2d1816917ba0a4c60d86071712392c0018c1301f605a45ee82931836168c30386c917110a4e0018c13075e000c609816917ba0d541498c152e121c24603429381f6) (q (ReplayFast.packedGroup 6 0x3ac4123819f01fd390e71183671c8509b61b38733104e0e3c1d2826d063e0874b474ef7871e17f2778c38f0e3e3bc42fe452da31e195c2964ef5843a5802778c4f7160538be0208e2e9dd30e246674ee782a24fd2136c7332a0209b2155c1c905560d3274cc1cb1d3125fe10c836712fd3b964d9945306810c06131830085570a740e582aa9d5b07244d942eb85d63ab24abc82712ad3b8e31197529dc315ec95e40ff868e03fc44042f7a59e0bda76fc5c72c813b7605594789db758a4c6f4ed1ad6e59445084e998fce0c02744c4df1d323a240484e99808e010c28342f785ee1cc2744c06d00e25032561ce5b02a204ae0958ac2949f082c52782049c5f07f49314b0383260822579c1571d111f2e1b382192f2a1d1c1c5858b0b925dfc0d48af302ae1f2c744856d142625fe8d4897f04892bce2e4838b13662c0c0b147cb82ae2bcc29f41a986ce08643a3838b0b1617240ae8ed102ae3a2429f87d52bba4654a9387cb048a00440d44a2986ce28a2453ce990999204626f869b06ce5e540ae85c9071a3b647178811114d3b6600f80112f96284276bc4df0ec23b5c32c80049d73086c22948a79c461d6c39b88a70bde1f2a124ceb9099a1bc43ad87370bde08741248245019606a2408c6df10213b5e3b18add1023284c3c588109dab20a41f58e22941b5bdc506878a9da74e3c29e4ed1ad6e391a767cff504853b362f68ff695e74ed45794ec99d8e446c3a191209d8f1cfc3a4911c9d8b4f541234ec382ae5fea75fcaeb25cd3af6035932a9d770e1c0c24eb98ec22b7439b4e4787160d9c93589b31c8e465c8ca924b10fd391e1c582192dde49ac00c8e469d6b40347b2813520853aceb5092ea9d63092431782428eeb42b40f18f6c8b17162c3ba834c9d5f16542c98d4c9d5b588430547cb8f965ff4b104eab82ca01ca754c28f2eb12a6e3c58a9a9d4f137c2a68f949d4b12e424e4ea1a7fa2f9a74dc5c728d13a663788a0d0eb61a143054e97b0be2d6274ac57d2afd3a4e53383409d231e74348881a9d1f0df41bf8b969d1b30142558c109c731e9c74a441589be14f403d92ae853319741b687eb2f0217fc14c82d50a161cdc0cd841508221d8254dc54d0fa2204434d8a9a9c5f0f9c0024d8d89662eea338d6f70ce25c42699c4df0a9a52a2649cb4d095e2d4258dcbb1095e2ed254dc54d09be171c3e88c93153645b429e4af18a9a1f5474b4a6787a6032c2474a4f8c521a8a4ddc219163525fe02592608f8f1bbcbba45278b9a26ea25ac35706aa2d6a1ddcb9b17ee12745f8407380e660b21a0c341018a00a2194c329096612ac5ff4329981612e45fc42f7843a092203ac8270432293a039c5cd00e60ca403985cd12fe01d49dc87e50b8e0e6c05796a9104e137c2d5858f2aa60bdc3e3831d0a9614bcb7184b5019a579401084fb09ee427486990bd1e9a3e946c683ba896b554c1b984b51046133410c80eb04ce1d74533824480eb17340398075065355ecad18527065101d626f85ab2aa601d2293c5c7104e4ee406c852728e92aae3ed882715560a84b108ad2955717b42f885ef054248824ddc4d51c1244624bfcc930a9a1f442e384df0a7a01ec41385ab0b1e5b3caa9897f116e02ac17b497f86e63a340aa46218c96188411b48a7914e3a8494e48a78bf217fc94e48238d725f323e3c5c7104e137c2d5858f2aa60bdc055815715be161c4dd87e100ee477c50c88a685ef4d7417b93b8896b0dcc26f8e8f2f9602ac0ab85472ffa588422940758b8e209c03a80d92772528c17b8e81145a4d7223cd50110ad0ade0c79150820b34cc55a8d6080eb4ee43f087db24360e6c413807504320412156c4e908e504161f582b6815f0e6c36f86eb0bf901d61cd882701b24ee490d87db0fc254041f5821d056d01ce1b9807300ea16c40578c050b26137c08296a90f2e48442a68c290a0a304436084b9077216dc5554105815e2f9c03a8073180a51dc61689c517821de426f85b1104a14442e4858f088a30441a885930b6e2cdc00d893f12820cb4197833106fa232443782ad120e1fe43fe81050ed6208c31e897f0f8d02be0398075015e27142dc96a908f2164c5d98bf917fe0d44384970888f316e42e68479096a23a448685d52aba2bc225fc2a10bf223da25ac381096a2b9425f44b5b18a2eea23ccbf915ca2ffa057c07317b216e403a96a917c2557449e89a5122202bc5e196b701b62f6c3848b0c815f5cfc5ed407580e601d4057847917ce30bc6028bf706ae12d426f854d0bae252443a964b29522f5223cce2f015e00ec03a807306e6172426f85ab2aa61534a54858f1d2211e43d5810f2ff614f409781591102477c1a685f9054138beb6780748aa738e4aa5446f861638ba057c07500e661140578be7180a30bc26f8553295230445ea85b7156a11bc59b40af80ea5b3c26f855300e652a474887ab015d3a46c228e91070262544d8887513a22ad4c628bac9d2316e45ec8bc317b60e14a9e8b3694e70dcc1a6962104321cda4e8d8c5177d23c62db8c1080eb274403a80732d6e61145398be7185e30145fb8bd5096a23c24e8c07500e66114b5b89d0865316ac71095fd2b463a341948e5a93a3152c2e68a7317ce30bc5ea8e0d2bfa2a0c3bc89d09cf315f49a14a738b72174c4a4887514e62f8c6e4cc2b156a2f42539d48b1786) (ReplayFast.packedGroup 6 0x25c0299773029200ec0c286f10e5e491c266985524c21dd484190e905163eca0c2d77306ce179c0ab83a5062a0eec26f8e43110201dca4c852d0ebe133454a939e8293014cbb98073003a0d9c1c683a5000a0c541dd8ed90bce0a8c2e4816509be089c413920f10aa02bc77b8f030f563c6c1e887a708aa169c9cf82470a1a18dc54a80b10202199490681851926052444e889b10de24fc3fd85d30b6e30320c2d083031a43a2029c073003a0d9c1c683a5000a0c5476c85e70b9a0eec0e885c902ca48340b1812f030a014c25398550de23a4a0c2c367071a0e9418a85c9241e02bc77b83412c8a13343b140ff985e53cc5ae40538bae250444a8163023a014c0eb8ebb312e2e9c3da8b9680a72fdcc358b78800b01cc00e8367071a0e942e4816509be3b64002854b00a604c4b5b85410b0e5dcc3ef87e705d60fa408d8f1724c225a407f405380e6001400e854b102217240b2920d06ce0e341d2979309be0e8418f816300a61a7c0ec826d03ae06142538e490ec106162dc85d5030a24fc8a983e4800b01cc0b2920d003a5e4c2e680050492486c13685b90ba624f449f89a522a60f949fe8c0f09aa3032124c5cd00e600740028165241a0d9c1c683a52f260c7c029826d0b72075c2e99417127e454c1f2871b1792522c606400586ce0e341d285c909be05742a68319000a09242a18805082900162a684df0bf217b434280051dae196445345438492477c402853c8a4f61a460044d5a8c22ed21f2cba7175251845ca43a19db2055cbb9852684db30b46178bc12e9a2d720f6c6530a79075e1c283e483a71c6c5da40538b8e483c77b86eb0326091c34a83bb24360d9cb5781651de238bc7888b02803b00740eb936500e60d9c0f681d32436014c2a5826d02ae59f4bfd426d83ae5adc0e940538b9a1aac04b805283a701cc00e93650b9a150cade88f503a6152c32a80538976134c02990ff1eda100c88f41ed8a9a5e542a141d1a8b607420ebc5cd003a01cc1b387d503da54c4268832904da135449d81d72d6e5e5a0ebd32d2ee6601c0eb426d871e09b20f6c07306ce59743ea801d00e60e84136873309aa1a2c2a58737265a09545d28b9f03da2eaa39bc54b09be1cdcb8796f7058e4e94baa83b684db171c90d826d10ad28a65cb8ba729162eaa506d8b921051f5603997f500e6057439983672f2a00743ea932d04aa2e945cb8b9f17562ea41c284b30e122bda3eac07302ba1ccc00e84d50d16198c50687378b9a134419487748d17173404b84bb09a61dd226ac4d52a622dcc5b08b6b16f2164c75241d1ad6e0744768466387ce1a2c33144d596e62d845bc8025246e12721f2c387172d007603983672ede0074bb997cb0b920e340b283bb02ae483451484d50e66149c2a583e48a4f161cbfd80771a425ff473743e580e60d9c1d2976f0b9a12ec2698e4507ca44942eb94990a8a1d0c4a087ab30c10f965e78c292916309200ec0731d56135439983672cba0eec3ea801d2ede17241c681631db2137c2a581d907ca54c459741d9a37a076226ac3bb06ce5dbc2e3838f10aa215c76c8aaa87cb09545a28ba7172a5d345d4401d80e60e343ea801d0b9a01cc25d84d322323f842e481630e6e14c4892905921fd0eee1b3969e803b01cc1b3838d074a01cc00e82030b9a135470481fd21060e840ed82270b92058c0368091008e149c29883e4803b01cc1b3965d00e60e841898e0906ce5dbc2e4816502c6483409484df1e160eec5978e6d00392cbe1b3976f104a16a42c7945d107e1ad475c8e66803b173426a807306ce00748f58b2f048d39b600e91eb009a45a4931401d9c12173426a8f6d0a4e43a4298801c965f39b4762862d165d1f5651480728cc71f543314f3fa3d6555412242378c9608da79cc6f11c462c24062838b04320d9c60a80eb069a363cbcb4f2f83de078c85a4e79a4d61c941c5821906ce39e4b5b8969063e3c8e71195ac9cf3333cae9831e9cb7551c10c81f1038239dcab08e5b2f5e25a236fc97f0dbe25a42298829069a163c7678e791e46151a76ac21903963b5417646e582ae54c452e838b04320d9c18f8e430e5e1b9437b82432a2a3ca683889f69e4f29741c5926b1366196c9d396c29e4b151c2a08f238a963a1a442c885090a5194b594ee586260d9c10c97bb0d5a0e2c93589b31dca196c0f897af1dea182a759c2192d423aca767c31304320d9c3b997fd2f5639dc75881f1110a1212759c2191d663b3a77bc71f1ded3c6e32b83672f2e14b40ce87db0e3e182a78cc5a707a2141a1a0c3670b920e34b5b81631db25e5c0978341019656ba54ac5a708e211d41238a952736143278bd6f72e220b1c08d4f138e92448a732ce65206d3c4637897849e17215455588569c8b01dc8ea928f0ca63914048800104111cde1b3969f071a3b642e4976f16061ccc29697df0de20a8471197912c420d3439b821b0cb22514a4c4b0386ce0e3476c85c92ede21543ed87e109ee5ff455583eb2c425e4477b96e30d2a2c0a722c36700ee4a3c44085f91c892a962c38aa51d850bae3ef87e705d5094e89290451f66447c8569083274618ec12994de9e13165ca454f07a5565ec2782c5b7280d3c0e0b2838d0b920d9c90d88550fb61f84136979712d21c7c931819d1ded3bfe34a860a87cb43a488f981321fd067e32683e481ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c2b593d88557342c638885b1b690926c118db31b8631bc68485b91c6101ce2cb85d7127a24fc4d2889b308201cc6da948b1b1101ce374807327ca342a039d8ad18bd002e124800b055610c40398d4f1ce63532039c37f00e614b46f340738b6e01cc1dd85d50b2a0fa2218c2ab0492002c2188d4d1d5e35242db85d5129221d455a921b1a5510c61558249001601cc1bf852d07d309cc68942ab8492002c03982ab07d210c46708d571aaa16e42b144318b2616dc59b894910ea10c41ab85632f1a339a218cd6319ca0e041a9928c87d3164c1f484d509fa17542dc8c10855701cc005824908622e7c2c985b7166e24f44a4891110ea0aac2a0856308a115066728d3506a6592a218c073001609241bf843109aa14b61ab928c89fb24fc8a984e7a8822e1a26ac2731a3510c6c0f84308603231c1804451956a3372218c37f0b2616dc582424b956a2f3a124c00b00e660741248b9f0016092c1248bab0b2616dc59b894910ea0e042188353073d10c60398b7a849301cc125800b04920fa62c98e4d04e62e4a1ddc93d04e626949fe8d1485d70d4cbc642b9989e5cb462a424badd260b2076c2b90495002e5ed80ed3046002c1dd82eb1a710eee03985b701da07c65f285631701002e54980ed001636ac6dc85d7127e454ca2080731a09002e00580ed304616dc0f88d391b6636c42ea893d127e26948a993fd28c236d41dd8d6a83e316dc076982307d22cdc49e89a5000a3a840f843e9801603b4c11807317ca0eec2db8b370ac624fc6838ad719d50eee41385c909be16ac2c795a3029b4e8406c400b81da608c00587f5029a34ec5688c6b1b722a4c6dd85b9070e481cc4b85d50e221c5c49f889b22a64fec4a594f50c2e0d063b3897a829b002c0769823077601cc0a68a9305d70d046da414d8b6e1fd42e485111526137c2a682eb088e31bc6e18d090dd222644d2891102990eee2db98230a2234e454b8d3d188a111c40f813f152634fc59b893d127e2694488891d1136454c38a9695129653d408187690c2e1b1c463892485d7207c22385b7166e24f449f89a51136454c9fe8c71027e53d44a5969527f62474369876902061e0a0a6c3870e36213424f87ab285d002e0768511000a07c45ed8bd9088e16dcc1185d1127a24fc488889b22a66104175813f310a1ba40a6814b1a1229bc05b80b50206207c41a923310661b1c369877b118a248c005871901be3c12175d8af18dd0aae2e496412d6e1c1c17540ed87762be4c1683bb00e616c441285c909be163c15581312d6e5dcc05587f101da114c51280770db6503427e8aa2855760b403982aa877701cca7342e985d231c21d0c3710f4620f21a0c387192d0c06369892485db19b49fe42eb81b63c12174cc5f053e31b2155cbdb17022f0c5ec8be30b6e164c14f8be72dd25cda14fc5b908610a666058b9f0e163042145cb91156a2dfa0f8cd3d1a76337c0f88d38850b1ba45bd426d973e09261398b8684472f642558bda83e316dc2b141d988a2088a0d4ca211449054e0208e84829349cc525405399e6006a002c073000a0d9c1c583a50432014ca98814924365dbcbca85e71daa333c793848502ae172479c919509be0bac0a9414980a654c40398005071608641b381a900422c2437880cb018a388c72182450b922514508876f02920d9c1c583a50f96201c27341a980a601cc00281a903b20eec3728f2683b301cc002836707160e9402981a9063e3b940ab86ad04325eec2c595310b9227dcbd7888502a71ea42a396f71d0d014e039800506ce0e2c1d2821902a6014c60b976f199e39e40b2813112fe1bac4b48e6905d6072c1a4830480a700140a9807306ce0e2c1d2821903b2014cab183bb2ba6221473c895d02ae12143e288b480a701cc002836707160e940a98e9b03b2014c0ab831f2a8e08642c585c902ca03a436f4053863e0e2c1b3926b13661c1c72d81f113ae014a0ecc00502a601cc1b3838b04321d1c2c581d9071617240b28af3142625fa0ecc00500e60d9cbbf838b04325a64b77415380e600142e6836707160e9410c824f073a089c0a9976f1d6613441948eef069a0bb417782e9215a1dd48949045050a27720a9c073000a17341b3838b074a0864268832902a6055c0ec83bb057a3acc783824283b301cc002815302ae06a41b3838b074a0c7c0398367000a08641c5858b0652173426883a50b920594777834d1d9e3c920ebc36707160e9442a8ecf00e9054e039800506ce0e2c1d2821924d626cc0eb83bb057a390cae996ef048625ac00b8aeb25ba054cb6f41d7936649ac32d81a906ce0e2c1d282190b160c7c0f88e771dea1cb441385c710aa01d4a3a8ece83530d9c1c583a50432057418a977f0b16391c1c585c90352201c579418d84320aaa0c2c7b51691052626f85c913ee0d3414f88ad30225f12029d84504da16e402985d515fe24fc057cbd323222d22029d4170a4e0e142558bc8803b171cb2087e50601001e2a592ae800b01cc00e8367071a05941d280050bce0c5476c80530a9602bc0a481572ee63b0c2c38f17000e0a641f4888105650526039801d06ce0e341d28005062a014c057854b0bce0eec0e88165241a42cc7f38251145102be2e4920f015e1a4c77b405380e60e3476c801d000a179c2e683bb03a20d9c1d283150b9205949068739073a) (q (ReplayFast.packedGroup 6 0x9241408c28849300145c941f1839201cc2c981f106a617ea0f8c5930b72175449e89a5073a001459b41c983e201cc0028593055607241248b9317aa0d4c46d42498b7217544a488752f4e0bac124963f16f907260f8800b00e60aac2d88825000a17241cb85932d6e072407483010bf630442db84470036624c197833116f248cc0df84d707771fc42c7430186a60d445be42ab800a607c2c985fb157907c6c67807380e60ca403981f1055616c441280050b9251dca22862b0dfe1ad44be42ab83e201cc2c9800b05560c045a58be10e1e2812180c00b2fea00142c989d70b72175449e893f134a226c49286e9099a09fc098830116810aae4128005171a2e045c985b90baa24f449f89a51136198c12d8b7f2e7e2e1a12dd6b702620e2412d8ab283e307c4039800515f60aac33685b9128a0eec617466d8ac6309c5028b5a85572d0c5c88b930b7234da039c073102e088a039c07305562be40f8c16517ce05942dc81f0855701cc0b28be70b260aac039816517c60a7c5e140f382ca2f9a039c0f315f203cc00282ab0b2602ac03944cd96b20a7c5a4424996fe0a7c5c740f3800a0aac2c984cd01e619b4406893f04921752406c89b22a61ba43b5d44116b519b600584cd000a2e4c3a380050b2616e42ea893f1136198e5a193fb16f9133600284cd049316dc2dc8248899b164c2ea893f113613342b186e91916319414f8c8c899b275c2c98b7f053e2a5a155c00b0b9a04c415581650e1e19b43b5890328ee1c9474c81cb101a198c26691188ed7002c00281c90b622094b5b80e9026217241cb876b037e25f43f8c8231176114a3b5c3770b62059400580eb01d200142e696e1064622dc5128af50fe223d426641c986ee5adc07580e9026217241cb8e21052a07240d48a2108e61dbc925804b0fce1e4416a470f8b6e16e46dd466d82ca07c2155c2ab0b9a05b4055c8250b9216a4055945d0db63a02155c5cd02da00144eb85930b72175449f889b152a0aaa180c30d195d0ba618797950676595a155c0051686226c002859327f6179c5be424998de3472079c5930a220924155866d0b72111c38c8563127a24fc5378cf7187e2694488889b22a6526c57f8385310a212438a9695106a1dac38780f3060101ce03982e898df322442d8e0098db0d5cc904c5f8e4a5bfa627c8b714492cde5c08b8d2e5a2e1a577cd1b0d9a3462551d8a517c928ce1c892528d0b2dfc3428bc28d0f1c9434341cd839a09a245dc22104cd227e360874919b22a8a423c5b1288a10ac26a4837800206320e4c82506ee0e4414a834d043e492c2d881cb039228cc3c881a914421b9c6ea466d9a0a31ac57c885b1b7114ce2dc866d108d08d61b086d7103e1ba405c8899113e20dc46c88bb046902b63d589ca81570dac41285c9071a137c49d85a9236e20fc2c786db08a602ac05696b72751002e2998b9d001614cc59b8aee96772be4c244b378b2e05945a74b2fa7f633b2584cc03180a2d3c2dc955912762eca0d5c7ab026206aa582cc01180a2d3c2dc85272e9a174c7208bb295e71a4c3ea8bfe95df002c2998af315de1724581cc0302fa3012577c00b0a662bba57bc31304152bbe3498bf906c216dc0b285d3169e24fc44d915315dd2bce2998387282e1c6c5fc4aefb16208c441a48b59bca522c6c8453395de14cc25588b50016303c42d816516a12bbe2998ad7895600145c343bb8b260eea568c16516b52b1e6139441171914ce00288b50a662ea45bd85630b6e2e7a55ecc2f172623c42b14aab8bae24fc44d8a9495372dfc2b18bd2952b1ba42b18b5a949730bca208b928a6714cc0b2800a8a67001400585c90a66292c907921b0e0e13dc54a4a97971e30ac42d8b58952b175c859893d152a24442db844704a2128a299c5c900160e3400285d7127a2444525920f10aa1c1c299935d01b6219454a4a4b800a175c49e89a51496175c54ac93f1136280a525d3fd13ad28c637595c8942739947a649b38cb65832343c6870ec124965ab86e9171922d649288b50016205e255859302ca00147468817140524960058165000a22d4005859313ae16e42ea893f11362424509892513665d9ca474285850a2d12509c5930b72175449f889b127a269400293fd14072d443748b8693af2d745188b929367536c5a2494596ba02e45c9492598961ba467048f58b5238da463c5b70e3122d600585c702f922b61a983571a2504361b9810c914f164c726488586e2378a440c62f16751c662c98b3680cf019c38c4149a5760522432c4ab1e0920463a58ec68fbf0d6c75442c985923a8a011c5f700451f562db8e26885b0d1c7024389871210b236fc3850dbd1f2e1ba8e7a8f8b00140014417882e4db23d1c21927951e0e1c88ac68eeb0e1464f476986c62af239bc35514051c663268fc68dcb0d2cae346df824a3332363c39715dd1ab61bf838117551a4e0028b848d1716542a145d18afe1742342c353003517461b884d50f2215f441e86e712022b4caf9458b86ae0d5463f454386ae006a005c00b000a619a296c3552e1113f61bf83811a9d09b62cb83550035002e00584ab09fa0014136445188a218d227ec223001513561b88791107d1146707871f153510c636697f0816f54dca7a80b7016a1b1c369886487d34ff45ed41f1800a07c45ec428b84e60a2a1ddc5632882) (ReplayFast.packedGroup 6 0x632180c07307020e742c9800b0b9a236c4818003074e505c3e18707175a0c0472e8bbb097212741418b952f662d8a180c3810b720c0400d4903870216e42c98351003523d62c9855291b701cc2c982edaa96252443a83810b72150c4e8407380e60bb45f348bb831e0c5cab748adab060c2c35b91572bed227e58f9476907751dc4379608902f0a541849631143655423c5c311037e2b2456a93cb15c65d82176c0af05da002c03980031b7a164c2e9893f22a62a8c3c5947d17c51e2e2c985d3127e454c55183770b62250443787b3302a1fe22e7cb810dd22d2a176c00b00e6000c6de80af05da173a336ce7d15aa1e8a2e7c59317c212e42e7893d127e2694488866d17b50bb600582ed00051b2610c818d199e1bac4b4895d2cc10bb6b548be50d922ebc14b8b9905da2f6a364c59324ce0d745e1822317b60bb45cc818d0b9e1b04a82418d84320e4c1b991831c4603040c6834d04ca03ac6c740ff94b61fe2057d82d00e702bc0b2859300162d740019545127e226c8a986e9172601cc6148a8b185e03fcbfa8c2c81ff2d7400580032a8a24fc44d93fb178225044378895127a233407f8bd5024a1ee4171813b0ff602040f3866513de2de207fc00b00062d74aa2893f11364fec2f38bc080e72d74aa2893f11364fec5e0893d119a0e347088c2d2f260d9c5ae8c2f01fe4644364818f17560c1c5bc807317a902be0b280ae8ac7164c2e7893f22a6158c5be88ed171d1dae3e1943089cf12ac2738e02815f1dac05785b90b26174c49f889b0f1612ac501478b8e1e02bc2c985b90ba624fc005878b0b2616e42e9893d134a4fac5a48b43128221bc1b585cd2ede2d042f39795168e5fe45ac8183211e1ecc841855d08661fec0f78f368f17226c2dc89c10dd224ec5be476b815e16e42c985d3127e454c3c588170ed62d0a40bc89b0e3a1ba45c8478b8e1e164c2dc85d3127a26949f580af0bd3164c2e9893f11362a6c5558663168617a45c840af8e1e164c057878b09722d5caa2893d127e269444d93eb27f62f3c2f38bba8f171c3c05785b90b26173c49e89a527d6244449f878b179e19b45e4478b8b72164c2e7893d1222269449f85e70f1627045ab866d16a11e2e5dd866d17691c663c58b5716b620ec5a34485893a2ea2057d793015e16e42c985d3127e12ac5a8871d1c0502bebc9870f0b72164c2e7893d134a4fac49f8367071a12140578718901b0864a088939064a1c1c231826b0d8225fa38cc5b90b26173c49e89a527d616e45cb8b492cee27045e88e11175912161b3871904323ba440686eb12d225740e58484901b08641b38e2312fe0b9cb2e478b938246445df4719982e16e438785930b9e24fc49e89a522a60d9c38c83070f161b245a2967716b11e2e5d4967718551c662dc83e52cee2d644e08bbc8e1f002c001469386161e64b0f972b12a2286c9c3466d9042111c384918b2826127c289832f120d149e3d9898885db164c25582ec8157345ca208dfc80e704943dc89ca803b5dd4009caa70dce1b6c4a8400b80160074a38801d0a4e51f4039870f0156004c1c0837d1b35004e0398c050e1e01cc00e8527000a22b41cf88e522a6238c4d2800b0b72625442587ab0e0e004c3bc8a45180502ae699801d8a4e19b4b7480ab0cda01cc387801d000a149c6028693138a1052349d78d11c626949f28bc68cdb01cc002870f115a0074c22866c815701cc600401d8b921c3c29380ab00e6002cb5b81310e320074602878b06a61a4a3c5c3812f1a4a3447189a5312a1eac5fc84af000e2fa238cc0050e1e01cc90d88ad180a611430e441586a60d4467640138b920e5c2d5854d2d92298420a8115002627dca49470f815601cc5ec466d978e2d4c5fc4527815660b212dd3fb1ad502ae12d815d00e6301412d80ab00e6149c19485b90d26642c3364527815601cc5ff425b80e602ac12d85c917f22bcc581425b82ca01cc00585b9108a2d3c9068b052ab2149c6018bb3104a096a0f8d1ad05e5054e08087a5147902ae0b280ab00163a6c746800b03e20ba43a38153015519b6bfa8c0282a716e459d84a700e6002c33684af099a2f1c5f48899070a153434d8687134a054c3b0466d80e62fe20f8c00b1d3601cc90681f081570594055800b00e63a6c6028747167616e42ea85fb927e226c266cb4f066b4fec5d940ab8156002c0b28e9b00e661240f842eb98fa4fec6be4249965e31020f8cb05161107262d494af13c9054e3838721109a1e2cbf7407380e6054c0f8832882a701cc005947102a50666c0f8b87171a0cd45c84153801601cc12481c9073a1334175815303320074b5b419986a64a34140837d179d054e17584cd001601cc124800503920e742fd80e901d600742c98b8716fe2e345c785b70e320df449f8941003624244378301113e34b40d4401d82ae0ddc2d88827072e3b7c00e872904be098c73f907f199e054c1918a0713da06622fdd6b7000a164c5c38b7f0b6e0df400d89c5060113362e68249000a13443808afb22450f3e1e7808d0d3210fa0e4c07305d65ba4175800502ca0722175c0050492173403985c902da05f417585d7101a24fa175cb43170e16dc38c893f22a60aae5c88a8b171906660cc8208849301cc0f8ce9b001507265948aa280e70724746807303922b5c1a985930c39072603981c903e2))) (q (ReplayFast.packedGroup 6 0x2b60568073001602dc00181b50b2616d42e9893f1136173a06fc295022e568c9368309110902de05b80ad127605942c980730e1e16d42e9893f22a6226c49e89110b960a1490780df1406139c9dc87070e3e2a5c2238aab093e265418a83d91d2215645c142858b26174c49f91531136249425c8aab05562d0a06fc5930b6a174c4a0886f112a24fc8a9889b127a233448885cb0e72550c9078a0309ce4ee41428707088e2aac2f487ab10ca127c5a18b91024a0b8cafd87fb01be0f741ec94f50da604ec0d7810724e102de0568073001602dc0b281b580065ba40da41d7820204540878139023a1dba0dac5930b6a174c49f9153154502de05680730b26002c00181d70b6a174c49f889b22a6198ca2086e91c7a2d6a056c0730b26002c18081b506da02dc18f8003178616d409285d3127a24fc4a088cd124e24248a9889510de02b45f084b907762f8cb748be50d9a51544178325064e1de408b8aad16ce04ec0f182dc877704944f987b92bf61de428e81010ae202ba056c5930b6a174c49e88cd178604941b68297173213dc1118bdb088e0eec5f19619277202b45b343bb8b2616d42e9894110de225449f8909127a249c09289f30f7257ec3bc851d020202be26b80ae875b0e0c73a431f860206d405b982c84430db441387992a761e543718a58816f0594039838f06da209c2c9800b0b9a000c2da85d3127e454c05b822104325b143a389632cb60af479195d304860c4c2688329137241e44618aeb077623dc5064221801601cc05b838f044218641d693b88443002c03980b70b26000c2da85d3128221bc44a893f22a624f4466836d04420494b4f93b907761eac171813b063e079c18a880321a10eee5bb8b7315162d02110cb4917a62a2c5e740b78b96164c00185b50ba625044378895127e454c44d893d124e2334488838f06da3844aa196af241e5a7c9dc87070cae1eac94987ef196e1d94110812505c604ec28e852102e6017426d864d063e2ddc05b8b40863f06bc0f387fb174d08865a48bd313aa2e5c5e88bc916ca5a543fd8865020619a406f80b6836b0c0403988270b26002c0da81d706e6000c2da85d3127a2504466889517862ebc09281390b9604042d5815504420e0c5cc80752ebe51d406c4221824a586c8ac41d780062d2c0b78bae836b0c040da81650e1e16d41b380732a86172c19482211cae075cbcb42218b26174c38c893e836b059400580730602000c71e85930b6a174c49f9153113624f446685cb036a0c7c110949f10ce64245a28b4916821eacb27431f977e2eec5458b46836b164c1b385cb09ee16d42e9894110de225449f9153113624f449388cd12221ce4b57920f27721c1c3d581b510ce201440390b3225a0794926886516d906d62da8221063e0f945d68bbf177a2d1c0ed812505c6513cafd87fb020e04ec290805d036a1df4a5c4301860200541dd982c88cf0a541ca830908cd0ab68a9889b2c91066e0c7882706da560c10d8395052a58840ce819b138e286cad382ad26b9119e96f87910fc6071c8fb43bb8bce0c06039800b060205940018baf077656245f143bb94f25ba45f2430180e6164c00580030b6a174c49f889b06022d2c9fd8bae8603172c0be83672b12164c2da85d3127e226c49e89110b96088490796af176a4ee438382f52c222192110d49f16b229e45ad418d8cae26da077c21f146502be2d5815508ce1432039c0af01de01cc005818d0b260884180800317aa16d42e9801b127a0c9c1ab88cd27d230bcb1f8c2c84430c042c980030b6a006c1a88bc0831b02bc07780730b26002c0c6822106de0eec00185b50ba624fc8a98b9314962094ac1821f102e09f45bc43bb831a2e4c1398baa8443002c03980ef015e06342c980030b6a174c49f894922a621d42428bab17822e4c525839104fa631441285b116f20cbc1988281037e30a460884472466135c11080e902be0eea110c3772796317c1108a26890b0dfc13998c519e9063600a80030b2616d42e9893f22a612141c8821917820d4424e8c2f0bea0a6c0c68c2905062de4342ce7d13ee1e8a0c6c6ef03191276bd28835093a30a2242c0030b2616d42e9894910ea2f0435698c486030df45ea417986da086443e965a825b0a541c985f504360db4b10869281df0c0403983810b720e742c984850e1e0e9c3e189c50d0a164caa5893f22a60e9c3d987ab01de09cca20827d025a1e0c5ba963f16ed04b65d4963f174d03be14a836f0b260e9c3d987ab171e0c2c1c980ef23ee049c09688a716f61e0c92589c3059e50acb9581790591229e4538b86938b164caa5893f11360e9c3e189c516fe1ba45a449c58b26552c49f889b074e1eac4e282730dd20a1413e8783168127162c9954b129221d43538b42915b1e64456986c92fb338c2188ce490c7218c49148db831e39da242c48512760c02242c5b900e6164c00588db090a000c1d387c317a631b45e7490386ae6484125448580e6236c18085930016000c1d387b30aa630ac61386fb0972121247acca501dd236e1808073070216e42c9800b00060e9c3e188db0a862f4a46dc0030b260e9c3d988db11ea154c14b8ba891eb164c1c085b9114e150c60748db8b26552c49f83810b72236c47a8c2b0df62ea246dc29511360db413b854318562d6c5bb830b2296063cb3d449d8d82) (q (ReplayFast.packedGroup 6 0x2ffc29482f301fe0b241b282ef18821bec62440ffb18624fc07f8365060e0a54b62940b189103fec61893f113624f44d285b905d609241989559101a349a04fc3812fe21cfca0b401380a6301404f801328fa004c04f80530016000c07f8c010f66026441d89aa81ff05940298db10f6603fc4c7890d0446175a04fd845013d037e9f581250ed5027e0298c050026027c029810505da58fc38783a70f661f0c06f8d9685db04141c085b900a65aa420a801a82f305e4c6183a712921ecc43a97a71af905e66bc83510c390416005800331862504437947d00a6002c0018165113e36c204fc09f00a6301204fc09f0026014c005810505da000c1d387c30aa653846cc4105870216e408283a70f66150c6fb4105b22237ba04fc01300a605945ec401380a6002c04f81050b2e392cc248c8112763164bd39267161623a46308c7d121a175c0098c73095e31da082c09f00a6002c0bc835918f23204c618381074e25243d987c310ea31f463098c518b258f408243598016014c04f817906aa0d64c61893f1292226c43a914b27f6592c08089151b02366cc4087a51a2a2c5c184827d19810d666f88381194e24ec6bc41798b1605e430e8c8082f3162c1ac85b5318624fc4a4889b22a621d4c3b93fb122a37ec6c097f12c96366c14a80b1003613f411881791a2910c63cf80aa86b324546f8429388c624fc44d8e2c813f014c005809f0b22157c2cb8e4b309231a4640836b2fea24ecbc9883f18fa316462087790f66499c1ac8c610ff25dbc4c28987186a269446481830525027e04f8053086219dc5ec448590420e1cc5e88df0f761efc43144318e1e630c49f82c99136014c266409f80a61c3c1dd893b07762f64c61893d134a0e341b2809f190231f463f93eb0f6659dc2498c6118921de414a8307147a0b3ca1e972b02220b24192c21f0051027ec61894110de225449f9153113624f446689a5013e37e46fd9695129604043bc8a3d1b3604943dc813b05c61fec04081ad03ce199457b8c9c813f454c44d93eb013e5044192814b020210c42f38d988863252c3bc8a3d178d027e1b28df7013e365a12dc25b18d10eee2fd98c2866331fc53c8c5885df0c2c2b742ab82125b6a112c0d90e3e550c9dc839b104e1db43b98cb7069a0894ada83ba85170d9cb574199851e0eb2082c3710f3254ec18582950dce1b6caf889511c7d004ebba85590025031e09287b922b102b61c983730d9102ae1b6839306160a54a15972b059e5884b0f82c912a223d2039c1251a8d014e0058073015a121402980c70156000c2c998c3127e454cb748ac705020662055c5932dd2041447288e922a6243446398c3015504169dc87ab2b12550cb748593020a630c49e893f119a454c14582ef0a810a2e55a944105163372082c105156a33f41398d2e820b347c1398d58818f164c00580c711d22434c618002818f002c03980ad090a014c15596e90b960dcc2c980030b6a174c49e893f1222454c082821900ea031c198830101b6303cac3886486630dcc03a82190b960e6c3e98ccf0536569c060810d9d62281a063c3730b26240cbf8829b0d82460c060c0c70182286c3b741058b6a5ba40828ba90b2616d42e9893f22a62524481843102190416b748827020a0cbe13d8c26820b041448142abadd2164caa193b92b121eac00185b50ba624f44a488cd10ea0aac17785f31a690bbe1bf85e917a50aae55a82ab172d014e24280732dd2014a086c82710ea2e94082c37f04ee09ecc628b73021a2eea057c3092d0d014e24280ad00e6164c005805306a6000c2da85d3127e25248a98875288209ccb25801b065e0cc4140827d17a616d42e5839b104e164c6138ba916ee303c39381bf088e51ec48380e909ae1fc49864053820a12140568073104e164c00585cd0b96000c2da85d3127a24fc4a488cd22a621d402980af05de1c044be80d927721ca44e3832909a23bb477591192246157457785ab0796111c55d890727424572057c563015e136c68040afa2a624242da8593103e29e45228ab50d161de46748cfb065e045c1b78447095602bc48345639a462ad467f42ef9722164c2da85d300a62e3c4a0886f0b9629e4177872714a61eac3fd8665002a164c2da85d3127e454cbf886c10eba129c2b142ef802a336a029c5930b6a174c49e88cd06fe014c5c7868b003638d468042ab86ae3762029c5930b6a0dfc00a8052820b1214039800b0b9a0dcc08280d92772195c19484d10556554c06c93b90cae0dcc41380150bea1cc410e82ef219117d62e5839b104e086403a872930160a6c51641058b261c3c05685b50ba6252443a893d119a121403995430bea196c082866909b634d2334c0732a8602b42da86639d1e1a2a32dc59300e602b4242870f0bea550c5d38ba9090a005453c8b948beb16d42e9894910ea24f4466837f0bea372400d868b064e4fa45e945f586fe09dc413868b13a204345bb45f386fa17a609285cfa312592a233c37508cd139e1ba8295033629c2180c39b0601136e1be8e352c95119e14a962108cd12e61b69582893b0dfcc624485b19e02b21f2c7270fe64a1ca9740a9936e02a411283bbab8a4d7218fd5010e62196c2f941a9801e003406381a8860303749ae42abae261fbca80877300e90a160928ba0836b04943dc8ba0816f0d9c0cd830726e1) (ReplayFast.packedGroup 6 0x3fc55a8455295a2a0c47188e9134a24341268595156a23a448698c30006239407f86e716ba169c3b446e78b2a2ad4474890d31865b3c001424d8c2e16542dc884b312a17543b3878512f2259c139824c8dcb2eb437183572c96238c47489a5121a1654c6187c5172a09cc67a93fd19dd1b8e5498003059316d416446db8c06099a369c89b2e8d1b26226970c8a33123c8fc83d10a311ade19d93788d2762d47b2468580a20f52334ca910e09162e006811a844b166c9fd8899122216ec0e796e51619088e111837101b2162c39182248cb721744ba87868aff1bb42bf962f16460ce439188530ca21d62039c7ab00e505e60848179027118be4c387fa8c3b19d456c4179839e05e4448461989ce182a2fdc5c91c2d17d61a9964b11ce2254664451b9122158428d45f38be62abc37086f30f1e281c58a44a5896212922f9d58f155e2c8c3d0872b16291246247849107a6113c01445e98dc21bcc4e3456f827e0d4c084856e8ba306fc05745938f664fc4b3b458b963a17422b7c59b017262c444e88cb10e60a3cbad82a88ac712b4a104553872a47dc9c389b310b1072626f81c88a870dd44f286e3144d150608093f289fb0dc453a44ef842208d2273c391037e0c444a897b489ab167c28444cd8d221bac3b144ab86c629ea249c3952a9e215c4de87dd0fc61c7c77f876288cf1a7418b961909de559220ac9c72a9d0f7e2ad84cb23f90cd60c18fa085cf0cd41f6421784320e2c1b38825042e1bbc3e58cb72cd225fc72197ab2e6a0b9c73343bb8b361b4405c86e927c211aa1d3c29505a90e861ba86f50c4a210a1acc32314660c8219aca4d0cb2475413443318886194c21d42eda2ee0afa175c77f0e6d0b3e1b9807485570db446d425b8d22182a112d3b9044a1fba0e7c2ab27f505e62b0915a81ff05e449d80531806014c07f800b0006073c5e385953186252443a8ab517b1073e0b280531806004c0bc81cf03c70e3c70841cf80a62d3c02980ff02f2002c0018bc7039e6124c61893f22a6252c3bc94f50d82226cb4a81012a6e02c40f1956915f5078ec2498c3128221bc6008bff16d61ee438941cf8016000cc2498c3127e014c00980ff02f22f1c0928941112a24f446685cb06ca0e3c9078723277226dc3d5834728160c4c09d82e303c62daa0bcc1cf02f25ba400941cf8016000c2da80ff0026014c0e7825b1aca35fc6b582c98b2a0d5c71d425b800616d45e3812517b20d441be8e150036238c2b089272c3614720e7c16502f103fe07f8015039d092603a829b0d09073e07f80132dd2004cac481ce84771654bf840c1853603020e7c0530016000c6008c0314f22eca07fc01300a6002c07f8179169e088c41383712b060a541ca8597000616d4aa2893f1136073c1aa914b0202006c1bf823b05060a042738c910612092211dc3712b060a546a5965b04920f7c1848cba839f24fc44d85970446073c41383712b060a5411d8d0306be052c08097210f4a1adcb1a86fe8477073c1118daf052a0e54413965b08ce34e413c8ca0844715fc06c93b90e461f744e389010741073e41383712b06186418393b90d761f8c4e38791074218bcafb417980a6002c0bc8b4e835315fc06c93b9138e1c8c3738b2282f3165c0bc98c3127e226c19a41799af255642db8de0820b0a540cd836d055903fec16984900a6002c00198c3127e03fc14a8307169e0d94a058c0281ff004cac498490016014c00198c3127e226c17583350661004e0298c050026014c0058003178e027e2dc83850f86037c2b0953e8027004c04f8825020a16c41bb817901fe04b445640ff802603fc029822303522ecc2dc83512e121c245fc41a99af65e9c474890d0652175a0bcc70f013e014c00980ff020a0ddc2d88825288a0e4c0bc95830d6e211c26a81a904761b9498b8a251cc6073cb43417997b230045858bb2820b04140bc80ff013e2094009839304b60dc414a95830616092212dc5b900a6096c2cb8c6918f631641a897090e1231da12dd8c3127a24fc4a489a5113621d412d97a7070235eca098d7682f303fc04f8053001624ec0bc859718d231f45858c5882f3630c0bc91af04b5041607f801300a6002c6f58dad1c962b946f040ff82ca027cbfa800b00a6004c04f80ff020a16e416482cf0ac2165c06f8c60859f014cc61893d134a4fac6cb87b3231622d2164cd951be63c2463d410582ca364c725948b020903fe07f809f002605949068053071a0dac41283bb060e0a54ac18249ae421e9435b82cf14be455a07fc00b00a6059407f4105afea37b207fcc790b7255642f38d78813f611402980130016000cc61893d127e26948a993eb01fe04145e78d99013e3622082c0533186252443a893d134a041429482491b6635341d382832f4e1eac65f87831afd092602998c3127e454c082809f0447014c5ec41058b7236bc6fa83810a8503fe0b2800b00a6004c00198c3127a26949f5893f22a603fc11181051b12027c6ca422398fe24546d94105a2a6226c082852905e6027c634825b1a72340c14a826106da000415641059b5e245463d40ff8016014c0098003318624f44d293eb127e454c44d80ff18c236646ca9537126a53d429480b119f21b048d48d2a81ff014c009800b0006630c49f889b01fe31fc9fd85e71afd03fe1c68053318624fc8a9893d134a)))) (q (q (ReplayFast.packedGroup 6 0x22bc2f5423383a6172c05481050dce2df45d780ff02f62efc1198bbb0e231f545da423382f62efc5be8b4706be48344138bb50b6e174c49f889b22a662c4b4a88350e0202c411981010d821de4b8e960524fe0f441e98b1b211e2a6484141d381521b9c5e0920d070e074a380d8b3129630ea373c0a9020a1b960b28bae8d7728bcb8144ab8b1212aa356c7b9139626443fd446f96b22d24233c1250f721472061c197309502cea9b94f5016232d2054c0b3018602a4002816503c60d9406c93b908ce195c3d5822305160c1c94987ef0ee2001418383652d3e1f1407f86f108dd12ae2d389f90a1911be90685cd318624f449f88cd08de08445e9964f16ed11be5a4964f1681084644d85a706c612ac108855c85672d0c13a8b56815302a407f4221a772036438f8ad306ca172c1cd8827056502a69dc85cb03c6209c06c80a90442540435c939f2e2502a69dc80d90b96078c1b2839b104e1c7c2f380a915a60aceb2e85a7273e137c3d383d12bb60acc286424d898e579a054c657073602a2110c31f0d760e22061c0b3020a08842e6816d06de030c126800508cf0e6c06c93b92a02195c10e89b6849b539c061c5cd02da030c126846708de03fa233c5b50446172c4138be517022f8c07f8595318624f449f892722a60054ad1811731662f0c3bc84668aa716d46db8db90d5a03fc2ca8d05318624f449f892722a662cc00a95a3022e1de46c58467af8a1ee409295de818717340b68003001658542e588272b461b949cf80c30f4e2c4a126c5cd02da1ab46474221816608842e6816d08ce1c42110c0b30b96093408282211785093618587d30aa5088608280b30dce08843808711049a09e45f0424d8b6a17340b6802501fe04942e995e5049a2502388c6e729cd1c060598a9300051b9e2e6816d0e02274c3ce85ef0bda1b9a380c9d30f3a17340b68c8f033a1bac7738a308a531ee45ea40d7a7fa14a2059c0b3020a035a36ac15720e115063dc8da081af24ec06b854117ca16541c394170e362f6a2a0cbe701af19dc06b444b84e22d0206bc44b02ca03fc2a0800501ad15062a0800283571ecc3e18bd081af06ac9fe89a9135e454c48685d716b62d0c6498a6901ad06ae6438c850b2a522cc5e81ab18c515061c385410e364834a0b4541870e1504c618595190d150649e89a528223212294c529190512165ab8b5b05e62d0a225c16516b908462d38095078a58142c485410a1903c62c696cc81670414059893b002603c422585b70b2e30bc5f3838d06ca169c1088c2d062a5df45bc85d3185e24f449f88cd05de1da4a058bd500060a3409283ac842316dc1b185970ba624f449f89271136454ca9b9695106a20cc05881010d821de4b02971d147a2fdc5ea838304221f141ec93f884230d941b1881f027e2e4c10888b9051a502c1568313204903c6078844b870e1c6c2cb941681e316dc2cb813f0b9a30bc6148be7103e0d8c3ea870d09664534a838b93127a24fc36087c51222233444d91532a6e5a5441980b102021de4be49569147a11145bc8bd52466127c0928513139502ce00984850b26304422a83870b7220842cb813f282e62f42e987110e2e24fc44d915301e21f144f88c0f170e0d8c23195372d2a20cc36a80b302061d9c4918921118a112c91940f18b2e0e1ca0b87170e2262f439c87bb181e03c42dc85970ba624fc8a99417104204fc1b18463106605d44e7448598220e1c2cb8299282d03c61c3882104220d7c2cb813f2a8a505cc5e8463127a24fc4a487110f861b5446c889b02ea1214078814a8ddf0f4c1e88b0e80a7014c6bf44e9a0e2044407e930e84430dc41cd8799044220f406c884115b5088e3bb8222824f049c838423b87365adc76f8e330fca04c4239830909d104b610d935a820b04b45ca893b025a2ea411d8005000664445d585950592630c5cb893f002a04145a2423b825a2ea45bd8595173e16dc3458a9f1d1e24fc00a889b22a62d14716823a8b271bb4b90426d820202c4ab4412d8e021bbc0968bbd176a16dc1bf826d168e164cb748bc08b2703fc1398b7d0f8a45f43bc85928e031bbc5df83570b2a0dfc7128bb48df716542cb8c5a8ddf24ec37746f58b7223c2377d8cf0d5a1ba41bf8273170e16dc34546e589be57f4ad1971100765f12356d57b01fd16b62598c0e88cf1e7c45d412d81fe119c2d6812d2dd62e52096c27b0259173e2598c1088cf04b4233859504f62e541408b7b0f8a0b24c618b97127e38ac0554467825a09ec5d4424d912a458a096c24d073a119c2e78c27177604b4a7345cf81fe0e742e687d92b121ab45d48bbf185e538490694170e36303a233c24d08ce309c3728bba88cf119c7478ba917a62efc07f839d0b9a1bbc6178a932772303c001816d0f56049437a893d1292233443a85ce8deb175c257957917e91bbe04f87c50dd309cc5c846e5964e03fa237c18f16dd119e07f839d0b9a1f62126c24d2b12119c5d586ad3141119e12695890b2a0dfc2338bc103a7074ca0b4467ab1216542378003318624f449f89a522a609cc522877901562e4c9fe8b86849b119c1268bce8dc71f14a734467849a1b9437180d908ce2e5a373c31713fd119e13b827316ca119c5bf46e3b16e09341ab8595073e23a4486954b17a90936371824d06ae1654c8a8baa849b1b941be85950fea) (q (ReplayFast.packedGroup 6 0xe5c02780dd139208648e3818f04ca09144b582d481bb0a8c0548397063e0dbc00585110342103c027924b0fda611c06e85110b9a0ab407e84d30976446207eca19078a0a7cb35843e81bb0a8c0d081db001614442e6855d07ee0f1407e80a9072e0c7c207804f0fda611c15680dc81fb27ac59a8eca81bb0a8c054839706de492c00585110b9a157414f83c507ee55ec1b0815b022e568c2d5893b03b6037421e966b01fa163c2868a170f4e182c31c81c3090604cc0b884b3179e2f841648c2682e3002c2a98b870502302a099d12321d2447c0b890ac81bb14442e6855d078a0fdc22a95a30b560a8c054836103b6129c21995c108ea175c2c784e30266015c06e83010e9243cc1d98f7889073f747f48feb1f821d249a841718c2605c2207d575102d0c7e15180a903420d84c1642438a22173412143019efe0ecc87a429f8d1e1a6430541a183420a7c0ab82a3015203acad1907113ea03fa14fc1a102ca0a8c05483970b9a0a7cafe8015054602a4190842d2dde0aeeb508a12855b4c5418f8268853f002c28885cd054602a40d0816506de0e5cafe80150642013c21696d3249609942c0826a84bf0594b0a971714360c8486642438aba069e82591050a2e44ea0d0d82d0016144415180a9072e0d940d3815f0342483c9dc825f0e5626da0d0c365054602a41cb81a702ae0e940d082191e461cbc12182a3015203fc0658f28834324ec1b282a301520e5c0d3815701d60e942f3907113ee002c0d08221013e2f4c5e48b7f0faa2f3a0d0c0ff0016046483885110fda0a8c05485cd0bae0aec49f83010aba0f4c2d381190342109424684910d923e420d0c119072e0b1415881a1147e492c37e41a786ca0a8c0548397074a179c0058511053e209c2e5920f27724d74111872b0f56573408e8a912cb64a4c0d382d5020204e42da8891112a249c4a0851d0ac2174a14fc0ff054602a41cb8365074a0a7c10c8f230dee574c4c0429f92760d9415180a9072e0e942f3800b055a058c2c2829f094e12ec110921d2c0e027c05886c117a658945a4429f8bae24fc8a9829f060302c48a9889b241a078c242429f8b9a5f2490684850d8253d414f42ad8b6a144415180a9023a013c90685d3127e25048a98895090a02ce09c8101016630ac5e9948b185d02ce156902501650a7e6158bd3053e30ba059c5a722a6226c059984d05590aee89d90152232412c28b84d3026a3a72111c347052a0c0206ec94910ea24f44668be1184a136c5e74059ac2a05b202acb6527d62de2027c34701b9002e00182bb054602a402c8365072e172400585a72cd20d842f3804f01d203ac0ab840f20e2025c4fb811904460f4c8dc87a70f260ad4162895d2496015430584830ec2478c9b7949889070e5c23a848309da1d6c1a59666809f169c2e483972d86013c09780972dde0d2c10f939f142204641e991b90f4e1e4c162895d00aa09a423a92010ec107c60f88c0e83c754dcc588b9080b31c3c00182bb054602a40f1805901d203ac20784bb06c2025c15180a91eda055c838904513ee0464745453189be169c4ab844d0ddd01660f185c908aa0aec1b282a301520e5c2e696c3009e0d8401d80970d5612ec9cf8f6d223e3f842278059142200ac11183d3148214c454490e9225243fc30983bf0c9247d20f1c2a3015217340f180e901d6134c207c54b2e22088c20741e385760d9415180a90b9a134c027c4df072e5b0c094812f0b92152c0f196f7044638e492587930c16273402745cf889e28422c0d5d310fd103e088802886c30d94592431f84ca465c8ca86590c0506f694c81bc85770a8c05485cd0006002c108816c8447137cb8f42218b9e30a2108c3971c4258544fb9717142107c62578bf483c75c4415d96f6820b0d94082417b85022e1a0a9d82101fd041618996ae815302a45ca810503c602a433b817b002605ec1b2815302ca1f145a2920d2a8a28a449f8295060e502c3008ba882a707c41b28b7b000605945a2920d2a8a0d7c514893f052a0c1c44d940b0296054c5d441f1927608420bdc0ff0b9617340bd8211000616d40b281f1063e1654c61893d127e2504493889b22a622544378ae10b96209c1b2838d18a208841118c42863f16d42e5817b104e0d941c685cd1ac2314caa2893d1282249c44a886f044234d4111c295016e58843d3831f162908862d384672bf627cc26b81010ef212ac2c741f180062e945d48b7b241a07c4c614211800a2e945d48b7b0faa2e7a0f1c361015204145ca816501fe078c1b282230b96483c39193b90736088400189b712aa1bc4145830725261fbc3b88ba901fe17342ca98c3127e08445a24221800a08821b0c0a9020a2e541b0801287131fb489d4361b0422ea41b080030cee05942ca98c3127e454c44d8b452d2a252c0808779147a28a21b0d8210cee0e342e4816517521654002836506c219c401d939f2bb60e2451443618b2a30e462a8c5106c2522c2318c430d820a542d384df01e2163c04a803a820b02a40828b98881b1734abe4233838e16020e9c5c9273d02a6054810503a608cc372920d175e2d1c07f9531177e1f142da98c3127a24fc4a189271136454c48296952a6e252ca7a810101621de4360971d07720f145da8bb116360f64206840f026a021c2908b630fee219c5de46e7904e56cc10e88868bd7) (ReplayFast.packedGroup 6 0x3fc12d83670f8a01d417995893212485c52e80d92ebe51445038a7d1e31096e011828b02ba0594ac4800304b605bc5a18b510faa2d6a145c28b171e30ac61287d518190a2e0b284cd04365d34c64828a85e714a4225405580aa0b7e54380fe856724f41478383024a21da02ac0a90b960b7c011838f056605740b295893212485c00184e70f5605bc5a48383024a45644679153090a0d9c02a42b389d2008c05485290f8a059410d82f305662d12179d49f2e9a228c5c789a305e514a60b78a7902ca2d62274c0a900461336613816516b616b4352444b82de2b4219bc7ab05090a2e594946084372d5cba68c2480ab172c373402382ca0cdc4e986912a8602a4ac493b902ba0cac011800b00060834225828b06ce1bac2668a7d1002129c10d908909d203fc2b69105225a43c41fd80551865112e054816f168a112c5a1433782a6550c05493b90f560cdc5ac898916b50cdeaa180a927721eac09f835b02de000c3e2921b293e21cc2948bd1051e2e9c6158b8f0706207c19b452981522624293d5590b6e303a286c54d273e20542268af089db1a6c2638bed078a156450c843900e227d490e867f2e9d136e2948c2c878f134426983eb078d1296be490e30ab2639a12dcb57094a2f3a10dc245048e18dc10d804d09020342106d5432b1213dc4e986910b96485c06c871f2772195c18c8893041a082c103825b10d2136a274c5b51381139e5cb84a51689136e40c881b0c662652252c5970921096e3af87630e3e096a248c125039d123646988d510e224bcb5e432b86564ee2245c7230ec1120e2b8849e88df0dfc345430186023112216c5bb27d9103e2dd84a484930dcc12440df8b7a037a1afd78306bd10362f884e687d31d4460c4217b042085a011c5ed00450b7e15180a8825b0314096425387060b7a027c04f04a50ece40491b686c316fc38a435f8aae29b21a3cb4711da2d62194c32904623e72194c973210d0c962da8a9f17c905fe608817f17ed0c7e6088c290faa30ba185c33b02a90c060548c4d1616314216bd86112dd0a9e80682a722290b263cd80d880ff2e0403f8be48577169c284850b09c60f4c3b742b9971e149c5c842b5a41a16d45a38b591abe2d6a156c945180909765ae8b4716962c2c5ac4243a41a2d745ab8b5116b21ecc0e042238aca159cbf441e585321c6c3848ba4839b0fa45cc41c3a886265a0e0c4b30e1214ca0d0cd8d176905865ad8b49197a2d6206bc0d70572312a099c5ad184d044e3da87fa822312cc5c340fd865255cc25d407f97c21f545ed405989d611da02ac1e503de42ccb2f8f74809f283c515400b801603fa012c6cd08d5002e15180a9001600943a3840c804b03fc005804f062e169c15180a9004a1d1c3cf85cd00aa01644fb96c720e2138c08884e917da0584286880f00760f4454c84770ec50156005804f062e0c2c2d382a3015200943a3879f072e173403f805520e2058c0e1816d2bfa160c0e095a32a421434403880f07a2120456e80fc80ab002c15180a90e8e1e7c027830b062e0e5cb798055305a045cb01982e80ab0a8c054800b0b9a1e7c0128747009e0c2c18b807f055a23ec5f682e7072e5bcc1a39543101e05b408b982f110240943ad8a8904ba05c402a407f8b4e0f4c08c91b90225013e15180a900161e7c09982d7009e04cc00582a3015200943a383970b9a05b41b796d900fe0d1cae94133854602a400585cd0e8e06842d3879f072e05b408b9615085a04cc16996f3204a5c64286405580aa32a2012c0ff054602a415a9615004a013e36a89f6804b002c2e682a3015224ec15a957909a6013c18b96cf0076005408b95a306de169c3cf80250b96036411197c50e520b542c49701204a122a012c0970976173426980031eda07340438024809f5854b678015022e1e7c1cb8a3b2db2090c4fb8347009e0aea15ac5cd02da002c151874701510ab63cf83970b92153465584e9007627dc2e7939e84d70dc4a64425f8b5217ea089c397001a2a44b778163068e0cf42bd816d02265f8c16a424d88024402121ca3b171228da0e6cbc5013e2fda02acc9b013e32ca012c5b5004a174c49e89a500a905c6797968882670dbc07480eb14421aea005c00b01fd02ce3d382b513cd01fe62f836f02660994135872110fe1e9c4ff400b816600540058511054602a403f95430fda02cc1b783970b9a611c126855d00760b9c1218157009e097c62f89e70dba1e9c34a8170816703fc0058511054602a403f95430b9a05b42f387ed072e0d941d28361182a02cc0ab9847049a0732059c5930a221fb415180a90b9a611c126855d05ce44ec1219105023a013c289920d318648342da893d127e25044938895016611ba126c4c70d0e1b741268e60839b0b9c12141c3864a5bba0e0c7250399068600a816c82e3065cba54133868e030c30140fdb08e182a06ec44d09d9022e1af8597029501fe07f82a3015206841b0807f0b9a022c0b696151e51022e0ab807f854602a40d0800b0a22173418f836f081e16acad1811700fe209c2e580d927724d7411180750e521cacae689c90fde2cf43c984aa80ff0c7cad182a301520684207800b0a220e5c2e687ed01ba41c4156824300fe27d419484d12252411428b90fe80ff0704045807e81bb002c28882a30152068418f840f0fda611c08b95a306de))) (q (ReplayFast.packedGroup 6 0x5adc07580e9159a22dc096c12b13ed03ce07892671786006c009809517ca2a345f08b8106ee2b3451c80f324221b844a880d704fe2d9a079cbe117ca03c45f194770f661de43fc8985134a462c5ed40f1803603ca06bc31115aa393ca3540a984320e44667895d04320e44667919b039620dc4b48244812b02542cb812d0b72555c054409581ae02545a240d782ca025405480f1036a16e40bf83812f4e239444d949f01ae1a2c62940d7812a02a40da817f2f4e239444d949f01e2006c47189a501ae312c1c0835100265e0c18088fd251a12bc62341b581e20254054801b18aa355c2cb949f0b6e375a078c12d01e205fc1c085b9012a1a2c5d4417f812a2e62078c0f10dc6539c00d80132a6202540548b9905662ea2096c01b1756025604a80a9025a16e490685d3127a24fc4d2889b27fa527c5a8412d82ca04b404a80a9241a05fc4d489b1113621d4a4f97a7169505fe1c393fd039a329c5a8412d825a02542dc80a902fe06d43e281d70ba616543748be483af03c409641b582fe006c00998c30bae16540788be503e213b45e58273057105fe49e8949134a21d49fe97a717b504b60bf8095070e006c906812d282d05fe0b2801b012a0e1c054812d14fe26bc4d8890d10ea5e9c5ed8e1f17c104b638d8298812b02a404a812d0267165400d86f52aae2d72096c165012a006c5f386f508dd043600d831f0f8a2e4a078c01b1972004a04ac09501e2006c0548c2f16ba48340a9949f1852226c49f914d182103c60b2809581520254906810c812b006c00980a9185e2f9c1bf8351093a23a44868095000605fc94688fd04410256054849d11d2243447188cd11ca0dfc1bb801b0026630c2eb85650ace304411084af0dda5e0c5fb8c2d179602540da8b9317aa5fa41c980f0821b006c5ae8b3917cd008e2ca85b910d9006e00d80232a8602a2011c00b004501565e98e19178d008e00d8bbb00aa008c0968373059e03fc0668219277203643b9810c8047008c00d828116f9008e011801b175d04b600d80a881fb0e6c2e588270fa218d49cf854d089a4bb432c929c8037006c02a407f825a028cbeb401b80365ba403f80fd2a862a4cac493b900061eac2da8663056903f615d801b0b9601fc41380ff01fa000c26f939f0a9a113c12d40fd80fe04cc15d801b01fe16542e583510546008c2e698c3127e25048a98895106620d43bc86c129ce075c111957301fa49fc2699083054e29f4c7842bb82665ba403f8c2705022e42099c01b2dd201fc3e281332a8656249dc87ab05660ad67478ba917a66314a52828482671f1403f8133056716542da835101fe630caf280cd0d1624fc080832d1192454c15497c3106904ceb7485cb00fe03fcaf281330bae25044a4889510ea075cc62837f175101fe03f8a93003501fe2e5802300fe0acca348be08567006cb7480230006172ca2493b90f562e645e182b30649088e16484a502a23504ab9858909a6615a03fc22300465ba400185b501fe1ce45f2807f17b60d7425995070d825632111c0230e72539c011801b2dd2000c07f80cd0e7216d42e68be517322f6c2ca835d0e1a12cc8a69507127a24fc360891122a65f2441984450ef2127c25283d90445098e0758c4e84470f145eb401b804617340b696e9003503c614680f08037015400d82b505764ee490d80ff04c60b7c2e58595104e173426f939f089e096c2a58a4126ba03ac111877915062f42131c2df01fe16bc00285cb06ba165407f82a3104e486c9cf8263089e0e7c4fe853111ca23a43609153121a175c41984a70ef2123c4c591b88577172c15a801b06ba165402a80ff104e173400185b5318624f449f8941124e454c44a883510661b043bc82df08de2e9c9dc87ab0b5e075c255858f09ae138c28e811d0ede0aec06495ef0ab90b7e0118be2856b006cb0d8988803730ac07f805505be0ad400d93b924361eac5e9828f06fa385447188e7119a21bc17087f9023a1de49ae80eb01d2088e26f85311ab5006e002921b17a60a3c1be8e1511ca303c1a885b700362e441118ba885bf015416f93b90006172c41382f301b21ca4395838f076304cc2eb438f8f5616d407f85af0b9a24f44a08927112a21bc0eb87f92bca1de4255858f167a135c27183d10a3a142c08e855d0ede03241e4971d233e1092179c0ff00aa0b7c9dc87ab0006172c15a882700420bcc2eb83b103e22e441c78e1504fa2f4c5bb87dd0fc61b74ac9438f81fe000c2da88270b9617349dc87ab05e6174c2b083b111c6239c493889510de119c0eb87f917a61de43ee87e309561b74b0342f38b6a03fc2d785cd127a2504493889510de075c3fc87790956163c26b84e30a3a047415d876f0aba131c1e442df856a01545d4835101fe0dfc94681f102662f2c37442b580462f9212dc5c7104e4e7c29898e704b64712131c37f3049096e080877908c90156c16802380aa0b7c002825b00461d1c179425b9cae0bca011c02304b60b7c02a81a10b9608640028367071e209c00185b5056a0594433990901b2297437d980b100a098c75985d502e224fc64c919118610ad60b2805504b60b7c01181a106ce0ad2179c36700ea08644b18827277239ac52e42b5800a000c2da86fb0baa24fc5df919105690b7e16f800b04b6008c5dd828b96fa1c445df425b8b9605f42e582a300aa) (q (ReplayFast.packedGroup 6 0x309c3838c03185e2efc60782252436000a0b7cb5b16b22d1c3bf817f032e31ec2cc816f2c85065e3668b4e82ff0d3c418816f933a21bc3fe416196960c4400592610092013419f882302c21a8c0b785550a16465c3d4416f8b86281c2cf972682c34984024804d300a02c438380db0d324ed48ca84cf02de486c0019537113224440b08cc7021235b42078d6e82c3369c6b48da5044a368a054c04b047a06fc3d1980504121a54bd987210722551c540804b047a0db41b3834f0f46028c05881bf0c324984a7d804d009208243aa869f276a02a40b0816f17c605fcba68d6882ff331c44481091ada12a46b5416f9ae224b46d4416182c2319a054c0a9169a05864448147969e12a45a840a981522f0408481612326051a0b0c109198e37748bd8dde815302a40a9889b1a19054eba88bbe81530e040dd404b8f46028c10c81530152091402580d081531bac0544153af661e8c0df821901462bacbd5926129f625b40c88133a596188c104412d84325f448c140c38f4e0a54184819701860b4c1a783b4822b44dc7e1913a8223188c96540ff905220ac30540f190064ee206bc27904ee2f82065c0cb019f0e649db40cb9ca6519a062c62903e9027e19c90728133357411782311f2d02561cc8edf0fca34c2045c6930116444420390ea8117102cc414053800a2f7c5c582731745008600280211841008e1978ba880432a0c5e6401f9616307a00dc0051841004e0d584da80172f7c002c00b018a00841b1882d0b2e008c2dc8053003e001404a801b16fa004c2d380990006174c231893f0d82226c8a9876903c6022c3808bbd016204043bc948b2e3a2eb41e9812d2d6d026600f80c5004600840298b7d06c6165c149954480430084065801f02a62efa029c021019e06d406b801f0042032c04a82170f8a014c04f86f10132359a06bc0cf0042032c04a8217003e006c0da8d86819f001400f8021019602543e2801b18ba004c04f86f10132315a065c0c50042032c416801f177606d414540cb803e2efc01097f50b52209401185b9018a165c00f8bbb177a522c5d685d3127a2444065800309be5adc2e4858f034203c45da40cb803e1ecc0e08bb48047007c01140c5803e00145a3401f81ae16e4aac80d70b72032c0628005022216541ae84630ba61b0449f915310661de408a87c5000603fc26f85a702661534b6498df156249fc028811b003e033c0b08385122654fa0b0c329187904ce0028160822b032c06280d7022216542dc85d3127a269400293eb1691035e065800502660452062c0cb018a05fc0b780d6836b02543e283670b6655120bfc5970a4e05fc00d974d185905fe2dc9556822b006c61740c5804204540da835d01960314231817f0b2a16e436085d3127e454c1878005012a006c242801305d248645a88003169a0b9c1ec90c082ff1b040bf41b5822a165406285b90ba624fc8a98005068d05fe00d80130132025208ac0cb022300145ad40d79a66000a04cce230131032e06585b901ae0084aac97f5000a483474b40d7819616e4aac80d681e3036c22280f081af0084bfa80cb0b7216a44128005241a174c0a9893d16ae244406b800309be1724b5b858f16a2036c22284b301e31c2425140d7800a006c12140cb818a006c01086a502a60882062c00500362d7204cc39104320d9c8d4834d0196031414d89f71d5a00a2010d82d000b035c04c8021070216e4002800b0d162efa06bc01b002632e4002800b01e2035c5be40f1800a002c5dd82810041035e002800b17760264010801b002602545468bbf176a16545724099800a002c011c01b17810086002800b0dc9001606b80210b720e0434580d700425e9c474890d11c6269404a801b002605ec002802306a2026461584ed03e2175a04cc5b928661eac1c08099251a000c0bf81f08043001400d8013012a035c010811101e2000c26f859506a21bd42368c2d0a9a52a471d8bd481e316541a880950036630c53c894910ea03c4c498c2d0f162de2088c01b004630ba086c3971436072c8c38bb70609008e00d80131972001606b8111021a0454002802282ff17244ef800680475e9c474890d11ca454c2dc83512e120e0400d8013184e165401194ad2c8617542a286c10ef2129c5ee84ba800b035cbd388e3134a5cb4002417b81d25c5a002c00502f504360888511021a0456088801b002602544128acd072e17249cf844f288a284423d82628223035c00185b5022a0e04bd3868b11d224341d880d7000604542da97a711c62694a1987ab11d224342eb8b0b24ce0d44b84801b00260254a988111179e54c400d8545171a032413e8b728223006c00997a711c62694b9681111792303413f80c9246d045600d81151852035c00d8c2f056603ca08ac0d70036004ca988c2901e70a045c940f1ac96006c5ea40d782ca035c1ae859501e216e42e9893f22a620cc3bc84630d82025400d801301e6008401185af00162f8c5c084ed022a05fc001854d2d92137c282927f13160ca20bfd2670f162f0a08acbd717022d9c9ee8097010e060c79b40f381ae0d7407884630d82006c009809517c21b3cac68b8081af2f9400d8013197203ca064c3910b5e06fc06b97d50192045418540f381e203cc0bf801b00262f945e1800306ee097c5f194770ef239c20bfc0f30036004c04a8be50006) (ReplayFast.packedGroup 6 0x5fc0018c0b0b7e08844508c248443137c3cb83792a46260a0bfcbcf02de032c61380f9185204943e1817f184a50fc0b38bbb02f22d5a0bfc16f02d22f8407c8c29159e086a0a2cbcf171a05bc0b48be117fe059c5ab80f918520e1441080cb184e24ec2b78bba81f3039c0b780cb184e168c41285c502fa29dc1cd885510ae181c27e81670cae539cc8b87291646218496b89830a161414c73832b01f22cf408d86f3079e133a073c16f0196309c2d188250b8a155c2aa8549184a000c0b48be1028a04740928bcf0726059c0b18b570bc604fc567893b18522eec42a88570c0e04249da8b8d02fe2ffc06a88230b36249405c80e701c6228c7148f8d09ae13ac7c785150af2115c7c5417f8fba1f8c2f985e92ee649f428c414582de155c61280cb184e15240b48be1000617140a28bcf0726059c5ab8acf1852215427e87ab177605e60bc855f039d05160b7821b02de155c61280cb184e15240b48be10006168c5678c290c0e24ec5c685f51775032e0b7821b02fe239406586d31775032e0bf88e522a6226c0658b8d04422d5c2ce8ab8819705fc4728145184a05bc1b680cb179e059c1778b56819705bc065821b82ce2d5a065c21b17c20df41b6817f11ca454c44d88e3134a0514612816f0b8a00b4a9b86c10162091c0ce859f13c2000c9f58c290736032c42a88570f9e0bda110c16702dd05fe0a28c2504362f840b7817f18522944125417f843621e45f0414584362f840b787f502ce2d5c0bf8223179e0514001823b05823434614414582de086c5f0816716ae2b3c614961b02de059c5ab821b17c22b3c61488270466047411088e511360514b4a422184462f3c10d8be102de1fd40b3817f06ae0e7c11e837f04c22e920a2c16f046604741118bcf02ce2d5c10d8be1159e30a441381450ef21fd40bf8101044208f61c994e70ba2645a119c16f04462f3c0b38b5704362f845678c29104e05143bc87f502fe2b9c0808221171a216c5ff8c0b0466249c565423382de16ec216851d17e2135c2aa970e844705bc10d8be102ce2d5c2ce835706fa039454188e311ca239c3be892711360b0444a96950006041c3dc8125103a04ecbed864100ba079c938842d18150886413819b305e12e20a2c21b17c21fd40a2944f02fe1cdc3d5837f174a1e0c1309916843705a40b7407ba6f64d7429d807b25c2569a10bc309052a0e4c1b680ab2c42587c3c68951046628d20e1c1c3126908163d98c9483fb156c262837883eb059c5a141f18a920ef20f4c34900020b320f1c19702a6499c05141d782de006c3668160839b23944739153112a04e408095e5144a058470c801a838b0d9cb1641c1803619e409941bb8d9a19e20dbc8111d921d143a6913c8357101c0d54005800a2c020dac005098106ae00294f8834300145004197800a2f320c9c0051745064600284bc82df001460e4161800a2ff20afc0050985054e0028bb8828f00145c54133800a2d52095c00516e1048e0028c088223001460f40a3800a308a04ac0051b8d02360028bee80cf2cc435a8a5480971554285402b83d607a470d401f844e076c0df97b3003e012c01583f7012a04ac0888067048e082476692cb0c5610cc214841d0be20f1c9658ecd0c561acc88290b324b622944778bfb2a2e3fe49b5908a80cf00ac09587a32f6606fc00f804b011a04b4033819302461adc05189f6824703a450d4111af6606fc00f804b005604b4033833b07223b8c088824703fe49d417e812302623f0a095c7a32f66208c00f804b025a0cfc0df802b011a02544fb84d101f2128204ac1bf2f66007c025802b011a04b4033837306ce0cfc3d1882301d227dc50d86b7012a04ac0c980a301f2039e0af8fc902d90256bd9801f009604b40df802b011a1e8c0748a1b0d6e195c19d955106e60d9c10181fd048e4b2c8ec862d012a304c2aa816c811b0644046812a80cf1e8c0df83110d42081c56a402b803e5ecc02587a30056019c3278ee315aa1a8a033c01f00965ecc096802b0f4606fc033823f038a33c2033c01f048e47ac0c9804b2f6604b4015837306ce08648ba87a30722019cb50809080cf0cfc41181bf04160c440b6815f01d227dc50d86b724f6028c07c80e331d100ae07387a32f66007c02582270322091c0df92cb0c460824021862d0c1a18ac3598ecd00564ed40ed824f05b2055c0338133028e41dc91488a50e6a42940db93c100ca40e20a3c8dd078223bc39a814724b6418a0a3c14720b64a548114147a012441ca8c907a8267122491488a511561cd48f4813307f210141e1845d1f5904ce09990dd20724a5484f413387fe4b148514067a10648a4452873500ce051c96281332141051e81f90f9252a429a099d2c507f642aa033c8dd2076428403390d8825704cc12340e78096133a051c65701ce04ac50387e88097007c10c97b30f4606fc1c88a812a8e1c84025895d01fe0a746678a7306ce028a054c1471699028e41180ff02ae05b40af86b70b3e2cf2025c6eb2fa5007e02582490cda012c73e87a30146286c0df8391015e012c35f80a90006059c002800b1846007c5dc40a980961e8c0758ac280971e8cbd9804b06ce0db411e81bf300a0824102991d015205841888665069e02c40b781532a6e228c4d1817f15162eccba68c0082ff086c5dd4153af66054c44d88e50d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc013802b019604440e096952c261b0436781d7113a1de40a3889510de02dc0cb95fb000619c403f808d09a6306c53387ab15bd026609980270222054c04c974d0035026671e802b8056065c05180cb004e044409985e702a602640c981230e12034c00185c92d6e097c26f81eb01d2006c095882506d616a42c791b70d6a114c37c815d84fe051a069c939135226ac8a9886f22f65d8c00d877906d65da204cc133004e00ac0cb85e702a6032c08880a3054e50b44d4915322f6006c2d4836b135621bc385824f02120e3441f87330ef2407cbb180032d6e3b64bb9811a8057028c15380cb004e044409987b5070a21244d489ab135a226c464915310de21c401580031836023404c87790fbe252c0a987a50035026626f81230e12172415396f70a9605842cd8a8b088e12b400d849f0b520f5c284877502020c9c0a5402b81460a9c1c281110f6a21244d5886f11a20b6406585110fda144405183850f6a0b640f193e92c8e27cc09283650c3a2b6414681ad0ef204ac3328313041640d48f982d0804f05b401580d3013204cc0cc815302ba028c153874703260c541c680cb032e070c00185c90246077400d9531004e0584268812b03a208fa0eec74703260c541b3859d06c650b48c689a902c2454ca05883306921de428641c38e8e064c38583152df626a4bfa9623003505763a38193062a065c0ae886709ee000c0958125035e40ac8e9966d010e42642ac808c8333026401580d3032e04cc065820d02120a3c2ce97472f7a22644d288cd0332000c09293e303861b7c17180a303be219c09541c38f561f0c9dc80a283330574091973f014500ae0698197013204cc39c82b50b3a05b41c68e111aa2054c095828f2e8e5ef444c802b119a064ca0481990f56047409297a3000506063b386af0f823672069c16d182e0266069809900365fdc0c0409981a6026406581470266070c0c9958901460a9c90f942c83ab5cb409141c3828e026406580d3105a04cc0ee80a3024624d44cb89a52e5a462c00587ab04fe5d7409540d3813204cc0a3819701a6054c0c080cb0246075405181c3041b5fd400d41d58196048c1dd816102ba2a1c001801b0b3a12420c0c0990302051a06ec37b06fa03720c0c0cb0502002a0add3eb00050376708800a81a719dc0b6409982da051c10680a3026604fc1c680990f56034c187818102a607543c5869d2efa009c0c9881310320cec19f801b070e13bca3982ff02c2071c0ad80dd10a107560a9830f028e04ac0ea97f7003507562ce81832f7a0a3417f811d039d0606187838d0e8e0d948fb93872efa01e40ea879f2d4d034e1c68e11028e02640cb81330e7209242ce87ab02a6034c668812a81a70c6434e829d102502660a3820d01460a9c39c8133048a064c3a38153013209240cb859d070a0a3c668812b06321b4c0c040998e8e054c0848147027e0c3c3c597f70256006c0c180d30b3a5ef47f9906d06660cb44c587d70f9a08d404c86dd02c109161c68147041a028c1538133070e0aec0138e110036054cba38899134a091442642bb8576051a106d54302da064c10682bb84e204aa15cd3fd0245091638d812280ef01dc7e740258b3200944708e188437167410d41c58b96209cbe2858f0ef21e9c3c9844d13e6182c00187e115bd06064d488cf22fd00ae10c838b06ce06041228e77038a0fa4bd58aeb2dde6014015834d097e177a15ac24900360ad40b642b38016028c00282b2856b002ca3b87792dd2065c1be82b528fa001215ad6e901460a9ca269433022226c4b1f8875318a054a159c221054f16fc091429d8ef20a22124c01b12760922144d1a70fbd0926065982106d6065c0b0816502a604cc147810906b6166cbb598c084870aa4144813683df0e6450386da83d70e4418681eb06760e920f5c157061a55420eec16d2b12179c9dc8133003604440a987ab3005069610186aa834760ec12182491eb9034e0ed8227034a4f249e69285034607ac1188f8880b7034c0ee805a83d7433c0f581ef20d601147a5429b82c202e4099429388ba3f4c340815e8517376c4c1805122a9098e2e4891e84bf5d34699811083c30d4c0f0839e84b7002c0c98277025509362ce80b90435092e8278f79026a4062124c3ff1edd090e205824c847f12b484b423d86da0e9a11dc2d5052a0c82119c32116560c8a111c5a3074105fe0bf8e070e7a182210dc6cd19862a2a0bfce0702fe101c1fc8f5e82ff3d5420090dc82f350fc2a885a309be2762033c5a30a92137c4f281c900ce255a0b7c5c30686086410e8479276d05169ef8a6a81f31ecc11040e7824a05e2065c16f0196309c0b48be101ce0dd4a648c25028a03e46148381073e238c4d29411000605fc5e787b5044216fc605414582de05a45f083550435039e07c8c2902de032c61380e702d22f841c0814502ce2d5c0bf80030b7a2b3c61287972eea532419d8223046621343d588150622645a119c0f918521c1c0f2816f0196309c0a2816716ae05a45f080f9185205fc0018acf184a532419e8393288e645a111c16f0196309c0b38b8d1352226c492827d04e62ffc5b98ba52ef21b84206831112c108861c0962a82ff05bc0b38b5702d22f8407c8c290262288c3d58c0b0d4e16fcc324145971a05bc0658c2701ce05a45f0835301f230a42e28bcf028a) (q (ReplayFast.packedGroup 6 0x5c24110858f0e0e1eac14082b502625adc2a3800701d603a49478683159a0432014c01b00b6002c0b680a3070204640a38153004e0d4426f818f03c205840978129026205ec01482b3116e0f4c2a691c4831f137c01385ab0036016c005816d01460e0408c814702a60d441cf81e111c605844d281232e5a16fc52380cb28661c1c3d583970b925b0c0bd97fb000e151c07588b70a9a098c8f191d5000a1adcb85815482db04640a3805b00160a04aa180ca8233016c0294095add2009a046c095011a2f5a083d3952f8903be1c2944c817f04c455296b6811b05a4046409d89be4c6204ac095013a468a04ac08d023202545f9809d073a0d545cd837f01de2fd4175827317622e0c05f984281df02745cd808d019650041398b82812b02342ab809517e202741ce89d301de041c74840ef811a02545288bc501de05b45f8809d1526000c09293b90f5600745a68d2917ea2fa45d885991a8d03be0468095013a063c6a2855701dd063e1d4808c812b02545fb41818b86124a05fc11b031e34945e2409d812a2fdc0468b2d013a089c8b0409d849e0254046839717062fdc0b38827165a032c07d8b4d18ea2fd409f881f03022ec4130965b178a0a341be8ab511c6239446c889b22a654dcb4a8e1929ea00d404e86c32e9202fa0c0c09517ee0234542974d06fa2fcc5288bc4815f178c1959104812b02540578381011a06045c18beb0b7e21244d28acb023106060468beb02ce02bc5c1809504e62e6c2df89e30f562d340ae8a8f178a2ec43c1827d16d1025604a8bf482fb1bc453241278582000a08dc309075d02be04a808d17ea02bc5478118815f02bc04a8bf5011a05b427a8b4c815f2ec404a8bf506ae023400185bd01a62fcc08c809517ea00ec4f1815d178a098410b8b9b04ee2da204ac08d02ce0e045a6811b015e4a6c35381f311c6287404a40af811a02bca008bf0823754c45a6808d22c200742648bf314c62b3c00140af85062da41c080af02da2d3435388e3134a504c08d8b4d2a620e0435388e3134a504c47291531136374ca9b969529ea252c05881010d821de4ab48a8f1ae902be0468119015e2fd41c08be90d9a00b2057c08d024e2fcc0578bc502da2d341aa971517d505b60b3808c815f023409391a302322fcc0df839107022b3c353800311c604c44d280af282635d46888dc482bb0e041ab8a85005a1cdc590822103025c22099d139225a1fdc89d4095812a26945a6855f0b3a37340998dcf024e50cc6e587ab0f661ed400181f1178904ce5a6859d1b9a164449d8d730c0e4a6c6a14127a84e00748b0411b8502343a08cc1671699041e18b98428207155c28540438afa638a00ec82d0e72007415a81690232041c4168739003a0ad4a00943f0b46040c18d869d0f2e2bb4830883f2506049c0bc835f0aae2a9c9e884e109c6197c099850b2776046c0218208826749fcbf64127905a1ce400e82b50b460f7a08cc82d0e7200740b382b4820f041c4168739003a0ad43cb85572eea1d5c40d4107905a1ce400e82b50b4647f44168739003a155c15a401d803a5fd40834103905a1ce408182b52fee041ea3e816c8207253c2d1855723f903e6a2298d920c205b2077cb332a55036e72c84ce803b155c00e40d38b7a03e2059c74d227d0266c9283d480f301e4b7682f92406512a03fc63112a613c422683d480b70594013402b8572028a013c16d071a01fc01391bb028d009e099805b004e0444015974d02a500ae113807f0056006cc10829b01aa3e9203fc05b02a600ac39c8027022204cc1d1974d00360ad4c10830d02565e4c0a380d52ff20a6c19a405b80560e34013811100b601fc2e59543241e04140c9871f013213dc0958197035e09c40a380b30bfa000c09286ad205e199405bd1d302e102ce375819d0f4e4fd204cc365052a0c1cb69814080ff016c1b2838d00fe026414a8307147a3f2ca1e96d3249607a407781270f2600a43058195008a072c09596970ca247da04cc07f2d8a04cc0158739056a028c0138111054e065c9f389a922a653d436083630b3a20cc3bc89b1070a01fc410805b06ca04fc04c82d527ea0a340a3822b11bd0266189813329ea1b041b1859d10661de402d838d00020af4069821f028e4094a2081612a265c7203fc0a3071a009c0c98387057226ac4d688d1117a01fc1838313032e001409581af13965024b23811d0666000cb6180db02461c6c12c407f8326009c08880a3057226ac46889a922a6226c4d8838710420d94099813f013216741b19695281620cc0838103051a0a543be877b11be065c0028213042a094a02dc3650266040402d80a300fe59a40c982b91352226cb4a80999276006a03fc05b01460a9c080802b0e72009c0998307032e001415a838531d9016e0159543020a4ee409596c105864b4c02d81192b7500ae01585cb02fa0264099802b01960e3400d80b700fe1b04b1280b1104e5b04189917102ba04aa03fc199026600ac04c801b00fe040405b8365104e032c1c680d90e565b04189812b01664fd40ae40b38f2602ca0ccc1330056026400d807f020202dc1b288270196034c0a386cf10b658940b080b12cba0c4c16280d9204a467cb8e40d3acb60ac4b6240b78196064c05b80d3031e09e409540d386ca589c1b2838d2c4256ca05bc19304ea051a03fc01b0132) (ReplayFast.packedGroup 6 0x104c27d809907e5077e1aa83531685077689681112231075e8789119029a3dd20eac10f0ff5074603a8030839b02bc87f41cb9eea070409e912c838b3db409590fe81671d2c05941c388e213ca0e0d0ff0bc64412074c3110f4603a40df8ad52f22081c34683ea836f132c00240eb8e9603aa0d9d37b0eaa09a20d7cfb51f4e04a47d541ad882a1c7c30241ab82ce00120d2c0431369068e044853902fd06864ee82db0a1d0676920817a8333199c3db87fa832f239416081f4832b40cc85f85172195064e0b480048323156c658418f812e3d8a0c6c6593145060e0c688568073167c01c407f8b8201fca0640d796ce035c5cc408987ee02220bfc3f70cf905ee1fb819082bf0fdc0af417987ee0f020b6c3f7077d05961fb83e2811b0fdc1f04085810a02320b0c40901190556258808c82a712a4046414d880e02320a3c4050119020e041808c827b100c046413788020232097c3ff011904ae1fe808c82530fec046412387f2023208cc3db01190446205808c821f19cc046410d86b65cea043d1dd010d03f6202829281df51f40bc40eb806606aa051c5a9014501ee20d807a818b195406240e98bfe1032071c4fd0009037607f8a34819b189c34240198032162a03fc59f0b82288c26f91550cba141c8ef800d00fd032695784df1da5024e4078092818310d40d240ad845e186c1288287118222fc4b287350831029605280ca814f1d740db80ca80fb198403e89be814b079414c870d1755028e3c7959c8117022c221808c812b12dc0464093886e0692043d315263a099203ac3d90119016e23a80e280a7004c001402b80563e6c1178fae805708b4118907c80534fec084813c804f021c04640258882068c046402188ee491a00ac43d02fe0232005d871011900160138005002a00840058002804300a4549802080170084b0d800a8037292470c400b804e0594013800500521e7c08b95a3032e049406e8021004a006c1b7800b06ae0e7c1cd88e3119a0b8414696d905aa0c5c53e80a52c0500a6012801b032e044402d800b06fa0d5c1cf88e311ce249c44a886f005200ac00187b9024a57ec09d87fb005e52fc018c5210ad2147a015c05b004a006c00280290056009c360800b032e0df41ab839f11ce21bc47291530b56568c088802109be255c053803102c2114ca2086bd028e0adc14b825a8063568c2d584df12ae029c08b9615038900a602d800b032e0df4012801b06ae009c002839f11ca454c471892702225fc42af85610b320584abd814704e6064c002802708ce00a2015c0cb0036001401386cf03ae55ec0a3402180b600840a380a3004a006c0058357054e065c1c28005004e014c11081e10f860584014c2110005008605180210196009400d800b032e2ad40028027052e064c47189a5005500860058021004a006c0058ab5032d009649d80048043238c4d281d4800b009c002810f0042028c15380292aa6016c005815306a2048cb8487070e36064c10c86c6800b016c005802101460e04002802902a60d441cf88e3134a009400d87c70191009602d800b02a6009c1a8802101460e042d58029073e23948a982a72e1257940b080050b325e94b2180cb0ef25b2400181e3015a048c38d819280430014013802906e6016c00581532992172c00d80210326127447188e5119a454c01295e502c25e9406584512892000c9dc8337032d009602d800b02a6009c01483730736172c0108193093a239c44a88e522a6232447180052992006c413803102c25e9406584512892274c00185f1004900c60c9802706e60e6ca64801b01fa000c9dc88270f921f4c012c101119a016c005837f103e009c1b9822702a60d440d08197277e0a3c4fd8125069a0eb4154878105ba04dc1078243036600c4152809311490086013802906e6172c00294c90036554c2d5805b0016054c1a883e50246032c01095a7004a043c0a889f70ede047403a8e51032e0734b254075804e0dcc0964025804e0dccaf2815502c202c4012402186e601d42e588270b561f243e9975f277e163caf2814d02a9001601380292aa60dcc002801b004216640b095e5021e0254413839b0b9603040c9821913ee2a82060c0290222001400d8027004216640b095e50202016c00580cd02a61dfc1a8849d11ca23248a982af2f8648ba04ac0270052001400d80210b320584af2810f00b6002c2af81112aa6054c1a880a30566034cb84800302461724098871b0ede064a010c111000a009c2d5801b02a61dfc02d800b2c86268c43a802700520dccbd38cad0042127405181010326172c0aa80c100e900160888027024603a40cb8095014651dc00282a70ef203ba074c11101d6032c02d800b004e043400180e9012a028a074c38128ee1de4074410d80b6002c0a983512436460405140eb804e5aa401440e98b7a1ecca2640c983aa032a014c05b0016054c1a8816d01460e041cf88e522a600a400185bd04421eac069811103c604640a380e901920584a20801b003a032c0ab827f267e04aa064c027028e016c00580c904fa04aa074c05b0016054c013835102da028c01480030b7a08843d580d30222078c1c08119028e384c09582810306032c00e801b03c205849ee84ed011a025c0438f368053016c005816d014604640a38153004e0d44014882d104a16c426f82a70b92))) (q (ReplayFast.packedGroup 6 0x238c47287790d82185c05893b9119a249c44d87ab05c20b8cb4a8291020209640658afb04921b0cab4897b03622daa12cc0050b862a740e88bf8831f144400285c314a23004ba68bb304a62a745fc832b00ea43040c7830916d5094e0028a5118025d345d9882701960a045c2826104f62e72124c281170a16741b1812506fa1ee45418ae7005a62ac40e877902021b0405886752ad22daa122c2810195090e0b38b4e82ff1d0431d815f123605fa11fcb750f662de2112cc0d0f6630420c7c1db004e063a0f7d12d319644120cbc2c12e85039e0c98b81015e000c00280e71722607c0f78b930702065c1cf41ef800a486c5bf81972c95039e0c980af000606ac5c0893b16fa001453181df168604240338b930702344455f8b850abe1324b8480cb0e122e1a057c0af03262e02061c3ab00821aaa057c005047e170c5c782251722607c0738b7d0a22059c5a180c3165a4ee454e8b7b170e1eac03a837f015e073640e802d0cca1b043b140c3972200140b38b430b3a032c0e689a1134621cc43a80e504f60a0c5bf8b7b16be1e0c0df80c30fba1f8c0f741cd81962d0c5c88511000a252ca7a87790d822bec5c3832b1c1601d40aa81cc847f08fc5c7422581ce2df45c7800506e208945bf860f047f2e4c0028167159e2d0a112cb8f01ce2df41128b93286a26c443a81ab01ca2d0a112c39b01c5039e002816701cd031e1be80c681cf2e3c5a1822516fe1ee4073422596862e3cba68b91159e2e4c0d480050b8618141ce80cb0e0e539c5c385f3044a2e12116d401003a53c2115cb5f01722d020a8cc0316b602e45c8406d80da054210fd0f1219a441409482032259061e30a818681d303a400f421780ea44020e2d0f1048a3dd20b5c0d70506032a0a8c59f01222a442a48e8880b706e495f808c8093071487440418082016c02490c8808305ac02d8ee30d2a032c0a8873f21aa465402092ee82d7001434a80cb02a21a6434b816b244a178c0fcc73f226d05ae00285e3000a05a431186250d321a54267862729ce3b6c020c1f90d3201049138695000a05ac99780050c4a016c31386972ec2260cae641f9800a178c34c81f923aa189c0c541f98d2a17b402d86970d32293a0f2c5e32199075e2f1818b980e09145fd415180b6188c869405b80b6188c11581d703f2090c857405b83b61a6431286230c52080c0eb8217047e08acc65938f043e17b48ef80170c1a09240a8913120a2425478685010a564524310822d026a3ef480d805b25b9054611f81db0c1a1a6431186290406085c115938f043e07942f691df049200cc1e188ef11f21cd443583030c96452428090870c3e53740c590111f6e0a8c0a880188343192c0d042499e6a3cac7b8803f0a0245244ee88b1236a0f0a115c1d7045608be2f18004845708bc11f81d7040618a430681db1e6e00fc4ad88ab23d208ac1e1422f8c52423c0fc90b303ae085c34a85ef045e0b9489b807b2a4907960eb821726f63f9c34b869903ae085c12481e503f24a5c9bd86290c1a178c2ae8fd91fb63f14297822f046e3fba124d37b0c463faa0f2c23f03ae085c9bd82030c52188c30681db1e3e0794790423f8c4e075c11acbfb0009085e002862703ae2fec11a82170d3208fc122c12b220908fe10186290c4618340ed823f1e623d840f2c03f03c9090e2f18235846a075a11fc1d703f2080c34a8699048608fc79e821709a5090e47781d70c521a5434c860d043e090c01f83c28487080c9c08f32847f076c03487352782191c12782030d2a4bbc7c0422b8d2a1a64c80421f88aa1a540eb8699099d085e2f181d6833f01a40cf41e5933222ac8f482170785075e0f281d6842f087c00241d78406189c34c81d6840f43847b2812b21ed079611f86290092420c0ed82030c4e079434c8623042e26644528735040d085e10b90e4840f07e410180490c4e1a5434c81db04561a6434a80490c4e07e40ed8207214204ac853420794ae081c977824f278243fa103c20721cd08ae7a88f5b1e7608ac9e0824f25dd08fe94b86993196140411dca23000908d634a96f0846314d49ff422397c62e9c13d80ca843f11540fc8203009218a431186950d321a5c0ed84cf2106087c1138e231dc6545c45287350446167c118822b25de2c6400f836706da0c72118c5ef0bda632c8ef938f002e114c29292dd1d6908ae1158f5b1e764ab47b5422b8256081c52b90a6843f115426786270c46189410f906108aa2bea10fc2171306632a10bd0fb02563da20b5c7bd019e4bba024c6950092032a083c14d1efd012634c8155012a2fe434c821702aa129c31386230c4a1a5c74a848f020e2f6c0aa8c0d06ae00140aa89831a82632c001804901a607ccb718c10820f1a6434b81550c46189c2538005181a257c227848f1d2a3b8410b803b0c4a05ac5a8974d176a0c4c5748106842f001434c81550c4618948308c0e842b1a1427981e38bda078c00b91de8427493c04442118b4a0322107c23b0645082e1058f4d219204dc08890c125b24342106c20f041a05340a38f48841f42e47a38161218908367a281112175082e7a690bd029a4322103c12b029a43f20fad3ff268e4f1c8c341f383e6048c09b8f5883e73d8c0a690de83d74d1c9ff885883d343b40b0912a83cb420cc5d803f1ea1078e2f783d108a5060e0c1885483c3) (q (ReplayFast.packedGroup 6 0x2cc66a8c3719a62b3c651421582fa40920fdc277012e0ce40f481f583f60b940fa81371ef107ee88f90ff027a3db20f4c27d04ee269c28093c708e507860b4827d09f613e413b827923d6074c1918321041e24ec11e836f0006078406a8097005a07a41db8f791eda269c0fac12f05c907a61158f1c83c3009c5bb802d015e216c5a0416989f613e413b809704f21aac31386a90bee193c0b491eb04160c8c190893b047a1c0c3af41d384ee09e404b820a82d309e413b8097041609dc13c86270d52193c355990d204a1d7c27c84fb09d6083c19f822108ed04a687490df025e43ca083c12921fd020e041808502d100ae123802b01cd02660e180cc8107020c04281072245021611791328107020c04290f5013244ac6df904d09f604d480b4099a1ea026404181e13196074c23881f08133020c0f090f5001f117c13f82150132003c00691df0d0617b4278828a83c33c047608627167d06e6475861e810b020c7ab8f770c4e194c042951d07a902161218e1d319609fc13e81d308e2096a041c0831eae02147b8411f848611c4118408584fa0212070c7f7023d02164d38f41045e3da413c84f91efa29347908dbf0a024d1c79591491ef60b6c3fb82570936367c0fa8d528107020c088822f2245020e0dc8083010a044488980e104fe3bcc8ea90af03c2085404c9011001e003409a868304b247bc82341e184fe144408891131de6009c121847104c6163c29a80cb0a6e45240879047034204d43b390110a0644c2070c9a7215e19049e3845f149a4d1c82384811fc644bc7db8257013603820dcc1110cca07a411790e4825701c402381e0806f440c0958f73012e4ddc0fd820103b643bc858908d00d2193401b88a50e6a0c0c0dc8fe5049e3af201bc09703b600dca8b8fb9044e5c92095d103004e04ac09b90ef2196445c9cc80cd29863ee48099135026a41249008157216222cc7f242d385a61cb2172d10902223d8a0ded1191eea04dc882411f8ece0682070c0e1023e06f2070c17310be222c07042e18c9e065a16fc22f02090b767ba912d02c243c2169d5a7019e4be2102c2050a810b3e81e812320890b361c08ad884970204bd8811104950b16191820c83c32adc0f041e384f62d8201cc45f0076137c13f82710b1e078c1ea8685001a00e20a9c15300590b0e13f82711d110b06132825a840f081c1608f5302463d72160c207026e053486d42bd833a430a15dc1292259099e1338c8e83b3528c0ec403984e200e40078e9e82ab055406542b9805a032c2568bda813b09fc04e41ed84fe065c05a81ec8477137c15b41678b0e0bec11d409d84e20272002c167000908b6116800483c30784002406d80da00120c5c18b0009075e0eb80048323064400241a5834a00120d6c1ad0009040e0818004807300e400241cb8396001215bcfcd000907060e08004856b301c002407d80fa001203fc07f00090ace26a8004856332c4002417d82fa00120c0c1810009010e021800481330264002428b85160012157cccb000903be077800480cf019c00241fd83fa00120b7c16f00090aa61bc80048097012c00240cf819e001207dc0fb00090a9e47f8004854b0b0400242a3953a001214ed3b700090a6ea3380048533260c002429794ee0012149d4bb00090a368aa8004850f636c0024285a506001213fc5c1000909f62a4800484f3155c00242778aaa001213ac54f000909c62cf800484d3170c00242658b8a0012131c4c90009097e262800484b7179400242598bc20012129c5dd000909262d18004848716840024105820a0012059c0b31e26447a110c5db0009086e98e931504d107c6531800483cb125c322808c817302e45a541b180e23f3a093c1270059002e21f800a80ef099c03b8264807f00fc9c141a9800a009425381ca833b079400241978d560104351418f8d12122a0b4cf7f224604dc885408d833a02320b3c375284a46dc461876d09c9059613d8b44824f025406541059eea2fec0b0912c816b1aac0209198809307cc024406386c651544cf89711216265c48889a50d9a207c2cd813f088e12b438485bf0436462c1b093fd161a508448e874f093e02d4094851300c603849788164805b00140b4816717b22d3c0938bc7005a301408280cb04a6300c4548196805b00140b4802d17b20e040938bc702ce2d3c1aa818f1766329c6a1855f04421eac0f88003161630041168e5f032e032a0c7c93b005b00140b48bd902ce2d3c601859d151e0e041aa89e9000a00b455f87370c2e04043bc9155000616f450f80d304421abc3218340824f00140b38b4f02d22f644f4818f180a06a46018ab502ba23942de8126835306a45d9800502d22f640c78c0502ce2d3c1aa826b18025c545fc41a9800a05a45ec818f180a059c5a781a918060df41aa800524ce329c001855f044203bc3da8c008353063c6028005151e090a0c7c39b000a06a40d88b8501f6300c07288e50582063c00141b1820a09120d4c2430009065e1408b84820b0014082816917b1041600281a9178e059c5a78355020a000c0338197180506a690d8003020b00140b38b4f020a2f1c0d48c0302d206c2082c00502ce2d3c9dc87ab165a2e7409282591262235c14289cb17662dac49d8105180606c65ec818f831e2f1c1be81250b3a20b44f48a8501ca2a0c01698ab1766) (ReplayFast.packedGroup 6 0x8ac00a803d011601740358437094e010c1dc869f25ea0ada045c015039a412a02ecfc50846410424c807b045500f6045904f04561ce401e805d1f25022e07e808b007903f625381e90772335c2c282770561022e3a6904e807b129c0f4904f025200f407e8fc5036a4104210808a807b04a48278613094e07a422a815f122e46d40b6803d1fe2060422a904f02fa3f140da904100e206c4975905503b605fa0bec0cb02fa10ba094c4a703d2413c796801500661154911868102bd03f60d5980481170ee421c807101961d840f88fce80bb1d3407e40159e5a00cc0a683b9094e00b422d9053011609d4115807b0e7204a482780150c264c54817864103ce01740d14129883e1d44820849720a9022e016845b20a63cb40a683b9094e022c07a833104e204a412d826904564c7403d819b1f8a126c82a41cd894e0734095903d03d24a4481b41cd894e41040c1812f26ee413a0e2c22f209506de28b904a8367041c117826e835f138c15b419f800601d403d4195a58a4afc0cf418783724b120c0c25f048604a20b5c1db02d5058e0ed800081eb10ec10340b984e2000412d40af8cae213c00887ef2b9a5c4c3b680af259644ca057c0f901f61bfa054c0b505c2569a04fc653032d01ee0c98bdb035602a403d80110afe032403d82a901524ee428087ab013e550c00880af1896321c1bf8357103a19940838a4303e902be03d93b90f56027caa1801106aa2e7c607837f039901ee03d8c10815306ac5a880b90152216c01640a98152027c05c974d0fea00440f88003015e032404f87f5176a0db49dc80d90cae0e6c008827103e200044db8181053a1fba054c09f01725d3403d80c90fea00446f48d8310b607c400082771a3a37fc08d87ed040a02a489440b980f63044607954317b6027c3fa8dd101ce09cc5cf407b8172064c0d5800300f603d4635407b8356027c069807b1ba2077a07ac09f00062b3c5ed40c984ca032206ad105019b04bc89640c9802209c412d40b9802207c204fcc0d01030044118407b81a62b3c1ab8c86806f0994158401d899e00460db826300220204013802d013e1d5c0418037003a1a7405c8b7723d64e6436b8aa8806f033413181b7013e530c06c822f007600dc03d828c806f199400198cb042a00dc112807f80ea07ba03dc265019201fc328807a819b06dc131809f019a02e43ab822f035603d46e880f901aa525411f40f5836e098c04f80cd017208bc008808104ca07140eb80c90532475432986250ffe0b1c16587b08173098c0db809f298603640c98259035600440138081003a1a745bb8b6716822de45478b631d4e071204fc22f036e00440408105036e098c008803b045e0204253800f039500460d58011056901ee0989780802301ec1178011036e098c75f81b7012e098c04f82470eae03d204fd1eb040209ba008c1b704c601ec1178011278a47ac137401180f608bc0c98263036e027c0ca87550ea60a4c05c81df1d7e099439c8329168605440c382ad0e4e5b8c1cd95b91d7a00440b197ff047d061e04b81db151e44b4882908f030e18fc30a803923ce000c4ac80d30cf50656117807b036e025c1318ebf032a1d5c34e823e832b06dc3ad80f5a99609ba04fc1b704c63afc07a809f244e011c0db821f012d03d600e8753047d027e0db82631d7e025c06c809f000603d43ab94cb035e08b405c81e1055903d63ad80f904064bfc0ca409f836e00e203dc1b700f600e49b0407b836e47540c9826300f647ac337800f04120d141a580f50f5a099a03dc259045e064c1328263036e0b0c3ab807b036647949c7937b3196194c00b8aeb02c65adc04f8345019214d422985ff0fd61a7464742c3836e0b7a0d9c1b723aa06ca01cc27d0585009604580390049071611781053196071215dc1970ca6071214ec2690686282c3b8829c855309a4151429586ae291a145c271058108fe123823e84df441415d90f0817300b405c8b80842b0854137423f8652039a0f0c1df01a502a60f08153015108f68879129026e3e12054c0a903262f6a054c0a9094e099411e82af181908f656781f1000508c613282ae815306ac11580a904ca0a8a115c02d046208ac2538193057208f46088265047230341458bb5047e2b3c2cd8003157e1e94080828c85170e04688823f83562d4211ec4a70456049c13b8296847309e41544231844e00b2115c1ab0196064c15c802d044e303c5a886cd05021c7433c8b8711ca04240728283176a2f2408d802d16da089e25680ca842b13843b682b2842318f433d924313b9083e117911e841b06ac5a3420b84ca058a0fdcf59022243ca0f4d045028e413a0f0c1531821074e86490d1025e43020cdc64f2591060e167904082e309f413f8210825309fc13a825a820f041c0948123028e4422083d0e9020e447a000c193000105a611f8002800305a413e8277319609dc1178001012e01220b4c22f000209dc04b820d04ee08bc13c809700020b1400a8321072607a20a4c4eb04e2163c11493688003064c11781e109f613e413c80012bca40940e9832306de083a000c277012e09e400083230415000613b809704f20004190820a816709a40c1400183c205a413e800309f613e413b809704f20a540fd82d105aa0004812819b042a07d44d380b3047205c41ac8a4d029209545b040b382e2)))) (q (q (ReplayFast.packedGroup 6 0xe6c13280110196018608780c32259011e0c9804704f20184036c017219901a60d58b4a80c3099413c81fd00bb2f940d5809f1695011e00882650196064c5ed87090b7e2f0c1c28243109626ac437804704be09dc12d404f83020032023c0111786032c5f1810f02250086008815500ea120c291401184ca0a8c0c980210356013c04b819f000603240068011252e0634038401182ae047402381db0102004439c90ff1fbe4304178830905ea42a412e910f0c96018412892c325d216ec24d80ad06aa5c2402e8d84809f099401082710022096c040827d00571fb4029804e80430994138803b035602040238011277201a40c7800d03e2096c1fa806d033e1fbc54881f5009243042708149004207fc015405d975e01745e040ad839e33242af851a809b0994026848701a1027e12f8494813b09f40b3409b84fa027204cc5ff05a5025e13e80be812309f40e4408d808e419a045c0110181020e13b970e80ff09c4b64407d80224a2203dc2430bb101c6008876080df09246e0406b84fa08ea01ec047007901a613282a92436011c0d68695072a07ac0d983d100f6067c0a981c080cb16ec246405d828a50d202dc28d053209f41e684110e0a161a02bc7b322750146008841b013d012e282804b09c65d02027c22f2252003454892271f0a08f408892972289011e00882650171010e9e38a4d041501060c28b5c804f09243c480f92ed24b5c142401784f2005c013804304f2005c0138041008b09bc4ed800c8083129c013801704f2072a013c027278e003201ec0cb02d6078c06b40278072005c13c803d004a09fc121825b007600340828537273900962678024802f0104001801725ee199413c8f75004e01fc5b6403d84f2004401e404184f24bdc01e801102e2005e00b80410d1a03fc97b880b053209e413f803d01320a3200bc279100a4bdc0ff83110d3a000c020868d01fe09949dc82af099e005c121848108e211fc2c782470652135c5c980df16fd005e006938f03150056326806900b500360228017002a0034007809703b6011cc9681f7045e09bc504807125ce44b47dd908f2746229439a9137216601943234047833a005a022c017045e003404b82032199005e0068097002e080c00a90c907e200d686081232179005e0068097002a041c038809125ce011400b90c9266607dc0274017802a0034083801726661d843a680ca802f00540068107266645043b087450195005600b800d002a4bf40238097082e0244997806f00a2080c02e805709f6441400a800d25fa005c20b8047265e0244037809700a2080c02e8057034a067c88c8035024d0176006809700a2080c20b801509f2010a02bc0572102402c8548fdf221a0174884405780ae04bc7f0900f215a449c841805d83724d2a02bd1431fd242d484990190c3e19349ac4051802a07c4028800d008e0244037932f082e005c00a92fd001e02f486684f90006049402b8fc120163ff403a81192585015e86090d7030e4272028c00d008e105c00a803526ea13ec86080cd2231010e06a9118806b090c00a84fb0581005e006992d001a025c100841703a60056117800d2996011c0078097082e02440ed801700de005401c91eb07aa000c092863122664414859908f258a44e445891e70312187c7dd92dd202900560068417045e161c129800d008e02440378057012e076c9978417045e003c0018fe7090200ec0928121220a42cc7dd92c502e6026c458885f038600d480a400d802a08bc00680430cca07d40f883ec808700343328015001e010c0b0811100a243a2021c66503ea197433086591eda3e047a18f85028e1d047ac84f91f0618443fb81630421003600a800f001a3db47bc80430caa193c32986511e863e047b1823d092e145c16d800103b60652021c00d1ef200547b6804303e601ac7b14043801a01747bc400d802a003488f804309f65ec2035c279126e07c40cf400d80d60034021c05d0091003609b800f002a13ec00684550c4e09e401d8e65004e04d4805809f25b24dcc110873903fe3ff40218ffb276a1d447e080ad010500369ba800d03e204d44cd900a80d705340fd801500a313ec1254015802a00f60de805d03ba3dd200ac01505ba003c41c850300a20b74008803b1eea44e4896813d004e4414065950b010a1cec89b8ac1099e4d1c859811f0a22038489d4015802200541eb90cd0b0e000c0db913b100a02d200ad10531961444008809f0fea3dd400790cd004e2014405913b22721d9c8ea81a12165003e00781c52089003e253800f04ee0a2a007c03d002a40f4007904f022204bc79690410256412a007c03d002a40f47419377001e3cb409b9040807b005481e8037007a01ac82081371e5a0904101903680d700f401b84a700bb07c4c65404380b21d7a01ec037002a40f48278111025e3cb49b69040806f09dc01b4015802a00f41dc84a7029a060c1f88f2c802b010c796803d00ba107c820806b20aa017c13c8033002a060403e84991f8a03ac82980030ea24b3483c8ac507ba093c0ed8213205d01f600a845500f601f4814971b11e624640bd407d80be005422a803d018a40bc326808c80d7017c00a845503c901760218015030200f41dc84a7056203d4143833104d201f4583819b205e3f1482a82570936086c5cf4043802a00f421b8036802b) (q (ReplayFast.packedGroup 6 0x6ac25a40158022005200bc2650022003401680cb1d6e434c2c786cd181e30bc38490d5002b1ae4396400584e20024098801104ca032c3fa800500b100260088007019606ac0338b4917aa0d548c08bc8800f00343fa802d05b20df40048003002a005c00d8023035600c400387eb11864524b9087b5008234445e0400784ca1fd416c80090006005c00d8023001a09f426f802f0062001c1248a0b104a163c1ba85f707ce5f3429e8265104a056449d980a800f099426f827d000e5ad429f40318036005c1ba85f90bfe289a017c0110fea032c015c10f00b9008e132837509be09f41248543012217e41d98b1080371fd403080e6802f004400680cb005a06ac00d80110012000c00a837d001a032c0168b5b0b36329c0728bbf11ca008c484806b0772005a00ac011001a00b406586cd0d8200540159721035612d4b8a8c0e80570044006802d01961b341be802b002200343fa802d01961b4407386c106ea20f416c87f5073a0c740048003005e1e3c13e89bb05425cf407b81af013a284a017c011019600341be802d035600bc6888164805f0044065827b1729005600887f5001a00b406586d101ce1b0400a806f0022003401680cb0d9a0df4015cbbf1a22025a00ac0110fea003401680cb0da2039c360806f0029008e006802b0059005600880150fea003401680cb0da2039c36686c10012000c61780230057040408b8b5b05da0392011c2650fb61f8441384df04e20db4146806b0f4e254c10e81ab0736076406e804d01d90056008800d005a032c36686c10012000cb908c2f308e06ac5ad80e511ca226c15f8101051a1e9c0118a072405002600880cb04f6004400681250f720df4065802d05060a040158015064e0d441aa93e9119e23544668909125e225c4c28031027204ec0ea87fb005e017c3a6808910f646d4441888f111a042c23480090175005600887b9001a0df4065802d002a15ac2b885750aee112423389291262249c8a988d7130a386406393e913e61fec0cc82910cd605d432d40158022032c01587b906fa00543a1881c805700440658283001a04943dc837d005a1b2c36287490ff62614466892727d20b8c0188177052219342f593c0802b04943dc97db0022032c14181250f720df401a93e9119e2354466892f130a00c40ea81990056005403285bb132614740a180a10ae622e201ac01102e6003409287b9019600b41998291051e00d40188929124e454c49989851c3227cc3fd81990cd6196a01ac011051e0a441998173001a1ee4065802d0c9a4f044588977005600d4335894d0d62267c4c68e190f0e27ca01ac2d70e9d00ae008800d005a032c04a8227002900665b282ab172d005e2b18c0e801b00349dc8018801b004401b802b001a005c05a402b806e4ffc1fa804e801b00dc00680450351006600880cb003200ac023953101e500ae00c8c2f005606ac0388b5c805700441328019019600341218017185a043c12d90cd225a022c17082bb03f20f4c2138084802f005c00690cc803306ac0088047073a00dc01d8019019600ac4f88c0f16a20a045c38a8f176a00d45e4811b04c200f201ac0e502ba23942de82a5000500ae008804701961c2414a8011019616fc384852d16b500661328011001a011c06582810056097c0d581fd078a039c051860122fa1be4533807b1d2a218404183310032251c04789bb053e1ccc053402b8022032c0238281001a01b4a9880e6801b003413e827700a601d427c802b0726010c0d98011045e01240498035219100ae13c802a80eb0044065804704f200348be80598502039a029c01104ca09dc13e882504f20cac05481b309f2016407c400d8022011c13c81ab00ea02fc1ab827d0006032c069800d16a202f45ae400d8022011c13c80ad01ce06ac03a80bf06ae09f400180d304ee0004065974d013e30445e0800d023604740298080813f00441328277007609f4001800104f2032c1cd832b0186027c0d98bb509f613e411480592ad102fe008827d000609e402380cb181e2d6c5678c2f017b0e6c04f407584ca004413c8c2b015a039c0d58b59181a011c065827d000209dc001807501721b0405e8bbd151e2a14616837b0e920cac0619108817b167413c811b17a20df40928a8331562b9c3bc826c8173004406596250cf202c40848bbd04f60aac5d340ad80c2011a04bc1ab16b501860088244808f064c5ed8011032602b40308be7008e000c04b8be30f6616f40658709231626ac4d6892b10e209dc010c00d023a0082056c011032601845f380470006025c5f187b301962f6c3848114812f0994023819104f2000c0c98bdb00ea00349e39104808f060404b804680c3011c90d80110006011c0c980ad019656241ca8be317b602e412f829717ca018403440b98022099408780c303d6085a030c265002201c403040ad8022000c02381932b122f8c1ca80cb17b6027e0088265104e09dc08780c303d601d40aa81b308fa43e202ec1ed2259011e0c9805d0006011c5f3839b013e2f8c13c82a7002e010c5ed8075217d027e5e187f5008e2f9c1cd805d0006049404f8be501c65ba40078baf063a19a46628b4a813f01740018bc30f7204945ed8011019606ac5a5807101030744c6a81d480e309dc04f405d808e2f9c038825f04ea0a5c02e407184fa011c5f38a9317c6) (ReplayFast.packedGroup 5 0x83400880cb001a00b40038e19134621d414080e5050609ec5be8bad16c6007c5ca40098022032c006802d000e38644d088732e8e0012003c09700220004615800717a656246178381001a00b40658d1105022efc2188b90800f0004615800d005a0b641be81ab096a2d6c2cd8a1d1a2203940a88bbf11c623943cf89a51136052c080807f155a000c5bb93eb024a30bc9dc800f100601e405b400583560044065800d005a2d6c70c89a310ea00045ac84b52c960a0c13d8b4916822d14074985a8003004400480cb001a001413e800304ee043c1668001000e1fd4140827b01ce004c5ea801f1755004e00887f501960a04073827b000a000413b80070026065c328864f2abe13fc5cb40138022032c0028277021e00340088127041d002600880cb000a09f40018277021e0b3400080070fea0a0413d80e706ea1374008800d17aa2eac10c81bf07225ecc03b8f3f05c206ca002c01101960a0400a8005225a004400980ca800b0044065800d0fea039c00a8009000a005c3a1874d0036008c13280110f561b04138825b226e0454967884f01f6007c0574023802204cc89b80990c561acc305401b8022032c14180070fea0e745b2803d057a0e4410c8323046609841b695d30fd205a477c4017a25a0056008800901961fd40cb8015011a076c86681ff051601f484790f1050200fa00ac0050006002400882650fea065c3328271001a00b4065825b1df63bf4899805100fa10d436686d10d961b1415a8235220a039c2308459006601bc0bc8a15181e23bc2dd83dd10ba13643d789070c5d0026004864f002a44cc0119136802b4334008800d08563b3400483ef0caa193c3298651000a000c3fa839d1276569c89d81a7063a00bc3d9815704aa2eaa004c011001a032c0048ecd225a004e3a49132801317dc2f687f5073a002449d81411c1900260088825000a1fd41ce800900261eac7e180110bee17b400680cb219a44b408a80a50e7600bc37f913280270044004800d000a000c06587f5073a00b402b893b227643348968bc1064619ac0e381ab21662d74140859b1a22073c0848029065a08dc0864009800a000c3fa801307110016132800d09be001400a853d0fce0024132800509be003400a853d0fce005a00ac01107ce194c01c8024800b001400a80178022001c065800d17a601544cf890b005a1664366809b0fea0e745e48563077201ac14c836921a500561328011001a001404d84df04e2486c00b80150b1e20ac787872d00463c5200ac0110fea0e74065858d002a006c0528059005f5ecc57e402380221cfc065401b80220034065802d228e1b346078c2f148e))) (q (q (ReplayFast.packedGroup 4 0x2e1328011032600040058b991696002454980032b120034157800f175e0e6c06c93b90cae05bc00e92cf01e23c8cab8400f80022f0c1c1800d005a166c03993b880170044132800d032600045f28b4b00122a4c13c83990536033c72a82191006003c058812d010e0db413882af059200741e5804b0015003e0088a930006064c0008bdb0b760034016844705720d8c06586cd103e166c09f827908d64ad448784d71146053c1648101056500260c98001170206ac5a5800780220004006802d019600161dd8bda80030994008800d01960e740028249000209e411c826b2eea51f43cb80ef1cbe10ac00382830502539c5af8b9301b61a84013804b0656002a003c011001a0004002947d000e397c01680cb07023444c2d4007802200140008e5f04d6003401680cb168e2df41dd8bb4800300440008009177a00141ce882501960a04073800717a209841114007800200245de81ab16b20034016859b000a1e940038c2d01ca2afc4718101134a0a340ad40098002001c6168381001a00b40d58d1116b1001e00880050196137402c40058022032c006802d000e38644d18875133e242c2cc86cd00020024002828101ca589433c828304f602c4080800f229e02e45ba400f8022003401680cb0f3e040c1dc8563170e02ac00c40098012) (ReplayFast.packedGroup 3 0xaa001c011000e000c2de8001032600145f187b3108a032c5ed8709231626ac4d6892b10e2008413b8114800b00440c980070002003401680cb000a2f945ed806300d1001600881930002003401680cb28fa397c5a580051701001e0c9801104ca0024000800d005a032c5f38be317b6111c0038be5103e166400580030b76003c1cd81ab169604fc126891d1702135c1388a0b2e9a2ebc1b680b2801f0044006802d00022f940658997151601a2005c011001a00b4000800717ca2f6c22382b9019606ac5a586d903760ee4080806a800f5ba40008b4b09ba001c5c040098002064c5f380090356002a004c4dd0011)) (q (ReplayFast.packedGroup 1 0x40d58b4b0b36000c0f8827d09be09c40028be3000e032c0048bdb00c60eec5f28b81104a24ec037858f175e016c76e87792d6e0a245e140098022) (ReplayFast.packedGroup 0 0x220994006802d0326)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40687 : (runProg 6 (evenMask 217) (s40687,get4 s40687 0) p40687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h44 h64 h72 h76 h79 h80 h103 h106 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s40687 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3082,(R (R (R Z7247 u28 28) u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1031,(R (R Z4029 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1825,(R (R Z4873 u8 8) u72 72),Z1825,Z1825⟩,⟨(R u113 Z2516 113),(R Z5837 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z141,Z3359,(R (R Z7538 u64 64) u128 128),Z141⟩,⟨(R u24 Z1216 24),Z4356,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1963,Z5164,Z1963,Z1963⟩,⟨Z2653,Z6288,Z2653,Z2653⟩⟩,⟨⟨Z459,Z3649,(R Z7776 u44 44),Z459⟩,⟨Z1410,Z4612,Z1410,Z1410⟩,⟨(R u106 Z2180 106),Z5452,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2784,Z6656,Z2784,Z2784⟩⟩,⟨⟨Z883,Z3854,Z883,Z883⟩,⟨(R u29 Z1557 29),(R (R Z4802 u8 8) u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2316 109),Z5624,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2964,(R (R Z6880 u64 64) u128 128),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u45 (R u29 Z3121 29) 45),Z7310,(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),(R (R Z4048 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,(R (R Z4896 u8 8) u72 72),Z1853,Z1853⟩,⟨(R u49 Z2532 49),Z6020,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3456,Z7589,(R u1 Z206 1)⟩,⟨Z1304,Z4407,Z1304,Z1304⟩,⟨Z1999,Z5364,Z1999,Z1999⟩,⟨Z2674,Z6440,Z2674,Z2674⟩⟩,⟨⟨(R u12 Z516 12),Z3703,Z7808,(R u12 Z516 12)⟩,⟨(R Z1464 u76 76),Z4691,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R Z2214 u44 44),Z5503,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2817,Z6743,Z2817,Z2817⟩⟩,⟨⟨Z929,Z3878,Z929,Z929⟩,⟨(R u80 Z1638 80),(R (R Z4820 u8 8) u72 72),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2357 109),(R Z5686 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u106 Z2989 106),(R (R Z6958 u64 64) u128 128),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3208 u128 128),(R (R Z7369 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1140,Z4254,Z1140,Z1140⟩,⟨Z1869,Z5093,Z1869,Z1869⟩,⟨(R u49 Z2579 49),Z6088,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z281,Z3546,(R (R (R Z7704 u28 28) u64 64) u128 128),Z281⟩,⟨Z1346,Z4478,Z1346,Z1346⟩,⟨(R Z2055 u8 8),Z5389,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2734,Z6552,Z2734,Z2734⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3760,(R (R Z7839 u64 64) u128 128),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1489 93),(R (R Z4752 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2238,Z5542,Z2238,Z2238⟩,⟨Z2846,Z6813,Z2846,Z2846⟩⟩,⟨⟨Z968,(R (R Z3988 u8 8) u72 72),Z968,Z968⟩,⟨(R Z1736 u42 42),(R (R Z4837 u8 8) u72 72),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u109 Z2409 109),Z5751,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3017,(R (R Z7052 u64 64) u128 128),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3320,Z7497,(R u1 Z100 1)⟩,⟨Z1192,Z4306,Z1192,Z1192⟩,⟨Z1941,Z5129,Z1941,Z1941⟩,⟨(R u113 Z2617 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3613,(R Z7741 u44 44),(R (R Z321 u8 8) u15 15)⟩,⟨(R Z1383 u28 28),Z4552,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5423 u103 103),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2768,Z6608,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z768 79),Z3803,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u29 Z1509 29),(R (R Z4785 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2298 45),Z5584,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z2891 u88 88) u128 128),Z6851,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z993,(R (R Z4008 u8 8) u72 72),Z993,Z993⟩,⟨Z1788,(R (R Z4855 u8 8) u72 72),Z1788,Z1788⟩,⟨(R u80 Z2476 80),(R Z5790 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3042,(R (R Z7151 u64 64) u128 128),Z3042,Z3042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3092,Z7259,(R u1 Z12 1)⟩,⟨(R Z1038 u88 88),(R (R Z4034 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1834,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2520 113),Z5964,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3382,(R Z7548 u44 44),(R Z164 u8 8)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z4364,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z1969,(R Z5171 u103 103),Z1969,Z1969⟩,⟨Z2661,Z6368,Z2661,Z2661⟩⟩,⟨⟨(R u12 Z471 12),Z3672,(R (R Z7786 u64 64) u128 128),(R u12 Z471 12)⟩,⟨Z1441,(R Z4628 u103 103),Z1441,Z1441⟩,⟨(R u106 Z2185 106),Z5462,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2795,(R (R Z6672 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z906,Z3860,Z906,Z906⟩,⟨(R u93 Z1580 93),(R (R Z4807 u8 8) u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2322 109),Z5654,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2973,(R Z6906 u28 28),Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 (R u93 Z3150 93) 109),(R (R Z7319 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u24 Z1096 24),Z4136,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1857,(R (R Z4900 u8 8) u72 72),Z1857,Z1857⟩,⟨(R u113 Z2552 113),Z6035,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3491,(R (R Z7604 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R Z1328 u28 28),Z4420,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2031,Z5376,Z2031,Z2031⟩,⟨Z2678,(R Z6500 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u79 Z551 79),Z3718,(R (R Z7817 u64 64) u128 128),(R u79 Z551 79)⟩,⟨(R u29 Z1471 29),Z4712,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2219,Z5522,Z2219,Z2219⟩,⟨Z2828,Z6756,Z2828,Z2828⟩⟩,⟨⟨Z933,Z3882,Z933,Z933⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4824 u8 8) u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5715,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z2994,(R (R Z7000 u64 64) u128 128),Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3234 u64 64),(R Z7381 u44 44),(R u65 Z66 65)⟩,⟨(R Z1145 u88 88),Z4274,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1879 45),Z5106,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2589 49),Z6108,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z291,Z3564,(R (R (R Z7711 u28 28) u64 64) u128 128),Z291⟩,⟨Z1350,Z4510,Z1350,Z1350⟩,⟨Z2070,Z5403,Z2070,Z2070⟩,⟨Z2743,(R (R Z6567 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨(R Z693 u16 16),Z3764,(R (R Z7848 u64 64) u128 128),(R Z693 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z4756 u8 8) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u106 Z2269 106),(R Z5551 u103 103),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u24 Z2853 24),(R Z6833 u28 28),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z979,(R (R Z3994 u8 8) u72 72),Z979,Z979⟩,⟨Z1751,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1751,Z1751⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5757,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3026,(R Z7084 u28 28),Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3327,(R Z7516 u28 28),(R u1 Z104 1)⟩,⟨(R Z1197 u88 88),Z4320,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1947,Z5139,Z1947,Z1947⟩,⟨Z2637,Z6212,Z2637,Z2637⟩⟩,⟨⟨(R u79 Z340 79),Z3618,(R (R Z7747 u64 64) u128 128),(R u79 Z340 79)⟩,⟨Z1389,Z4568,Z1389,Z1389⟩,⟨(R u109 Z2128 109),Z5431,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2772,Z6624,Z2772,Z2772⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z3816,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u93 Z1529 93),(R (R Z4789 u8 8) u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2302 45),Z5598,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u49 Z2901 49),Z6858,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z4013 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1800,(R (R Z4859 u8 8) u72 72),Z1800,Z1800⟩,⟨(R u49 Z2495 49),(R Z5795 u103 103),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3046,(R (R Z7162 u64 64) u128 128),Z3046,Z3046⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3099 u128 128),(R Z7273 u44 44),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),(R (R Z4039 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1845,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1845,Z1845⟩,⟨(R u49 Z2524 49),(R Z5988 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3432,Z7555,(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1267 29),Z4370,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1974,Z5318,Z1974,Z1974⟩,⟨Z2665,(R Z6408 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u106 Z495 106),Z3680,(R Z7797 u44 44),(R u106 Z495 106)⟩,⟨Z1448,(R Z4644 u103 103),Z1448,Z1448⟩,⟨Z2189,Z5477,Z2189,Z2189⟩,⟨Z2802,Z6692,Z2802,Z2802⟩⟩,⟨⟨Z921,Z3864,Z921,Z921⟩,⟨(R u93 Z1590 93),(R (R Z4811 u8 8) u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2329,(R Z5672 u103 103),Z2329,Z2329⟩,⟨Z2979,Z6918,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3180 u64 64),(R Z7345 u28 28),(R u1 Z38 1)⟩,⟨(R u24 Z1111 24),Z4152,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1861,Z5075,Z1861,Z1861⟩,⟨(R u113 Z2556 113),Z6052,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z3500,(R Z7616 u44 44),Z247⟩,⟨Z1335,Z4436,Z1335,Z1335⟩,⟨Z2036,Z5380,Z2036,Z2036⟩,⟨Z2705,(R Z6520 u28 28),Z2705,Z2705⟩⟩,⟨⟨(R u79 Z557 79),Z3724,(R Z7824 u44 44),(R u79 Z557 79)⟩,⟨(R u29 Z1476 29),Z4719,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2224,Z5528,Z2224,Z2224⟩,⟨(R Z2836 u103 103),Z6797,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z945,Z3886,Z945,Z945⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4828 u8 8) u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2365 109),Z5722,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3003,(R (R Z7008 u64 64) u128 128),Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3258 u128 128),Z7389,(R u65 Z70 65)⟩,⟨(R u24 Z1154 24),Z4280,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1917 109),Z5112,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2603 113),Z6136,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3575,(R (R (R Z7722 u28 28) u64 64) u128 128),(R Z295 u72 72)⟩,⟨Z1356,(R Z4521 u103 103),Z1356,Z1356⟩,⟨(R (R Z2080 u72 72) u103 103),Z5411,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2750,(R Z6576 u44 44),Z2750,Z2750⟩⟩,⟨⟨(R u80 Z708 80),Z3771,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1501 29),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2274,(R Z5562 u103 103),Z2274,Z2274⟩,⟨Z2867,Z6840,Z2867,Z2867⟩⟩,⟨⟨Z983,(R (R Z3999 u8 8) u72 72),Z983,Z983⟩,⟨(R u106 Z1755 106),(R (R Z4846 u8 8) u72 72),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5764 u103 103),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3031,Z7089,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3335,Z7522,(R u65 Z118 65)⟩,⟨(R u24 Z1202 24),Z4326,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1951,Z5147,Z1951,Z1951⟩,⟨Z2644,(R (R Z6232 u64 64) u128 128),Z2644,Z2644⟩⟩,⟨⟨(R u1 Z414 1),Z3633,(R (R (R Z7753 u44 44) u64 64) u128 128),(R u1 Z414 1)⟩,⟨Z1394,Z4580,Z1394,Z1394⟩,⟨(R u106 Z2170 106),Z5437,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2776,(R Z6632 u44 44),Z2776,Z2776⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3829,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),(R (R Z4794 u8 8) u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2306 45),Z5606,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u113 Z2933 113),(R Z6864 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z1017,(R (R (R Z4017 u8 8) u72 72) u103 103),Z1017,Z1017⟩,⟨(R Z1814 u103 103),(R (R Z4864 u8 8) u72 72),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2508 113),Z5806,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3050,(R (R Z7187 u64 64) u128 128),Z3050,Z3050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3103 u128 128),(R (R Z7282 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),(R (R Z4043 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1849,(R (R Z4892 u8 8) u72 72),Z1849,Z1849⟩,⟨(R u49 Z2528 49),(R Z6004 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3451,(R (R Z7581 u28 28) u44 44),(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1287 93),Z4378,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1984,Z5350,Z1984,Z1984⟩,⟨Z2670,(R Z6424 u44 44),Z2670,Z2670⟩⟩,⟨⟨(R u106 Z505 106),Z3691,(R (R (R Z7802 u44 44) u64 64) u128 128),(R u106 Z505 106)⟩,⟨Z1457,Z4682,Z1457,Z1457⟩,⟨(R Z2210 u44 44),(R Z5484 u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2806,(R (R Z6708 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z925,Z3874,Z925,Z925⟩,⟨(R u93 Z1594 93),(R (R Z4815 u8 8) u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2337 45),Z5678,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2985,Z6949,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3202,Z7353,(R u1 Z42 1)⟩,⟨Z1128,Z4176,Z1128,Z1128⟩,⟨Z1865,Z5088,Z1865,Z1865⟩,⟨Z2575,Z6072,Z2575,Z2575⟩⟩,⟨⟨Z267,Z3524,(R Z7689 u28 28),Z267⟩,⟨Z1342,Z4467,Z1342,Z1342⟩,⟨Z2044,Z5385,Z2044,Z2044⟩,⟨(R u113 Z2719 113),Z6536,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z3741,(R (R (R Z7831 u44 44) u64 64) u128 128),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1484 93),Z4727,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2232,Z5533,Z2232,Z2232⟩,⟨Z2840,(R Z6807 u28 28),Z2840,Z2840⟩⟩,⟨⟨Z959,(R (R Z3978 u8 8) u72 72),Z959,Z959⟩,⟨Z1712,(R (R Z4833 u8 8) u72 72),Z1712,Z1712⟩,⟨(R u45 Z2385 45),(R Z5730 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3009,(R Z7020 u44 44),Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3263,Z7491,(R u1 Z89 1)⟩,⟨Z1174,Z4297,Z1174,Z1174⟩,⟨Z1930,Z5118,Z1930,Z1930⟩,⟨(R u113 Z2613 113),Z6152,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3589,Z7733,(R Z299 u72 72)⟩,⟨Z1360,Z4544,Z1360,Z1360⟩,⟨(R u45 Z2095 45),Z5417,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2757,Z6592,Z2757,Z2757⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z3794,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1505 29),(R (R Z4765 u8 8) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u106 Z2282 106),Z5575,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z2887 u128 128),(R (R Z6847 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z988,(R (R Z4003 u8 8) u72 72),Z988,Z988⟩,⟨Z1770,(R (R Z4850 u8 8) u72 72),Z1770,Z1770⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5783,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3035,(R (R Z7094 u64 64) u128 128),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3351,(R Z7532 u44 44),(R u65 Z128 65)⟩,⟨(R u24 Z1208 24),(R Z4338 u103 103),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1957,Z5159,Z1957,Z1957⟩,⟨Z2649,(R Z6268 u44 44),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z441 65),Z3641,Z7770,(R u65 Z441 65)⟩,⟨Z1406,(R Z4591 u103 103),Z1406,Z1406⟩,⟨(R u106 Z2176 106),Z5445,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2780,(R Z6648 u44 44),Z2780,Z2780⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3845,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1552,(R (R Z4798 u8 8) u72 72),Z1552,Z1552⟩,⟨(R u45 Z2312 45),Z5619,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2946,(R (R Z6873 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z1024,(R (R Z4025 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1819,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1819,Z1819⟩,⟨(R u113 Z2512 113),Z5815,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z7208 u44 44),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3086,Z7248,(R u1 Z4 1)⟩,⟨Z1035,(R (R Z4030 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1828,(R (R Z4874 u8 8) u72 72),Z1828,Z1828⟩,⟨(R u113 Z2517 113),(R (R Z5950 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u12 Z150 12),Z3373,(R (R Z7545 u64 64) u128 128),(R u12 Z150 12)⟩,⟨(R u24 Z1219 24),Z4358,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1966,(R Z5168 u103 103),Z1966,Z1966⟩,⟨Z2654,(R (R Z6292 u64 64) u128 128),Z2654,Z2654⟩⟩,⟨⟨(R u12 Z460 12),Z3651,(R Z7780 u44 44),(R u12 Z460 12)⟩,⟨Z1411,Z4616,Z1411,Z1411⟩,⟨(R u106 Z2182 106),Z5455,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2785,Z6660,Z2785,Z2785⟩⟩,⟨⟨Z894,Z3857,Z894,Z894⟩,⟨(R u29 Z1564 29),(R (R Z4803 u8 8) u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2318 109),(R Z5631 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2967 u42 42),(R (R Z6882 u64 64) u128 128),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u45 (R u29 Z3125 29) 45),Z7311,(R u65 Z30 65)⟩,⟨(R u93 Z1088 93),Z4127,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1854,(R (R Z4897 u8 8) u72 72),Z1854,Z1854⟩,⟨(R u113 Z2549 113),Z6024,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3458,Z7591,(R u65 Z221 65)⟩,⟨Z1307,Z4410,Z1307,Z1307⟩,⟨Z2001,Z5369,Z2001,Z2001⟩,⟨Z2675,Z6444,Z2675,Z2675⟩⟩,⟨⟨(R u12 Z521 12),Z3704,(R (R Z7811 u64 64) u128 128),(R u12 Z521 12)⟩,⟨(R Z1465 u76 76),Z4703,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2215,Z5506,Z2215,Z2215⟩,⟨Z2818,Z6751,Z2818,Z2818⟩⟩,⟨⟨Z930,Z3879,Z930,Z930⟩,⟨(R u80 Z1644 80),(R (R Z4821 u8 8) u72 72),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2358 109),Z5708,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2990,(R Z6987 u28 28),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3209,(R Z7370 u44 44),(R u65 Z63 65)⟩,⟨(R Z1142 u88 88),Z4255,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1870,Z5103,Z1870,Z1870⟩,⟨(R u49 Z2586 49),Z6092,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z282,Z3547,(R (R Z7705 u28 28) u44 44),Z282⟩,⟨Z1347,Z4490,Z1347,Z1347⟩,⟨(R Z2056 u8 8),(R Z5391 u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2736,Z6556,Z2736,Z2736⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3761,(R (R Z7841 u64 64) u128 128),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1490 93),(R (R Z4753 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2239,(R Z5543 u103 103),Z2239,Z2239⟩,⟨(R u24 Z2847 24),(R (R Z6817 u64 64) u128 128),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z969,(R (R Z3990 u8 8) u72 72),Z969,Z969⟩,⟨(R Z1737 u42 42),(R (R Z4838 u8 8) u72 72),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u109 Z2411 109),Z5752,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3018,Z7054,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3323,(R (R Z7500 u64 64) u128 128),(R u1 Z101 1)⟩,⟨Z1193,Z4310,Z1193,Z1193⟩,⟨Z1943,(R Z5130 u103 103),Z1943,Z1943⟩,⟨Z2626,Z6180,Z2626,Z2626⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),Z3614,Z7742,(R (R Z322 u8 8) u15 15)⟩,⟨(R Z1384 u28 28),Z4555,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5427,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2769,Z6612,Z2769,Z2769⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z3806,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1510 29),(R (R Z4786 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2299 45),Z5586,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z6855 u64 64) u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z4009 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1789,(R (R Z4856 u8 8) u72 72),Z1789,Z1789⟩,⟨(R u80 Z2479 80),(R Z5792 u103 103),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3043,(R Z7153 u44 44),Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3093,(R (R Z7264 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R Z1040 u88 88),(R (R Z4035 u8 8) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1837,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1837,Z1837⟩,⟨(R u113 Z2521 113),Z5968,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z177,Z3384,(R Z7549 u44 44),Z177⟩,⟨(R u24 (R Z1227 u8 8) 24),Z4366,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z1971,Z5190,Z1971,Z1971⟩,⟨Z2662,Z6380,Z2662,Z2662⟩⟩,⟨⟨(R Z484 u42 42),Z3675,(R (R Z7790 u64 64) u128 128),(R Z484 u42 42)⟩,⟨Z1443,(R Z4633 u103 103),Z1443,Z1443⟩,⟨(R u106 Z2186 106),Z5463,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2796,Z6676,Z2796,Z2796⟩⟩,⟨⟨Z907,Z3861,Z907,Z907⟩,⟨(R u93 Z1581 93),(R (R Z4808 u8 8) u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2323 109),(R Z5655 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u106 Z2975 106),Z6907,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩⟩,⟨⟨⟨Z35,(R u109 (R u93 Z3151 93) 109),(R Z7321 u28 28),Z35⟩,⟨(R u24 Z1099 24),Z4140,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1858,(R (R Z4901 u8 8) u72 72),Z1858,Z1858⟩,⟨(R u113 Z2553 113),Z6036,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3495,Z7606,(R u65 Z233 65)⟩,⟨(R Z1329 u28 28),Z4428,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2032,Z5377,Z2032,Z2032⟩,⟨Z2679,(R (R Z6508 u28 28) u44 44),Z2679,Z2679⟩⟩,⟨⟨Z554,Z3719,(R Z7818 u44 44),Z554⟩,⟨(R u29 Z1472 29),Z4714,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2220,Z5523,Z2220,Z2220⟩,⟨Z2831,Z6774,Z2831,Z2831⟩⟩,⟨⟨Z934,Z3883,Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4825 u8 8) u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z5717 u103 103),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z2999,(R Z7002 u44 44),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3235 u64 64),(R (R (R Z7382 u44 44) u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1146,Z4276,Z1146,Z1146⟩,⟨Z1894,(R Z5107 u103 103),Z1894,Z1894⟩,⟨(R u49 Z2590 49),Z6120,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z292,Z3566,(R (R Z7716 u28 28) u44 44),Z292⟩,⟨Z1353,Z4511,Z1353,Z1353⟩,⟨Z2073,Z5405,Z2073,Z2073⟩,⟨Z2746,(R (R Z6568 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨(R Z694 u16 16),Z3765,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z4757 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u106 Z2270 106),Z5555,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u24 Z2856 24),(R Z6834 u28 28),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z980,(R (R Z3995 u8 8) u72 72),Z980,Z980⟩,⟨(R u106 Z1752 106),(R (R Z4843 u8 8) u72 72),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5758,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3028,Z7085,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3328,(R Z7517 u28 28),(R u65 Z115 65)⟩,⟨(R Z1198 u88 88),Z4322,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1948,(R Z5140 u103 103),Z1948,Z1948⟩,⟨Z2639,Z6216,Z2639,Z2639⟩⟩,⟨⟨(R u79 Z343 79),Z3619,(R Z7748 u44 44),(R u79 Z343 79)⟩,⟨Z1390,Z4573,Z1390,Z1390⟩,⟨(R u106 Z2164 106),Z5432,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2773,(R (R Z6625 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u80 Z819 80),Z3818,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1530 93),(R (R Z4790 u8 8) u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2303 45),Z5599,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u49 Z2907 49),Z6859,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u24 Z1002 24),(R (R Z4014 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1811,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1811,Z1811⟩,⟨(R u49 Z2505 49),Z5803,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3047,(R (R Z7166 u64 64) u128 128),Z3047,Z3047⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3100 u128 128),(R Z7276 u44 44),(R u65 Z22 65)⟩,⟨(R u29 Z1056 29),(R (R Z4040 u8 8) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1846,(R (R Z4889 u8 8) u72 72),Z1846,Z1846⟩,⟨(R u49 Z2525 49),Z5992,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3433,(R (R Z7556 u64 64) u128 128),(R Z190 u72 72)⟩,⟨Z1278,Z4372,Z1278,Z1278⟩,⟨Z1975,Z5326,Z1975,Z1975⟩,⟨Z2666,Z6412,Z2666,Z2666⟩⟩,⟨⟨Z502,Z3684,(R Z7798 u44 44),Z502⟩,⟨Z1450,(R Z4647 u103 103),Z1450,Z1450⟩,⟨Z2203,Z5479,Z2203,Z2203⟩,⟨Z2803,Z6696,Z2803,Z2803⟩⟩,⟨⟨Z922,Z3866,Z922,Z922⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z4812 u8 8) u72 72),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2331 45),Z5674,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u106 Z2982 106),(R (R Z6931 u64 64) u128 128),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3181 u64 64),(R (R Z7346 u28 28) u44 44),(R u1 Z39 1)⟩,⟨Z1114,Z4156,Z1114,Z1114⟩,⟨Z1862,Z5078,Z1862,Z1862⟩,⟨(R u113 Z2557 113),(R Z6060 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z255,Z3501,(R (R (R Z7617 u44 44) u64 64) u128 128),Z255⟩,⟨Z1336,Z4448,Z1336,Z1336⟩,⟨Z2038,Z5381,Z2038,Z2038⟩,⟨(R u113 Z2708 113),(R Z6524 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3733,(R (R (R Z7826 u44 44) u64 64) u128 128),(R Z562 u76 76)⟩,⟨(R u29 Z1477 29),Z4720,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2225,Z5529,Z2225,Z2225⟩,⟨(R Z2837 u103 103),(R Z6799 u44 44),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z953,Z3938,Z953,Z953⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4829 u8 8) u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2382,Z5723,Z2382,Z2382⟩,⟨Z3005,(R (R Z7015 u64 64) u128 128),Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3259 u128 128),(R (R Z7391 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u24 Z1155 24),Z4290,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1920 u103 103),Z5113,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2604 113),Z6140,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3577,(R (R (R Z7726 u28 28) u64 64) u128 128),(R Z296 u72 72)⟩,⟨Z1357,(R Z4524 u103 103),Z1357,Z1357⟩,⟨(R (R Z2081 u72 72) u103 103),Z5412,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2751,Z6580,Z2751,Z2751⟩⟩,⟨⟨(R u80 Z712 80),Z3773,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1502 29),(R (R Z4762 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2276,(R Z5563 u103 103),Z2276,Z2276⟩,⟨Z2869,(R Z6841 u44 44),Z2869,Z2869⟩⟩,⟨⟨Z984,(R (R Z4000 u8 8) u72 72),Z984,Z984⟩,⟨(R u106 Z1756 106),(R (R Z4847 u8 8) u72 72),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5766 u103 103),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3032,Z7091,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3337,(R Z7524 u44 44),(R u65 Z125 65)⟩,⟨(R u24 Z1203 24),Z4328,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1953,Z5148,Z1953,Z1953⟩,⟨Z2645,Z6244,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z415 1),Z3635,(R (R Z7758 u64 64) u128 128),(R u1 Z415 1)⟩,⟨Z1395,Z4584,Z1395,Z1395⟩,⟨(R u106 Z2171 106),Z5441,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2777,(R Z6636 u44 44),Z2777,Z2777⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3830,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),(R (R Z4795 u8 8) u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2307 45),Z5608,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u113 Z2934 113),(R Z6867 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1018,(R (R (R Z4018 u8 8) u72 72) u103 103),Z1018,Z1018⟩,⟨Z1815,(R (R Z4865 u8 8) u72 72),Z1815,Z1815⟩,⟨(R u113 Z2509 113),Z5811,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3051,(R Z7204 u28 28),Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3104 u128 128),Z7284,(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),(R (R Z4044 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,(R (R Z4893 u8 8) u72 72),Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z6008,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3452,(R Z7582 u28 28),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),Z4382,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1987,Z5353,Z1987,Z1987⟩,⟨Z2671,Z6428,Z2671,Z2671⟩⟩,⟨⟨(R Z506 u76 76),Z3694,Z7803,(R Z506 u76 76)⟩,⟨(R Z1460 u76 76),Z4686,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R Z2211 u44 44),(R Z5486 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2807,(R (R Z6712 u64 64) u128 128),Z2807,Z2807⟩⟩,⟨⟨Z926,Z3875,Z926,Z926⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z4816 u8 8) u72 72),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2338 45),Z5679,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u106 Z2986 106),Z6950,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3205 u128 128),Z7354,(R u1 Z43 1)⟩,⟨Z1131,Z4180,Z1131,Z1131⟩,⟨Z1866,Z5089,Z1866,Z1866⟩,⟨(R u49 Z2576 49),(R Z6076 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3531,(R Z7691 u28 28),(R Z268 u8 8)⟩,⟨Z1343,Z4468,Z1343,Z1343⟩,⟨Z2047,Z5386,Z2047,Z2047⟩,⟨(R u113 Z2720 113),Z6540,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z3756,(R (R (R Z7832 u44 44) u64 64) u128 128),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1485 93),Z4728,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2235,(R Z5534 u103 103),Z2235,Z2235⟩,⟨Z2841,Z6810,Z2841,Z2841⟩⟩,⟨⟨Z960,(R (R Z3979 u8 8) u72 72),Z960,Z960⟩,⟨(R Z1733 u42 42),(R (R Z4834 u8 8) u72 72),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u45 Z2393 45),(R Z5731 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3011,(R (R (R Z7021 u44 44) u64 64) u128 128),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3317,Z7492,(R u1 Z90 1)⟩,⟨Z1186,Z4300,Z1186,Z1186⟩,⟨Z1936,Z5125,Z1936,Z1936⟩,⟨(R u113 Z2614 113),Z6156,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z3591,(R Z7734 u44 44),Z300⟩,⟨Z1380,Z4547,Z1380,Z1380⟩,⟨(R u45 Z2096 45),Z5418,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2762,Z6596,Z2762,Z2762⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z3795,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u29 Z1506 29),(R (R Z4766 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2285,Z5581,Z2285,Z2285⟩,⟨(R (R Z2888 u88 88) u128 128),Z6848,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z989,(R (R Z4004 u8 8) u72 72),Z989,Z989⟩,⟨Z1773,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1773,Z1773⟩,⟨(R u80 Z2468 80),Z5785,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3037,(R (R Z7106 u64 64) u128 128),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3352,Z7533,(R u65 Z129 65)⟩,⟨(R u24 Z1210 24),(R Z4340 u103 103),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1960,Z5161,Z1960,Z1960⟩,⟨Z2650,Z6276,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z446 65),Z3642,Z7771,(R u65 Z446 65)⟩,⟨Z1407,(R Z4592 u103 103),Z1407,Z1407⟩,⟨(R u106 Z2177 106),(R Z5446 u103 103),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2781,(R (R (R Z6649 u44 44) u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3847,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,(R (R Z4799 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u109 Z2313 109),Z5621,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2947,Z6874,Z2947,Z2947⟩⟩,⟨⟨Z1025,(R (R Z4026 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1821,(R (R Z4870 u8 8) u72 72),Z1821,Z1821⟩,⟨(R u113 Z2513 113),Z5816,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R Z7214 u64 64) u128 128),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3087,Z7249,(R u1 Z6 1)⟩,⟨(R Z1036 u88 88),(R (R Z4031 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1830,(R (R Z4875 u8 8) u72 72),Z1830,Z1830⟩,⟨(R u113 Z2518 113),Z5956,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u12 Z156 12),Z3375,(R Z7546 u44 44),(R u12 Z156 12)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4360,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z1967,(R Z5169 u103 103),Z1967,Z1967⟩,⟨Z2659,Z6352,Z2659,Z2659⟩⟩,⟨⟨(R u12 Z462 12),Z3656,(R (R (R Z7781 u44 44) u64 64) u128 128),(R u12 Z462 12)⟩,⟨Z1412,Z4619,Z1412,Z1412⟩,⟨(R u106 Z2183 106),(R Z5456 u103 103),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2786,Z6664,Z2786,Z2786⟩⟩,⟨⟨Z904,Z3858,Z904,Z904⟩,⟨(R u29 Z1566 29),(R (R Z4804 u8 8) u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2319 109),Z5651,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z2970 u42 42),(R (R Z6883 u64 64) u128 128),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 (R u93 Z3141 93) 109),Z7314,(R u65 Z31 65)⟩,⟨Z1091,Z4130,Z1091,Z1091⟩,⟨Z1855,(R (R Z4898 u8 8) u72 72),Z1855,Z1855⟩,⟨(R u113 Z2550 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3488,(R (R Z7596 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1316,Z4414,Z1316,Z1316⟩,⟨Z2002,Z5373,Z2002,Z2002⟩,⟨Z2676,(R (R Z6448 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨(R u12 Z522 12),Z3706,(R (R Z7814 u64 64) u128 128),(R u12 Z522 12)⟩,⟨(R u29 Z1468 29),Z4707,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2217,Z5507,Z2217,Z2217⟩,⟨Z2820,Z6754,Z2820,Z2820⟩⟩,⟨⟨Z931,Z3880,Z931,Z931⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z4822 u8 8) u72 72),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 Z2359 109),(R Z5709 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u106 Z2991 106),(R (R (R Z6991 u28 28) u64 64) u128 128),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3211,(R (R Z7376 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R Z1143 u88 88),Z4262,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1871,Z5104,Z1871,Z1871⟩,⟨(R u49 Z2587 49),Z6096,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z283,Z3559,(R Z7706 u28 28),Z283⟩,⟨Z1348,Z4498,Z1348,Z1348⟩,⟨Z2067,(R Z5394 u103 103),Z2067,Z2067⟩,⟨Z2737,Z6560,Z2737,Z2737⟩⟩,⟨⟨Z671,Z3762,(R (R Z7842 u64 64) u128 128),Z671⟩,⟨(R u93 Z1492 93),(R (R Z4754 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2240,Z5547,Z2240,Z2240⟩,⟨(R u24 Z2850 24),(R Z6829 u28 28),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z970,(R (R Z3991 u8 8) u72 72),Z970,Z970⟩,⟨(R u106 Z1749 106),(R (R Z4839 u8 8) u72 72),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z5753 u103 103),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3023,(R (R Z7067 u64 64) u128 128),Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3325,(R Z7513 u28 28),(R u1 Z102 1)⟩,⟨(R Z1195 u88 88),Z4314,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1945,Z5136,Z1945,Z1945⟩,⟨Z2628,Z6184,Z2628,Z2628⟩⟩,⟨⟨(R Z323 u8 8),Z3615,Z7743,(R Z323 u8 8)⟩,⟨(R Z1385 u28 28),Z4556,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2121 109),Z5429,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2770,Z6616,Z2770,Z2770⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z3811,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u93 Z1527 93),(R (R Z4787 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2300 45),Z5589,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2893,(R Z6856 u44 44),Z2893,Z2893⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z4011 u8 8) u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1791,(R (R Z4857 u8 8) u72 72),Z1791,Z1791⟩,⟨(R Z2482 u128 128),(R Z5793 u103 103),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3044,(R Z7156 u44 44),Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3094,(R Z7265 u44 44),(R u65 Z19 65)⟩,⟨(R Z1041 u88 88),(R (R Z4036 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1839 u44 44),(R (R (R Z4880 u8 8) u72 72) u103 103),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2522,Z5976,Z2522,Z2522⟩⟩,⟨⟨Z183,Z3385,(R Z7550 u44 44),Z183⟩,⟨Z1254,Z4367,Z1254,Z1254⟩,⟨Z1972,Z5192,Z1972,Z1972⟩,⟨Z2663,Z6384,Z2663,Z2663⟩⟩,⟨⟨Z491,Z3677,(R (R Z7795 u64 64) u128 128),Z491⟩,⟨Z1444,(R Z4636 u103 103),Z1444,Z1444⟩,⟨(R u106 Z2187 106),Z5464,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2797,Z6680,Z2797,Z2797⟩⟩,⟨⟨Z908,Z3862,Z908,Z908⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z4809 u8 8) u72 72),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2325 109),Z5670,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2976,Z6908,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3158,Z7330,(R u1 Z36 1)⟩,⟨(R u24 Z1107 24),Z4144,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1859,(R (R Z4902 u8 8) u72 72),Z1859,Z1859⟩,⟨(R u113 Z2554 113),Z6040,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3496,(R (R Z7611 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R Z1330 u28 28),Z4432,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2033,Z5378,Z2033,Z2033⟩,⟨Z2680,(R Z6512 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u79 Z555 79),Z3721,(R (R (R Z7822 u44 44) u64 64) u128 128),(R u79 Z555 79)⟩,⟨(R u29 Z1473 29),Z4716,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2222,(R Z5524 u103 103),Z2222,Z2222⟩,⟨(R Z2834 u103 103),(R (R Z6778 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z936,Z3884,Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4826 u8 8) u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2363 109),Z5719,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3000,Z7003,Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3237,Z7383,(R u65 Z68 65)⟩,⟨(R Z1147 u88 88),Z4277,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1905 109),Z5109,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2591 49),(R Z6128 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z293,Z3572,(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),Z293⟩,⟨Z1354,Z4512,Z1354,Z1354⟩,⟨(R (R Z2078 u72 72) u103 103),Z5407,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2748,Z6572,Z2748,Z2748⟩⟩,⟨⟨(R Z695 u16 16),Z3767,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z4758 u8 8) u72 72),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u106 Z2271 106),Z5557,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u24 Z2859 24),(R (R (R Z6838 u28 28) u64 64) u128 128),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z981,(R (R Z3996 u8 8) u72 72),Z981,Z981⟩,⟨(R u106 Z1753 106),(R (R Z4844 u8 8) u72 72),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2435,Z5759,Z2435,Z2435⟩,⟨Z3029,Z7086,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3331,(R Z7520 u28 28),(R u65 Z116 65)⟩,⟨(R Z1199 u88 88),Z4323,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1949,Z5145,Z1949,Z1949⟩,⟨Z2640,Z6220,Z2640,Z2640⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3620,(R Z7749 u44 44),(R (R Z349 u72 72) u103 103)⟩,⟨Z1391,Z4576,Z1391,Z1391⟩,⟨(R u106 Z2165 106),Z5434,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2774,(R (R Z6627 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z3823,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1531 93),(R (R (R Z4791 u8 8) u72 72) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2304 45),(R Z5600 u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u113 Z2921 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1005,(R (R Z4015 u8 8) u72 72),Z1005,Z1005⟩,⟨(R Z1812 u103 103),(R (R Z4862 u8 8) u72 72),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2506 113),Z5804,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3048,(R (R Z7169 u64 64) u128 128),Z3048,Z3048⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3101 u128 128),(R (R (R Z7277 u44 44) u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u29 Z1057 29),(R (R Z4041 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1847,(R (R Z4890 u8 8) u72 72),Z1847,Z1847⟩,⟨(R u49 Z2526 49),Z5996,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3434,Z7558,(R Z191 u76 76)⟩,⟨(R u93 Z1281 93),Z4374,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,Z5330,Z1976,Z1976⟩,⟨Z2667,Z6416,Z2667,Z2667⟩⟩,⟨⟨(R u106 Z503 106),Z3689,(R Z7800 u44 44),(R u106 Z503 106)⟩,⟨Z1452,(R Z4648 u103 103),Z1452,Z1452⟩,⟨Z2207,Z5480,Z2207,Z2207⟩,⟨Z2804,(R (R Z6700 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z923,Z3868,Z923,Z923⟩,⟨(R u93 Z1592 93),(R (R Z4813 u8 8) u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2332 45),Z5676,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2983,Z6946,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3182 u64 64),(R Z7351 u28 28),(R u1 Z40 1)⟩,⟨Z1120,(R Z4160 u103 103),Z1120,Z1120⟩,⟨Z1863,Z5079,Z1863,Z1863⟩,⟨(R u113 Z2558 113),Z6064,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z256,Z3505,(R (R Z7622 u64 64) u128 128),Z256⟩,⟨Z1337,Z4460,Z1337,Z1337⟩,⟨Z2041,(R Z5382 u103 103),Z2041,Z2041⟩,⟨(R u113 Z2713 113),(R Z6528 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z567 12),Z3735,(R Z7828 u44 44),(R u12 Z567 12)⟩,⟨(R u29 Z1479 29),Z4722,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2229,Z5530,Z2229,Z2229⟩,⟨(R Z2838 u103 103),Z6801,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z954,Z3958,Z954,Z954⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2383 45),Z5724,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3006,(R Z7016 u44 44),Z3006,Z3006⟩⟩⟩,⟨⟨⟨Z87,(R Z3260 u128 128),(R (R Z7394 u64 64) u128 128),Z87⟩,⟨(R u24 Z1158 24),Z4294,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1924,Z5114,Z1924,Z1924⟩,⟨(R u113 Z2605 113),(R Z6144 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3578,(R (R (R Z7729 u28 28) u64 64) u128 128),(R Z297 u72 72)⟩,⟨Z1358,Z4532,Z1358,Z1358⟩,⟨(R Z2082 u72 72),Z5414,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2752,Z6584,Z2752,Z2752⟩⟩,⟨⟨(R Z722 u77 77),Z3774,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1503 29),(R (R Z4763 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u106 Z2279 106),(R Z5564 u103 103),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2872,Z6842,Z2872,Z2872⟩⟩,⟨⟨Z985,(R (R Z4001 u8 8) u72 72),Z985,Z985⟩,⟨Z1761,(R (R Z4848 u8 8) u72 72),Z1761,Z1761⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5767 u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3033,Z7092,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3339,Z7525,(R u65 Z126 65)⟩,⟨(R u24 Z1205 24),Z4332,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1954,Z5155,Z1954,Z1954⟩,⟨Z2646,Z6256,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z434 65),Z3637,(R (R Z7762 u64 64) u128 128),(R u65 Z434 65)⟩,⟨Z1396,Z4586,Z1396,Z1396⟩,⟨(R u106 Z2174 106),Z5442,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2778,(R Z6640 u44 44),Z2778,Z2778⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3842,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1535 93),(R (R Z4796 u8 8) u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2309 45),(R Z5609 u103 103),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u113 Z2939 113),(R (R (R Z6868 u44 44) u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z1019,(R (R (R Z4019 u8 8) u72 72) u103 103),Z1019,Z1019⟩,⟨(R Z1817 u103 103),(R (R Z4866 u8 8) u72 72),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2510 113),Z5812,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3052,Z7205,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3105,(R (R Z7286 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),(R (R Z4046 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,(R (R Z4894 u8 8) u72 72),Z1851,Z1851⟩,⟨(R u49 Z2530 49),Z6012,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3454,(R (R (R Z7587 u28 28) u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R u93 Z1293 93),Z4402,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1996,Z5354,Z1996,Z1996⟩,⟨Z2672,Z6432,Z2672,Z2672⟩⟩,⟨⟨Z512,Z3697,Z7804,Z512⟩,⟨(R Z1462 u76 76),Z4687,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2212 u44 44),(R Z5487 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2809,(R (R Z6730 u64 64) u128 128),Z2809,Z2809⟩⟩,⟨⟨Z927,Z3876,Z927,Z927⟩,⟨Z1606,(R (R Z4817 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u45 Z2339 45),(R Z5681 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z2987,(R Z6952 u44 44),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3206 u128 128),(R (R Z7361 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1138,Z4184,Z1138,Z1138⟩,⟨Z1867,Z5090,Z1867,Z1867⟩,⟨(R u49 Z2577 49),Z6080,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3540,(R (R (R Z7696 u28 28) u64 64) u128 128),(R Z269 u8 8)⟩,⟨Z1344,Z4472,Z1344,Z1344⟩,⟨(R Z2052 u8 8),Z5387,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u113 Z2726 113),(R Z6544 u44 44),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z3758,Z7833,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1486 93),Z4730,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2236,Z5540,Z2236,Z2236⟩,⟨Z2843,(R Z6811 u44 44),Z2843,Z2843⟩⟩,⟨⟨Z962,(R (R Z3980 u8 8) u72 72),Z962,Z962⟩,⟨(R Z1734 u42 42),(R (R Z4835 u8 8) u72 72),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u45 Z2394 45),Z5742,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3012,Z7028,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3318,(R Z7494 u44 44),(R u1 Z91 1)⟩,⟨Z1187,Z4302,Z1187,Z1187⟩,⟨Z1937,Z5126,Z1937,Z1937⟩,⟨(R u113 Z2615 113),Z6160,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z316,Z3595,Z7735,Z316⟩,⟨(R Z1381 u28 28),Z4548,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2107 u42 42),Z5419,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2763,(R (R Z6600 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z3799,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u29 Z1507 29),(R (R Z4767 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2293 u76 76),Z5582,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z2889 u88 88),(R Z6849 u44 44),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z4006 u8 8) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1782,(R (R Z4853 u8 8) u72 72),Z1782,Z1782⟩,⟨(R u80 Z2470 80),Z5787,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3038,(R (R Z7136 u64 64) u128 128),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3353,Z7534,(R u65 Z130 65)⟩,⟨(R u24 Z1212 24),Z4350,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1961,Z5162,Z1961,Z1961⟩,⟨Z2651,Z6280,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z447 65),Z3644,Z7772,(R u65 Z447 65)⟩,⟨Z1408,Z4600,Z1408,Z1408⟩,⟨(R u106 Z2178 106),Z5448,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2782,(R (R (R Z6651 u44 44) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3848,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z4800 u8 8) u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2314 109),Z5622,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2957,Z6875,Z2957,Z2957⟩⟩,⟨⟨Z1029,(R (R Z4027 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1822,(R (R Z4871 u8 8) u72 72),Z1822,Z1822⟩,⟨(R u113 Z2514 113),(R Z5826 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R Z7226 u64 64) u128 128),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3088,Z7257,(R u1 Z8 1)⟩,⟨(R Z1037 u88 88),(R (R Z4032 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1831,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1831,Z1831⟩,⟨(R u113 Z2519 113),Z5960,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3378,(R Z7547 u44 44),(R u12 Z161 12)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z4362,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z1968,(R Z5170 u103 103),Z1968,Z1968⟩,⟨Z2660,Z6364,Z2660,Z2660⟩⟩,⟨⟨(R u12 Z470 12),Z3665,Z7784,(R u12 Z470 12)⟩,⟨Z1440,Z4620,Z1440,Z1440⟩,⟨(R u106 Z2184 106),Z5461,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2787,Z6668,Z2787,Z2787⟩⟩,⟨⟨Z905,Z3859,Z905,Z905⟩,⟨(R u29 Z1568 29),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2320 109),Z5652,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2971 u42 42),Z6887,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 (R u93 Z3147 93) 109),Z7318,(R u65 Z32 65)⟩,⟨Z1095,Z4132,Z1095,Z1095⟩,⟨Z1856,(R (R Z4899 u8 8) u72 72),Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z6032,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3489,Z7597,(R u65 Z227 65)⟩,⟨Z1327,Z4418,Z1327,Z1327⟩,⟨Z2030,(R Z5374 u103 103),Z2030,Z2030⟩,⟨Z2677,(R Z6496 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u79 Z550 79),Z3716,(R (R Z7816 u64 64) u128 128),(R u79 Z550 79)⟩,⟨(R u29 Z1469 29),Z4709,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2218,Z5512,Z2218,Z2218⟩,⟨Z2822,Z6755,Z2822,Z2822⟩⟩,⟨⟨Z932,Z3881,Z932,Z932⟩,⟨Z1659,(R (R Z4823 u8 8) u72 72),Z1659,Z1659⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5713,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u106 Z2992 106),(R Z6994 u44 44),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3232 u64 64),(R Z7378 u44 44),(R u65 Z65 65)⟩,⟨(R Z1144 u88 88),Z4266,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1873 45),Z5105,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2588 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z290,Z3561,(R Z7707 u28 28),Z290⟩,⟨Z1349,Z4506,Z1349,Z1349⟩,⟨Z2068,(R Z5396 u103 103),Z2068,Z2068⟩,⟨Z2742,Z6564,Z2742,Z2742⟩⟩,⟨⟨(R Z692 u16 16),Z3763,(R (R Z7845 u64 64) u128 128),(R Z692 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z4755 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2241,Z5550,Z2241,Z2241⟩,⟨Z2852,(R Z6831 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z971,(R (R Z3992 u8 8) u72 72),Z971,Z971⟩,⟨Z1750,(R (R Z4840 u8 8) u72 72),Z1750,Z1750⟩,⟨(R u109 Z2420 109),Z5756,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3025,Z7082,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3326,(R (R Z7515 u28 28) u44 44),(R u1 Z103 1)⟩,⟨(R Z1196 u88 88),Z4318,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1946,Z5138,Z1946,Z1946⟩,⟨Z2633,Z6200,Z2633,Z2633⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),Z3616,Z7744,(R (R Z325 u8 8) u15 15)⟩,⟨Z1388,(R Z4560 u103 103),Z1388,Z1388⟩,⟨(R u109 Z2122 109),Z5430,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2771,Z6620,Z2771,Z2771⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z3813,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u93 Z1528 93),(R (R Z4788 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2301 45),Z5596,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u49 Z2895 49),Z6857,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z999,(R (R Z4012 u8 8) u72 72),Z999,Z999⟩,⟨Z1799,(R (R Z4858 u8 8) u72 72),Z1799,Z1799⟩,⟨(R u49 Z2490 49),(R Z5794 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3045,(R (R (R Z7157 u44 44) u64 64) u128 128),Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3098,(R (R Z7271 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1042,(R (R Z4038 u8 8) u72 72),Z1042,Z1042⟩,⟨(R Z1840 u44 44),(R (R (R Z4881 u8 8) u72 72) u103 103),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2523 49),Z5980,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3413,(R (R (R Z7551 u44 44) u64 64) u128 128),(R (R Z188 u72 72) u76 76)⟩,⟨(R u29 Z1255 29),Z4368,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,Z5316,Z1973,Z1973⟩,⟨Z2664,(R (R Z6400 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R u106 Z492 106),Z3679,(R (R Z7796 u64 64) u128 128),(R u106 Z492 106)⟩,⟨Z1446,(R Z4643 u103 103),Z1446,Z1446⟩,⟨(R u106 Z2188 106),(R Z5465 u103 103),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2801,(R (R Z6688 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z920,Z3863,Z920,Z920⟩,⟨(R u93 Z1583 93),(R (R Z4810 u8 8) u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5671,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u106 Z2978 106),Z6909,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3179 u64 64),(R (R Z7331 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R u24 Z1108 24),Z4148,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1860,(R (R Z4903 u8 8) u72 72),Z1860,Z1860⟩,⟨(R u113 Z2555 113),Z6048,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3498,(R Z7613 u44 44),(R Z244 u77 77)⟩,⟨(R Z1333 u28 28),Z4435,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2035,Z5379,Z2035,Z2035⟩,⟨(R u49 Z2682 49),(R Z6516 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3722,(R Z7823 u44 44),(R u79 Z556 79)⟩,⟨(R u29 Z1475 29),Z4718,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2223,Z5526,Z2223,Z2223⟩,⟨Z2835,(R Z6795 u28 28),Z2835,Z2835⟩⟩,⟨⟨Z941,Z3885,Z941,Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4827 u8 8) u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2364 109),Z5721,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3002,Z7004,Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3255,(R (R Z7387 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1148,Z4278,Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z5111,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2602 113),Z6132,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3574,(R Z7718 u28 28),(R Z294 u72 72)⟩,⟨Z1355,Z4520,Z1355,Z1355⟩,⟨(R (R Z2079 u72 72) u103 103),Z5409,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2749,(R Z6575 u44 44),Z2749,Z2749⟩⟩,⟨⟨Z696,Z3769,Z696,Z696⟩,⟨Z1500,(R (R Z4759 u8 8) u72 72),Z1500,Z1500⟩,⟨Z2273,Z5558,Z2273,Z2273⟩,⟨(R Z2861 u64 64),Z6839,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z982,(R (R Z3998 u8 8) u72 72),Z982,Z982⟩,⟨Z1754,(R (R Z4845 u8 8) u72 72),Z1754,Z1754⟩,⟨(R (R Z2456 u44 44) u64 64),Z5760,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3030,(R Z7088 u44 44),Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3333,(R (R (R Z7521 u28 28) u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1200,Z4325,Z1200,Z1200⟩,⟨Z1950,Z5146,Z1950,Z1950⟩,⟨Z2642,Z6228,Z2642,Z2642⟩⟩,⟨⟨(R u1 Z408 1),Z3632,(R Z7752 u44 44),(R u1 Z408 1)⟩,⟨Z1393,Z4578,Z1393,Z1393⟩,⟨(R u106 Z2166 106),(R Z5435 u103 103),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2775,(R (R Z6628 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z830,Z3828,Z830,Z830⟩,⟨(R u93 Z1532 93),(R (R Z4793 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2305 45),Z5604,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u113 Z2928 113),(R Z6863 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u24 Z1008 24),(R (R Z4016 u8 8) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1813 u103 103),(R (R Z4863 u8 8) u72 72),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2507 113),Z5805,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3049,(R (R Z7172 u64 64) u128 128),Z3049,Z3049⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3102,Z7278,(R u65 Z24 65)⟩,⟨Z1065,(R (R Z4042 u8 8) u72 72),Z1065,Z1065⟩,⟨Z1848,(R (R Z4891 u8 8) u72 72),Z1848,Z1848⟩,⟨(R u49 Z2527 49),Z6000,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3437,(R Z7580 u28 28),(R (R Z192 u72 72) u76 76)⟩,⟨(R u93 Z1286 93),Z4377,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1983,Z5331,Z1983,Z1983⟩,⟨Z2669,Z6420,Z2669,Z2669⟩⟩,⟨⟨(R u106 Z504 106),Z3690,(R Z7801 u44 44),(R u106 Z504 106)⟩,⟨Z1454,Z4680,Z1454,Z1454⟩,⟨Z2209,(R Z5482 u103 103),Z2209,Z2209⟩,⟨Z2805,Z6704,Z2805,Z2805⟩⟩,⟨⟨Z924,Z3873,Z924,Z924⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z4814 u8 8) u72 72),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2333 45),Z5677,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u106 Z2984 106),(R Z6948 u28 28),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3183,(R (R (R Z7352 u28 28) u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1127,Z4168,Z1127,Z1127⟩,⟨Z1864,Z5084,Z1864,Z1864⟩,⟨Z2574,Z6068,Z2574,Z2574⟩⟩,⟨⟨Z265,Z3506,(R (R Z7629 u64 64) u128 128),Z265⟩,⟨Z1341,Z4464,Z1341,Z1341⟩,⟨Z2042,Z5384,Z2042,Z2042⟩,⟨(R u113 Z2714 113),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3738,(R (R (R Z7829 u44 44) u64 64) u128 128),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1483 29),Z4724,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2230,Z5531,Z2230,Z2230⟩,⟨(R Z2839 u103 103),(R (R Z6805 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z957,Z3963,Z957,Z957⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4832 u8 8) u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2384 45),(R Z5729 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3007,(R Z7017 u44 44),Z3007,Z3007⟩⟩⟩,⟨⟨⟨Z88,(R Z3261 u128 128),(R Z7490 u28 28),Z88⟩,⟨Z1167,Z4296,Z1167,Z1167⟩,⟨Z1925,Z5115,Z1925,Z1925⟩,⟨(R u113 Z2612 113),Z6148,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z298,Z3579,(R (R (R Z7731 u28 28) u64 64) u128 128),Z298⟩,⟨Z1359,Z4538,Z1359,Z1359⟩,⟨Z2083,Z5416,Z2083,Z2083⟩,⟨Z2754,Z6588,Z2754,Z2754⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z3793,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1504 29),(R (R Z4764 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u106 Z2280 106),(R Z5565 u103 103),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z2878,Z6843,Z2878,Z2878⟩⟩,⟨⟨Z986,(R (R Z4002 u8 8) u72 72),Z986,Z986⟩,⟨Z1765,(R (R Z4849 u8 8) u72 72),Z1765,Z1765⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5775,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3034,Z7093,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3341,(R (R Z7530 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u24 Z1206 24),Z4336,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1956,(R Z5157 u103 103),Z1956,Z1956⟩,⟨Z2648,Z6260,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z440 65),Z3639,(R Z7769 u44 44),(R u65 Z440 65)⟩,⟨Z1402,Z4588,Z1402,Z1402⟩,⟨(R u106 Z2175 106),Z5443,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2779,(R Z6644 u44 44),Z2779,Z2779⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3843,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1536 93),(R (R Z4797 u8 8) u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2310 45),(R Z5617 u103 103),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2942,Z6869,Z2942,Z2942⟩⟩,⟨⟨Z1023,(R (R (R Z4020 u8 8) u72 72) u103 103),Z1023,Z1023⟩,⟨Z1818,(R (R Z4867 u8 8) u72 72),Z1818,Z1818⟩,⟨(R u113 Z2511 113),Z5814,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3054,Z7206,Z3054,Z3054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u45 (R u29 Z3115 29) 45),(R (R Z7289 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),(R (R Z4047 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,(R (R Z4895 u8 8) u72 72),Z1852,Z1852⟩,⟨(R u49 Z2531 49),Z6016,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3455,Z7588,(R u1 Z201 1)⟩,⟨(R u93 Z1299 93),Z4406,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1998,Z5357,Z1998,Z1998⟩,⟨Z2673,Z6436,Z2673,Z2673⟩⟩,⟨⟨(R u12 Z515 12),Z3699,(R (R Z7807 u64 64) u128 128),(R u12 Z515 12)⟩,⟨(R Z1463 u76 76),Z4690,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R Z2213 u44 44),Z5497,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2815,Z6734,Z2815,Z2815⟩⟩,⟨⟨Z928,Z3877,Z928,Z928⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z4818 u8 8) u72 72) u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z5684 u103 103),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u106 Z2988 106),Z6957,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3207 u128 128),Z7362,(R u1 Z45 1)⟩,⟨Z1139,Z4188,Z1139,Z1139⟩,⟨Z1868,Z5091,Z1868,Z1868⟩,⟨(R u49 Z2578 49),Z6084,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3545,(R (R Z7698 u28 28) u44 44),(R Z270 u8 8)⟩,⟨Z1345,Z4476,Z1345,Z1345⟩,⟨(R Z2053 u8 8),Z5388,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2731,Z6548,Z2731,Z2731⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3759,(R (R Z7836 u64 64) u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),Z4732,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2237,Z5541,Z2237,Z2237⟩,⟨(R u24 Z2844 24),Z6812,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z967,(R (R Z3986 u8 8) u72 72),Z967,Z967⟩,⟨Z1735,(R (R Z4836 u8 8) u72 72),Z1735,Z1735⟩,⟨(R u45 Z2396 45),Z5747,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3016,(R (R Z7030 u64 64) u128 128),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3319,Z7495,(R u1 Z92 1)⟩,⟨Z1190,Z4304,Z1190,Z1190⟩,⟨Z1940,Z5127,Z1940,Z1940⟩,⟨(R u113 Z2616 113),Z6164,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z319,Z3596,(R (R Z7740 u64 64) u128 128),Z319⟩,⟨(R Z1382 u28 28),Z4551,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5420,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2764,(R Z6604 u44 44),Z2764,Z2764⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z3800,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u29 Z1508 29),(R (R Z4784 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2297 45),Z5583,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6850,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z992,(R (R Z4007 u8 8) u72 72),Z992,Z992⟩,⟨Z1783,(R (R Z4854 u8 8) u72 72),Z1783,Z1783⟩,⟨(R u80 Z2474 80),Z5788,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3041,(R (R Z7144 u64 64) u128 128),Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z139,Z3357,Z7536,Z139⟩,⟨(R u24 Z1214 24),Z4354,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1962,Z5163,Z1962,Z1962⟩,⟨Z2652,Z6284,Z2652,Z2652⟩⟩,⟨⟨(R Z455 u77 77),Z3645,(R (R Z7775 u64 64) u128 128),(R Z455 u77 77)⟩,⟨Z1409,Z4608,Z1409,Z1409⟩,⟨(R u106 Z2179 106),Z5451,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2783,(R (R (R Z6652 u44 44) u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3852,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z4801 u8 8) u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2315 109),Z5623,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2959,(R (R Z6877 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z1030,(R (R Z4028 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1824,(R (R Z4872 u8 8) u72 72),Z1824,Z1824⟩,⟨(R u113 Z2515 113),(R Z5827 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3080,(R Z7240 u28 28),Z3080,Z3080⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40687 ok40687)
