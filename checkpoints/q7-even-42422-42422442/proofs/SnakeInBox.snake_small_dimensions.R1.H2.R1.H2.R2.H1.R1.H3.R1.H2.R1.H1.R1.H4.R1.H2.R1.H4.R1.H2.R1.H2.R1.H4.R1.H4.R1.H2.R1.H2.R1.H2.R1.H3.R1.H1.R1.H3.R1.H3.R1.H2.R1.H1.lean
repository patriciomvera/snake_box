import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s32184 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326223) (lf 8781713105571002810380) (lf 57349)) (node (lf 6509813777) (lf 954873085252239432) (lf 9076861061328427384936) (lf 6509813777)) (node (lf 4362592287) (lf 8855220876281263800364) (lf 4362592287) (lf 4362592287)) (node (lf 1826975) (lf 90168208441380) (lf 1826975) (lf 1826975))) (node (node (lf 110511187370117) (lf 3211591) (lf 738672806958759958) (lf 110511187370117)) (node (lf 7046832137) (lf 1080950779503951888) (lf 7046832137) (lf 7046832137)) (node (lf 4899528773) (lf 8855401024664405458996) (lf 4899528773) (lf 4899528773)) (node (lf 7986798631) (lf 129752774836280) (lf 7986798631) (lf 7986798631))) (node (node (lf 44533509398541) (lf 89620398407696) (lf 8781587017975575740452) (lf 44533509398541)) (node (lf 8781505959783715618958) (lf 8264843990133075312664) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159822) (lf 139652339056726) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 70926084186193) (lf 1108019659154571380) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 118208171532423) (lf 1008895937332641822) (lf 1153018270220599344) (lf 118208171532423)) (node (lf 93694038668630720082395158) (lf 7822230220953321111580) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167561) (lf 1130485979371716622) (lf 5839167561) (lf 5839167561)) (node (lf 16577781975) (lf 8781532959386884407304) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1204363) (lf 3473695) (lf 8781397854696597929998) (lf 1204363)) (node (lf 303139) (lf 14362632278) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 109962706092076) (lf 17114325167) (lf 17114325167)) (node (lf 827459) (lf 91269867438118) (lf 827459) (lf 827459))) (node (node (lf 24740957921293) (lf 3227993) (lf 1153003976569323542) (lf 24740957921293)) (node (lf 33538393350157) (lf 1080959575597105168) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107132035269) (lf 116560447045686) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 1071964473856475204) (lf 15638241481) (lf 15638241481))) (node (node (lf 46731190542357) (lf 123156241842192) (lf 8707655927592038826022) (lf 46731190542357)) (node (lf 35737416605713) (lf 98966247473176) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396716473473078722576) (lf 1130500272620437512) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507192074449) (lf 6124985639985762959368) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825410069) (lf 963877534184423468) (lf 1098986069003108408) (lf 3825410069)) (node (lf 35737953558581) (lf 109961632350236) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 738675560972320788) (lf 761931) (lf 761931)) (node (lf 2056427) (lf 9076861008551869251592) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 738671707447132180) (lf 11074084997)) (node (lf 1026915284114751620) (lf 783709901133381648) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140750441906352) (lf 8265006131814288850990) (lf 140750441906352) (lf 140750441906352)) (node (lf 1925315) (lf 1130538757541249062) (lf 1925315) (lf 1925315))) (node (node (lf 918828891447050372) (lf 3244397) (lf 792723698129174564) (lf 918828891447050372)) (node (lf 130304812916909) (lf 918839882200645648) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551710733) (lf 117660629778496) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057627309) (lf 138005084799046) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136316053) (lf 1008895936929988632) (lf 9445615762534310641702) (lf 117110136316053)) (node (lf 3691421747) (lf 8265105198911463276568) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 1130537656016338952) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445818464106941382832) (lf 9002749773083725561864) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 253979) (lf 13087653934) (lf 1153052355081388088) (lf 253979)) (node (lf 1548467) (lf 7084333437505344225310) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 1130537656821645332) (lf 2056403) (lf 2056403)) (node (lf 70927023611969) (lf 6493992581253686394892) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764852231) (lf 3391803) (lf 81368558534676) (lf 4764852231)) (node (lf 2617548809) (lf 900805692213133328) (lf 2617548809) (lf 2617548809)) (node (lf 112713432342661) (lf 7379562419573154644020) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 1071953478740197424) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745222791) (lf 3342709) (lf 1098968476816965668) (lf 11745222791)) (node (lf 91277957943850287122169894) (lf 1008918473160097808) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 9371954905720602493000) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718443) (lf 1130534363923857512) (lf 17114718443) (lf 17114718443))) (node (node (lf 84023517438318590189256710) (lf 963877533110681628) (lf 1062946276330897456) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337380) (lf 6641602571436743295004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653250196) (lf 137998104985612) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443662549) (lf 8707655911099364409352) (lf 16443662549) (lf 16443662549))) (node (node (lf 2080563215) (lf 900825489529700416) (lf 1044949469739221062) (lf 2080563215)) (node (lf 4362575925) (lf 7896107270340352737310) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 1130533258909286422) (lf 14832738461) (lf 14832738461)) (node (lf 3285391) (lf 7674638245168773726220) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548871) (lf 3195157) (lf 6493929531958414721038) (lf 548871)) (node (lf 6509797401) (lf 13423370312) (lf 6509797401) (lf 6509797401)) (node (lf 8523341879) (lf 7822230229749414133804) (lf 8523341879) (lf 8523341879)) (node (lf 794705) (lf 1044925283906158628) (lf 794705) (lf 794705))) (node (node (lf 900803497552822404) (lf 3342663) (lf 8781388851895389683734) (lf 900803497552822404)) (node (lf 1400875) (lf 810742494416699408) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 9371954894725486215220) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 138005084799032) (lf 15638257831) (lf 15638257831))) (node (node (lf 5436219409) (lf 89620801110032) (lf 8707908128071660404772) (lf 5436219409)) (node (lf 35737416622125) (lf 7895918115857467949080) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395977) (lf 698134917183275016) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129454063665) (lf 5460866824533992112136) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7896026205551489900690) (lf 13087522846) (lf 9445669811227397324848) (lf 7896026205551489900690)) (node (lf 93696104730989123407757334) (lf 7822239228152575868956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839069209) (lf 792718756098211854) (lf 5839069209) (lf 5839069209)) (node (lf 17249001717) (lf 936823494653034504) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1597587) (lf 3326241) (lf 8707655914397899292686) (lf 1597587)) (node (lf 1400995) (lf 15033720928) (lf 1400995) (lf 1400995)) (node (lf 4362543153) (lf 112161729380396) (lf 4362543153) (lf 4362543153)) (node (lf 942187) (lf 1130511269750145062) (lf 942187) (lf 942187))) (node (node (lf 80999653353768227677749252) (lf 3359067) (lf 9076843001849941131286) (lf 80999653353768227677749252)) (node (lf 90673421184014633310388236) (lf 864790088797028368) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127557309112516) (lf 9371954895824997842998) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040960235) (lf 1130538759554515012) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840614172431630340) (lf 548880) (lf 882796790993584166) (lf 83418980840614172431630340)) (node (lf 7583834161) (lf 100065759117336) (lf 7583834161) (lf 7583834161)) (node (lf 15101206729) (lf 1130511267736879112) (lf 15101206729) (lf 15101206729)) (node (lf 141303419347177) (lf 8707529810309797806088) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825410057) (lf 1080971124496269356) (lf 129749620408376) (lf 3825410057)) (node (lf 35737953558553) (lf 112160655638556) (lf 35737953558553) (lf 35737953558553)) (node (lf 680011) (lf 1130500273425743892) (lf 680011) (lf 680011)) (node (lf 115457138711704186634747966) (lf 6051171644292049518604) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13221601413) (lf 3440943) (lf 9076536755975767752724) (lf 13221601413)) (node (lf 3691372583) (lf 900803493189845008) (lf 3691372583) (lf 3691372583)) (node (lf 680003) (lf 109962840309806) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 882802294390292528) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 3162479) (lf 8560081973902582349860) (lf 1171471)) (node (lf 6936768500368374268044) (lf 1080969471201902608) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 9372026958916594040896) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218401956012) (lf 1044949473161969744) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 117110136283269) (lf 13087473688) (lf 1153012772662460454) (lf 117110136283269)) (node (lf 12282388627) (lf 9371954879332323426328) (lf 12282388627) (lf 12282388627)) (node (lf 5704818709) (lf 1153059502443986952) (lf 5704818709) (lf 5704818709)) (node (lf 16577896691) (lf 7231871349203642138632) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269899) (lf 1008905283517022260) (lf 1062957271447289924) (lf 1269899)) (node (lf 1564851) (lf 98966650126366) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 1130493676490096662) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067233) (lf 8560027917512914272268) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 1098959680723943444) (lf 10134560903)) (node (lf 7046832167) (lf 1008892084880637968) (lf 7046832167) (lf 7046832167)) (node (lf 8412670172896167502018) (lf 8855301945472603127860) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 1107982275759226928) (lf 15906676901) (lf 15906676901))) (node (node (lf 1140973581) (lf 3449251) (lf 7674728330355460833316) (lf 1140973581)) (node (lf 97318524510375) (lf 1080980466318344208) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707800064226900869260) (lf 117661435084876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718383) (lf 1130534364192292972) (lf 17114718383) (lf 17114718383))) (node (node (lf 87421443301523) (lf 10940022812) (lf 1153018270220484656) (lf 87421443301523)) (node (lf 1098981675319574692) (lf 7527046286976412385308) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5839052823) (lf 137998105100300) (lf 5839052823) (lf 5839052823)) (node (lf 16443416757) (lf 882780298319167496) (lf 16443416757) (lf 16443416757))) (node (node (lf 999886538786652302) (lf 918839882200670272) (lf 1062977062656868422) (lf 999886538786652302)) (node (lf 4094074909) (lf 8265096195010743402526) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 747687708499165220) (lf 6510338079) (lf 6510338079)) (node (lf 3449251) (lf 936825693676175372) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3326231) (lf 7231862345302922264590) (lf 1138821)) (node (lf 4362280977) (lf 13690830915) (lf 4362280977) (lf 4362280977)) (node (lf 12953575607) (lf 98967589650476) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942032) (lf 1071946881670430756) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1006739467) (lf 3178833) (lf 792716001547780118) (lf 1006739467)) (node (lf 15772000427) (lf 954857684640038928) (lf 15772000427) (lf 15772000427)) (node (lf 5436416069) (lf 8265006136212335362102) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365787996326) (lf 107762541969476) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 10134659219) (lf 107214061027344) (lf 9076861023945032040484) (lf 10134659219)) (node (lf 3288719377) (lf 8264916047727113371672) (lf 3288719377) (lf 3288719377)) (node (lf 53331750395921) (lf 1130484879457419272) (lf 53331750395921) (lf 53331750395921)) (node (lf 111225344864161882050265136) (lf 7231754255613330292744) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1253401) (lf 878297596391964716) (lf 9003074054247129382960) (lf 1253401)) (node (lf 105015642742935) (lf 7379562406379015110684) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510157849) (lf 137998239318030) (lf 6510157849) (lf 6510157849)) (node (lf 140753999134952) (lf 1098953083654291464) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 8560172033800502018062) (lf 2483101701)) (node (lf 3020201989) (lf 16107044931) (lf 3020201989) (lf 3020201989)) (node (lf 96718788228421268288241712) (lf 123156845821996) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990885) (lf 1130517866820010022) (lf 1990885) (lf 1990885))) (node (node (lf 112710479093899) (lf 3162467) (lf 7231871364596804927524) (lf 112710479093899)) (node (lf 97318390292621) (lf 12080021520) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044949476249731208) (lf 109964048269376) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 138002668585030) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235091) (lf 734173610880778264) (lf 1071947978161717286) (lf 117108257235091)) (node (lf 132503030849709) (lf 105563317338136) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353741) (lf 1130517864806744072) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347121) (lf 6125057697579801018376) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 84122774184073) (lf 1144008874291871788) (lf 1044949469739221048) (lf 84122774184073)) (node (lf 4362543129) (lf 117658213859356) (lf 4362543129) (lf 4362543129)) (node (lf 1810635) (lf 137998641971220) (lf 1810635) (lf 1810635)) (node (lf 141304358887615) (lf 666609714423037964) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 7231862348606289805445) (lf 3424565) (lf 8560036929110215540756) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 10200743952) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 123156980039726) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 936845489918836784) (lf 7047258181) (lf 7047258181))) (node (node (lf 9961448974183116652550) (lf 3342703) (lf 9076590807967389319204) (lf 9961448974183116652550)) (node (lf 8707709974640019669132) (lf 954873077803057168) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 112163608428616) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574767) (lf 1130534362313244752) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822230218758660702340) (lf 774708756574732316) (lf 9445777892120896274470) (lf 7822230218758660702340)) (node (lf 31339638579237) (lf 7084261378811794538524) (lf 31339638579237) (lf 31339638579237)) (node (lf 117112149942421) (lf 1130484879725854732) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880243) (lf 8707610875103090622472) (lf 16577880243) (lf 16577880243))) (node (node (lf 103914386137229) (lf 864791194952532022) (lf 1153029265336877124) (lf 103914386137229)) (node (lf 1466539) (lf 100066161770526) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 1130500273559961622) (lf 6241820749) (lf 6241820749)) (node (lf 17248952545) (lf 7231871351402665394188) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 8560172037099036901396) (lf 11208417415)) (node (lf 3825606693) (lf 774706000279355408) (lf 3825606693) (lf 3825606693)) (node (lf 8412670172895966150788) (lf 8265042163909842763828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 107762541953080) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3288473615) (lf 3359103) (lf 9445615761434799013924) (lf 3288473615)) (node (lf 131403519221903) (lf 14362001424) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730827) (lf 139651667968076) (lf 16040730827) (lf 16040730827)) (node (lf 70926084202605) (lf 1108015261108060268) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 100615985504407) (lf 774708756708950046) (lf 8707746005082144538672) (lf 100615985504407)) (node (lf 1098981675319459988) (lf 6715398554930970476572) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804116164759) (lf 1130531059214909452) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975031351) (lf 1062924286098341896) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 2080612377) (lf 1008913531800387648) (lf 1153051255569743942) (lf 2080612377)) (node (lf 12953559197) (lf 8855446048566051340318) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 1130500274499485732) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 882782497476739084) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 9076536752677232869390) (lf 1138823)) (node (lf 10625756948515482959888) (lf 14227767363) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 12819292335) (lf 8855301941074556616748) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668560) (lf 1153059504323035172) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 11476787339) (lf 3408215) (lf 882787994900561942) (lf 11476787339)) (node (lf 1417261) (lf 819750793317302288) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 109963377180726) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 1044942876092203076) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161207443) (lf 109964249595920) (lf 7231916401692590342182) (lf 14161207443)) (node (lf 62125695688721) (lf 8855220865286147522584) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843385361) (lf 1130493675550572552) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107241) (lf 9445363544462503018504) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759301641) (lf 918828887084204067) (lf 107756837699640) (lf 31337759301641)) (node (lf 1107989974220161174) (lf 8855301932278463594524) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1549285556453179416) (lf 1062934733740933134) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 17181868264) (lf 8707800026287440527368) (lf 17181868264) (lf 17181868264)))) (node (node (node (lf 4630683653) (lf 3457321) (lf 6125057704176870785044) (lf 4630683653)) (node (lf 125906229502117) (lf 17047249022) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151792) (lf 8264952088618760306734) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990887) (lf 1130533259983028262) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835717) (lf 3260777) (lf 8707610890496253411364) (lf 112711552835717)) (node (lf 103915728511141) (lf 1080963973643681808) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925323) (lf 8855392024062220468288) (lf 1925323) (lf 1925323)) (node (lf 132507057873101) (lf 138004547862598) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 99516339658901) (lf 864780748853870616) (lf 882796791127900198) (lf 99516339658901)) (node (lf 131953275027628) (lf 8265060162915189489688) (lf 131953275027628) (lf 131953275027628)) (node (lf 14430150867) (lf 1130533257969762312) (lf 14430150867) (lf 14430150867)) (node (lf 132506789224625) (lf 738665110377365512) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 84122707067016) (lf 1008901984982138926) (lf 1062977062656868408) (lf 84122707067016)) (node (lf 516139) (lf 139648446742556) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 1062934734143586324) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 8781316788803793485836) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617319431) (lf 3473719) (lf 7674638249566820237332) (lf 2617319431)) (node (lf 1035927981061849222) (lf 783712100156669968) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681079912863791333380) (lf 7379517383576880857140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 1062946276330831899) (lf 7852564549) (lf 7852564549))) (node (node (lf 10671480971) (lf 3482023) (lf 936838887815708708) (lf 10671480971)) (node (lf 61026184060967) (lf 13422362640) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 116561655005256) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194343) (lf 1153059507275825232) (lf 16175194343) (lf 16175194343))) (node (node (lf 47832447000599) (lf 878307490923020316) (lf 882802288551723056) (lf 47832447000599)) (node (lf 64325255864357) (lf 8264852999531353325596) (lf 64325255864357) (lf 64325255864357)) (node (lf 990909030104334484) (lf 1130494775330652172) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1675403390463279188) (lf 7231916385199915925512) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 990895282651873428) (lf 1080971125167358006) (lf 9445669822222513602628) (lf 990895282651873428)) (node (lf 2056363) (lf 8265006123018195828766) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 1130511268676403222) (lf 15101305037) (lf 15101305037)) (node (lf 1157564758318907584) (lf 8707610877302113878028) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 4899086345) (lf 3260741) (lf 6125057705276382412822) (lf 4899086345)) (node (lf 7046897701) (lf 918821190502694928) (lf 7046897701) (lf 7046897701)) (node (lf 98531217821732469624815622) (lf 8265060178308352278580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 114359611818040) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175837705) (lf 3473791) (lf 1098968476817080356) (lf 26939175837705)) (node (lf 7010555477762724118670) (lf 5829873772398985314328) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040681615) (lf 131955623329876) (lf 16040681615) (lf 16040681615)) (node (lf 70926084202545) (lf 1099009161364930670) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 118209782161559) (lf 900806791725080606) (lf 1044931877553094704) (lf 118209782161559)) (node (lf 65424767508519) (lf 95667980976156) (lf 65424767508519) (lf 65424767508519)) (node (lf 135254360342678) (lf 1130534357749841932) (lf 135254360342678) (lf 135254360342678)) (node (lf 16577880247) (lf 882780298453483528) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080579601) (lf 12885450816) (lf 9003074071839315427408) (lf 2080579601)) (node (lf 864795044384964764) (lf 139648580960286) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1827031) (lf 882795697320525860) (lf 1827031) (lf 1827031)) (node (lf 3326221) (lf 1152998479011299340) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3375377) (lf 9076861010750892507148) (lf 90117)) (node (lf 6510092319) (lf 963880284506996808) (lf 9076870070726705397868) (lf 6510092319)) (node (lf 8523358271) (lf 7084360466799689891884) (lf 8523358271) (lf 8523358271)) (node (lf 17114587295) (lf 137999715713060) (lf 17114587295) (lf 17114587295))) (node (node (lf 83572078723204) (lf 3227975) (lf 7674584207470803320854) (lf 83572078723204)) (node (lf 7046897673) (lf 10603446288) (lf 7046897673) (lf 7046897673)) (node (lf 57729259987013) (lf 117659824472116) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 138004547862584) (lf 6912794663) (lf 6912794663))) (node (node (lf 3288473609) (lf 107212584452112) (lf 9002947946860493013028) (lf 3288473609)) (node (lf 8781505959233624260750) (lf 85772107743256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130856783577230) (lf 131956428636256) (lf 130856783577230) (lf 130856783577230)) (node (lf 70926084186161) (lf 1130538762775740532) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 118209782210711) (lf 1008913529518686238) (lf 8560226095687728234544) (lf 118209782210711)) (node (lf 93696104730989123407855654) (lf 8264952078723155656732) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167513) (lf 738675560569667598) (lf 5839167513) (lf 5839167513)) (node (lf 16577781943) (lf 9002893888271801679880) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335435) (lf 3490079) (lf 9445480641351349747726) (lf 1335435)) (node (lf 319523) (lf 14362001475) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 7822338316140471222316) (lf 17114325151) (lf 17114325151)) (node (lf 876647) (lf 91267719954470) (lf 876647) (lf 876647))) (node (node (lf 42333143965709) (lf 3277145) (lf 882787995034877974) (lf 42333143965709)) (node (lf 59926672416781) (lf 11677319184) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455598217) (lf 8855401025763917086774) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145161) (lf 1130534361507938372) (lf 16175145161) (lf 16175145161))) (node (node (lf 46732801155093) (lf 123158389325840) (lf 9002803832771928522790) (lf 46732801155093)) (node (lf 62126769446957) (lf 7822239225953552613400) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027432137) (lf 85221278416904) (lf 14027432137) (lf 14027432137)) (node (lf 132507192074417) (lf 6493920521460625080328) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 204821) (lf 1008900885470511148) (lf 1153029265336860728) (lf 204821)) (node (lf 3825655861) (lf 7822338307344378200092) (lf 3825655861) (lf 3825655861)) (node (lf 1007709) (lf 1130493676355878932) (lf 1007709) (lf 1007709)) (node (lf 2089087) (lf 9445795890026731372552) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221568645) (lf 3522861) (lf 7674584206371291693076) (lf 13221568645)) (node (lf 1026919682161262724) (lf 810731499300257808) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 565315) (lf 8855301942174068244526) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1153059504457252902) (lf 1925283) (lf 1925283))) (node (node (lf 918828892453707914) (lf 3260781) (lf 7231916400593078714404) (lf 918828892453707914)) (node (lf 130304007577741) (lf 954868679756480528) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 8855446067257749012544) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218402152652) (lf 138005219033158) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 99516339626117) (lf 1008913529116033048) (lf 1044926379994955814) (lf 99516339626117)) (node (lf 12282405043) (lf 117657945423896) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 1107970729612066824) (lf 1744981) (lf 1744981)) (node (lf 9445818463007429755056) (lf 9445471630853560107016) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1286299) (lf 819754099167117364) (lf 1153055653616320568) (lf 1286299)) (node (lf 1548459) (lf 8264925058224903012382) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 1153006726691160084) (lf 1728667) (lf 1728667)) (node (lf 70926084087873) (lf 738667308461096972) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 4764917767) (lf 3440955) (lf 936830091722686484) (lf 4764917767)) (node (lf 7046750245) (lf 918820090991050768) (lf 7046750245) (lf 7046750245)) (node (lf 117111478853765) (lf 7822284277342989189172) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 1130534360165761072) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745353871) (lf 3252619) (lf 1107975676205924388) (lf 11745353871)) (node (lf 91277957880799342247591950) (lf 1080976068271767568) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306960629901) (lf 131954818023496) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943791) (lf 1130537662458789992) (lf 16040943791) (lf 16040943791))) (node (node (lf 84023517546408279848181778) (lf 1008895937198424092) (lf 1071953475719856176) (lf 84023517546408279848181778)) (node (lf 134702322573461) (lf 6715389547731715719196) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 882790748511567884) (lf 1761367) (lf 1761367)) (node (lf 16443662517) (lf 8781442887394336833544) (lf 16443662517) (lf 16443662517))) (node (node (lf 86441664369572064459407374) (lf 900825483422752832) (lf 1062963868517138502) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 109961766567966) (lf 4362575917) (lf 4362575917)) (node (lf 1008927826794610844) (lf 1130534358420930582) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3318163) (lf 8560081960708442816524) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 6125057700878335901710) (lf 155659)) (node (lf 4362313745) (lf 1144024264971190339) (lf 4362313745) (lf 4362313745)) (node (lf 4228243487) (lf 7896017206044386557996) (lf 4228243487) (lf 4228243487)) (node (lf 1056865) (lf 1130531060825522212) (lf 1056865) (lf 1056865))) (node (node (lf 109961364447366) (lf 3375437) (lf 9002749780780306956310) (lf 109961364447366)) (node (lf 3154485291) (lf 864785690750451728) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 131953475846196) (lf 7047028807) (lf 7047028807)) (node (lf 16577847527) (lf 138005219033144) (lf 16577847527) (lf 16577847527))) (node (node (lf 82209907429028706310520840) (lf 107212987154448) (lf 9003056033251550101540) (lf 82209907429028706310520840)) (node (lf 26941189365777) (lf 8264852997332330070040) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843418185) (lf 1130480481410842632) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926083956785) (lf 6051162634893771505672) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 7896026202252887867526) (lf 1144001175226966046) (lf 8707908134668730171440) (lf 7896026202252887867526)) (node (lf 93696104730988573316399126) (lf 8264961085922410414108) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510256201) (lf 85221681070094) (lf 6510256201) (lf 6510256201)) (node (lf 16577896681) (lf 1044909887320539144) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 9445525677347623534606) (lf 7158066364012550996100)) (node (lf 1466531) (lf 15033172035) (lf 1466531) (lf 1466531)) (node (lf 70922862534705) (lf 116559775957036) (lf 70922862534705) (lf 70922862534705)) (node (lf 106994141370981130044981282) (lf 91269867552806) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000833945388945089052676) (lf 3391835) (lf 9076861016248450646038) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651596) (lf 954862082686615568) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114362699776136) (lf 131953610063926) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906726091) (lf 1153029267149291588) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840616371656237060) (lf 1597456) (lf 91264163184678) (lf 83418980840616371656237060)) (node (lf 7583703057) (lf 7379562404179991855128) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 85221278531592) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856721) (lf 9445399573259522048008) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 204809) (lf 11544059948) (lf 134148203790392) (lf 204809)) (node (lf 3825655833) (lf 8855392004271011168284) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608356753915930) (lf 85222083723284) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457138711704186634616894) (lf 6493893502061884063756) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 6494001592850987663380) (lf 11074183301)) (node (lf 6912663591) (lf 963853888912556048) (lf 6912663591) (lf 6912663591)) (node (lf 1614019) (lf 7896161322331974303790) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1130511270421233712) (lf 1876069) (lf 1876069))) (node (node (lf 25840603766799) (lf 3244399) (lf 8707655926492527198244) (lf 25840603766799)) (node (lf 8707709976289488486564) (lf 12885426192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 139650862661696) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 1130531063778312272) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6641530511650192507012) (lf 1143997876692082712) (lf 8560226090190170095654) (lf 6641530511650192507012)) (node (lf 16308953267) (lf 131951596797976) (lf 16308953267) (lf 16308953267)) (node (lf 7852433429) (lf 698136016963354636) (lf 7852433429) (lf 7852433429)) (node (lf 16443662547) (lf 747672309632122888) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286173) (lf 1080971125033140276) (lf 1071964470836248644) (lf 1286173)) (node (lf 1564843) (lf 7084369466302363254814) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 747682760361295894) (lf 1810525) (lf 1810525)) (node (lf 17249067201) (lf 8781388846397831544844) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 1153002877057695764) (lf 11208302727)) (node (lf 3825524745) (lf 1080949679992307728) (lf 3825524745) (lf 3825524745)) (node (lf 7822338331541218279556) (lf 105565196386356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 1130538758212337712) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854093) (lf 3187075) (lf 8560172045895129923620) (lf 26939175854093)) (node (lf 97318524477583) (lf 14227767312) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 123158993305676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9372026984762366017710) (lf 1099008061853302892) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615582834835) (lf 10469531676) (lf 882802288686039088) (lf 100615582834835)) (node (lf 1098981675319574676) (lf 8264916049926136627228) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 7986667543) (lf 936833944040112140) (lf 7986667543) (lf 7986667543)) (node (lf 1103514964915290292) (lf 74771488768008) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 999903581552459926) (lf 918841539252813888) (lf 1099005860212703302) (lf 999903581552459926)) (node (lf 4094009373) (lf 116558836432926) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 1130494776941264932) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 1044912086343680012) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 738668408912248846) (lf 1204357)) (node (lf 6509764625) (lf 13691805772) (lf 6509764625) (lf 6509764625)) (node (lf 12953575599) (lf 100067101294636) (lf 12953575599) (lf 12953575599)) (node (lf 123709958095056) (lf 1130534359360454692) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9597722763) (lf 3211601) (lf 792716002487304214) (lf 9597722763)) (node (lf 11745452171) (lf 963864884028997648) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 105565330604086) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 138001863196740) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 98966985670672) (lf 9076870031144286797860) (lf 12013707411)) (node (lf 7583703087) (lf 94568200896536) (lf 7583703087) (lf 7583703087)) (node (lf 62127843418129) (lf 698140414741495816) (lf 62127843418129) (lf 62127843418129)) (node (lf 111225898279995991998988336) (lf 630578719320277000) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 31337759301653) (lf 810742501865848876) (lf 9076861030542101807152) (lf 31337759301653)) (node (lf 135801968320663) (lf 7527136358968959959068) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549291054145634376) (lf 1130517865209397262) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 17181884660) (lf 1107960283043250184) (lf 17181884660) (lf 17181884660)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 1044913185855422478) (lf 4630585349)) (node (lf 3557072901) (lf 16107724912) (lf 3557072901) (lf 3557072901)) (node (lf 141300197744817) (lf 9371954890327439704108) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876163) (lf 1044926383417786406) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835723) (lf 3195235) (lf 747687702794911780) (lf 112711552835723)) (node (lf 130304007577771) (lf 1144013269854748688) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679563) (lf 112163071557696) (lf 1679563) (lf 1679563)) (node (lf 62129722466349) (lf 127553751547974) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516339626131) (lf 878288798956634136) (lf 1098969576328593446) (lf 99516339626131)) (node (lf 132504104607919) (lf 7822320290746845429784) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353737) (lf 1044920334828765192) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 6493992579054663139336) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84122707067016) (lf 878301994572759086) (lf 1062963868517138488) (lf 84122707067016)) (node (lf 11511056563710617616408) (lf 123155772080156) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2056413) (lf 1130517865612050452) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106334) (lf 7674512144379207122956) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1105927) (lf 3359031) (lf 792714902036152340) (lf 1105927)) (node (lf 819750800901554310) (lf 1143997876691730448) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 46734412161093) (lf 9371954891426951331886) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1130517867491098672) (lf 7047258149) (lf 7047258149))) (node (node (lf 9961448981879765196806) (lf 3375473) (lf 9445525689442251440164) (lf 9961448981879765196806)) (node (lf 8707709976289488437388) (lf 963880277192015888) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 9371864833728054919240) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503521126143666995246) (lf 1130537660848177232) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7822230220957683957892) (lf 783715955829489692) (lf 9076861025044543668262) (lf 7822230220957683957892)) (node (lf 31339638579221) (lf 7526983236581629083676) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206597) (lf 738675560435449868) (lf 134705007206597) (lf 134705007206597)) (node (lf 16309182643) (lf 9002758780282980319240) (lf 16309182643) (lf 16309182643))) (node (node (lf 121506572181645) (lf 900819985864613942) (lf 8560226106682844512324) (lf 121506572181645)) (node (lf 1466523) (lf 9371765731446508404766) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 85222217941014) (lf 6241820701) (lf 6241820701)) (node (lf 17248952513) (lf 747674508655378444) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1122313) (lf 3178821) (lf 8781532965983954173972) (lf 1122313)) (node (lf 3288637449) (lf 783713199668314128) (lf 3288637449) (lf 3288637449)) (node (lf 12027736550504451858498) (lf 8855337974269622157364) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892455) (lf 138001863180344) (lf 1892455) (lf 1892455))) (node (node (lf 5435957263) (lf 3383707) (lf 936838887815823396) (lf 5435957263)) (node (lf 96218744414351) (lf 15033171984) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027415695) (lf 117661971955796) (lf 14027415695) (lf 14027415695)) (node (lf 62129856946257) (lf 1108015258960576620) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118208171548823) (lf 864780749256523806) (lf 9002893910262034235440) (lf 118208171548823)) (node (lf 1499191) (lf 7084333436405832597532) (lf 1499191) (lf 1499191)) (node (lf 135254830145746) (lf 1062934733606715404) (lf 135254830145746) (lf 135254830145746)) (node (lf 13798700558169410289718) (lf 1098953083654176776) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 2080612369) (lf 1080969474624847936) (lf 1153052355081388102) (lf 2080612369)) (node (lf 12685058221) (lf 123155906297886) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 90170355810340) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 8560172032700990390284) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 6494001589552452780046) (lf 1204359)) (node (lf 10625756967207314882584) (lf 14228676692) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 12819292319) (lf 105564659515436) (lf 12819292319) (lf 12819292319)) (node (lf 140752589652176) (lf 792724797103849499) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 13624270987) (lf 3424599) (lf 82468070162454) (lf 13624270987)) (node (lf 26941055131661) (lf 864786790262095888) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047094345) (lf 8265060179407863906358) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404873) (lf 1130531062973005892) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7748434236364146507923) (lf 112163272884240) (lf 792724798580326438) (lf 7748434236364146507923)) (node (lf 4362477613) (lf 95667712540696) (lf 4362477613) (lf 4362477613)) (node (lf 62128917192721) (lf 747682759421771784) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363565) (lf 8707502788712033533960) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1677910025) (lf 918828892922937388) (lf 936856480001851448) (lf 1677910025)) (node (lf 1107986125593821334) (lf 105563585773596) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1549291054145536024) (lf 1130533258372415502) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 1040507) (lf 9445669789237164769288) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630814725) (lf 3375405) (lf 6493992585651732906004) (lf 4630814725)) (node (lf 125905692565637) (lf 702645106632753168) (lf 125905692565637) (lf 125905692565637)) (node (lf 140750441922748) (lf 98967723868206) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892547) (lf 1071947981182058534) (lf 1892547) (lf 1892547))) (node (node (lf 112711552966797) (lf 3309929) (lf 9002758795676143108132) (lf 112711552966797)) (node (lf 97318390243469) (lf 12214255632) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663115) (lf 116561118134336) (lf 1663115) (lf 1663115)) (node (lf 132507057873069) (lf 130852286480454) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117108525703317) (lf 864774695835664408) (lf 8560172046994641551398) (lf 117108525703317)) (node (lf 1080969475564880044) (lf 112160387203096) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916691) (lf 1071941932593037320) (lf 14295916691) (lf 14295916691)) (node (lf 141303419117745) (lf 7674584199774221926408) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10268885128) (lf 1080959579020197934) (lf 1153049056546455608) (lf 10268885128)) (node (lf 417835) (lf 8264916051025648255006) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 1130533258775068692) (lf 2056415) (lf 2056415)) (node (lf 2105473) (lf 6051207673089068548108) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764803079) (lf 3277113) (lf 8707655917696434176020) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 810733698323546128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 7896026217641687826484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1062946279485440048) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745222795) (lf 3195253) (lf 1044925280483213348) (lf 11745222795)) (node (lf 61026184060943) (lf 1144024264971190288) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724033677) (lf 8265105225299742343240) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114734831) (lf 1062977065811017832) (lf 17114734831) (lf 17114734831))) (node (node (lf 47830836371475) (lf 900827138327379996) (lf 96761721323568) (lf 47830836371475)) (node (lf 64325255864341) (lf 8855148809891132719132) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 792718755963994124) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1675403390463148084) (lf 792708305905909768) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 990895282651873420) (lf 12215148598) (lf 8707908145663846449220) (lf 990895282651873420)) (node (lf 2056347) (lf 8855301933377975222302) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 1130517865746268182) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 792710503989641228) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899151881) (lf 3293509) (lf 6493992586751244533782) (lf 4899151881)) (node (lf 7046733833) (lf 954849988058529808) (lf 7046733833) (lf 7046733833)) (node (lf 12027736550504384708614) (lf 112162266251316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927751) (lf 138002668585016) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361882121) (lf 3506559) (lf 1107975676206039076) (lf 44531361882121)) (node (lf 8781505959783715651750) (lf 6641530511643681980440) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130856783577290) (lf 139652204838996) (lf 130856783577290) (lf 130856783577290)) (node (lf 70926084186217) (lf 1130537662861443182) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 100615985488019) (lf 918841536971112478) (lf 1062946276331012144) (lf 100615985488019)) (node (lf 65424767508503) (lf 7084360458003596869660) (lf 65424767508503) (lf 65424767508503)) (node (lf 135254830145686) (lf 1098963530625744908) (lf 135254830145686) (lf 135254830145686)) (node (lf 17114783975) (lf 7674728314962298044424) (lf 17114783975) (lf 17114783975))) (node (node (lf 4362330137) (lf 13087801408) (lf 9076861048134287851600) (lf 4362330137)) (node (lf 1564735) (lf 7084333445201925619756) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 1130511269615927332) (lf 17114587351) (lf 17114587351)) (node (lf 3162383) (lf 8560226075896518934540) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155653) (lf 3457297) (lf 6051198666989325418510) (lf 155653)) (node (lf 1946361873) (lf 13423108168) (lf 1946361873) (lf 1946361873)) (node (lf 4228309039) (lf 7379508371979579588652) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 936838892849070116) (lf 1843297) (lf 1843297))) (node (node (lf 900803497552822404) (lf 3260743) (lf 8560027923010472411158) (lf 900803497552822404)) (node (lf 10920940896786848202760) (lf 1144001175226662928) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 40136939708425) (lf 8855446060660679245876) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 130852286480440) (lf 16040927463) (lf 16040927463))) (node (node (lf 5435957257) (lf 89620666875920) (lf 9076734923155465437220) (lf 5435957257)) (node (lf 1450033) (lf 6346391613663047041048) (lf 1450033) (lf 1450033)) (node (lf 130856783528078) (lf 139653010145376) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129722499121) (lf 1153059509691744372) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6715326495144419672198) (lf 10940039198) (lf 8707800048277673082928) (lf 6715326495144419672198)) (node (lf 93696104730989123407855638) (lf 98966515908636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510272585) (lf 747682759824424974) (lf 6510272585) (lf 6510272585)) (node (lf 16577650871) (lf 9076680864566774104072) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597579) (lf 3178785) (lf 792711603501269006) (lf 1597579)) (node (lf 1351843) (lf 14362894422) (lf 1351843) (lf 1351843)) (node (lf 9371810785588483047582) (lf 8265060173910305767468) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942183) (lf 137999849816102) (lf 942183) (lf 942183))) (node (node (lf 42334217707533) (lf 3293529) (lf 8560172038198548529174) (lf 42334217707533)) (node (lf 59926403915789) (lf 1144009971319816208) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 117659958689846) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 1130537660042870852) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46732801187861) (lf 131954482479120) (lf 9076590809066900946982) (lf 46732801187861)) (node (lf 62125695672337) (lf 7896026202248525037592) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101206733) (lf 137997836550152) (lf 15101206733) (lf 15101206733)) (node (lf 141303419363505) (lf 666607515399782408) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1677893641) (lf 1008913530458210348) (lf 114354578571320) (lf 1677893641)) (node (lf 31339772813337) (lf 8265060165114212745244) (lf 31339772813337) (lf 31339772813337)) (node (lf 778315) (lf 1130494775867523092) (lf 778315) (lf 778315)) (node (lf 70927023792239) (lf 9445804897225986129928) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 8560027921910960783380) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 819738698689216528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 105564793733166) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 96767425577008) (lf 1990851) (lf 1990851))) (node (node (lf 7527046286980775231620) (lf 3309933) (lf 792723699068698660) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 963875879145439248) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 123158187999296) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218402152620) (lf 140746078863387) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117108525670533) (lf 10939990040) (lf 1062940778772873254) (lf 117108525670533)) (node (lf 12148170899) (lf 8855446045267516456984) (lf 12148170899) (lf 12148170899)) (node (lf 5704933445) (lf 1130538755527983112) (lf 5704933445) (lf 5704933445)) (node (lf 1990771) (lf 6494001586253917896712) (lf 1990771) (lf 1990771))) (node (node (lf 1302683) (lf 864790095440904244) (lf 936856480001867844) (lf 1302683)) (node (lf 1548443) (lf 95668115193886) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 1153059503249293332) (lf 2056395) (lf 2056395)) (node (lf 1729453182927241280) (lf 738667309400621068) (lf 1729453182927241280) (lf 1729453182927241280)))) (node (node (node (lf 4765048839) (lf 3473723) (lf 1044916484390191124) (lf 4765048839)) (node (lf 3825606695) (lf 954848888546885648) (lf 3825606695) (lf 3825606695)) (node (lf 117111747289221) (lf 7896071253637961613364) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 1098975076504469552) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206178758790) (lf 3277175) (lf 1153011673150717988) (lf 783713206178758790)) (node (lf 91277957943850287122169870) (lf 13690830864) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 9372026963314640552008) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 1130538761970434152) (lf 17114718439) (lf 17114718439))) (node (node (lf 84023517546404981246148614) (lf 1008913529384468508) (lf 1098975073886732336) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 7084324429206577840156) (lf 134702322458773) (lf 134702322458773)) (node (lf 6376054807) (lf 1130511268005314572) (lf 6376054807) (lf 6376054807)) (node (lf 16443547861) (lf 9002803816279254106120) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014031999119) (lf 900827140743299136) (lf 1098992666072973382) (lf 105014031999119)) (node (lf 4362575901) (lf 8265060166213724373022) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 1098963531296833558) (lf 6510338135) (lf 6510338135)) (node (lf 3326211) (lf 8707655913298387664908) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162391) (lf 6493992582353198022670) (lf 77978150488493595035746308)) (node (lf 6509797393) (lf 1008918479804039244) (lf 6509797393) (lf 6509797393)) (node (lf 8523341871) (lf 8264952087519248678956) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490641) (lf 1062939682415673380) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 109961364447364) (lf 3391821) (lf 9076536757075279380502) (lf 109961364447364)) (node (lf 11745468587) (lf 900814488306286608) (lf 11745468587) (lf 11745468587)) (node (lf 4899528713) (lf 139650057355316) (lf 4899528713) (lf 4899528713)) (node (lf 16040911015) (lf 140747891277880) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 94568939094032) (lf 9076843009546522525732) (lf 1204243)) (node (lf 62125695688749) (lf 8855148807692109463576) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535388905489) (lf 698136016694919176) (lf 44535388905489) (lf 44535388905489)) (node (lf 111225898279995991999184976) (lf 6493884492663606050824) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7896026205551489900678) (lf 1144021518340046878) (lf 8781695110963702595632) (lf 7896026205551489900678)) (node (lf 100617327796375) (lf 100066027552796) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510256153) (lf 137998239203342) (lf 6510256153) (lf 6510256153)) (node (lf 17249001705) (lf 1062924286098456584) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1089541) (lf 3326245) (lf 1152999578522812430) (lf 1089541)) (node (lf 1351717) (lf 15033983072) (lf 1351717) (lf 1351717)) (node (lf 8657575993) (lf 117659287601196) (lf 8657575993) (lf 8657575993)) (node (lf 1892581) (lf 137999849930790) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 6494001601647080685604) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 1008905279020367888) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127556839309448) (lf 139650191573046) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040943787) (lf 1153059506470518852) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321931657363) (lf 139651063988240) (lf 1044926379994841126) (lf 86321931657363)) (node (lf 62126769446929) (lf 8265006119719660945432) (lf 62126769446929) (lf 62126769446929)) (node (lf 16175079633) (lf 137997836664840) (lf 16175079633) (lf 16175079633)) (node (lf 132507057856689) (lf 7231799291609604079624) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 466969) (lf 11543273516) (lf 135247849635896) (lf 466969)) (node (lf 4362543157) (lf 116558702215196) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 137998641856532) (lf 1827037) (lf 1827037)) (node (lf 115457138711704186097745982) (lf 7674485122781442850828) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 747678906701889556) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 1008889885857349648) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 117659421818926) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 96767425691696) (lf 7315726437) (lf 7315726437))) (node (node (lf 81604190059559036492267526) (lf 3285391) (lf 8781442902787499622436) (lf 81604190059559036492267526)) (node (lf 8707655931444491223180) (lf 1144019866924613648) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 7822338331533634011208) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080994217999302828) (lf 1062963871671484496) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7822122132367603810436) (lf 734173611149213724) (lf 9445669805729839185958) (lf 7822122132367603810436)) (node (lf 8929043885775664726162) (lf 139648178307096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 1130481581190922252) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 7674593206973476683784) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946329101) (lf 12080930868) (lf 1098986069003124804) (lf 1946329101)) (node (lf 1564827) (lf 7896026205547059920926) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 1130494776001740822) (lf 6510321749) (lf 6510321749)) (node (lf 141304358904001) (lf 6494001588452941152268) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 10134610055) (lf 3473729) (lf 882786895523250196) (lf 10134610055)) (node (lf 7046897703) (lf 10469212176) (lf 7046897703) (lf 7046897703)) (node (lf 8412634141899923931268) (lf 9371810779537410097204) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 1153018272033013808) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898509) (lf 3219847) (lf 9002893903664964468772) (lf 44531361898509)) (node (lf 131403519221927) (lf 1008923970718318608) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 9371954907919625748556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 1130537662727225452) (lf 1974385) (lf 1974385))) (node (node (lf 118207768879251) (lf 13087506460) (lf 7674728336952530599984) (lf 118207768879251)) (node (lf 1098977826827436180) (lf 8855211860285916020764) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65426780905495) (lf 1130517865075179532) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 936823494652919816) (lf 2023543) (lf 2023543))) (node (node (lf 999903581552459918) (lf 954868685058244672) (lf 1108013059601662022) (lf 999903581552459918)) (node (lf 12953559221) (lf 8265105202209998159902) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 792723697592205339) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 1062926485121597452) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 7674584203072756809742) (lf 1335429)) (node (lf 6510092313) (lf 963886881576763476) (lf 6510092313) (lf 6510092313)) (node (lf 12953575583) (lf 7527136367765052981292) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668572) (lf 1130537657895387172) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 11476770955) (lf 3244369) (lf 7674638250666331865110) (lf 11476770955)) (node (lf 15772016811) (lf 1080958476085461008) (lf 15772016811) (lf 15772016811)) (node (lf 7047028805) (lf 7896107283534492270646) (lf 7047028805) (lf 7047028805)) (node (lf 7584161865) (lf 936856485035114564) (lf 7584161865) (lf 7584161865))) (node (node (lf 14161191059) (lf 105564055535632) (lf 9445831934216913190948) (lf 14161191059)) (node (lf 35737416622097) (lf 7084333434206809341976) (lf 35737416622097) (lf 35737416622097)) (node (lf 62128917192777) (lf 1130485978969063432) (lf 62128917192777) (lf 62128917192777)) (node (lf 111225898279995991730552880) (lf 7674476113383164837896) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1677910037) (lf 819749701120606252) (lf 9445804919216218685488) (lf 1677910037)) (node (lf 855784546461073558) (lf 7822284264148849655836) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12691792315561036808216) (lf 1044920335231418382) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 16510779624) (lf 1152996279988043784) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 9076861011850404134926) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 17046986878) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728433) (lf 131952938975276) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876131) (lf 1130531060959739942) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049477) (lf 3178857) (lf 7674593222366639472676) (lf 95118293049477)) (node (lf 95119232770189) (lf 918834384642424848) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 7896161332227578953792) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 138004279394374) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108525670547) (lf 783715955561054232) (lf 1107976775717552166) (lf 117108525670547)) (node (lf 132504104607917) (lf 7896107267041817853976) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898653896) (lf 1130531058946473992) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419314385) (lf 738665109437841416) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 84122707067016) (lf 864786796906020910) (lf 1098992666072973368) (lf 84122707067016)) (node (lf 499755) (lf 9371954881531346681884) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 1044920335634071572) (lf 1810587) (lf 1810587)) (node (lf 9445881521099733975230) (lf 8559955859918876213260) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1006706695) (lf 3408183) (lf 7231916391796985692180) (lf 1006706695)) (node (lf 1035927981531652258) (lf 711654505045000208) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115943860034904130) (lf 131953073193006) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852630117) (lf 1044931880975925296) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961448981879698046982) (lf 3408241) (lf 882795691481956388) (lf 9961448981879698046982)) (node (lf 1433647) (lf 1008916274136809488) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 7896161336625625464904) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194347) (lf 1130538760359821392) (lf 16175194347) (lf 16175194347))) (node (node (lf 7822230220957885309060) (lf 864780749122306076) (lf 9445804913718660546598) (lf 7822230220957885309060)) (node (lf 29140480991253) (lf 7822131141761518780444) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 1130493675819008012) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 9445480638052814864392) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 846763051944411276) (lf 954870335600754742) (lf 8707800059272789360708) (lf 846763051944411276)) (node (lf 2056371) (lf 7527136360068471586846) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 137998776074262) (lf 6241755165) (lf 6241755165)) (node (lf 17248821441) (lf 7674593209172499939340) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1677860873) (lf 3195205) (lf 1044916484390305812) (lf 1677860873)) (node (lf 7046832165) (lf 819741997224149008) (lf 7046832165) (lf 7046832165)) (node (lf 12027664485213765386246) (lf 109963242962996) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449944167) (lf 10402447416) (lf 7449944167) (lf 7449944167))) (node (node (lf 44533509398543) (lf 3408255) (lf 1044925280483328036) (lf 44533509398543)) (node (lf 131403384971407) (lf 16107044880) (lf 131403384971407) (lf 131403384971407)) (node (lf 14966988943) (lf 123159530176596) (lf 14966988943) (lf 14966988943)) (node (lf 62129856946225) (lf 1130538762238869612) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615582834823) (lf 864777994370547742) (lf 9445615768031868780592) (lf 100615582834823)) (node (lf 31339772796951) (lf 7527055294175667142684) (lf 31339772796951) (lf 31339772796951)) (node (lf 122060220809366) (lf 1130533258238197772) (lf 122060220809366) (lf 122060220809366)) (node (lf 17114783987) (lf 1107960283043135496) (lf 17114783987) (lf 17114783987))) (node (node (lf 4362330141) (lf 1080969471201927232) (lf 1153055653616320582) (lf 4362330141)) (node (lf 12685058205) (lf 9371954882630858309662) (lf 12685058205) (lf 12685058205)) (node (lf 17114603743) (lf 90168208326692) (lf 17114603743) (lf 17114603743)) (node (lf 3195149) (lf 8707745985290935238668) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 7231871352502177021966) (lf 1335431)) (node (lf 10625756967207314849808) (lf 1144030866671910996) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 17114325175) (lf 7527172396562072010796) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 792724804284579878) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3178841) (lf 1098960780235571222) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 918829986595848208) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416009) (lf 112162400469046) (lf 5436416009) (lf 5436416009)) (node (lf 15638257865) (lf 1062957274601717828) (lf 15638257865) (lf 15638257865))) (node (node (lf 1220629) (lf 116561319460880) (lf 7674638259462424887334) (lf 1220629)) (node (lf 3288702993) (lf 7379508360984463310872) (lf 3288702993) (lf 3288702993)) (node (lf 12396644407632368042000) (lf 1130494775062216712) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507192107217) (lf 5534689829625983565832) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3825410071) (lf 918841537910636588) (lf 1044942872669356088) (lf 3825410071)) (node (lf 1107989974220062870) (lf 9371810766343270563868) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1549291054011318296) (lf 1071941932995690510) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 2089211) (lf 8707908112678497615880) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 738671706507608084) (lf 9463472261)) (node (lf 810742502000967812) (lf 711652306021711888) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1153027620231151792) (lf 7896026214343152943150) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892515) (lf 1130534359494672422) (lf 1892515) (lf 1892515))) (node (node (lf 774704907278172292) (lf 3178861) (lf 9076545771971115532324) (lf 774704907278172292)) (node (lf 130304007577765) (lf 1144014369366392848) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 8265105220901695832128) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 138004682096710) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516071190661) (lf 878307490654584856) (lf 8707745999584586399782) (lf 99516071190661)) (node (lf 131954281685166) (lf 8265096191712208519192) (lf 131954281685166) (lf 131954281685166)) (node (lf 16309215443) (lf 1130534357481406472) (lf 16309215443) (lf 16309215443)) (node (lf 9445818464107210014928) (lf 8560027915313891016712) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10268868744) (lf 11678277678) (lf 1108015258624950328) (lf 10268868744)) (node (lf 94905178124558540946620442) (lf 8855211861385427648542) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 1071941933398343700) (lf 1826971) (lf 1826971)) (node (lf 70927023743073) (lf 8707538819708075819020) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1543626759) (lf 3326265) (lf 9002803822876323872788) (lf 1543626759)) (node (lf 3288653861) (lf 819740897712504848) (lf 3288653861) (lf 3288653861)) (node (lf 97926681115943859833552900) (lf 8264961099116549947444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 1062946277337956400) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938911367) (lf 3277173) (lf 1062939679261130788) (lf 96217938911367)) (node (lf 61026049777679) (lf 954875276826345488) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323533) (lf 117661166649416) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203907735727) (lf 1130533264412213352) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47832447049751) (lf 954852741669879836) (lf 936845484885475376) (lf 47832447049751)) (node (lf 64324987297813) (lf 86871887822876) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 1130500272888872972) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724904574675183108148) (lf 7674638242969750470664) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 8117414155484147122316) (lf 12214362166) (lf 9076843027138708570180) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 105563719991326) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832804045) (lf 1130531059885998102) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 7231916387398939181068) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760533807327459983364) (lf 3342661) (lf 738672806019235862) (lf 79791760533807327459983364)) (node (lf 3825606665) (lf 963857187447488528) (lf 3825606665) (lf 3825606665)) (node (lf 1646665) (lf 8265096207105371308084) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 127553751547960) (lf 7449927719) (lf 7449927719))) (node (node (lf 3288473613) (lf 3539327) (lf 1153011673150832676) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 7084252369413516525592) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122059750981774) (lf 123159664394326) (lf 122059750981774) (lf 122059750981774)) (node (lf 62129722695761) (lf 1108016360619688046) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532435) (lf 963859941058854942) (lf 1098975073886847024) (lf 118208171532435)) (node (lf 65424633258023) (lf 7379508363183486566428) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951382) (lf 1153006726154289164) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114783959) (lf 8560172030501967134728) (lf 17114783959) (lf 17114783959))) (node (node (lf 6509813785) (lf 1144019866924638272) (lf 9445795929609149972560) (lf 6509813785)) (node (lf 4362592311) (lf 7527055302971760164908) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 90164651393051) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 8707800028486463782924) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155655) (lf 3522833) (lf 6051207674188580175886) (lf 155655)) (node (lf 4362313753) (lf 13422362691) (lf 4362313753) (lf 4362313753)) (node (lf 4228309023) (lf 7527082324569524437036) (lf 4228309023) (lf 4228309023)) (node (lf 8657838161) (lf 1130517866685792292) (lf 8657838161) (lf 8657838161))) (node (node (lf 109960357789828) (lf 3293511) (lf 8707601875600417259542) (lf 109960357789828)) (node (lf 10920940896786848186376) (lf 783720896249823248) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 5436416071) (lf 123157382692916) (lf 5436416071) (lf 5436416071)) (node (lf 16577798375) (lf 138004682096696) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398537) (lf 107212852920336) (lf 9445669804630327558180) (lf 44533509398537)) (node (lf 3288719405) (lf 7084261376612771282968) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 139654083887216) (lf 1712209) (lf 1712209)) (node (lf 70926084153425) (lf 5239505895649074839560) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 7895918115861830975622) (lf 10603749406) (lf 9076734929752535203888) (lf 7895918115861830975622)) (node (lf 93696104703966975552176150) (lf 7527091322972686172188) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510272537) (lf 1130494775464869902) (lf 6510272537) (lf 6510272537)) (node (lf 9372058511608756486326) (lf 9445615746041636225032) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1335443) (lf 3244321) (lf 7674638246268285353998) (lf 1335443)) (node (lf 1368227) (lf 1144031966183538774) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 8855355984270085161004) (lf 1581121) (lf 1581121)) (node (lf 843811) (lf 882796796832153638) (lf 843811) (lf 843811))) (node (node (lf 42334217805837) (lf 3342681) (lf 1044917583901933590) (lf 42334217805837)) (node (lf 90671650296583557193433100) (lf 819754091852234768) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035209) (lf 123157516910646) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 1107993270875504708) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840616371656237074) (lf 1335312) (lf 9445525690541763067942) (lf 83418980840616371656237074)) (node (lf 4362477585) (lf 8264961083723387158552) (lf 4362477585) (lf 4362477585)) (node (lf 16174948557) (lf 882790748243132424) (lf 16174948557) (lf 16174948557)) (node (lf 132507191877809) (lf 8559955857719852957704) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825410069) (lf 1080958479508570156) (lf 127550328717368) (lf 3825410069)) (node (lf 4362543159) (lf 8855355975473992138780) (lf 4362543159) (lf 4362543159)) (node (lf 778267) (lf 792718756500865044) (lf 778267) (lf 778267)) (node (lf 115457138711704186634747998) (lf 9445831918823750402056) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 11074117765) (lf 3408175) (lf 9002749779680795328532) (lf 11074117765)) (node (lf 1368103) (lf 864774695634010128) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 7822320302841473335342) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 138000520904752) (lf 1990819) (lf 1990819))) (node (node (lf 918828892453707908) (lf 3342701) (lf 7674638258362913259556) (lf 918828892453707908)) (node (lf 130304812884109) (lf 1008911876090232848) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162573) (lf 131954281152576) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855504637150434525356) (lf 140754333728838) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136348821) (lf 10201096216) (lf 1071947978161831974) (lf 117110136348821)) (node (lf 16308936883) (lf 123155503644696) (lf 16308936883) (lf 16308936883)) (node (lf 7852433477) (lf 1153006725885853704) (lf 7852433477) (lf 7852433477)) (node (lf 7986913395) (lf 747672308692598792) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269907) (lf 963877534721294388) (lf 1044942872669372484) (lf 1269907)) (node (lf 2056381) (lf 8264952079822667284510) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 738675561106538518) (lf 1663131) (lf 1663131)) (node (lf 17249067249) (lf 7674584201973245181964) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 1062930883168108564) (lf 9597689991)) (node (lf 3288653833) (lf 963856087935844368) (lf 3288653833) (lf 3288653833)) (node (lf 125907840311429) (lf 8265006135112823734324) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676933) (lf 1130537658700693552) (lf 15906676933) (lf 15906676933))) (node (node (lf 9346855575561) (lf 3309943) (lf 882795691616272420) (lf 9346855575561)) (node (lf 91277957943850287122137102) (lf 1144026463994478608) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8117504253868195217548) (lf 139651399532616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 1153059508886437992) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546408279848181766) (lf 1080971123422527516) (lf 1107982273275691056) (lf 84023517546408279848181766)) (node (lf 846776247694688404) (lf 7379472334386467536924) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7986667591) (lf 85221546967052) (lf 7986667591) (lf 7986667591)) (node (lf 16443547829) (lf 9445525674049088651272) (lf 16443547829) (lf 16443547829))) (node (node (lf 855771350710796430) (lf 918839888039215168) (lf 1153035862406725702) (lf 855771350710796430)) (node (lf 4094074925) (lf 112160789856286) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 1130537656955863062) (lf 8523620447) (lf 8523620447)) (node (lf 3350935) (lf 882782497342423052) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3277079) (lf 738668407972724750) (lf 1106053)) (node (lf 6510092317) (lf 1080976073842098252) (lf 6510092317) (lf 6510092317)) (node (lf 8523341855) (lf 8855247897879028072492) (lf 8523341855) (lf 8523341855)) (node (lf 141302345474257) (lf 1130533259848810532) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1138699) (lf 3539277) (lf 6494001593950499291158) (lf 1138699)) (node (lf 11611234443) (lf 918828887084204048) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 7896071254737473241142) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 140754333728824) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 95668450738192) (lf 9445777891021384646692) (lf 1543675923)) (node (lf 4362477615) (lf 86871619387416) (lf 4362477615) (lf 4362477615)) (node (lf 62128917192781) (lf 698139315229851656) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225898279995991999184944) (lf 630578718380752904) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 7896026205551422750854) (lf 783720904101576748) (lf 9445777897618454413360) (lf 7896026205551422750854)) (node (lf 135801968418967) (lf 9371765730346996776988) (lf 135801968418967) (lf 135801968418967)) (node (lf 5704851481) (lf 1130511268139532302) (lf 5704851481) (lf 5704851481)) (node (lf 17248985321) (lf 1071931485487415304) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 872488965) (lf 3227943) (lf 882783596988366862) (lf 872488965)) (node (lf 3557138469) (lf 16107462768) (lf 3557138469) (lf 3557138469)) (node (lf 8657575985) (lf 8855446056262632734764) (lf 8657575985) (lf 8657575985)) (node (lf 1925349) (lf 936839992360697894) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049483) (lf 3514795) (lf 747687701855387684) (lf 95118293049483)) (node (lf 97318390292645) (lf 1080962874132037648) (lf 97318390292645) (lf 97318390292645)) (node (lf 127557309112456) (lf 8265042170506912530496) (lf 127557309112456) (lf 127557309112456)) (node (lf 9224444023324234301610) (lf 114354578571291) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190675) (lf 878287699444989976) (lf 1062940778772758566) (lf 99516071190675)) (node (lf 106114751783085) (lf 8855301930079440338968) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556937) (lf 936833943771676680) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419347153) (lf 675614715594063880) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3825410057) (lf 13087637548) (lf 140746078863416) (lf 3825410057)) (node (lf 3825639449) (lf 8265105201110486532124) (lf 3825639449) (lf 3825639449)) (node (lf 1810643) (lf 85222083837972) (lf 1810643) (lf 1810643)) (node (lf 115457101795695841518534718) (lf 8707502790911056789516) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 7674593213570546450452) (lf 13221798021)) (node (lf 100617059360903) (lf 1080947480969019408) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 8855446057362144362542) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 138000521019440) (lf 7852597349) (lf 7852597349))) (node (node (lf 9961376916589078724614) (lf 3309935) (lf 9002803831672416895012) (lf 9961376916589078724614)) (node (lf 8707709976289488486540) (lf 918844280247222288) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827885064449117683724) (lf 8855355999663247949896) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 1130533262801600592) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309074) (lf 878288799225069596) (lf 8707908129171172032550) (lf 7822230220957885309074)) (node (lf 1482805) (lf 6346391615862070296604) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 698139315498287116) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880275) (lf 8560036922513145774088) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127663780156267462668) (lf 13087703092) (lf 1107993268392083524) (lf 85837127663780156267462668)) (node (lf 2056383) (lf 8264961087021922041886) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 792718756635082774) (lf 6510321741) (lf 6510321741)) (node (lf 141304358772929) (lf 747674507715854348) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 7674728321559367811092) (lf 11208351879)) (node (lf 7046750217) (lf 1144000075715018768) (lf 7046750217) (lf 7046750217)) (node (lf 8412670170696942895236) (lf 7822320306140008218676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 1153059505128341552) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140973577) (lf 3416479) (lf 9076680879959936892964) (lf 1140973577)) (node (lf 131404458762415) (lf 1080981565829988368) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898083468) (lf 131955086458956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856946281) (lf 1108015258624950299) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87421443301511) (lf 1144000075715338268) (lf 8560172052492199690288) (lf 87421443301511)) (node (lf 9002857884217955877012) (lf 94568469331996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 1044920335097200652) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975162423) (lf 1044909887320424456) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 8191210140077751713934) (lf 1008911880586788928) (lf 1108015258624950342) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 117658348077086) (lf 12953559213) (lf 12953559213)) (node (lf 8523603999) (lf 792723704772952100) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 1152998479011184652) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 8560027918612425900046) (lf 1597573)) (node (lf 6510092305) (lf 14228414548) (lf 6510092305) (lf 6510092305)) (node (lf 17114341567) (lf 8265006130714777223212) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942032) (lf 1153011673150554139) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13624254603) (lf 3342673) (lf 9076590800270807924758) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 11543085072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4899512329) (lf 8265042165009354391606) (lf 4899512329) (lf 4899512329)) (node (lf 13282160193960349040712) (lf 1130517868833275972) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013723795) (lf 107215269134352) (lf 792724797640802342) (lf 12013723795)) (node (lf 62126769446959) (lf 8264925054926368129048) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750363153) (lf 738675560167014408) (lf 53331750363153) (lf 53331750363153)) (node (lf 111225898279994892218925104) (lf 8707493781512778776584) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 204823) (lf 864785697394393132) (lf 9445831940813982957616) (lf 204823)) (node (lf 1107989974220161190) (lf 8265006121918684200988) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1549291054145634328) (lf 1130531059349127182) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 17181884648) (lf 8560226073697495678984) (lf 17181884648) (lf 17181884648)))) (node (node (node (lf 4630618117) (lf 3424553) (lf 9445804900524521013262) (lf 4630618117)) (node (lf 99517413499013) (lf 17046683715) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304816) (lf 139649520484396) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925351) (lf 1062940781927301158) (lf 1925351) (lf 1925351))) (node (node (lf 112710479093893) (lf 3211625) (lf 8560036937906308562980) (lf 112710479093893)) (node (lf 130303739125901) (lf 963870381587218448) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 8265096213702441074752) (lf 13758980235) (lf 13758980235)) (node (lf 13429720636300764741676) (lf 129752774836294) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 86321931657349) (lf 819744752580083736) (lf 1153012772662345766) (lf 86321931657349)) (node (lf 105564995961004) (lf 109961363914776) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839167571) (lf 1062934733338279944) (lf 5839167571) (lf 5839167571)) (node (lf 141303419314353) (lf 7231862342004387381256) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10268885140) (lf 864786790463569966) (lf 1153035862406725688) (lf 10268885140)) (node (lf 516147) (lf 131951865233436) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 1130531059751780372) (lf 1827027) (lf 1827027)) (node (lf 9445881521099197104318) (lf 8707529812508821061644) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 792714902975676436) (lf 1543577607)) (node (lf 1035923583015338118) (lf 774704900767711248) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926090784102505085681668) (lf 139649654702126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 1130531061630828592) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911371) (lf 3457393) (lf 90164651556900) (lf 96217938911371)) (node (lf 26941189316623) (lf 1080973869248479248) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 8855392028460266979400) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090799) (lf 1153035864219058256) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 864776894858919964) (lf 9445831935316424818726) (lf 1237015)) (node (lf 31339638464533) (lf 7895918118056491204636) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364932) (lf 747682759690207244) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007157) (lf 792708304966385672) (lf 2007157) (lf 2007157))) (node (node (lf 990878240020267148) (lf 963877534855512118) (lf 9002947964452679057476) (lf 990878240020267148)) (node (lf 1400987) (lf 7822284265248361283614) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 882790749182656534) (lf 15101305045) (lf 15101305045)) (node (lf 141303419248833) (lf 8560036924712169029644) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 40133852274697) (lf 3227973) (lf 9076861015148939018260) (lf 40133852274697)) (node (lf 3825508361) (lf 864777994168942608) (lf 3825508361) (lf 3825508361)) (node (lf 12027736542807803314182) (lf 7822338320538517733428) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 16844898360) (lf 7047274567) (lf 7047274567))) (node (node (lf 1140957193) (lf 3441023) (lf 1062939679261245476) (lf 1140957193)) (node (lf 131403384938639) (lf 17046683664) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730767) (lf 9371954912317672259668) (lf 16040730767) (lf 16040730767)) (node (lf 62129856913489) (lf 1153059509154873452) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118207768879239) (lf 878307491057238046) (lf 936845484885590064) (lf 118207768879239)) (node (lf 31339772698647) (lf 8264925057125391384604) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951382) (lf 1071941932861472780) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880279) (lf 1152996279987929096) (lf 16577880279) (lf 16577880279))) (node (node (lf 6509813789) (lf 12886237248) (lf 8707908152260916215888) (lf 6509813789)) (node (lf 12684992669) (lf 131951999451166) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 137999715598372) (lf 15101321375) (lf 15101321375)) (node (lf 3244301) (lf 1044912086343794700) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 747675608167006222) (lf 1597575)) (node (lf 10625756967207180632080) (lf 1080981571400237142) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 12819226783) (lf 7822320301741961707564) (lf 12819226783) (lf 12819226783)) (node (lf 942181) (lf 1130500274633703462) (lf 942181) (lf 942181))) (node (node (lf 1155085) (lf 3211609) (lf 1107967979624529942) (lf 1155085)) (node (lf 59926672416805) (lf 1008901980485435408) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047028745) (lf 8265096208204882935862) (lf 7047028745) (lf 7047028745)) (node (lf 16175145189) (lf 1130533261996294212) (lf 16175145189) (lf 16175145189))) (node (node (lf 29139004497941) (lf 117660831105040) (lf 8560081975002093977638) (lf 29139004497941)) (node (lf 7583703085) (lf 7822230218754297856024) (lf 7583703085) (lf 7583703085)) (node (lf 12396716465226405969936) (lf 792718755695558664) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419363561) (lf 6051198663690790535176) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1677893641) (lf 963864889196724268) (lf 1062957271447273528) (lf 1677893641)) (node (lf 9076653868811560468630) (lf 7822320292945868685340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 1130534357884059662) (lf 778333) (lf 778333)) (node (lf 2056435) (lf 9445777875628221857800) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000343173) (lf 3440941) (lf 7231862348601457147924) (lf 10000343173)) (node (lf 1026919682631049378) (lf 774702701744422928) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 140750441922736) (lf 100067235512366) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990891) (lf 1130537658029604902) (lf 1990891) (lf 1990891))) (node (node (lf 918820095354028164) (lf 3195245) (lf 9445480653445977653284) (lf 918820095354028164)) (node (lf 103915728511117) (lf 900825483422728208) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921925) (lf 8855401031261475225664) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823917) (lf 134150821412934) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108257235077) (lf 900803493190197272) (lf 8781532975879558823974) (lf 117108257235077)) (node (lf 131954281685164) (lf 116558433779736) (lf 131954281685164) (lf 131954281685164)) (node (lf 14430134419) (lf 1098963530357309448) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107209818288) (lf 8707601867903835865096) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 237595) (lf 11677491246) (lf 1153051255569743928) (lf 237595)) (node (lf 1564861) (lf 94568603549726) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 1130534358286712852) (lf 1728715) (lf 1728715)) (node (lf 70927023743041) (lf 6125057699778824273932) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 2617368583) (lf 3359035) (lf 882786895388934164) (lf 2617368583)) (node (lf 3825524773) (lf 864776894657298448) (lf 3825524773) (lf 3825524773)) (node (lf 117111747322053) (lf 100067638165556) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 1130533260654116912) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671480967) (lf 3309941) (lf 1071946878650089508) (lf 10671480967)) (node (lf 91276186993368266130636814) (lf 963882476215304208) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960629957) (lf 123158724870216) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194287) (lf 1071984265065775208) (lf 16175194287) (lf 16175194287))) (node (node (lf 84022336846697872777953286) (lf 954870333855924252) (lf 1044931877552980016) (lf 84022336846697872777953286)) (node (lf 93089501971846011145191444) (lf 9371657643955939688476) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 85221546852364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1675403389523623988) (lf 8560081958509419560968) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 1302559) (lf 13087719478) (lf 9076861041537218084932) (lf 1302559)) (node (lf 1548349) (lf 9371810767442782191646) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 1062934734277804054) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 792710504929165324) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110511187370119) (lf 3162439) (lf 7231862349700968775702) (lf 110511187370119)) (node (lf 7046897713) (lf 1008893184392282128) (lf 7046897713) (lf 7046897713)) (node (lf 44535120453701) (lf 116560312827956) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 138004279394360) (lf 7986798663) (lf 7986798663))) (node (node (lf 5435957261) (lf 3342721) (lf 8560226089090658467876) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 7379400274593406222360) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130855844003982) (lf 131955757547606) (lf 130855844003982) (lf 130855844003982)) (node (lf 62129722695729) (lf 1130538762373087342) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615985488007) (lf 963877533244899358) (lf 1107982273275805744) (lf 100615985488007)) (node (lf 65424633159703) (lf 7527082315773431414812) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272597) (lf 1153059502712422412) (lf 6510272597) (lf 6510272597)) (node (lf 17114783927) (lf 8707745983091911983112) (lf 17114783927) (lf 17114783927))) (node (node (lf 4362330129) (lf 918844288233209928) (lf 9445831958406169002064) (lf 4362330129)) (node (lf 4362592303) (lf 8264925065921484406828) (lf 4362592303) (lf 4362592303)) (node (lf 2089183) (lf 90170355925028) (lf 2089183) (lf 2089183)) (node (lf 3260687) (lf 8781587004781436207116) (lf 3260687) (lf 3260687)))))))
set_option maxRecDepth 524288 in
private def p32184 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x89c12c5339888a19fc2b38478a66f0bb494553358846180c2d042bf857e0ac41ee5333a4a22202998c8870d2e22b445d532f888619642a3845a8af7151c88145798af216dc2bd532d8a7215da995c043010d4ca600580cea64f152422d5325873a4c940b248b1889622c20b0c44508f20584992c37111090e7633f856d08f10e6e1cd83c907394c8e01e8bf0a64301740f08160a63f238c3fe41858026003c0c2531d801e061a1b8c8cd101d0db61b883c106d94c6e2fc8572a633175c98bc5f10c254c560b985fd0aed4c4e09d85df0ab54c4629685f30c2d4c3e2ff86db0f65496e210925aa61b31ac1f083e31821063601e8083003203020c4c18d00360622985c225008e08f2984c4b309f94c1e088814aa60b14cc3e88618a44b175c30946cd804202c491246c98d9a18bc364484191b22102981c50309f6026c072484390e2210a980cb47040a2eca97fc66f04894bf635486eaa5f74bec581820d168d4bee102821317654be604980bc83db0f141df85f703d94bde971929aa5eb0364015425b8836107c12d52f3a5e624e40ff8930a5e707e41088972a5e310641ca52ef8222061a976c62d0c5e1baa968c7d50c31487e0fc821317e5409e2dd84fc968b0b943cd921e907b2d1441e4fad822205427d5cfab25a23eb407e9026a5d7024c07252e98bf217225f8c09301812d1647788f48233071408c85c8961b2fc45a2820116192fc60fc821317e14b962d692e4a5cf17cc30992e58b6213ea971c44b0bae176423852e1a5c208445a352e195fa2cb296fc21704262cc2949c21312712c06108894083d718040f5461ba5262c0230cc61b0b5a186296ec5db2535219e47e83bd10e2219a96dc38525b323dc42bc8e910ad2c0696b8b0103e62c2a96bc1f9040a2d62583d2d725b2085c1008b06a5b34b5c58581ff16594b5e0fc821304222f6296ac7d10f921bac92fc41f24bd2bf610982111989076e0e181da8883110410b8213041a2bf2969c5f70c252be6969821103fe082c57c52d3a5a62bf40f98b06a5a707e41028b50a5a303c40748fe0a59f024c05f52cd8392070c05f52cb9102236e47688da9f5703cc07f81091f554b26114828f00554b1e51e8a3b03ee2932962c413086d4b0e00e8648a5831a0c3d8c44508ed0bbe17787b10dd54afe222806508f14af641588dd919a237295dc34307b920ce113868d0c911f8e41987e3110e11ea95cc5f309f94ade346806b04ad4ad647687f0a5674aac44852b190fe23ac3f74dc19d120d5c6e052af87fe10c222cc44308b14ab62228472a55723ac43f52a98b6a171c2734b2f8416081459752a780d20212952c0f7020a040c7f052a3947a07d452352a180ce13f23a5c79f0e954a7e22186510926116259ec1a30a922cf294ec4b309cd4a6e2f986128e971d2c2e45299851a0264072529782220532063c60308461eda061c0c30022031a910c41b244116860e281ea89a717d494b44cf899e168426952978f3a1f3c20b87b6a52b084c1068b02a527084c106820115f14a466628d030f7e3412220c4411602082c5964441840a08445cb415589721e842ff86e10f6e0f2c357414f829e004c0aa443f88820efc21f408d811a003c045527580d2022a3efc04d08d51f7600687df0fb9135e04b84d7018148ee197923a801300240009274a51f1984234528d8cc61a922a9c22704ad153e2a785530b914a2e113868904ad0d2e1a583dca5131da43ca528786860e5a451c04d02a11f863f088a30b3149c60e192708f731e743dc485b919a216a942c2eb2507089c129524588964912940c44b044a013c015527f8a721722922c4710a4611ba26fc66709be11c26cfc00700024912404c8ed1011232647588c891bf1f8c46f4d9d9b3e36742e4527d8cde013c236527b915a21ea922c129248a166293cc549166520b608983dc8fcf1f9c41652778392027293ac599248e116a45cc8b924e7233445152718b920f1c0ee526f8d1e0962936c22704b549ae0888184a4d314bc309520b8bb6482a933c0e305fd49961fb81d8826b051409a802aa4c704c409f802aa4c3038c14682fe83b3177c0ec525f8c02071407181eca4bb070c926525b8f3a17fc37487b6a4b30fbc21d52578f921f2c662525590ee1fde47187f6a497070c925480b919a202a460c8e31181494e2ed8ba8a48b4914404525191da21d2927c8c111c621da44dc8ef10791fa63f4889aa49b1784925c3f103b549262cc924790ea4916476889ea41b1784906524390ea23b445b52418d521b1291fc8d70e2548f614682fa91e31c5446bc8f111e6234a3f5c7eb11ad48ee1f78436a4730f441815237816e076a91ac22904560f72919c28d059d488e1fe9222902b23bc40a523187c6308208cc11903d5213e477884ea45f113422785c8a45b0d0c915c28d07e60f72914c3f502724822913d227040e084453052279492082c57f522583b6075c1fa8150a4470d041c25221838a05c40f548b18cd611ba437c8fd08621fb63f6886e8fb71f6c458862aa43f486c3d6521d82ea06ea90dc8f910972364425484591e6211290cc1110055485e0e281eca42b14e42ad481d91e62072457c8fb104722bc411521391e623c2908c3ed086d483e47888f310d548360e180bb24170fdc0ed41d9838604ec0ec520983860762903c6af07ae1722902c4b909f5) (ReplayFast.packedGroup 6 0x112c113825105da0ba41758649013a138435751019e76022c13f90c700d6089c880534d811643649a6936b84da42d29a6c08b0916410c33b84451e76089c035936b220a1a3c9b690830ad211e4442882f919a203c9a6882ea6db410c9b591051e7601ac1c9536b8116122c2b3933910fe23ac44e85990a9243a479d8043267b01ac041526f84fe022a1c9c227072649ba2b0c4450ac1096e113825b03cd3cee0458f3b05064362994c601264f12cc27d46cd8bc21b32880d10104b14c962218651264d31f62228c7ca64304542e4445b8886116a880c2530d1a0bac27f50ff8cee1ec265ec0db005531f62b48478966b025c2e448d18d561722465c6a90d8520be087819502c9022e04590d88fc71c8c352408ba1e631f44178f3b00d642d4341822300ce4054034908300a6111487f837701161a143439101220a0b742b687e2811731f44178f3b00d642d4034908306ee43cc341822300ce40540298445011611f487f84810ad22cd487490c70cc21a94391910105ba1f8a417d0f3091a022a400c2d70d06088c2228cbd119623444718869110620bc400847b049a05740694b3598fa01ac59a4cbd8d4e1bd436948bf91da22fa63ecc7d21e51f8e3f1824c98fb022c24090e908fa12349958f3a966b099485a45038966172227fc4ff0b72140a46fc6590a9a1d72459c0d10ff723ac3fd48a78546195c264936090bf0784069447791e6217c1de408b811611dc87f40cd832e0332408c10f032a04a62a48039025111de879844500a6436423b806900d6019c84190b5202a0ddc341819d0ad211e444288cd101e07840b34477a1b23cec46f90d91e76014c038806f2106405407790f30ad23cec0d78477220a1e3488388a7000a4c84305881126da166a453c569035e01f43f98869114e4d4a452c6a90e321b1a43ac61d0f6115ee3f98869111211d622284748ac315b41bd932482bf4ca40af447786f622ca0c9c443034e21d2045c19308ee3cec87f90f321b215ec45290830116020c252803f21d2410c0d38cbd0ac242d2452c0630116020c59a84a5007e43a4821819d0ad24dda2bdd0d921e6064445284a521d215ec0d890430a9232f485a937f220a1e343c591070c32440c1b6855d0c160d6c63e4cbd888a089c344825906e60e4c882867f0ace21d22bdd0f3114a1294874819121b2420c0318569166a1a742bd867f0cf64414880878d197a1a0c85a4cbda20e182c30c90f3210615a486c822704b24dac99b843f218e10ac65e457b888a11e443f937911d6441444e878b0af6166259ac37306ee4cf2452c19121b2229484181b1010e00f47e380fd01d2431c80a935f216a4df49c148a58322018c0438015008600fc874904326e642d42b4868904b20dcc9bb4473836202220c9c4771e7643fc87990d903262cd434e84a508e642d40d6937b1526158687490d92086152445291050f16440c1b6835b163e15762ae85af0ac1229634184450ace0de443a4473a1b206b41138259072644142b3867f06e6111423948758a9200e42cc889f114a23b4456887511ce116c30f8772966b43cc0c9937b21b22cd485a8089007e410c0d3936f0f164e0e9bf9104a7031de43244b35a1e6089c344825901120e4c021803f220a43a482185670a92069c5998b350a7215642d68572a6f743640c881b120864dec85a937f220a1e343c591070c32440c1b6860b06b62ab29bfc68300ca159c1bc937926714df682190d90f1a1e2c883861922060db4305835b18e14dee0c88445044e1a2412c83730726441433f856708e711cc9bcc88710fe22b447588e7113a1dcc9a9874726f12a4e01f8082832743cc84181930ad243640ce84a521d2018c2228a93216a1a0c23c887f11d622742cc859b0a8e182c9bcd1030f1e441a549c19321e6420c2b490d90d3a1a8c702822704b2095c9b5841915de2a4c863935f202a079c0f08a7c952710a418f8ac524762a4a9bbc10f0a9205942cc881126db21a44534193a10643649b681910326410c9bac03f01114db684190f326da42d49b9d0d906ee1a0c03184450ad211e444288cd101e0594087904326e300fc043536fa0864364881836d06b62c729b6c689044e096484190f30ad22b4c9b5c7850af11ff60d19042819b0184222856903c211e40b088830016238c3fe80cc88df112c23753698f624d9e068931f11054d962ef81d6a6b716fc2dc8572a69321d4476806526912036475880c88ef43fc9ad8476a6b316fc2b948df84d642d2310c44b00924d621cec6210c3e18742b6839d06f6221c46f8772a6b74364135827d216a4d6c863536390ea1524476889f0b394d8635386b483d707ac975535f85d64a2a9aec63b0c7a00aa9add28b05d603bc80a535989c211b29abc67b0da54d5633d87b0a6a7182c2cd535182f206ea9a7c7750c914d361b98258a68f016c99c4477a1fe11dc86c48b3833619fc9a3447784d642d4344847721e518ae47688b30c55237e45688e690f7237c43d534b835601f295ad2b500f911de02d844504d609f40d790b5218e089c12b933705aa0bac88090150cf611dc43f888311d6238c3f787fd00fa000c068534780b611142b4847910fe221447588cd0fde203c9a3534991024b029a3c07d000a05929a2c29507b94ad695a8874a68707440a9534180664cba99fc1e120294cf685a86892677)) (q (ReplayFast.packedGroup 6 0x12fe0458609011609b486b903d216a220c442886524e614842ce859b0e0e152c2b390e521c21e24871421da5a229da10cc609032e2094448889d043a086428e859d0b360f942ea81cf097e15142b293ac912f2b5404147f98a3a02ac3fc8896a75b16ac40953ab85861b229b1d363101d1f762eb855882b7056c3ee53a9a55642d29d3c603242d4e962ec84e4a7474ccc9af53a1834606b481e535f806e4d7a9cfc65908b54e76021866108d94e6e33c868321e94d9620f81e699b70fc49044ad1882a079a466d36520262b448038569119a336a9ccc039265d4e5e2b3908ca72b2214939859aa6cb2334045883501e64d929c9c097017d4e461a2811a91df00f404348cd81162334477538f8692046a91bd23721b642bc13490c0a71b17840eb538b8b72184a9c4c5690ad643ea9c3c2ed21b1336e0458609106a336a9c2c6090b354e0e236846b0cd6156a995c5f703d149f67e281cd208122c62aa88b0919b4cac035808b119a49f49c148cd919a19843f184fea707121c86b48cd919a022a25bc4b724ed4dfe6ff8e030b914df60f09084a6f718040f4537983c241e29bbc1e120f94dce1bb837921194dbe43a845895a34dbc95b803f007a010c568808aa6df4adc02188ef01154cfe85990d704ca431256ac01311c52b4e99f90d695a34b04569887f268e20d42ac8ad50afe2b429b6cfbf098a42c29b5c4bb0a014d963048ad4a6bf131494f53558f321d243cb53538cce11b29a6c11111c54d1e2db85bf09f94cfe862827f21e94c963ea843ea61f0444977818b08364c0e2fb9216a5ff1f2430c52d78bb6075a960c0f301fe3ea295bc069010d4a3e2b390d0a51b16dc2ad527d890e431413290b2a46f48dc136827f215948de8648265216d488e27f920785da23ce346855291df124424390e691db40e40e68fbe91d31f4c21f418986e60622472c6010846485a471c1870316106c46cc601242d233624d848721e922b60798109201920d694d85f310690276038809c9003017c400416180c6058212dc1c504b522ae3d0920684a7112c12948a9807a020a3f1c6850fc5229e37a88a685df1c94177487184264b5a11ac5e1246d08861108234839f06fc0e744558886115222bc44308ad1176221845c90d30e8491141e38382078a126c223049911e622284788f531e6c3d447af8f361eba3d5c79b0f551e9e3cd87a688f7111423d47ad8f361eb2407c495101d206e438881a900f21c4403400d90d2003242ec86910b920a643488288ff321a43fc47f390d21fca443c8ad110d20e646c8838900b2364402485191d2214241bc8e9106d218e47788628fcb23bc3f2488d91de22322d5c8f30b55214e4798852912b2334472486591c62252413c8e3104d1fd647687f48b5722a42d54863915616aa1dec8630779218643283bc8fcb21841de400d8fca0032937c63f0d89494e0e19364a47701849aa520b8bb64b4a882c48d268d43ce11292fea1b3089c95b50c78f3a4c3a85ac06525811f7e22587dea107104c91d44df8896137a821c44b251d4056344928c9f8f070c9054f3b8bb2494a08dc1c702351d563cf8754852f08a414b47b38f3a1eca3dac79d0f691ede3ce87b684ab089c12a41d5838607520ebc1c303ad07760e181dc848b08941224243844a090a11fc225047d0906112824088d7112c2354471889611c2357c7a10d5d0d36115834c8a83113c2a0423d844a08f20f4c1c503d107be0e281ee83cf07140f3446d889611b2234c44b08d10e4e03883929c0b01bc9af40c78f3a031a5d7c44b24f9239e03080652015094e26d846c813b089c129818301c9022e79d908300d20274045869324ea239c0414257805618ec12b4a678a7215ca04ed0f3013a019485a822700c2405479d908300d2381404581b12086436413f8393218e441491682eb0ace1a34129817902e24c0c97585ad0be63f1c0eb81cd16ae2ebc1008a66a49b05a4015522d80d6089c175825685a712ec2e442cd859a0f0c16951078b621402881c06b010d440608e81b6a107420c04e806321e543a699792470b39381e377869691d7125499242c7858e0f72407c03926491ff601080bc813b027440787fc91cf010c254480f901e420c79d803f00d202740c8808290ff16b441ac5b109f9203e0cb809c8c43199c310439d883248b2174c1e1019d09664348834813b022c86c936b21b2027493790c6813b3cec0358227011643cc33b84450916027417481b1210615a423c8885119a203c1ce868f04b2095c1b982eb267e059a1cecf3b00d6089c04590f30916027417481b1210615a433b844508f221fc475889d0b32150c2cd8885119a203c44388ad1176436401f86931c0a44142bc837b073a059c34b81df03c208040fb86ed202a0bac12b833d25d6021c48f8a670c5a493423884a8905f01a404145618b5e15ca174c2e9216a3cec0358a930139138625984ea813b027485a82e9811609b486c409da1e6022c86c848b208619dc2228f3b044e01ac04e9083021e15a42b08479220a2214347882e813b3cec035822721e64d3404590d90916410c33b8e071c0a09fc1c990c7220a159c99c888710fe22b447588bb11ce22742cc93530a86152c2a49107220643a4335844b008611c4880837307220e340b587730056187c3a286970dda027419e8339086a4b241ee409d896e) (ReplayFast.packedGroup 6 0x182412d8689094a154c86a82d5035a2bbc87783931f5241fc069856904331ffc939821884b7022c304806121b606b41638aef221a0e4c842937d04b615a441a8bec858f19cc34787b115aa4432047c21d011602ac466847d0d2612a4021844b01e6018433b87b11106219404787091f7d023e33b80610f62220c432808f0dee3efa15bc6370d85023e03087b1110a49cc441931f00d6089c15b855305aa034c06881df011e024401582c71f76481c066907a858f01ac15b933b072605ac97793a1058e4a3c9c242c780d6481c4548fca856f1a3434790df222606b430485670b35087e2b3860911d9087686b821d015601ac42f808b0c1243d4344855305aa06b410f908104b607845848dfd27121e3430c421f90be23340d6821d015643d4344806b0aa60b542528942843b02ac42f85650116233430490f50d1201ac99d85530832129487380f5043a10a486b421d80d611f4045821f2102096c0f0821c843f06447018dff03620e3482085490072167443a88a1097a131426188271f8a43dc10f81cb01860adc163421d843a29fa42fc5650d260c14569470ba07a18749a6907c8c3b017442f4565a18a02ac290c06b244512fe92186968313105421e40ab8312402c055900d04ca403a12cc7690aad062657680610116159405588cd08fa03cc0c490ad04b242dc25290b10c1212fc2908893112249443fd92ab0f6211d430e856920f201a4030870b03be033c001845b0a924d3481c470ba5de40e49d0815e897f022c304870b217e1e3485790bd035a159c41a8b4084b3018423e86770e121ec444188651f7d062604580ab01e62bb42b288cd08fa380425284bf00c21a0c85a8883263e222412c82d7031209949bb80d29f7f18242904fbb83c242227d4c1e120fd12fe86186091f5241ec2b4819703c212fa7d4c06100d24d3481d81a302bd3806466847d15da022c85a888904b2220c98f868301e601842b28e0105ae034c0c4826926f906260c480d29c0302ac864826d21812c5e32b8091006e0a8c056925508b1250e045860912864c3c977925f162d250e873808b0c12410441a8942967b16dc2ac494392862cf26fecb0b26ca2c5a59cc41511b106260ef81890499159604580ab01e623345768b39246e129485886090ac92ce604588cd08fa02ac5768b39094a37f485a8883263e018407981911c020b5c13280d326ee18240d8815f20793806466819108fa022c30488ed02be15a481d81b120f537f6861826521a92ce6055923695db02ac99f4a4b8bc2336a4a1c87f268e1562476c83515d9239e9bd883514fd1fe6261929e897f4dec58440ab897e02ac805901311ce1a0c466901308fa022c3fc90070ad2086482284788ff3022c4668609094a4044809847d00d21fe44548fa9006e131447681ad201d23b60348d8310ea150c2a49005007e4c3c088814d1282250c59c86cd005521d62ce924708ad209685a92b30a391fe60c881b102be4012055c8cd015642cc030808b08fa1fe483c856908ea203682282188ff3233405584bf21661294858808b01e618242b2847d00d222a47df936d012200dc9a688ed0ff11596030847d0322057c81c81b120f24de42b4937b14f9057e01c85490b3a227c44e9251255621d422d40ab897e057c05545458a92115a0afc08b01e6057a10cc609032e166a0afc08b119a11f485a888310ca2214939815f101a151428e84bd0986086446684a50aca063416182e9210d159623e808b104a065c2b2480d88fa203244bc2d50671203685a888524e6064440681b1112e15a49c248978c1216742cd8547272e1e2c845456588fa022c41285690b3621fc351929d0ac920967dd8609098a1472406c6090b3a166c2a385490ace411c3c5904882bf129423e80f30c12057c10c907f05d3065c2b48a4a843301a444b415f832216742cd85690ace41fc87781b1207e152c3c590ec8157233425f84a521ce11f404580ab0c1203cc0af88251151057e04f8e011bfa017c0c882e9023a06c486b908106ee078407982190ff620340af42e9a08200e42a4859d113e494422d84570cae12f487b872d275502ae46684bf094a439c23e808b1f8a131404880ed0c1202ac174803f010620960349081032e078441242e99f8a131401b805f05d102ae7e28037208249f42a480ab24aa115a174cfc5012203b43fc851d24fa22440d887fb05d2420225fc4bf20163f2480b5045a4e622127e4c26d201d2bbe99c8ad58ace4e5225fc8cd095211f404584bf216e42cc03086770f62220c44292ab10ca49cc45a87072172199c02180f30c12147425e84710a8616740d690ae904b29349958a3c8a8b182404544bf919a12a423e808b097e436c87a90b51106221443292730a8a010c0798609035a14742cd859d097a15a42a1908508e201a433388a92212131c7e44545a16a2214939888310ca064402180f30c1214742cd859d097a15a42a1908508e206c433590450a96442a25fc8cd0952151425f47078c9a1bf434b456595de143c56f44bf8116233423e860901e6017c02184bf04da435c85a8883110a4c7c43292730a42147437686f70dfa12f486f90dd0cce1aa436384710586150c7e1859d0122065c067907d03be01a497744bf8116233423e80f3274212fa2a2c8cd032211f404580f30c1212fc13681b121ae41f485a85692729))) (q (q (ReplayFast.packedGroup 6 0xdd263ec00b1f4206648de4b57801631f47d04b41a3de002c7d08b41206a2d5c6fed20118fb0a0c8de4b5780163e845ab91931c0a2fb68a98be184d646f25abc00b1f423bd4778826704e6454c888806f06e92d0601780e715a52c2633d805b005e03ec562cac50f612b7e0058fa115be2bb6888827723792b4e02a8ad295bf46f456ac00b1f4209f4141919324020aec37b4ad3a4762b16958807c92ff19b4121497d8b5a15da475c3f3246522860b6811a90bf010403583748def198c12045458a724ba202fc5b70c25002e005805e89df073452b44578a92116a1cec06910e90bce3b4855c801701a400591931dea3bc41799111008246f413f826507390bce13891bc80bf0bcc02f9003007a115c277910322a513be00584ef2325115e00591930a8a480422b826922a5115e03584568a8b42ac81a84a70a8a47ea179c00b23260bcc8a984ef84ca46f2179d1ef00ce1c2c901805f200600f4043847d012642ac0058ef51de2018c2b4867b08f2220492884ef240212941ba868923be44442a9865b0076116417984bd01824b3c1fb82ca854315a4243847880bf017c81a82a100ce027c0059193010e010c02091df22220b3414e88a101fa2a32150d1ef21560a842b485790dee13bc90046f7813e129425391df23f613a42628ade89df002c8c9827f23790a8600580fd2325017e02f82a1010201fc22bc00b23263bd477891bd04e209fc1329111073b48048a983758d12198c174d33b0aa6090c1ce82408543002c8c980eb215647bc2bc82e882c319bc121405f811a002c8c980eb0192027c855910120ee00fc8de842903c2058453b843f0f76017c14dc3ef086e04361e582ce80bf002c8c980eb215607842148a77021a44440648eef1de6017c150829b06ea484411e437587f6104c208841714e629d454282db06ea219c3d4416183ce07a499584150bfa2afc56385851589043607580c9013e08b414e82cd00bf2a2c5688a708017017c8a9806b00160584466810c806b078453c400b80be454c9c3920300d613bc81a91ef00c248ec441931f10ca217c8018091001647ec07680d105aa4a2c90086f708ad002e02f915300d623348ef800b20ee217c801803509de40d49c3920323de48ec44092510a9223ac22d92010c961a244a1c4a711e71ce435248cd8086128c043485f89de40d402f9153270e480c8f7923b11024944035800b20ee00f40438161094e128c900880f23bd1486337824088af03cc7df416189de017c290915280bf017c005907710be48040b0806910ea477c01c8549119a129c8fd91ef216a2204928845b08ae192c32d84c52222400c02088e785760902466c16100d2021c02091bd04be44420b0d0ab23de002c83b8195021e017c27790350d0615a40f0816090bf09b48de480d8e1215a43f0c7e1110911ee020823c80bf017c900848b23dd017e02f810d9142477a02fc10d23f61ce423e84ef206a017c111800b20ee010c330887504a61a9403490030ce647bc8558091006a11140878569001a222423d410d890e47ba005c03f001642ac06ac0690362020a005c157007e13bc81a81e1101a47ec8f785790ad2002c90084a72206454c8de839b06ee4dec5e6400ba3de15a40ab8579101a47ec277903503c2065c02e803f091619dc384816111062214443810d00164c7c93988bb10be128c8ef8651119a239c9bd80d512fa2c244bf8bed05aa01fc19c802b019e03a4801820d015e2d5a473c6050b352336376869690bf4dec5f0480d89de40d42a2c60901e6141c0f0815711cd13be033854523be010c43a80870106480423e84a310be47ec8f784ef20ee06c48558569101a1c22277c11d00ce15148ef8875240213bc8018043010e128c8fd91bd119a03fc30481cd222219bc12082b903aa4bdc53445458a8a46f2476c6010b411516476847d00ce3bd477888cd222201042a2920109de217c136900322a648b4175862d2506090412191ef06860ae415783dd07221044855833d00c614ac3d893a323f515160338041010623b423e8451094e198c8f791fb0482090c15d834f200613a4262854520ee06c4855857901fe15a456f4545806e06442a48545112b225443c48ed80ce021c0209111237a233613c825f240238148a948a1890247ba44ac80b039a04aa43ac043094a021a42fc6730cf248b48a944ef812600f403384ef0106444415d930b018202f4413c13907ea1ffe2f0920889df09e48de44e989d216c42774545807215123b9d29d096616b427d42f785ee1a34936470b85ee23ca055c02b02f60392047c08f0156022c27f938711591c260318c7c843f1d1c9978773112a21e2047c08f043e401c809808b0c1215a4476421f811e404c055808b0726087c80c467f882210e230ec037098a15522b2c84110c1155628f889311224944955936e858f018491d82db26cd096e1a18366843b1a3c2a9421987da0da20afc5bd0b8e13f2069c65d119503362aa8470811f023c079808a811f02ac03588cd043a022c047845109521a242a982d52676089c23e860902be033427f88350dc6248c3509380819b034c066908c82bf15a410c861c819b018433f8aef019a06b483e40d380c2034c87181ad02be41240d8934c81a7018499c8aef110606440d681a3263e1c2a047c08b01e62334055821d0116023c030806b08fa) (ReplayFast.packedGroup 6 0x18d470e846d09464fd61308d1e93530f141eb82cf133926461e283d7059e4fd4a0083cd13220be44c885c7038e16d40e493ff0546263c189899d27f226a401589a70e4213ac9fe49a98b8e16f44d4872109f926760e381c9133950069fa83c507ae0b3c4c885c70b6a13dc27593fd27ff355c12e82691aa61bdc6b753fd838e0724151899b1ad6131c9408e2f04ba022a4cec241044a18cc015499b838e07244cd899d005535ae6b584c70986358a6b5cd6b09923a529fdd3fb04ba09cc68d53fb9bd2099c68b53f9a7f209d41348de8a7f3382412e8e32a7eb0f141eb82cf1322071c0e48e3727ea00ac11293f8a7eb0f141eb82cf132238dc9fa93f984ba38324c8c5c7038e16d40e482270056112c31984ed132235cc9fc82411c194fe62258e9d0c661a3414e899d098a3b3413a8edb0e4209cc35284a71a6d26462da85c7089613b44c8829f135d2646319844b13220a8c4ce84c9048237e24c8c2411aa5263e0e381c91322263c01553f7853e354a9fac63304811f862b387e126712d4610b8b508d731ae435e8648a7e7113c2ba53f18cce19942ab42f38452089c17c409b8bbe026c04985c9078e076a0a4c14905e54fbe107821514754fb60be818100554fae20d85fd030616829f4c41b02e2079a9f3c5fd02e607a2156c5fd02e61682154c2ad076a0aa29f2cb5127c7297c0fb8a7696a308341008b50a7c312cc27653dfa2b2125c7ab53dd82720db2155c3e306120aaa9edc6650d8a18fe31f876a848b19b412243018efa17ec3da42fd86020f2c17e53b78276494a863c3f5276d1b763e3877d218d0aae14582aa88431b7421053d9827615629ebc1770375108621087b6a7ab176c914520f8862483c3d5536d882e1f3c9e14df58fae4db2430cdf510c14f4e3478254a7a314fc08d53cf88260ce29e6c7d520ed4f2e20983f1278d4f263dd910ca78f1f5421d53c5860a4c92457c5ef081e1dc445753bb8bb61f3c9dd53c387da10ea9e0c06f25054efe36893bd881e17bc3d653bb8bea18529dcc4bb24ed4ede09c81d4a76b143c88053b38cd209023a7c74f0a814ec61869152a75f4b643d748af82ba1ebc45781e2907f0f9c1a083a3045e0d7c41f82aca75b19a411f52558492218620381c1077a218442b884b24a94eae12482dea7471f4c80253a18bae4c429cfc5d720ed4e5e3e5925aa72b0fc421d538588260ccc21e538185160c34155537d8bea1f2430a53798bb64a7a41fc851107d4bc612792f08d771afc35d8648a6ef0eb4957536f8fa24db62968618a6cf104421b51dfa3be2f8a268d1010e26169426888d4a6cb0eb41948430a69b1b443d6534386860daa8efd1df03fe2b628efd1df19614cfe1c2930fa5b21eaa97bc1410ab51c3646b870ca5d3176c7e39209008a02bc096802aa56719ac23652b18d1a095294fc5f30a5a184a947c6df05f514ee29d811aa4fb098488f52558702078416f5247a4460b2291fc5db2219480e20b87cb24b1477e8ef920315b1488e3348242a43304e41b552038402337a843c3ef065e421a900c5390ae947ee1248382a3df0cd447451dfa2222b640f98ba0a37b05041b5519380de00aa8a9c6d12201444e2a08fbaa03318c480c51118bb61f54886c5f30c2943be2ed90eea217176c5d05101a47e1eb2268c88d09a143be3eb9310a1c717dc91050df8682092443090bd90960b82433c79b0ee20d0443350ab87a20b2a846c5390aad422e1e582caa113051c904486790ce1eba843c413087942162ed8cdaa1031dc43d5507f8faa40f283cc34108ed41de2f88614a0930f9c2e880a7208f04940e7503d8bae185281cc2910d8540d60269352a03318fc3615017809608f2809c663047d40462ed924aa01708fc11e862d001e154a803c5db03b54016208843aa00715242ce9273007221e422b4fcb834e152401c924908b53f263318fbf808209027ddc04502a6070c0e985c89f5301b490c4fa1822a00aa77ac11306990bde03782f69de717f42d04eef85ca212c43040cf8bea1ed202cc54d273d002e067805900161c2e037870a9c0311dc41d82aa97c31c8435240cf819e002e8a9800b17c23e826ffc047048137f6336823e98fb1a143524b578cde2d5a56ac5fd242d1d3600782428d5b0f7433ec74d0699189e022934285d319bc02782e886cb012c336836504850a5e024846a833319bc0278470819f033c8c991bd001609f47d040cf80b240d40058fa1019e1c8c6fe415b8d5a0a5a067c05905da1a342a98071001e002c7d08dfd23de1114855800b1f42015433e91bd04ee06648888ad5200600bc04880e700fa1fc43f792ab0ff61ec423a80cf0c4e056a33ec00b1f4211f4242867d0d492fb6175833896af013c2374b41a4861162129c6610942094a458c04d1161094e024825295db1ce456fc4a10d4912d625a86ae958b0d0c1cc48b3a7521fba33ec66123bd0166901800b1f422b7c5f680592006011c576405980163e8402c919304fa46f202ccb57240200b4007800b1f4222cc8a982612222012c83b8b411166454c8f7867d00163e8402c81a515892d0600580f71f4122ce0058fa11c0a4a2c81a82d500aa02440738b4100fa22cc3f74b4180163e840d791bc95bf480c56f900316822fb68f7800b091a3e825a0c00b1f422d045ab920115da002c7d08ef51de231f48558bed00e2)) (q (ReplayFast.packedGroup 6 0x257c497802b008224f613c8dee925f070c0e2892f126607d449e495f838e070c2da85c303920204015844b0c66392413c8def048626646d38559039a15244af49999c9a112c72485bd03620d940a08dcf27e639942b48547142926466f782631c39263e23e84950936392472888c98cce181a455c0431c91181e26c846c88c3356c1b785c7038e16d40e48461119200ac2258e491156394427384c50c82197430387290d85181e72885bd0b6a39b43088607141922ae6ad81c9038e1184464802b0a9a0dbc32e872b0d4a39342538d1f00b6112c7248481006e22aa464c2271c3a08946f7825f1c8915360e381c926b911866ad802d08c2153468f8e49092e393402d88ab915606ac463c0f700f922ae24b87f10fde49449559341220a39943c58e68914b148c35247e78e32232a3edc7a519a51536230836f1c92010401f8da7078a0f5c1648d5b038616d42e185490ab21f9c72892a9098a1f6c2a647e78cba16f42e1872b094e1a943438e4d1cd215cc240856719a91b5e34486a488c30dbc6ad83d7078a013c164804d1b4e010c68f81a50dae010c68f865d08fa11842508e511c9a2c244528e608daf010c68f86d70e56136436446d79ca21274381436f931e0dbc36b8e490086347c0278def04ee391236bc36f1ab6396c4c785c7038616d42e18451099213b436b82a51bde012c6d385590a921f6e5d180a115b91b5e2da85c708a213b41b78d5b1cb613241e283d7059e30a22a6c1c316d200fc0e68da686df263c1e283d7059e171c2da836f1ae615342768e9d0dae34dc02089a91c1a1f6c3f38ecd094e09d476d47e78202131454747db9d6e070c2408a8d16ce028c60e4703838a477a36bc36f04fa3a022a6c04f008638341398d3686df263c1e283d7059e171c2da87db0dae0dbc15187e7008613b42a688ab25161c0c25382751d3122ae15184c9151e0c441958bfd0dbe309a2a6c5b5008600fc2e384ed06de0a8c45584c90a9a26646d748ab8086231a381ce951ad61c0a3f3c3c507ae0b3c4c787db0dae0dbc15188ab1192308c264928b1a4e01344c884bd0b6a170c82187e70ab5308e36b87db131e0f141eb82cf06de232469582a313324d5a58bc09101d602b24ccc5c70b6a114424084ed183923264c787db0dae0f141eb82cf06de22ac2e385b51332114426484ed119126669458d270942264613a8d329193263c3ed86d7078a0f5c167836f11560a8c27b8d0d01d62a3a455c2a3078a0f5c16785c70b6a13ac69784c70e070404547454d83864ffa1b7c5c70b6a34240218041007e13b44d48d5304ea35bc1b7854d1ad6353c6b185b50b8615642a48c228a9b353c6b185b50b86129c3908d670f1e35f42ac87030902152466b436f9a9e354c6b183c50b6a0f4c2e18d7b06de157c2a646d78dae09f46af46d78fb6263c36b88c9132222ac14084f71b2922ae14088ab1d32013c1398e08915703e424288aa93230a0475948c98b8e16d427586d701f20a8c1e283d7059e2a3c26382811d911b5e13986d68fcf12f482183c5079a1c843c78769087230443f38e8d0e0630d23f3c7e706ae370a3f3c7030856306236bc6d704fa099c71046d784fa1f6c34280f9131e0f141eb82cf038e072438585531be64a043f386d7202a11f46c58e711157132458b47e7802e0f141e9804b0cc6404c419876306d51f6e3f3827d1abe3a142da85c7131e16f42e188ab07ae0f344c882fb0fce09cc140827d119213b40168015002e0f1416780f90fb626642648e9093330a8c54747db8fb63a6432b88a70992121445ec8c524f611623edc67b088a0a8c35386891be639c43318657114e132432488bd13321d143ed48c9809e37ca3f3c98f0fce23242289357a51635de1388d2291931f9c68483c507ae0b3c4c789911aee1bd435382d51a4e229c45e88c926ae34aa3f3c98f00860f141eb82cf1aee1f9c463d28b04e239c23f3c3d71322263c02089a90b6a171c02184ed007e1bd435382d5005a0f1416785bd0b861f9c6a988a7117a2324369867b26fd1f9e37a82710fce13246af454d8a9a0d7460447e78cae1a9c0e18b690d6a2314463927b0fce117411081251b5535de2e381c30b6a35dc69d82a3008600fc2768ea11b7a13249ff528ba516013c0218d16a517349c0208df8919f221c467499193224a2c9fb8d1727f60a042a986891c114fde945899127f609cc13a85530d1234ca945c99127ee354c13a825d1ade4a2c6ab53f78b6a171c4c7804309da0f141eb82cf132226a402193f727fa37e29fbc04304ea09749fb84c91d324a2c71353ff839a2da24c8c5b50b8e07240e3928109da263c02083c507ae0b3c4c88d0904ce355c2a98689050235ba4c8c2a313224ff626493f797fa0c4454749919a4e099c71385530d120a0474c498f878a0f5c167899d13220f141eb82cf038e0f340e4898f13524fdc17d8227135e00aa12bc22704ad4fde4cd8adf8b8e16f428249a993524fdc6b949a9853a0a8c706499b83920714072498f93220f141eb82cf0b8e071c1e685b50392071472d8d5b1cc237bc4cd82a509da112c015822705f638744c782dd01ca36224c8c3c507ae0b3c2e381c70b6a07244c88e5b1ab626a46f7899b09d613b4225802b044e387431e863504c639543908ade933737bc15281c70392266c26384c91ca23924225802b044e) (q (ReplayFast.packedGroup 6 0x377c034802b0c6635f61b582429af71c0c75b8d631d3a194423e8e8106ca36e47e5826d0ace15a471b8ef11acf0e4c6ef4d6386de3b3438184a31a6e128476d8d5b85063a02381cd5b0e06359c6cc80671ac5359e3818d5b1ace377c0348d629acf359c0ab8d7d1c6e0f341e981c503c23a041ca837714e9359e6bd8e9d06de3b346b380e91ae535f63818d5b00d6358e6b18eb69af707146bd91de91e7198c4794d7b89023ada6b5c7e30a09356e6ad8edb1ad63a7424a87029ad7356c76d81c9038e4a04706844b1ad600ac11382631c6d35ae0e481c7250238346ad8edb008609ec69b4d678092136c9664d5b9d6e07146ad91de9ac7123469b4d5b891a34dc43a84811d39355e2e385bd1c0a4cdc2824d4b86060ce21b7c5c70b7a141c27e836f1cb6352c70685071a9e019c69b806f1ab5353e2e385bd039207146ab80e486df352c1b78d730a0e0f5c1e283050596171c0e185b50392030c05e804909c9352e1b78d730a0e171c0e385b50392011c6a5928109ca4b326a5c5070b8e16f427e836f1ae6011c0e181c91a96396c15d80bc9a97019c69b8d4b04ce38da6a5c5070b8e16f427e85070b8e16f438584fa86df141c04f8d4f1b32352c1b78e369a97352c69b826b1d010dbe037836f00de263e903898e9ab7098471b4d4b9a9e366428385c7013e16f40338d4b06de355e17884fa9aa7032427e4d4f8192141c0af4d4b8392071403380e49a8f1a5c921935e9897098c68b46078386071462581c3038a181a69dca7f03e229a2686c84110d9312e6258a55040629a2625c20f03ea29fa61ec27d1c4129f610f8a7d1a1a01bc68d8c3d1a3d29f66958d1f12ce087c53e80711a3630f61328d2294fb16f42e181c51a2615d40f0856914f92f3635483cd07a61974419877907312d9e32e86a496131df42b9499b979a032c61e4967843e259c6ad80f701d2347c0338d8892cf040c07e80f11a12019c6a546f983860714483890b03ea245a303d3e5158d13be303849509dd181e748848b1d3113be2408eb288c3199c02184a30c0d087e4cd84611612087c5b3803f008213bc23082751aa636841e283d7043e0104164846101fa073437c846106de0f140e183cd12ce295c397831b087a297a5b3c99b08c2071c0e181c9038a00ac3198c4b064e2d9c4ac81f312ed32fe2b48a149897071448581c3120e18cc0fa891716cf15341e283cd24224d9c121933b27f113be277899b08c22c26112822727f1259e10f846107ae071c1e281c3039229ac483831f0056295c02082c889df266c6b786f9043e11840e381c303920714277802b010e148c295852912ce241c48581f71245259e19589670146283a277c21f133635bc23083d7078a010401f82c91c1236d414e80fd038613ba4cdc6f9043e0dbc2e383d70b7a0f3432e872b094e1a94342868905f6266c2824a8d8e1613f237cc6f9131e2676385815e8fdf00fc0db46f98fde11849fc86f9131d26660e381c90896010c01548ab959e29840538a8c8df30dbc35483c507ae1fbc164865d0df1229632186ca8fdf1fbc0e481c72502171c2da84e7043e11844528d5704ca357a452c1c9038e0894020802b2502229471382651ce1229608084c512351fbe717846104ca39e23f3c0411339087e1b784611156087c584865d0b8e071c2da81c9114a1fbc68b928109ce1f9c4c747ef843e171c2de84fb078a0f5c11682c908c20dbc4558b090cba1fba452c21f08c2099c13e85c70b7a13ec27e870b1c411fbe35486f98e321b12163c7190d85087e4558b67133211841b783d7078a197439588a505921fbc6848c4b1a5634ec33d81c9038e4a04693803707ae0f141e686a508fa0b1c686899b05f64cec1b9821f1a860e4c3c687851a26351c21c8d230ad21be42158cbe843f1a9423e8567043e34fc1b28d230326343a625cd3b0392071c94083d7079a1a24343854d1a360bec02582d91a1e350c6958d270b7a16d42e185730ab215242b38c4a8fdf1fbc4cc8ade8fdf0f141eb88a505920dbc3958999079a1fbc23e901505f6266a697c65d056e1a923f7c1c9038e0f141eb88a505924a046a7899908c20f344cd82fb1ac61fbc02d827d1ce91fbe69787ef2556359c7508e910cf64ce43848ea70726375a6b3cd2f0fde4aac3f8925126823afc9a093391df23c0433d83930e1237926b1c6892676071c2de83cd07a6170c0e2878b06ca0e642b981bd030d353e01780331ac534be081934a99af15243f04c7d98fa334c545830d1591334e1848317152931f65438aa106462a6a613c27304fa37ca452c36f0cba1cac36486c50c6e22925fec3c507a6404c4ce804b06d526661b786a90e3a26645fe865d0d89308e24684971d212ff64558b6788c22c2669989a984fa39f24ccc36f11560f5c1e282c913521c7433489990392071c94081c5095a477a48ec91f0afe24724d4c68506de1aa438e83c507ae0b2433488a50d8526660e481c7250211f44cc8c7d1a65266623e8999090a31f4759499988fa31f474c498f8b8e16f427d42c7812203ac163495f80c24da249ec2751a2d22ae2308281115524be0e381c300960532455c27f1a4511862308e551c8a22ac1418d1e9157118472a8e451156089449e48ab88c239546ad88ab1c8a0f141e68437125d22ae2308e5506de1c0c24a88ab131d24be0d681c70392) (ReplayFast.packedGroup 6 0x1561e2815f032601540ca415f8d12481c176801f00e22f3412a40558a9a11f40af85c70b7a16d42e1836f00960b0c00793371b3a3aec77e8dbd1d423a1402a81af19ad0f160af85c70b7a1b3c28241959c2209dc7424193832602a40ca8d1300e2355a0cac1930d12057c2e385bd032a0dcc3fa419583261a24054815f0b8e16f40ca83c50feb09541768504878b02a43408d1702ae348c0e383c503860f341e983990f1634fc1b483590fea054c0268d27112b151c63f47f5832615342e385bd0b6a170c2ab84a1133a13ea0cacd23033a055c1e283cd0b6a0f4c2e18d0f037206541cc878b1a7e156c1b5854b06b62c7a0cac1570b7a170c69585750ad22c920c9c0a9079a16d41e985c31a36064c68987f51a1e065469187e7072a06e412f837706de0b0c94585590a922c8a3fac0a90fe9064e05481930feb1f9c340c04b06dd064e054819305861f9a303c54b09df0d7463f42c3809e0dba0c9c0a91a1e349c16184ef0fce0dbc007878b1a46346c0e383cd07a607141cb8d43031e0de43408563032513be05483c507a61f9c1b582bd20250b0e05484811a5500b6016805882bf01bc0af402d815200b427782c30fe913be69184ef1a6500b60548607045a19a41b782bd0096011c007802d009e08fc903834f12461ccc5f688df2516348c6878d091a66069c40785491129237e46f8911125e39f46b78e99092e06bc0738ad31d6524be02a849f050636ac6af8e71034a203c07392b49247181c007898e8c0f181c6998d1b04da348a488ce8505063b7a46fcd950506362a3f3c9111a2e346c12f8d228df31f9c37c8d328e0721ec46f46078c0e1c0a488c91104ee09ac6f449119c4209846f947f59cfa09ec6f942c385060b0a3f3c7e71c66098470447e784de09ec6f447039cfa09bc71046f99896346a303c28304d638ca277c2790506345a161cd3304ee3822054c60701520b0c0e291df0a9a089c035899909dd1536396868916cd02a60e282c323be02a47158487090238bc2308e26815316f43038cbf01520b0c0e291df0b8e16d42e1825f26fe121c240808b08c237e2161c0a90c0e32fc0e385bd0b6a07241618da71b5e129c30986f904be022c30481ad1ace24bc03f80811a9e00ac2a68d828df316d42de86131c5e18240d68e2f038e07246b3892f00fe02046a7802b1b0a153607989228587181c9c3806b15be057e0e481c505d60392054c6070b8e16f40af938709f6071437c854d23be02a473a93871d0a39f433a8733067a0cfc16a82eb0586362c69b8d5e8a9b39f403582271332125473840a988fa0f341e2843b0e624e1c2e385bd1cea02a41758504815332fc6f9806b044e2664738803b270e3a140e481c50aa6039419c854d1b160a64161803f2476357c6d58881012203a40e687f501511be69c385c70b7a197439686891c0a1a94253850082bf181c65f85c70b7a07240e28da71cfa057c6c5806701ca0bc443a8e710df2129c27d46f9838a39d424091de82bf181c65f8da71cfa38841eb81c703860f340e480c90df201a438182c31abe03a40af83031d0a0b744888a59121e0734015803f1b55057e32e87e3094e057a381c72d0cba0f5c1e6833924820c0a37ccdd303c20f4c1e683950192181c0e181c90df203a46af803d058602f237cc607197e369c73e865d1c42171c1eb85bd079a071453a824914e60c0c3f184a709f9181e1eb83cd038a356c303806700d60be437c8dd31c8a362c71080f103c20b5c53946f98c0e0f4c1e68d5b00d60e54033800f078a10dc6da86f9038a0784381896701e603c46b98e508e0729dc1d38a748df336141328d88858b19a416282408c0f087c01e87e7079a0f1421b81c703921be401582270c0e1c0a37cc3cd078a10dc6bd86f892b325640fa820312c925664ac81f713e135ee0e181c51b31356e034821f007a1f9c6bd8703044e26646ad8d73095135ee034821f007a0f341e284370c0f181c043498392ee253c10789828c0f071c0e185bd0b6a07240e284a70c26181c6bd8d67005635f44c14db59b96099412f8dcf197e371a6d7ce0904be38ca6d3cda704f209b46f44da79be6098c7104da18952021a6cccd7d12ee082c4a74d7d83e607fc4ac4d7b838607145a886069ae713749664d67838607144908d6392c607cc4c04d5b838a021c8ef804309dd1f9e16287e69a6f0244074895e997f01041b7499195f24a8c51d492f838a070c30d92c68fe3071c0e486410c8600aa381d3f91322395231bc6370d890dbe15e93b280b30dbc766870300b238343f88d37094e3b6c13c8e808fe3016470682771d01016675b892f008234dc02d804b1b72011c6b9802d0e0611f40d288c7125e1c0c0208d63095a3a740258db90a9234dc0d2805b005a11f43f8925100b2356c775492f925e0d94381847d197e3b6c1b78ecd1d6e129c69b805b125e36e40d28d631d3a15246adc78b0fc2002a497ccbf1db6198c1e283d31afa1c0c1b78ecd1d6e129c69b847d1ac63a74775934110e64aac8828ef110f249cc2a385c30b6a155c4978e81032209ac2cc8e370ad2359a65fc2251ac63a7438181c70b7a16d42e181c91ab634dc75b8d7b1dd6155c2a38d99125e01fc0d8802b1bbe4fcc65f4d998e06356c69b8d7b1ac63a7475b86770ca2089423e81c7078a0f4c0e48db90072115c43992ab0e12))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea297ac7cb27854bc63518798a5d3103436882e4a59b105490b48d9882a2362963c405081a32a2961c6012441236606488d8a56f105490852b584f2447a70ec52b1c394ac67a38f3104f23d3a954c7d306714a8e2e085b30ab1373e3e68dce968313245a044d18a260c6420686d109a14a2e975800f259d49f6193832b198539d601e8e7482df05bc9bd524da49a432493e8f5ea49b4934137827b215949e6373933b05f1499e0ba92f0a49f0c9c1888c40a117422c21c524d9e66098c7a2518d882a10ea8b1c68d0dd53d8e12a92b11a7e1a247b1916305064632921c5b9248302bc93b522b84fa0a04133912ca43309947a451938ed24912879cdd326f542ae35d8d890c9142261a18394a103180481243cd879a0b22812c5a100da485a80dc3f3028602d40ea5009810622a401f81d483d707140f581e69e033be4692827f1a693bf62d685b10a093be66908e470506395a778ce471c3e09ac6904eeb808a0b3276fd02520120ddc80d4edb807a0212724ce491ea93b367478ee704f23862764c8f513313aee0338ebb01053afe03380871d7700440724eb7830a20ba3dbc5410b910ede2ff867d076e1eda753c1711d4e1fd2759d1371eaa09dc85f4e0d8c02168470692169d4f0e64347855300de079a750c24907563d1a74ec3430efe0e5a74cc51911e13a56034818a9d23215c1c34e81882e10ea73ec013031539e6035933a9ceb006405f4e718efe237a736c547234539a603a8f769ccb17ac6254e61883e48aa722c41f1c89051e2ef81469cb702ec2f084e09cab17f4351852b095e12a4021808300d2037c728d3470ae939369e9928300e215e2724cf4304c63e7a593ce4903150ea61d483a7164d39261a2811106cd0ea61d48ca69c0f381c6534e458dbe499a71bc3c9068a38ce6e992169c5f05cc0db4e2b8ed20db2713c76902820db2710c68b0f0d346e1f98d1b06cd387635184ae9c1b05a46e94dd78846375a704c3cb05a1373e36d8dce9c0f0924628412b80ce01b40da4127825600140934df982e60d8a6f9c4c9233537a63d0829107b90df61f982390ece0da2170c37d05c137960b7924c9bbf019c0434dd79ba64e9a39fc3370e7d14ee0b4853a9ba7037c97a4dcf8bfe1eda6e5c1bd1b8f4adc0db4dc38a724c4a65ec0e11979365616f83bb0715037606e8d949b7b08dc09e836c9b7308dc9674db5a5d6003c5f84daf80e2154a6d5c6032441369e92786b49b3b04cc0a1802a88bf177422f4c4f862a0cb46274d9987a20f0c1b44d9581ae00aa6c5c5a10232062a381c703273126964d189a50c91362625c86ae9b0b0d1401547918ece1e4239ec6a30e79360e099802a9afb01242584d73a41235cc0ed4d7b808e1bda6bbc06f267535ce02280c09adf076c904804517e1359e3e387e69abf112c2544d5b87ba48d46abc2910c91353e22684fa9a8700840c54d3f80d64a0a22fc45f09c934de30184230f71051e0a381dc933b177c4ce4d338d9e1c4a695c41b07b9239e02388e696470fd45914d278b7e139268fc1410ab909463248d1704a20e5a68dc3d105a1345e3bc87830c91344e36a86d90c91343e1fa92089a1310349d8461d88fe1872488c7bf122112fe24f84be99af129c8814193892e064a04dc1c30135334e24a93628d9b00443664c4b881a4d3231bc6750c6d0f5e0fc83d6987b0c546694c278a724f625fec21727dd2fb61fa921895db198457642a180c60a8222bc03908ad266620489988b4f17cc2d3467d8bfe19f25e6c49726812c8e2ef9088963f198c1214adf882a4c0a369c6f50cf60b6c35386d2846b070c11a4ad387e207621b1c601131d044e1b18112819b19ac0664521809e148253ec4a5273929d602790f294e7105415649a98bee18524ced20903b6024c09a49998bd64202298c5d90a6218424c7c41f01c607ba4b3c7690ab524f61fb92e8925f1dfc1cc45a78bb21494308437da4261eb43d485a706fa11da491c5010b621842488c4030da20c5c88048df8c06108c3da48c98ed24bda3fac17108360e523f3c6db018d1ece90b91de8ef70bec17f809323251d561f990ab06d119f6372877b0f650ede370864887131dec9a7438787120edc1c34113822619f225fc651097e4d02066c04d019918de3268e068b8f00ec32d845a8b7b177425985448b6b01a408881b103151366035868f05d10f5e0f881fd14d10f3636080be878b1cac361436f8cba1b0a162c01f2585087e25088c88327069493c415f82be290c0908a5a82bf04940918a3a80b313645d7402d80b200b40c9815f015229f468f8d33032a24f20c9c15f03260a0c1408e44832726a472a415f8152171c2de865d0326065410f8a7d06de1a1c162806f078a1aa438c8b6702be1b0a1e2c193032a087c0548a7d058a01bc56f436f86de02a40c9819514fa087c03882c486df0dbc0c98195015229f434482c486df19740c98195043e003c121801f015229f411283d7079a0f4c2e18399058a01bc12a82ff0d5219243b18754858b0b1461e8e1c858b099c1358e44832b011c16241938152064c68f8d771a2d064e0c98c271bdd064e13b82731c8901569fd8e1d27ea37ba016c059005a01540c980a90fcd064e32e82bd0e5a18dc15e836f0586011c3968b670d92148c954415f8a4613f202ac05502be0f140c9878b032a0dbc15e800f17f9) (ReplayFast.packedGroup 6 0x2282a20c04308d950fe008800f01c929865308abf041a2e42530c217041e29826adc3f31ab537ce6f991b2a6b34d6427d52b1802a031286dc041010d42de0208dde9e7b3cf486d90b704c609ec95850db9e7a0a0c13692b0a16f3cd413790ae9e7b3cf485b825f04ee4ac285bd12d04c23dba79ed0db216e09ac79e5439827a04bc6e94bfd8c0a2ff42208a5f0412291a88fd439222e447c1418f44a87350e47af826d1ead50e6137826b22bd4f8e0b98574a4fb2d449f1820f040629525b2c0a316c92a1e543927c9b0b48d46c283dca4fb49f45fd831d15352a1e1938a869cb71b042938e5aa85f07f449c51fb880a47eaa01c605160e500c0fe821514ed500e51e8203148d4c062df8504950f0c3c18d8a869a8700646a1527d86220c1c545505d8036003c0a945ed8bda05740f147618ec2500a41ed381107a312a7f5cfeb039a4192775d26303793a06117831f21a539c61c38af28c7f199431f86c28fcb0d043f2438784760e1c4248cc4992305d4127839a984f4c2c80b81d49083177c613423b908208ec633c3f11d012d9ea0c905d0c9121260ff8bf28b47168c1ee438790821e7411d8603145a108c2d088e503862d9c1c383f50272431c91a80931bca0ede01e81bc870f08ec42088df018e108c47286030d9e0edc0c485a11ce2055c064876d24b6329c93e8e0718a20b8c424885718ce0e1a5b3c84108460c04738823b0c060edc0c4927d0b4240943a88e9502220ea47ab9053033e2d1a4f8c5df0ab10ede1db942e92cb02d409b81d48ea3108c73883010315168e1c78750876f08ec17bc3f1231908ee42085a3260211045cb896513e250e493e88df0eea180c91080c711ca0bdc34584231c1a0edc11d8c91249a1a845b38eeb0379324611d803d059a1994648543da54a3c5407e8f5ca6c74d8c07f81051e1d50e69808b97285f21042b2833ca6c73fa407b8f6c93e3258c10589ee92cb259410589f0a603168c420841724b13a56a028e94a5b3010404152918042006c072505d858a0094072484786b20d5c82e4751822e0b922d1d291070b2ecc1058cc485cb1d441a642a786820fa40df828b080a0b9477788471092168c40a889b10ae073c153835707094a46420843f208f496c19c4841908234127b1c4090ee24d8c96c91fa909b0fa42e990469083210466281ff17e6497c4208d03109a4a4462886d1198a07fc5f9832d0c0248846538e07067a3d8c1d39136a5c319943b54bd98bc204dca174b97972e082c0ff8b58972f2e5c0f98bd890df21bc4cc484da5c22106420908707de340c21f843b060a0fec20a841117e6329c6288e070bde032c36888af05c633f4426884b104623e40f187af02ae1db42bc521ba4360b8a8dec76923792106420843f17e607cc5d98bc387e24f3a5bbcbc303e62dda420d439260210549e18a731a0610ec1ef83f11862321c5d98ca719fa06fc4208477851611daa1cd2c326034c04a1c543b82ba4b6aa1ccb4703f22fca980d43926010d4e0bb8067037506ce01e81b285eb06fc17a8353039d50e60c49437a4be0ce2a1ac41511d950ce204936294eb0fbc802455f9bfa4eb49858a75202e157a9e7d3cf08751fd63fa82eb27d150c616e9126a85f02dc0eb542da4be2fcaa15c04917e150a63bb853d0ae5509e7af848b1eb51aee3bb87810d7505be6e9816f0055509629f811b07aa17223f2c28b07ce1f920c4c3f10311508e008802102a150863c28792a83f33ac61886b31a05507630081c3246a178411a84b3023238ca270c4f709c1506e33486c2a833008c00e80e4a65b1df49965079880a41e2a0bc04502951d4e3a9853f0699441e2d69106a75f10249d7838a85e7107c07182f2a82b008400980bea6c717ac9b141678da222ba0b1c167000e058aa09c7850f2d504620a9258a81f105421b540d807a02fa0acc15925b5502e1a483988ffb1dc443446278d9e0c0a2b2c0c705e223921a9c35706a615941534351808a1ff431342f587ce0d4204cc2f50131210692f8c5088ef101436885eb10cd0d46409881908ee21041dd8351054d4b6e204877125b626623e6c7cd0fcd0ee6164866905cf010412142e385ce0ee417154098f0a05e42bc54078cc60b32428c7650f3105860278160902f205c428835e992319743cc4c6798ce31741d68c9098cf0e8c1d38c66a80b004c00d8082a8071d943245401874644da3afc023002a02fa3adc44f0896155a30fc75f0c3e1d6a73ed3f91cfa03029ffc6ab0a094ff6007814ca7f70dac0258368a7f3006400780c0a7ef009400b80bca7eb07241ee53f3807a440a2afc5dd09da16fc2af53ef87ea2cb609c8dff218d0ea61d48c9107562cb27aac26d1ea912de14980b1096d4f96331865f06d939462fc8e50a76301c417e53a785264ee29cec229044e0bea9ccc4b90a894dfe2fd87b8a6d319a436253638ee21eba128c3430ece1d8c12853458f424d1293fc17f02f600aa17fc0e306c60bfc03882f8a4f30114023836c85ff49e417f415b8bba49fa04cc09902b548be29f85c89c6718049178e32a6bb029435985d109a1360e59183f50386178441382350d9a360c6874dffa6ae37fc1b3535786ce19b41b5534f88360e5a71bc6011c6d4d361fa814306da011c0ea4d2b868634aa170c40d108a0b826e7c4171b9d4d2e14582a6a66f1a2493652f78eda)) (q (ReplayFast.packedGroup 6 0x18c435086630d3e19743308e8111c20234528807b22ad2386423823b0f1a1a1c3c586310d42198c34f865d0cc23a044708af10efa2bdc5e18af30f7a4f825e1c84704761e34343878b0c621a84331869f0cba1984740946128ca181c83b8aeb1562176c2ec8a6d15ca0494229905f2252435482e82611f0523862c2858115e65184575484784761e34343878b0c621a84331869f0cba1984740862f15e65184a328aeb156216041d18af10f0a2aea317c58b0b0a16445758af114a2389c3c28ab107462aea303c39328ce06ea11dc23b0f1a1a1c3c586310c5e1a84331869f0cba19847408079108e4c94a30946511c2181c0dd81b723f22f0c82e4607a2ae06c46bb84ef2342181c82f44ef890246ac830854709dd35de86a848121ad2386a3292d128c24c9403c885d23f20ce4209939528ae41740db83930362238412f8f2f090243e482085471aed3cbe876903f0a9635de1ad8c7e91c3238479686f11aee13dc7978481203a03a47e84f2f9fa603a480f4f2da29212048a04d77a28e120489f48e1a27a12048a2485d83760e4c79c825f1e95211e350878d0d0e1e2c331869f0cba198404686311d0201e479c9157047617cc3c685a70d421a1c3c586630d3e1974330808d0c623a041958079208e109c12f885d0f0a23841c98d771c9a4ceca2c84132402006400d800f26024e5405f814d05da3c349f2908b1ec2211c1528c1091c301e47a5485d84be01e43c38f9106e60d647a5839310ba3de4796819d0ad22d0a42ec4810a8e3cbc30f819d11c221741d94f8989023e2292ccf5909023d6a8abcf6909023daa7a5cf4b09023d22823c417264a4f1c1f79046847708ec34f878d24b108ee3c686a10cc61a7c32e86610d0e1e2c3188e810476455ca3a860b27c151d6a328c8d074632b42089395041a2ee28abc69f0f1a08ec343878b0c621a84331865d0cc23a043de915727c3468c24091aea2af1e343c586a10cc6198432e86870d3e18c4740823b0f7a4f643c6878b0d42198c330865d0d0e1a7c3188e8100f208ec3de843f0a32097ca32947523fe0d6429a8fa727c2455aa3ac78d0d3e08ec1068201170a0bdc5e44e8195b20caca3a908b28ee308463a822f1d02432c86086b3075e0e8c6688b3719320d443bf8cdf0f7a339aa3acad928ea2cdc8ef820505ee2e82a3ad47518420fbca375475a8ca31d456c8299045e0ce4209939517420284a3a94571f8608348ef83a3070e438c64c5475853251d43598cd106a2083466f4c0789920a946034f839f060d647b44f399e6e120479c547da8ca322aa36d46d1f0d51ee24b848d233209dc8734f919f0612047c8421986860862a3cc32f211551ae1068b5aa8c7463421f83ef067147e619783ef0b4e4f1c20b94630b62176ca3545bd8a6a411c2de87868a2f47e42a391d48a13145c56b850915c5145e28b8511199d417682e9370a8af515c477547787da513421c547583760e4ca3a8f3f1ee2097c7a85475a8ea09dc13590b8a8eb4374130912ea4f749ec22e5473a7b2452412f91aea8e3377c282546fa31a477aa36d0f104ee468a567c5150a362b3a8ffc08b23fe0d648db546ba64a17cc19c83ef278e0f2c20b841505a21bac9458504a8d301ac2a950e98a8e43a29f0c6610cba1a84702938727e63bf49f054678fde440a9fec01b27f90d462ec932506725184a3290770c2a104ca3385b9272a13b4a2b835111de06f2845c3ef2115518e2089462a8cf4df48028786a8cb51349e1508d8bae4232a30c5d728c1496621f841724b2411aa31d0770f0d51862ab85b70c294f6687e848121e14e9e2eb9214a73b1f4c97850df8022003c0408eea91a34fc436187a111a105661a081589f4314a494d474d864610c2366c6012442297224cd25f24f9123e20781e2890b121424c848f22d5095612a92830c5a1d3211fc23d047e003c316933a8bdb177c9ec453b83861b32203c4070bd904c6098853a90cf036c9d3477b880a437a3add39d0ef51556204886684b311fc2aa40ab80da02aa0a4c7690eb6052412c8fa10ab94d662fc9358a85f32c42c88b30926308544984a03840650ba500d461140615fc50054618b0a162c50a48a1825e22827aecf5d04c2447290cd2192252099c7b4521984fa4862a2fcf59223209ac8ac545d8cd611c2a2dc5e70bd22a12977c07125dd14062dd85c50a0151662fc8574a60316dc98054578032003c05e5455997615fc660545397de15fc5f54049809211b2a28c3930ae512168b7848522f142ae324829121553d7e7af8f5909063d6aa27c5bf0b62156aa26c3c9077e0da2a24c021002603027a6c25d04e63d32780c225289136e61f982cb1b720b3a77ccf011df1512e2dd85c509f54b161f692c4828f0fd40a343d78c0a0f5a695c1c51a553c06780827d050239fa88fcd9d24110d1e1a3911ea89308a416554478cd21b2a93cd27917e150f6358802c914314fc450530f975e11a43ef866b06d94a9632f866306d128f6204838ba61e0e2a51dca3b167e161c6794a3b8b1a15fc5a143d78c360f5c302861b147a082452a43d787ae07dc51d522b9e1e3d5c0808f6c9edf3c547cc84c91ef53d3e02481d48f6f50f495280ff02123c321a3d22b068e09a413f8f46868f48ac7a782651edd0d161a283d5068e1edaa22c1390379510e2f084e4914b18d445248a1868a) (ReplayFast.packedGroup 6 0x46dc118878b2386468c32c88470e0a130c22a887710f2230446e824b0d6a18a43ae834f05422c7c87242a18f1a1e2c42391c323461964118823b236e130c22a887711821c1412586b50c4621cc955825d226e0e4c85082a1235d092e14c829f1f92439211dc2310f161e348e191a30cb200c434384a70d4a1cac39091bf2382092c11d8fee8497132401b88bd114d08ee01e8ddf235e40b491d88cf0da508c63c693e08433476424091e6806300c43308663046218bc118824b0062086433086630d421e2c3c6823b166250bc2c78382847751ec42e4231849608c411d80310432198434f86630d421e2c3c6808d067a0cfc146845b198a51845f18cbb18d616041d18cc10f0a324a22dc58b0b0a32ec6608e270f0a31ac1d18c928477086434f833f043208ec659869f0f1a0cf42d3920d0932331211dc03104760864330869f0cc61a843c5878d097a16f422d833d0a6a0a34a308be3197631ac62a845306ba417c91f905c88b7142c8cd8481234908c6125803104760864330823108b621ea118c24b04760864118845b86562b2a118c24b00620864330865d0cc61e2c3c6823118361d5463583a319261e1466085810b0a0e0e65d9461198908c633186610062086412584ef0462116c635822f0eb108c633086630f163ccc1c1823089df09dc24b90c288b71e2c331944d1b320db4125803104760864330865d0d4200fc22d80891c4e06c465d84ef0b1632cc3038cc489df1acc229917088b7019c034806b05f242246228c930492446c2409118849700c411d86610cc60ca4125845b09de21ec1d683a7076230446098b131c4e1e146158581185913be22d823b065200c433084ef10f74564240915a89df197422d878b0cc61d54125823b065200c4330864b0f1a0eb41d38c5f0efe21ec3df90d3232e45d42a3848104422f0c415445b8f1a1e2c35086630d3e198410c803109de116c19e88e1108e1adc1d683a704be337401f91031e59337601893e518be1e142c08c8291c308ec34f878d0f7e1f0c73888e1247e31d657b820b17712f8e350808d0cba198c3c5836d07e64f7409e81b105a2021c3038e7491c31e3492d445b97c6211c35b827708b521ee1d683a7191a238465644ef8f1a1e2c33186610062092c32584ef10f62f8e216862fa8f6455a277c78d0f161a84331869f0cc2086411d80310c5e0cf4738946109de1efc92d8cfa89df198433193d909de00fc88194731e5a120412f91a289df198c33093d927ca157463f83ad09de468a110c03b04412f0e46e861f23e918be3e193e1042e18ba43dd46d092e3d0c7bb8fa700760eb430f92bd0441092e11d832900620864330869f0cc60a641258bc3067e08c6018823b0cc21974350864b0f1608c48b8848122f508c6118822f0d660a945f193df04ee3d647b2845d10f6187a5f1cbe322b23f7412f803d220644625f1c48108ba21e446e861f22f92f0e194833f0eb3430c24090c48d6f43c42a39114849708ec19482190cc21a7c3c5878d049608cc8cb854722e9116ea3685471f4d092e3c5869f0cc2086411d8329085a092a1c1cf590a8e3d92125c15d04670a6419f415da2ca151c8ac403184321a84658878d0f161a84331866104762f0c01883ad02ba43943df824a82bb1e343c5864b0d42198c34f865d0cc208ec5e1815d00620eb412587bf0465092e64c877f19cd08ce11986610d421e2c3c691c3234643a40c88ad9011a39a20aec3ad0c0a1f0c8e191a3237e4394423803b045e116c43b8879118223743ac86290d6e12f4287853523fd00c63c686870f161a84331866104762f0c1d6832907c2192c3b683fd068200c43e184312346439443588470076214c22d8869070621cc12592ab0e1246ba018c63106e60eb466f80310f0e339c3df8847211a3362018ccdf075a1df49be8cdf0bae442c66c81250062417c2a390688063337c2eb8cd918aa33742fa83730b0600c40ab815d17c6108c2d04bc38c6a18cc5e187bf0f86339c3bf8c9918ea0e9c3be877f06da337c66e946119b2160c59b812f027a3154018815d1bae2f8a62ad0e10a8e4352018cc550b6a0d441308031072644cc874912898ab42642a3909c9787192c63a8c5506520e9c5e18c9898ab470c8d190e5108e00ec30f887b08b52f0e3b687850efe0d0c66e8bc319ce0df42f583b1080648c49074bc3966e4f745d0820f19be438c8ef48e186860df2303c78b0cc6513435086310d0e1e342ec937d20ee181c8448786908f39b48e145bda34212048d543519ed2151c7b9423b8f1a1e2c350869f0cc20864663823b19c60d4467c858b0b02340c67f8af520ee176c1058bb686a3157409d8bb728c2083c681423b99c62d2c2c885890b1e340c67f908d19f10866330869f0cc61a843c5823b15ea338c03c8351011a2d2c8ab83af0756322c10c8caa86a308ec3c5878d0d3e198c1a885bd08224e545db8af5041a340c87181f317ed16f665583a328f90d4634f878b0cba1e34350823b19c61a1c331866115ea01e431885bd19fe1e141a88847267601ac8ab4847a252120489545bd8b0a1604681946119f10d466718af500f232ac1248c5508264e545db9479186a0c74050884727be3da46918f731a4a3c3c248854701863db467c83510b79211ea328c8b176e2bd4a2b8c35045e02847e1423b908e08ec3c686870f16))) (q (q (ReplayFast.packedGroup 6 0x10458f874500d600d424081631d3500d6029816100822c7c1218669047a0f3c3a280670b7601a40f785c50b660aec276837109063b746cb8ddd006a35c21b8c5531d35014e3a280670b76171402984fc84731c0c5d7405388fa014c04641639c5209a472540538e8a019c2dd801f0f4217143cf822500a6058c75a86630eb219220b1c74500d638b4136859880a7122c3a2806700d201ac02982390eaa365c71a8ddd073e0b5473f868303220ddc126883106e207840b1439f9bba38d46cb83cf0b7607bc3d0879d07aa17043f987270dd61a2c1cf8ee50afa39fc2b6837913362ada3f9c5bb0b8a14123aac74500ce11f42e285bb0cc635aa11cc74500ce16ec03585c504721d543acc6850a091d5672b8e3505f3099473f4239879e0f643a2806700d60be400f87a10f3e089432486630472395c9088a868e8b010423e80868e67126c2438eb48e5b1cb424884811d611cb674984871d2d1c0e2e285b30586092c27546d38bba392a01ac4c901d200d2357c4911d950e0e7718e9b1dca36dc3a383828d0300cc3fc462f8ace4ab2314c2d91891189602382bb17e1177639985dc8c0f132422c45dd8f420af49b445bd86fe37522cec59d1a521234749459d8902125c6964599891639da2c9d27d172e29fc56381f514d115ee3c085728aa7122c24a8e928a3b38c40328eb089df1e843cf8225089619bc32444d98ca2193c75244b580d6436a23fc7d32709116e57a86b315c911561f881d4800311fc26186570f62000422c439d8d0a1c7c352438386b61c0a174c5d926210a861f7833508790a562d091de8477108c97a42198bee10542d041638ad2058a03ec80d0ad218942cc875d11b6227a037c069007e11ca02bc06f05423e52002c47d00621e2c343878d0d4a015c00b800f002a01f40268043000a154c99d82191a2e1cac3908295096a1abca279042800b1e34002805700fa010c027810084330864246849d23cd08667cd84871f2905960d781a71e550406759826b02c901f63c6810100fa479c24891d08203015c018868708fa1a94002878d0e72040402093d904e24604240917482031e34037821880af00c4343878d00ae08ec3c580050202086610c82a1892e474211dc47d00621e34343878b000a015c0808219093a08ec018846d0d0e1a94002878d0a4e09f48c4423b8d0e1e3457691e684331e347ca416584be3d0a080c47d0d4a1bb4037844b08de11b42a184bd090e12347d38f9b04a6087c57687211e323e8c7b38fa50546195435386b5118623741388f43044a2c7c120834f07e61d7416787451aad01be240848d1f0d015e0188687000a1e3402b806f00fa250c2408ead1d5645d4138826521e2217c8a0407d890e0862037c05700621a1c002878d00de11f48e884910432250c477918100d609948a4406f80ae00c4343847d0d4a1e2c3c691d123ea3fe432c84910a8e00dc10c89430e561c848c091f123e6229c264927b1189015e23e805700fa00c4236846f0d0e1a94002878d220602348a4806f1f92097c87e406f800a1e342ee86870d82097c13290fd23022c7c576806e80fb11f402b80050f1a01f2075c25f224d01f6881914904be099487e824b2301015e23e80050f1a015c12984871db23b5c03e808b09b2092c080914c80fb094c075405788fa121c02b878d1dae3b6400280eb0116136403e914c820309948c440eb84be440c8a6407d806211b423785dd0d0e1a94002878d011a099412f918901161cb458f806f89d616fc4644057806211b434385270d49001601886870f1a0404002847d0d4a01bc02b8f77235e121c8db894308c2094c66b872122d246fc7f79137238221d46ef8069205a4284075880080df010c7bb8057891a46ba017c067010900163c68101000a3ddc8d780310f16470c25282a10086440c89b8683005e42844068191011900be080878d000a0e747bb400582021e34343823b2142066c02b80051fde00bc037807d01f603e48db8aed22d101be3c6823b214246bc2b480570af500163c6823b214246bc2b48057033604041c1806f205a11d4441888511124c7c1b887f300fa000c00280d102ca115416a837327a644da037c78d02023a34747868708aa44dc702806f05d245a413990e488ab09848728267049645a21c1c78d0202094c08291b68543150c2a5846f009a41aa11dc78d235e04043c5878d238600c41c991370476150c2a5906b009a11c423784bd094246dc0828609104908ee3c68393226e08ec9d4889c84771e341c9913702021e34459805b0475092e15d8520847706ac2ce8609236e094c7f7802f118d08c615d8d7a82031e348d1878b238604047bb8bcd10f249cc43992ab0462211c8d7823b0496166489b819b0726428211dcf77179a21cc955856921420e4c85a9136820308c43c6878b108e468c8e180310d0e04048b4823b128646da11dc659047646bc2b490a1072644dc150888124a211549978457098600ec83591bf0d024392150d0b5235d08ee11d86090b2508ee32c889f24a2115499784c3098a00ec8df8fef032a4392080c78d047646dc304810084971a0c95f41018f1a1e2c42391c323461964118823b236e092c7f784c508aa21dc43281010a39092e3c6823b236e08c43c591a3007a092c8df91c3032a439401d825d226e0e4c8508609032e43a2125c78d0476) (ReplayFast.packedGroup 6 0x1f474d8d3500b604a41b292a31b6e064c0d2854903721f8473f8ee504d60e4c71a4129829201f474d8007095a00d42d985c10aae0e0c771407d8cee001c01a807d1a5209bc1408e291c961ec42ee8ea31d3e18dc45a92ab220a1c2475483931bb101f603e86770292001c25681288707151c66c41299df234942ee826f078a38940948e89097e1bb437782ed1d0d04a601a85c50b6619b41b288e7254636b427681291ac101f633b8149000e12b401a85c50b660a0c136827f1df234a468e85530bba01f4336836511ce4a8c68884ed1a1604a62a484c9199901f66948d410a8e1fcc68a83930f29001e0a48035008201f4336836512fe09041a78383025219440038dad04da09fc6d28da90bba4e1c15d8dbb1b7e354431b8037168104a601a8149008201f41b2897f069e0e0c33b8e730da609b413f8e291c964e1c7518637116a4aac3848dd9072618bc7544007806a0524020807d06ca25fc1a783830cee1944407887324a24aac45b87090d2e001c09487f90f12389474782690df6209472341298c5e3a2a003c0350292010403e836512fe0d3c1c1880f10e64aac43c880b034e04a400390fe87074a8c74d8db71cfe15241d98ee50f120e0a1d9c1a70ace367c3f043839cfe0f1c2dd83cf0b663b9c21d86150c1610b465b407d8082052401a879f078e16cc3ce83d50b82155c26c8e9b1dc619642a38e7f00fa377430d836b1b6e0e0c1218457034e3f2c1ad862d10f2400c2b1878710b60dcc55582170765186e03481b125b101f673f85470cb20f1c2dd83cf0b82055c2b487f3033a15d4341867b00fa38d477083ad270e10dc65a44d989b200d433b861b0e12379c0208e8904da09fc71f8e67072617749c38eed267a200477d461b806a221c45d8e8904da09fc71f8e670bba4e1c77686371df5136626c880d0c3600d433b8709110e22ec2e085bb02ae15d43cf83cf0f3a0f541ca87870d161bfc13682691d0e391c31b88258bba3a0a37fce251c52151c3f9461b89b217042d9855700820f1c1ea861b0dfe01a44128e2504fe387c04181b106d648246d2823d06b60aec5c081cd1ab1209603480410b8a0f1c2d983d504da09a47398e470bba3a0c04181b106d636b4904823d057613b46b084c9039a2e8a37fcdcd04da375230dc5470c3500262b380090fc113662e085b30aae136437f880d82921e52400c4d9008200d41e383d50c6e1bbc91d86a7116e22fc40081b106d6090c11e862d05320aec91686b51a9a13246c74801879e0f541cc8d8105d634fa37fc677006a1a3c1c986ff0e12375413f8dd1270e48b46f1923b1b011bfe2e085bb072615d433b8035110e22ec34b87f90dfe1b4c2a388008da739cc74f827f0da51bfe33b86ef0dfe20342a38ea3270e392a406c19710191fe61c98dd504fe1fe46e886ef270e378a400c56919e51fe66e885dd1bc11fce0ce880c8f631c9c17647598d1e1d561358e348e8b0804528462989b219dc998461b9c5209b473942ed8f421e7417691628aa734e42ee8d20878b3a0c1418d388293154c30d83c50b7617043b685730cc61e843cf85b3044a1a8c34e8649058a009400b8b1f029218a47258567142a15242a38da906ca399a314c5bb0b821db42b98567143e0cac48f43c58c36154c1e28663006a1e843cf82250d3a192400b8b1f0c52392c13e8e728c530d3c03986290f161d141c98ef104fa099c71247458e8a09f47338dd1035e19642a3807c8e8b3a246ea86590a8e066c03e46299cd609f4745461b84621ce42ee8553078a198c01a87a10f3e16cc112869d0c920b14012801704822c7c15d81491466186c314892b14261d146bc8d61240e09ac6ac47458992039c75184f71b1d18a63d0879d1dd235d490384f70dd638e46cd82d50d060244073895e8c3719ec02d87b11102494430d878d0f1618a43788e9f26823bb2314cead26823c1230dc5bb0b8215cc2948a1b144a15fc5164553878a198c01a85c50b7615f42a9861b0e7208c42828535078e0f3c31480e323bd18a69e3833c8c37198c2be803507b20f3c30d901505f63124039879d0c52339456d832b1de118a603986d115ae0c44778461b8d32198c01a87a10f3e089450486488aa70f14331857d1d4600cc02d8035044a477c2a98e630bba1ce44798ee90ce6195c92f87b10672220415d92510c0e35e22a9c7a10f3e040c48c82670c921a2471e43c58aa6198c1e2839f0e5617742918d210cc600d41ec83cf0afa405469e8d1d05f618a21e2c553078a34e22a9c6630b8a16ec253857d216e14121e2cd290cae0f146a08d290cc61e843cf85b30b8208942a98d450d0e19242ab85471435154e6a08d290cc600d43d0879f0b7616cc2e082250eda155c2b985470ace335450a869d0c910f16694803506ca34443c58d251a8a159c7e5439f8f420f1201ac553073e13bc343868902c211f45ab80350b760f3c1ea85c10ada05041cb85730c361d142468d448e8b12346928d1d0ace06b41bc8b248c3734b4716826b1ced15f63428be08463139c2e285b30bba08c427644e78b8a16cc273819509c915b62d985c112cd154e2a980351a6a123475a4553806a127c2458d2c873f00d42ce43718c360f5c69d8a4c82c7500c5838a4d158e07ec53f405388822ff45268ac7040e29a201ac04100a62c7c0b080350aa63ad201ac05302c2)) (q (ReplayFast.packedGroup 6 0x9bc45b8e2d151a18dc75e4003800e0004749803300e6018428384e7006a1e843cf82250cc6000c75c86570986116443b88c1006e0a640568ebd0d0a192425589fe815b1bcc9b040378002001c33187a10f3e089437b8017031a1922003c0610a0e139c0008035044a001c3318e93006e000c75c84c328961e843cf86850c921964507400380023a4c33180610a0e139c01a87a10f3e1e74112819509b2000c6b487291d7a131476386590c921a1c34d87db1d8500de00080371c9e018428384e70dda1c1426c8eb8806f001c0008d2d1f920a64749866300c2141c27380350f4217142dd879d044a0af44738eb91ad2195c261814910ee230401b86ed0de618bc75e40378f421e7c9b08ebd0d0a1c8c5078648800f018400080351d2634b475a80071d72130c37e80371ad24d7c43b8865015900de01b804100c2141c27385b30c0d00de0008eb51c9e03b4030850728960184283867a800f0004749865100c2141c2738035032a0af426c80071ad2393c3768299006e13149af887724a21fdc45b8b171b2203b43858ebd0cea1a5a073c2691a3902b607f851e80c3000403080f5015a3ad43318d2d094e15f40948ebc815b03d403080011d6a00040c9869d000239dc05682250f3e1e84331864900023a4c13e826b1c9e38b41188e0511ce36446b484c901ce246a0c9ce77031a23cc13e8e4e831b39dc344826b1c5903d607a806100023af473b827f04da393c3d88e2c81eb018407a80ad0c9a000401a8e931c9e18dc45b925111b605244078d691b620aec1b2930b1d820d3c2a3861e8253010436785c50b7651c207ac00101e902b60008eb90bba393c0568eb501eb09fc73b40ed84d238b2068c2811c9d02b62ee8e4f0cd20e7c39580ad1a5a099c7168523202902b6727804119ae38b41328e7680c3000475840078f42511a000c00709ce00040308ecb01a202b40768d6d008e090498583c707aa39ec9ab828304fe34c47298193031903b600384e7025200040308ecb01a23b3c32880350b8a16ec0a49251116e39ec1368e310c6e2a3476840d1857a0342056c2990252001c00080611d96194401a8ecf015a3b4435386ef01da35b42648da7029103b6000800700c203b476540ad8002001c0308ecb015a35b4076c2bb01a3034472940ad8002001c7678299025201847658651006a17142dd80370992052443b8a8d0fee38c41378d31097e364c04880e90159034613f8e7a80c3001ca258001000e198c01a87a10f3e0f1c1e782250d0a192403087230e3e394c76c8e7b087210ac35189e480c31e8434285c50b761e7437584fd0e160bc47188e5304ca39ea000c129000e139c01a87a10b8a1e7c2dd879d044a186c00086630d0a0b1432480170dee090c00180610dd613f438582f101c6034472f8e3904ca3a0a068c4c3141e246c4bd87010e0a146c0ff8e6f141a1f544f5406187b20f1c39182cf00c2130c32c40618e46005c2d98e5f0aa61c2c71c82671a7222a491492ce80071e8416340018252000426184c500063b740ca8d708007000c30d81290002131437f40038c3604a400084c3098a000c376800709ce00d415e8edd1aea239c312866d1b3618a41e24003800e139c2e285bb09b23b746ba82f90dfd000630d8129000e139c00084d900063b740308e570e0a33ba030c4d91dba195c01a82ed1c6a154c312861d1ae1000e000800709ce00d400184a9199d000e30d800100060bb400384e709b217142dd86fd1c7209bc69c84bf09f9000e00384e70002136430d8129006a154c385845726be21cc43b92ab10ca03fc85a851f0dfa38e2000c61b000e139c0768001032a0af46b886fb08ae3532000c6ed0c3604a400380350da61c943838edd1cae00046cb870b1c6a099c25f8d348003195c03080f50a3e09644498891000622fc92892ab0ff600040688623060e1ad2383c61b0da61c9407686ff800e17142dd84fd08af001c38586ff008e1c1c70f828108ae3472383c047000e09bc13484571a411bfe6ae82691ab11b4e076861b000e139c2e285bb0e862a3436986fb0dfe18946ac826f097e342a37fcd8704da363237dc5c50b76354a369c5c50b7635c417cc04705762fc427e40ed8dda186c0948007006a17142dd80ed151a0be476e8e350cae18769a4814885f304a401a861c81db04a437680ed0c36001c2738035057a187472b82f91b2e1c2c71a461d8cee19446a340ed80c203b430e467b8b8a16ec54646598d4627fa303c2bb031a08f491480c289b31e84a0d4129800e139c3d084d91d36198c30381291d3d181e26c8e9b000e3a5c3d085c50b761e7430386ed0de61c147518e4b0c5f1a1437582f109f9181e303861b800e512a303c6070d62136474d8663000e3a5c27387a107b21e7c1e382250d0a192400b82410c36359416784c70e46283a30dc4d91d36198c112879f0f421a143248017048609043858e29058a001c27383d90b66239c72582671a524b649148db88c0f001c2a9c5c5204d13660038e9709ce00d433b84d91b1e0f1444388bb0aa6392c15e87071d3d0af63d08669057a1b2a2a9c27f1ce513663498007097e34a41378e290e16512a25fc04108af019c6d043c580c243fa1c1c685289506e6419944a831b0aec0c641938272030a0a4c0370c0d04a63618719289501f63518d5e800f052401a8007095a) (q (ReplayFast.packedGroup 6 0x10244d94629938e08bc4d046238fa60a8230fc42108961c8c254461d87da19fa1d9d0d3221e09a485f4035884214ac2108a090e4e1c8400f80170896021c36f8035076624aa277c4ef12d9186e51989af0d66284a303c92b0acb084c4a445538aca154a2eec001059516d600083d9078e0cbc1654421829228b4320863b08421bac92f856d9312080449545658d8a510a2a9c6410c66112c9fb86c509d10e0e1c189250a22283a28fc05723bd139e1f88436884305240038a2c8707143c1c1437586ea24cc109890a86eb08040fe8902800f0dd427380070372245c100897686eb0dd43e5851e86eb10841ba851f93f6147610b892a86eb10fc2b2946285f3262410189fa8373105c28e40078f4618140dc80070f960dd417c820d12151426284850f159d14763e5939486eb08040fb8375122d10863e385ff0841139e10b820312151086210801f089a009427344ef841a24aa273c6db0a0a1f9c07244d9904e030486344bf845e3cc2250c7691a3d121609d844b089e27c222cc3ed2685115e21182ac88730d0c20e892e8857433c85d82671e810f162fe93e287670c444e0439f868610441ca43838a36246a1bac90718ce24b217cc94f18ce2632178c41d1d390bb602b807d13c90b0e2ec85252535052612c8fa10bb60524161892a829319042948619029218ec96a40f785da03dc0818fe485db3d8407e8f16858f03a40778f16858b3c6c07b8fae858725b40f98988857b13dc30c42818ed61e6212cc0571411092e2f885748487105456a41b98372082c0fa890a8373241c0ff894e832717dc0c6c5db0c2903d62d6920880af005c00f847d010e112c02b814708fa18ec31986a500ae125c246844b028e308c07a859d003e005c39c916b04ce09cc89c837521cd051e246849f092e471a02bc0f50326015c39a844b037204a6240848b1ef9015e0c68a2d0896015c0a389fb0f8228e42c28128828f064c31d801f089616142c88a251292502499d89df22ae3d2c1d18249139e051c4e0412982522892118c231146508e65198a2d04631ef451c41938c6618ec23e82310902064a118c44b08fa18ec3198f7909161a947be41298bf604a20c6c18d09021234225848b1efa11f4319863b0d4a14b407a41b99ef2065624a8f8a831b03d4296844b08fa18ec319818d1ef2064e24a86a51f150636225847d0c7618cc24f84970d4a471a0a4c5f31a9d03d607a844b02923de42438f7a829312447c440f5892e03d20a3c3ed08fd04a62278b08824f4864a2f40f58896127424691c481db4ca45b340e78d46021a056c03d1af9013e0e681a1024d00de1f89384806b12147af403387e22672003c9591305000e25286610fc500060008003006e39ec003854303321c0c729804f04fe3b2a003c037000639ec00084ef0ce605841a780350b760f3c1ea85c1000e3b2c34386891d623b542b983970a3a1fcc3f083b31bb606bc6d985b51a61001e01b80031cf600042778035000e0d946d981a700663b44346868b1d6214743f08ed48067000c01b8e7b006609fc7294033800600dc73d800706ca36cc0d3800102c20d3c01a824b058635b47678637116e20240e68126800f00dc0018e7b000213bc0b0834f006a3b4c32780071da202b431b827f00663b3a056c003006e00042778161069e3b4c3278e7b116e236c3ae87471daa1a3c1368e30800f1a343458eb10a3a001c76a404f806e02b400040378002058401b866f009e464a01bc001006e0166027866f248900de00084ef02c20d3c01a8543006e128c25080591a4a39fc7448e770c9e016c00380ed1d15016600080370942128c27780590d1e039c141812881cf0004277868f0eaa34d202cc001006e12840734037800205841e383d506d60504277808d00b200dc07a9289011a0a0c00084ef0d1e04a61368d1c81eb0f1c1ea836b0282023401b8d25251203b6347826f1c4901660008161078e0f541b5814100b202342a184ef0ce600d434286870d1203b46928e771d063a1c7458e25088a1a9c882822311023a2432a87470c5503b61ea83cf0d0e1a241cb80ed0b7617042b98d1d1a8a34b41bc8567192903b63448687031a09ac02d8e41035e1f8201bce7f1a6a1d6494440338586394a001c00109de000c2838036800700cc00186930002039e94481608067141c000866f08961e843cf81b90065034675e85671dfd018672785671cd500ce000850703321c0c00180331c8e09b470f403384d209fc71240078e8e4ce4965875c8007001c0008033094a000c76e82c31cae141c337844b0f421e7c73f8265037238d2019c007000205840278b570a0e17142dd856d02824a8404440038a0e000427785c50b7600cc03080d1000634d469084fb0d1a039a001c0010a421ac41ec83c700c20b3c2838003000213bc0b0804f089617142dd83d50b82089427e86e700ce024c0728083250250e46f2811a81a3000428380ad870613ba030c507000213bc1c185070b7616cc309800102c2092c28387030332051c11c84ef078e16ec1e783d5095e46f494487830f024b6474a806703de0dc201bc68b289500ce03980078a0e00042778033095e001a019c6850005001e00082391df1000e283944a8003001c030850709ce00040018eb500663ae415e80d08067000474980031d6a01842838007006a17142dd868124a2) (ReplayFast.packedGroup 6 0x1e3c2d985c100761984021846f08e6156a01dc007079e0f1c21b878d0f3e1e3c0f580010f420f642e285b30f3a00ec3ec87290e6a1a7c34c82cb09ca14040378649053a482401192b0807717042d9855706de00ec28e851708523a2228ec4291ce5145e2a38c6f090210a473b403b8c0a00047238df11cce392c0d6803b21d21204727436f8b8216cc2ab83cf078e10dc63183cf078e10dc63085bb0b8215cc2c08c6480c304643c781eb079e0f1c21b85bb0b661e742e0878d0a3a15dc3ec86130aca155c28b806118c231942c08c6280c301841b745178b8216ec2bb83d5079e0e647238dd10a2e39aa1b7cc8100020f641e3852506460dbc1658c0a80c317043c785b30aae00041ec83c700c214941b782cb0ada0c8c1908aae8adb30142c08c0886df1e841b7456584a60e0c230829d1816300c6078a89065a01820f5c78f09d600fc3c681eb0f1e0f3c1ea83990a3a12142e085bb0aee0f541e783990aa60f1c21b80010ada15946e48deb271210a49b98c8e8adb17042dd857707aa0f3c1cc8dd51c4a3a2c1bf856b1946323c1968ab68acb17042dd857706b2379c71f8f0308520ddc2b58c8e8aa700047238df106b2399a28ec5bb0b8a1c7c39a84fa8a2f0dec2b58c5a89d700042758df71c2a0d6c6d145018e5a3012275cdc106b20d746d642a58cba0e2a14ec001053a37c46ae82a51cbd12163448e78889f09c412e8e2487171ca4362429f853e00047058e7f04e2395a14fc0011c1639fc14f82771a690a7e046829f1d9600047058e7f078e16ec2d983d5071606c41b38db70c260d5c304873318e10e2e08c829f1d9600047058e7f0b8a0f1c2d983d507161cc43928edd0a02377c01f8043007a0d9c6db92091d3613946b88357039a130c5bf438b879e16ec14a829f1d9600047058e7f078e16cc1ea86af1d36184c0db860911620da47718359190a1464556429f9d6a00047058e7f078e16cc1ea85c1071606c41b38db724120d5c14f8e9b0ab212042a48c6e853f36dc0008e0b07b20f1c0218461053e3b7426d8d7105a207341528b6087173ad40008e0b1cfe0f1c2dd83cf07aa17046ee8575036e0a542b4803f0902440c74d83951c6a22c41bb83691dc60d6462d42a380b61234577429f8b6617049c1429d80020a741518e0e853b0a7c14e8d74870700041ec83c70592188417c42a3854635521a6c0011a3a346469e8d3905b21bd414f8c00846308c42e085b30aae00046f5842105b2311a11cc5c10b66155c60f8421046309741398d1c82930004709829f1dd104660008e191d1e046413b8d4882333a3c0008e19023209c4737411982323a3c0008e1907b217141e385b307aa0524766825f1b8a0d9c721835727e601ac2a68d7f119a3bdc16884ed180e3ab20f5c06908e504660008ecd03d63a3c0008e190232097c7214119a7e6153408c41eb9db2121c763414980023864747827704be3524721803f2205046677b8ed9000238641ec85c5078e16cc2758d7f05a2131c1528c1c822b045408c83bf24110346343803580621a92014c22f0551007e009931c802f0f849b24007829228b428e89fb1256001c0a485651459002618c840d22a5001e0a48a2d000e08344b64007829228b4003844f029228b42428009241a0e0c00b8ad303860fbc20a8a73281e0c14118801f0b5a16cc91085a1242e055c0648029218e511404f80730216200c90985170afe2892014c645090a0524516823100120c1411c803509ea0fbc014834d07ba0a245128a390c5627041c58b44803f00242428149145a08c45398239082a00d400b84f503860fbc31d8029003e1914914924b03d60ac40ab81710f0e0d341ee8a2501a228e44e0838b881a1b444ec89cb04921dc41a0838a84af104456240258bce312a00bc009210600a400f8017004a095a28fd02b2862465227ac413065e48f2277c415054112168f78009801205243038a2c8463001c118444b9c92098413d9150848348dc02bc05704e209d412e912c80af015c12f92b48013113c004824127d213d49104241829228b4120848509dd0dd63e986a30f2d09060a48a2d089e29cc48e820d048215fc50d4241802e18cc12086450896275c50a896106ea1dac4e386290746315228bca1d142a26644ea44d9894e021a227c1490ada28b21bac017004a136212cd3cf087d08e62f385e5144d002611c80350896002412c93f70ee5096612c8375001218cc322844b089e17842f692290c5d0dd60048149145a00d49948374889b1a8c3a0423980121904319844d0896154a03ec3f126cd002612c844b09521904319851f0d8e01f423e8149089612ac7e4808b0c3608e48f191d50f1e1e3432d91b30a2e002c0d680088473190431986c7047117763598d08847328b430d91fd000e08e228fc0350c8218cc36587d30e7901f60a48a2d00fa0e0a210c0011bf6151c70a42f987b21772176c08b1e9a3d7201ac035029228b2133d0af2182099c79a4057a22e098c8af403580ae0be410b803500ae0bb421042f98896113c48b82f9042a083c48189070bda0f1448e405788421b7c28f80570c3e256c10689188c3f00d4210844b0952187c38f843e8a3f181c1f88ad30a3e105453980350842112c50084a90c3e1c7c21e451f8842181c56980350c66007c322802501ca21fc914851f0c5f1dac9ce462b881a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9a47ea46cb8212089c07e8fd504520bec3658ffe8da703c408480fd1ffa3ebc27b822701fa3f6411482fb20021b2e16c89b9041a254a363c7d705d11aee114822b07de3c04a1e83dc8d5f09cc12e8f52857f0afc35d9305128a1b1c3578a168d8f163c50246bb857e251415f84d90d5e005401381510d6e18f431a8015003a1a940448227044a1ae60d181ab1e3e3c9c1318f208d6f14a496846b5834606ac0d68f248d5f1364353c5f320fd1a6e0d181ab032e3c72347c1ab035a455a1e6c3ef002a08a41128023066a0f347804681844e0074013822b030e4d3c0c544d989b2249a33ac5db1f41136615f8945042227da225c68114690afe15f93c9057e1eec30c8635002a007432385d70d1e1dac0de84d90f310afe357852d057e1abc353863d0c6a089c00a801d0c8e08942f982c30a52185481e80870d4a11b42ed876b12ba112c35b42bf8d5e1a9c493863d0c6a005400e87d50c1e3e8404386a50d3625a411382250c7a18d43528015003a021c37c800304561a747e3833d057e0b544fb81ff0ce91a6e4938227044a0cfc4fb869b24991abe35392dd12d11a9e35387d5124e082c4fb46a7924e082c49381f3130a27dc4d493250c3218f431a86470b5a1a3c32481bd12861e6234ec6430c6a48341fb86c31e011a6e190832d134d0b1e2f9903c858b0b1c162468f802a009c2eb85db02a51a063df8a2e889b14cc22643ad87460eb44e8467f8cfe07d40ff89048cff25540f989148cf7279c22989e08c2317cc29486108ceb261420f89bc8ce715cc2ba876d02ae4cfa334c5fb2659196600a8027045608941b483670ed2053232ac22704561e141cb4651802a008c05e87ff0181193e22d8a96869b04a47bc42f980020f6417c82c90e360d32326c019001e02fa250c4a1175e389a324d07f0ed519162fa877d0ac24df2320c41f0c4118ee18492ae8c5f0fc42ed90070c5e482231bc60106df485c812836e8c6714fc0be85768c5f08642de8ade81b70a3405780db277118ae47284f7018d18a62fa87cf082e1ed2310c5f72606001c2d0461f8a52186230dc5db20ed0dee37286e104390dde1bd83772249181e84b8379211d17b6040807f005516f60498045000d167690b83bf03b5153e3a5854f0ed51666292920a8adb17c45334565a51a40f2003c0071f5100ce00380328aaf001c86f4553800e447a2a6c0071ab5147600390aa8a2f001ca1c4501800e3baa276c0071b0913ae0038d9c89cb001c3b044dd800e49fa0b7c00702dd11ce0038de488c3001c35d444f800e43ca128c00704a110860038d8287ab001c6894399800e38321c5c0071c6d0e260038cbc8707001c6e940dd800e03721b7c00713390d36003875a8597001c1c442a5800e24f214fc0071a2d0a5600393ec84a7001c9314239800e1ae209ac007026902ae00380aa843f001c964421d800e1922015c007005507ae9138b2b157e08145c84149808611aa08cc21d07324a0a001c1490232000c0f585bb079e09e413a827b1c8e3494035808d23be1ecc910928483d700046fb85bb079e07ac6f8829523be1ecc14182eb1a3249d49108d3e83d7000413f8df68293000c2cc8001091609e47014119800600ee0008119007637da08cc00104f209b46f5408f9b8e023201dc27904c63892001c1190b760f3c14f803b0e6e05243c7878d054a023c275806f043e094c14a8487090207ac001823884a73b041ac8e76843f00042dd83cf1c060a542438481011637ec001c4610005023e14f803b02321cdc0a4878f0f1a0a9400083d5078e0da42dd85b30b820b2c330804308de15cc2ad806f043e000c1a68ddf011d000e021800300020f641e383cf04a6377c1688d4a869b16ec1e785c10ae60f541cb85b30c260d3210fc5bb079e16cc39b878f0b821984021846f0ab601bc3c6857307aa0a941cb8001078e0da410f86131bbe023c1a6c34d18ba31642c28c5a869b0d3471285bd1d150d3612f8e4106f63732165c29f023200ec39b81490f1a1e3c15282cb0b8216cc2ab800107aa0f1c1b48c7e8597108416585471d12097c71f42cb9ce6097c71442a580020f541e3836907b217142dd83cf0b66170434493f31cf2153435282d107321984037855709da13ac938829d1d3e35d415285471dd90a966048b81014e31da14ecc7b18221acc6454149853e046401d873700020f1c2d983d50b8205246928d190f1e0da46a08359053a1a2435286610aae2254694429d80023464692825f1a39052614f803b023200040a48df7053a1234701429d800216ec1e787b31c0a09ac6f541498e6e052433086a50d1209dc1308e24829316ec1e7827704c20a747128e050f6500ee14f803b029108e673d83591da507ae73983591d49052608c81eb0f1e16cc2e081490cc2155c1188e670aa634847258547092e31ba118c001046234941388d18829300040a482270472113c1188d188473089c7784149800e1e7c3d0839d0c921a2434c814907060a94778838307b20f3c34482fb0d320d34118c00104e609f46fb414987b20e740f5878f00021e842e283c70b7616740a486c307160b2426e84fa82930f641e782fb00020f1c165836f0aa608e4118814886df31cc602831f1de10a7673984971a4907ae00083c707aa018201dc29f023200041e383d5007601863c783688077046414f806100d2) (ReplayFast.packedGroup 6 0x185c51446fb940624c237cc973140627ba080c101226e43941308f768de7097c8a84663a37644dc13190e48cb3265c4aa80a713cd185e4fb87c3145d14be1d383b1126d09a61348a2889b3196415f42f589b214bc3e98663124e0bd430b86ee8cc714bc49384d905ea261410090ef14510bd6297892705ea083417b896885eb136429783350c8618f431a864705ea198c4d242f58a5e0bdc29784d90f9a28d426c852f066a005401180bd124e0ccc8c682f50cc626e217ac30507da0bd4331896285eb028437982f50cc6272217ac28b081a1e6c11282f5045e3f0a379c5cb262228a2297c617124e14bc4fb46cb8bb64b4c39d81928c2f4dbc26cc4d9145d14be10b8a2889b314bc49389f7042e08445148607128a4f5426c452f924e14bc51486170672080492f89848c2f14bc51486cb146a249c1f7832f137a1be430b46cb924e14bc51486cb038a1bcc1f8820d12d11be620a86cb84022612331c7d5074a0afa297c9270a5e25a40f98985082a497c19c83ef278d14be49386430c7a18d4113864703860fc43798a350a5e26f437586d10cc6104420a89db16ce261412480cb2041198e4de86f30c2e28d2297c3f10bb618f431a8227002a00741128023065e35cc29780870d4a3cf2297c52f25a119463ec82d90d95185e321863d044e08943d186eb0da2185c91a8e851c76097c70846178c2e3a1c12f8e3c86ef0fd409c8651218d09a61bb89f684cf089c11282670cc609a237bc5390bf215ea37ac7410d521d0a370c7d120ed03d607a85a08d8300c4428467f8026003c0c54663860a1bd2226c7d108990e961f6918c825312340944159874a0562118c2311de100963de80248c23175c30840d5807e0352319c5fd0c65196e20892868443196c110448f8bde123a173c66305cd185e0008e128aab00046f842f587d60bd22a9d0251b1514760e28e3289eb10146ca447787ce11da1e9cd431cf9094620c8250879b17ac2aa438b87ea154a1bfc3d50a390d161e9834485ff107c17f42f996a22e5a179c22b07150b5e29c945884bb055ca2c414b882e1f2c18040bf8456089c1cb402d817e1b841138229060a052c01683bf07de0fdc947825c805b00b427a89bc805b0c1416b802d136a243c1088217126a0bcc4dc402d860a0b5c1e6837f0bb60afc1bf83051e021ac40168227002a08a4013822b0cfe245448081fb1212107c2fb8e6105f60be438e86168cff0c1478086b1005a0054013822b25e6107c2fb8e6105f218521bfc37f122a4a4c4f743cd860a08a41e68e450d950f3618282d705e74f5415f42d79e021b0411482250ebe0b220a5c0bf0dc20c1434e814b210626ec195890e82970974179814a84bb181c4da40bf817e1b820a5c67f0c0e25ca05fc0bf061e27da05fc305044a08a41f78f0105920b5c360830505aa089c00a8023017e1f4c0c4941902961c6412e42d7860a1a741e6414b860a052c81b82d722a91bce114822b0f3a105c1ee43cd879a249c18c8a2e8b6b27dc18789bc89eb1bcc2da822709ea0f3438d80368dc30c1407686e11219112e22589f687673eec0de4275868250ea12ec227076609748938263231d097612e827522a11bd6113822504e7099c12e82731e8d1aee35d80ec8ddf1bbc6b146f388260cbc35d46ef841a08044a646e78bce00221d6c3ad138a0e9c4e146e5844e08947e08fcd04be3f6a370c327063a265a155c0a505551b6e0b985788d971b2c4b98909042e2602365c6cb0406080448a46cb93de07fc4904681845608941f983668c0f25a410589268a3f089c340839a89d3272410b8912886f0d744e6437f86fe2c04490437f842a251216cc1c505b10b7616e90cc85c31e6c14586d105c10dde3e08a3485b31e74211923481cb26d448a8227003a008c4b980e501963b7a076c43f01da0efc16c822b044a0da4113878f04810b6e16d83770c0e42421bbc37f06ee445a16dd16706ee425a075c227044a434c075916885b303b420a898501da105c51a80ed082626f416c879b038203b420883fb139a26ac3f289da85b323d42f7843f11d21eec6258a2e82971b3c28f82db05b2408a076c0ed078e10da076c9ab029610dc1f883ed01da10fc3e9843f044a089c12086b10c7a18d400a822b00461a943c684a5094e0e5c4ed86cb017a13a2365c225053a08bc1d18a2f063e43020a5c14b087d1abe3658f328297089c114822b044a052c02a83dc82970fc41f687bb044e08ac1128241057e1f2c3c68397029606ec0ab86af132625444ca89a3136207dc1d1834112e24b6c539899e8d5f089c11289cd13b608bc1d1826682970054013814b0d6a2512215c42b0d5e448c1308f6481db03b449343b3844e08941d946d38f1a0e5a365c26b21591b1613382699eae098488b40ed805a48d41f88015004602f4113822504d203b407b8fe52196448407f80e9230a40a4362826323151b1600a84a71bbd03b691a83f1002a008c05e86430c6a1b1445286cb01fe149c00a8023017a3eac45286430c6a1b14112808b044e4474321863d0c6a191c36d86d301d91b6e113911d044a022c11482fb0da71c6413191828d97149c321863d0c6a089c11486471f561b2c17d80ec8d97089c7e682251f821c641318fe284d300b491a83ed07e20afc00a8023017a190c31a80fd02121b4c36288a50a4e1b2c38c8ffb044e)) (q (ReplayFast.packedGroup 6 0xed4039842d039d13a6494896b040a07cc4a38a73130d11ce49482a509d2052c4b7847303e629cc4c544e992ae27f410281f31276115c4ba44e592d61754508447388e625ba26ec0892655133e00185c88857108c07642a5854a0b0c50842bf87ee3f1c0579209016a0afa152d36f146210ac15242ab825a05ba152c4dd12d60a9427285d1143210dc503850b055626b493289290422251a155c4430d66133c0528928854b261c26e896b1116223c9098843054a26b4359925f137e0aac49442a58bb60fdc7e380af241202d415f82a5137e0fec2118a370f7e1b4473287a914461db404486330449139621b8a070a16110c22384cb099a1acc04f8fc7135913761058928886f14a421b444b8bb60fdc7e382db241110de2258437130e482c4b544379252082c21b44d98b5e516221bc529086d11ce102894a88c3112422287710add113e2ec9268889724a47d085db03e625aa21bd2d113f110be2eb8fa0885b04740da442b83fe24a2210c5fd24010f561a1935701562b121d6d1bb1f3e09ac8a842df880a092418882de8733111c2248862872f1c5446b93bc871717dc11585a087130f8c3a643838c0212cc2f080dd022a0f3c1e385a1000e482208ac1c3022a17221bfcd37083a4dfc00f437b8ad6159c84d437787ee076a1b7c3c924710d662f98525264d048684d8567213d047e090811f15fe0494599411f823e048c5cf412196fa2c740908c6e86371aa49ff42fb807a019c967802d1db50bd6343803112850bb633286ab004d005600a863685b700542de42d9802a17b2165c01506f50afe00a8640854b0054310429f802a0dba14ac0150c5d001e00a8006806700540194269802a155a133c0150715099600a837e84a7005428b4251802a140211cc01509d508c600a84e48457005426e416f802a05ba114c01508e5089e00a8460844b0054227421d802a09420a6c015084104d600a83d481db00541cc40e7802a1472072c0150711037600a8382819f005406e40bd802a0b2a055c015053d022600a8294810700541294061802a08e202ac015026900b600a82a4805700540554027802a0872011c015005500765608a6303ea29e200ac023004e1eec17a8227044a090400a871f003a01540678089005a039418f89f280ab009c17a8227044a090400a871f00c2190c31e822b072e106420e86ea803b009c17a8227044a090400a871f0c8618f407687cb21061baa00ac06100460bd411380150452007411580bd05f60e5c02a8089019e1aec0418230817b0bd411382250482009c3c78023289a0afc05e80550112039c067841b0df1039e17a8227044a0904013878f289a0afc01180ed0fa6105434e837081130bd411382250482009c3c780610046005400e82672182445c8b38089094a057423e915905b2171c0329333267102f617a8227044a0904013878f289a0afc0118413083e1be2030c2f5044e0894120878d004d015601387bb05ea00b42da829901d9008e01387bb0046039417a8227044a090400a801d00c21e3c02a82672182445c8b28875010e0b648ac847d00ca151c2e3887325564ce43c6916680ab01541df8023084e0bd411382250482009c11580bc80c3015401183f30299015617a8227044a0904013878f00461c040308427002a0074274865101ce0bd4113822500aa099c118842b246a0eb41ac84190b6a1aba030c2f5044e089412080270456018205ec6d30759008e01189f705ea089c1128241004e03b41f7869d0e523c02011c02305ea27dc1f79325281e1bba011c2f5002a008c0768997017a24544aa831d01421b920a6c3770c0d05060ea81d7077e03ae2d685a081cb0c6c01640c584923cc2013c2f5087e009a05fc26504e23cc2013c9f7004e0c6c217802c804f009c06282f50c6a089c00a822501d6090405f8269089617c429886a308da1c6c093826701ca033c32a83bf0c361362072c2bf0e02050433d89ec817f0bd41138225048203ac013863d0c6a1b7430b861f0d49009e013801d029a02fc0c782f5044e089412080eb05b618f432382d90f261e1c92d82ed085a03944e842ed85ea42442b48a20819f14bc06789d0817f053417a801d004e02fc1768187086e0afc13480ea886f0bd411382250a3e0904844878b28990bb605f82f5044e0894075824104d2112c35187010a5a1c6c4f082ed090e0b62180c5330c31053617a80eb029a1c0a16cc2f5044e0894862911b04be456a0a6c0c5002a009c2fb8705207a064c0a640cf875624e2062c01d004e1c2438e80c50c2e09a405f80cf077e0c040c788df05ea089c11282410f160db41d690c1086e414a067c0bf003a009c16c86dd031d031615f871d0e120bd4113801d004e08ac112824106ce0db434083bf07ea1e2c1cb8607019e112c06285310bee17c40c740c585ea005401180c50cb21b9238ec71d044a089c17a82408e3b0bd411382250e3a40ec825825f20a51c7638e822505ea430416d836d219e0d6c4e6471d85b610de112836d086e1c7216dc2f5044e1e2c1cd82db13b51c7617a82272246097c8b2471b802a0074043470985ea03aa383c77d1a6d1bee2068b448df31bec37c47058e0227da377c6ef124224240fb89048e0709a43f38616817f107405f46fb8df6260437c8a0303f62502380c2bf27aa181a37fc28b25d102fe3bf80be8c2f) (ReplayFast.packedGroup 6 0xb24166865d207116362fe829f0d021634575468194e62942239c6090b2211cc3dd82f68c471ef45a54473842618242398a7302962d32239c2130c1216442fe84150b4205f41218a7308e6179c06483f716962c6c28d86e70da20c6435886fb0512037405a845500960b42304c6230c1219ee5658629842a29420a2c3f70bbe0ddc0a292088c474b7c304c5910c8e16d615683c927ce05cc06c816f05564f422c8d25f0b2216d42e5c20d0b7b085c5cd45b594da16441078aca8b234fac5398243082a03240a592950c4616d41048a53148a29042c88a4e8b6b296452e8a6f14d61646124845986261b4490d802487d717bc2898008871302d401142a795e20a9c1c485bd185a0c2c62683250c6a33fa1c4c2a70b962bc21a5c30511d10b8620f828d07ee191c07a81e7019e08a4921921681eb05a409680f4854f0a9c9b78590854f16442de8c2d06962bc467f82e117620e2466082a71a021abc2da83eb037e1abc368840d05161e6c20a8adf21c603246528eef0682320c1f693c6854f0e2466085bd185a2bc41708bb10b220d2c153845918990a9e050869d0d5e4db464186290eda134c367821921c6055c1538ca487130b845d8820b15e10b8667f85910b7a30b41a58af127aa320c17093bb052a0fc46808bef071218246264389881e17bc0e0879b07ce0a2c36880cb1dde1bec1a087bb200a3292170c5bd185a0d2c2c893d519060f9c67f8af1198207fc5f790e3194a0ff41d0852f1a021efc1c4886b24be0b84626459195e233f4343867b0b2233f457886810d771054355c7d327291646578834b0b7a30b467e8cff0d7634042c886d30d563132369c5e70a361b441458d090df61acc0658ce917de08342728bb08d7733f45788687037219ea355c20124be2fba34ec0c9019623945f7460988264f1a2decaf10c1216f434e8bb10d561abe0f98bee8d570fbc20a93c68d533a4447b469d8c1244442deccc10c120d2c57885bd03fe2fba2dec6550b7919ee67e867b15e1182667e8af10c121a061008bee8c132bc43408cfd0c121a1e1068bb08d0333f433dc217198119a6318926e8cb71e4c06887988cb34b4427b84d28cab176c32383f7005a482400c82aa8ca3079c2db812d271d191e1fb89648c871b4437d46418a02497231ed40f2552463231bc0af0b5e05bc114811a8c6b0ccc474447f87e211fa317c32f258913963008bd90bc20e0c9bd84e50b390f561f981c5068605c420d93e91bd2094c1ea462185063d5215cc7cb28c50abe15782b907b9186e2d68d6e8c131054304834a8c2f1054304c5ed01d9181e09c81b68bdb04dc05a84548b970c9c66045bd84162ec21a5caf11686172c5a185bd15e208140fc8bb1052a2fba15fc79f069506d62ed82be801b06d400645d387ee0e2a060c7630ece04d2056c0ad01822fc49b545cd852e1f7c96b44b7819e12da2e5c2111981171e25d92408b7b16f467e414da10205322decaf104262d0a2dad25f18990a1641c82848b57105c3e5843a8b231ef467f455790960b7a12ad13704aa4392299c7cb05ed14c69e0928300e22b42297c5db26f9095e12b92ef0cb50e2e2ed90072412011420d838b01264c0a075d01b2452431c09c85af015e08a407583c9023605ba28fc7d50b4d145e3e889a889d7107c93044e5816208a222fc7c924b511663e7925a886f19ac23441b5836a10dc106892888931da422c44478f021ddc013442182e619a2152c4150bfa13ac12141b5854a06d45154145828a147c16d8420888b1b7c22141ef8bfa02240f743998a46117a0dac96b036a13944948a190b9a16342c5857f128e281c51184470bce1e8c3cd852b14621ef4222839911ea312c4df82011bf2261a222c2a5088a0704762898714e61f62223c5e70f361124222844728122774204860b0a5e23d443186091d5d13960da84e48a0302c405b802289cb28dc50c857f1446140427241b5836a261c28b81fd128d06d60da8a230b0e251c28bcad30a2e27e20dac097140e16444a381d9077e0ab2095c093036a04ac01e80228a5f1eac3d6876d0d9e4d6204bc5fd164614e42ef81c301364854904855903ae1d941df83c708c6153c2d080970111026e2fe8539028a147c04d80890841147e2fe85390bbe070c0f492170b3a02241e78b348a3b0a2c37d438381b20e0a28bc217125114061018215130e115c4a344eb85b61682274c09b00a91396511814b13f111ce3e98335031104ce29f817d02664e42230c41501d9079e20f80cf03cd015602a925288871f641c3429f87e2105414f4437854a28aa216c7d307490af620a80eb19b50a962168a23054a077c27284370b02477a152c44308e60a9421b84e9141625e426982bd15bd110e2728501088606fc2e984eb0b0217ac3cd839911320a94272843712f208640ab84610b06274c871893e89d710dc0ef91df0a0213a62c084e4888711cc2d385170a0213ac1528443088e28444b59011052a027c4c384cd038213a4445451788e6172c8864501885a288a275c2a50faa141c30c44e98892111c3cd85eb0b55139615286a7143110b62f8842d0bb61854239c7d5054b0a944fc442d85860a9421b8443088e1394494847309d2255c4f189e9040a07cc28680a3127625d42668173055a4f9c445888f083e03244228807103626dc216936f13e910b618c92e90216))) (q (q (ReplayFast.packedGroup 6 0x220643e8b4c90e717dc20d930310e6168243ec8e5266a21ce22588659606082c52843558f92031a023cb4710f62d2c59d8b3116262034528820b014a2c0c0238b4d10b621cc92f8b1a808f176c4728d6f07ea2cc443288e5266a2c8492f8b3116260f8c364833b1636396472e8fe507fe0a2c70082db17e2416c0238355219521ce28988728c7718ec9c0487b96622c3c0ff8a508c77343431d47e78bfa1f9a43ccb290ee22d0a43bc7d709dd1d0e2fb907e8d7f1a7c35f874285270f0c1498d728b3f0294359859f107921d6699830290e700242cfc59f09a12196191832d147d217e8e984971f2d1a26344868524791cb6285851314910d360a3834c862f0c5c58a872d14810c5e18b8319148d217637c871d2655216e5a68b4b0f7e2cc2428c60308464cd48128b26908f0fb48024839860e4d2a21cc317062a2bd2178c77f08720bc43468d368f9b1f3463e4833862e2db23e1c5330f8518261498608843f087c695436b87a20f0c1b547f384262b2a2c3c07b0b0e0a9a37fc3f127450c7e1098a6c80530c7c01446f78d66331a03dc07b24be1642343c833161d08c637b82308c472a143de8a808c13106495d407b8fe6052c03d8b3b04262b9203dc4bf00f61fcc3438609048603245a680d71696009447c884b0dfe2c4a304c687169a1a1c03d86230bce1a1c03d80d71072210c3028b0d0c111a1e03d868704262bda343c2130d0e179c10980d70c9e2bd42878d09152d210e28785dc8f870824536407b80f612fe58d82131545031657d820d148501ee3f987d301ae16449f583a500f620b41f887c31c9a02346138b3716262ca459080c514a101ee3f987d30b220e949f580d70412084c53683f10f8639340468c2715762b645588a97049201ec25f4839947e0804582483383fa084c541482d960620961068a5090471acc5db400d801a21f240dc745161d1f0e72a87c2818b08bc03c80c48f8714ac70e8eb70f851f96206879b0fc91a363468dae901b1acc58948078d662efa38fc0c925990e7638f839c8f9f071ca1242fb85f64c8a155c13705551f363e687ce8dff0c3437f48038fa24bc2373c7bd0dcd0ff620083fc90030fb42d547ff80ce22a22a7c66b0a9d15962eb85648ff717cc491475b8f0a1d6a3fcc0a715151f8635987e08fef1acc48847f38cf6085610a821714a11f9e04485a08c770f8c31d467b9662084c33d47e387ea050c0ea47e1861a1c4a3edcae315ce1b4454e47cf8f9e310c1928bfa8f9f0c641858c188ddf485c1e586ef0b391f361968c3d064230023e1cebb1ca11f06a048e4c8d5f010c23842e585ca1aba3dac7a127311ece0b694588f631974a03477384da4472042c5390ee61d840424773808600fc2ac476180d248022adc7890ab51bce2fc85a102fa0372093c1270a8e1524379836502ba3d9413591228de73c8c829826b2095171e1ee85c705ca15da2bdc5af0b5a15ea1a8c4a90cc612ba130c26106a21bcc12f8f490a8e3d4a379cf410a8e3cda1a8c27704d642ec2a390b084c33154379826106a11bce8998547225100d63c080348cc7010ca2e46218cc61bcc1368279217d0eb61d686211eee09bc89b41a584be452a0b2c165034a3dda379c6f3221d0ade31682b68b87170c2e3475f8c721a921ced2ed07391d760e3882c834b06948354281a6aa0a02278c4f10b911d4e975806d0af1171e2e0875307b90a3e14785c68eb7111c1728de88eb3092427a4755893e12547bd474d8b5e349a27dc13509f51d2e0b993e704a606da3a3c237010d1d061968bf687fb100c1fe8bd28dcf146c37344fb8966149c27d473d80864d4a1f2c3e514d919c602086708e6b071c917415f82be2baa399c4af0956198423841dd87ee0e2410f813703b91cc616782cd0096087a396c315065a2c62395d40915751c8e39188408e5316bc4be4723a566370a310c62107591be605786f88e3b037438dc53f28b11c26451803f09591c163c085788e071e342bc470180020b4237cc0b501111bbe2d89276872b0d241ca46dda60251620b6c17702d90e26057838883c705dc2ba40d783c61b740fb80d714d91b7636e80d781ae078c10086d3841a2d72198c2492801078e0f1908306621b4c19886dd81ae2a0a198c1e321060cc2369c203159505b60b68022859302bc16445918da61b720f1c1e30b2247bc377814b0d391bbe06b859103c647bc100814b0dcb2fe43de8bf68c132a040fe8a4e83c7035c30481e30dbb2944205c1fd1505078e2c88ad30c122bac3048aa30b22035c304814b23de2a0ca2d840b15ea078c47d93bf15ed078e12e85910bda035c411858b23be078c057867284bb05b409681b683c717b422a8377025a16bc2d88673051e49dc064825d03c5182606b860908e61b4e1008213161d11ce80d84728d5f087c1ee46098402084c06b8b0f0b222b4c10080d717d6035c1008bc501ae16440a585f90bda08045e48bf90bce10342c591df28122f4430480af0ce614fc0b694588ce7008c16c93d68c130d041bb85af074619ca2c8c0d706622b2c1018a828b1b085c5ee44738272228486380af004605dc0db4331842e035c1008bdc81af07142fe93eb0b220fdc9068473083e0a3490b85a101ae022405a901b03aa0ddc02585b305920b441ee833120323bd2239c5910c1211cc2c6469d95ee1a1e3de8af48d03) (ReplayFast.packedGroup 6 0x35c10081f7097a01ec08c8a6c89a3009431284f8846f08dc100814b15ea080434e80d7097a193c2f4850f152e342457b423781ae13440a58515046e188c3de820d16bd08de28a850f046e0834a2d8a710bba2a12268c0d7097a01ec2e790c70bc6027c0a58bf717f22a0c40384d08c4b035c25e811900f5178e3dd8c670dc908de5a78b5f16b6103411b44ef89de178c1008ae5104e185e10081f714d9178e27781fd0e8913be01284ef17ce209c27c4515a8d62a0227cc6d3150513be012868689db009425fc3b70857080c20ec21715050f56145830727550ede5ee83ad84022b2a157c6d10a39096e0128bc504022a8a08cc3ed02721aac22a83c91bfd031691485b30272070c1f68411068601f4157825a805704641cf40258e9600940158c3b188a03141068aa2818b0c7c5bc402b897e0096015874b075a0edc55483ef085600ac1db80c5075a1d2c55480d715e22acc2768aaf004a0c4c47b88f910ae212c20a86012586168490b8aa702ae03243b88758876f0eb4015874b07aa107427c83b6883b1eec2779411083913be3dd84ef18d50f561d6802b0e960f5463584f987de10ae3e5918c87ab00ac64683ad01ae03143a5802b09da0f5415385e508560fbc20a860108c2409490b80110192322c28d80090da213e4358880d04d2094414490b7007a0b4227cc57f041a2e02215c0c5075a1d2c01580d70c2e0f56632842b07a913b61d6802b0e9647bc635442ba4ca15fc63143ad80560eb4558441d98d21ef463643d5841a2dea1d6c3d5005610741d68339047510761ea841500561aac1d643d580560ede3a58c6a875b08345c240c580561d2c6358879068e0312012cab3004a2aba1a3c60107e208d41c192cc85db090423d83468477105427340c5818a08241098a5a8203040480983ac805700ac11d82ed00561d2c1a282f317350d1609c90c7076e10aa178c31311050bb601588010056180c211879d038a2ff44729335204a0fd4a0e80d900f608e40ea82ed05e2406c27682b510a10bb630182ed07a50c362c38b3085db1dfc20e4237861a20ca015c74b00560bb41a28237041a2bda11bc415278629cc15385e50f764844182842d081a083431284610022004c09e8dbd046e1da40de82d9007a346c35883d50da2440428a8ad887ab15fc57443458e9600ac176874b05e7083456542ed85e60c7c5dc831f082a4f0c53983ed0c0a18941ea85310fe611843008011027a36f411b92170ec61da43c4878f06ce06f42f1940d068a346c27c869105d91fce2168461027a08dc05c8d1b0d6229b43738bb68c4b10b420a833924210c7e91488270272431c07585ad06b64b32179cb9b029b03ac09c90c727de0edc179402b8e9600ac0a68b310fe605361f6814d1606116443d841509ce0fb430092cd0b42409406c823908aa189412d8b26829b10542c3814d063d21ee20a814c88b301ec152c5e119b60a940ed402b8396180443d820d04122ff45298a4f082a0fb490b85a10192036422c8249048e29141a19287005610ec3c493fa90f7072c2168bfc90f3161c59048338bce1b4435993b48837106c1a18ea686130c244194877807a4be21d3c30f074e100a3a5c2170e962ac2432c35b242d1d2e10a82170e9621941fa81d910e70a9c2bf8aea90df2fb49a682f290cb085c1078a6c90bf139463d435ba64606f2122c5270bfa12cc06e84fc818f416c1ab835b219609148c84099838a1e7421180c711be239404c933490bb05aca054577a8a215da08dc3c10235216e009800f031d21167b8819f20cd168e063878d1a6d026604c85a2903f207c422827904be453a422d10904da42e240fd1b921ba098c89748199032207c13682831ea1207e8a7826b1f3909ee40f827b04ee09e47ce427b9ee209ec8dc481fa1ba44241418f3e8eab207c3aa885e903f124424d849d1ef920668dc8f7104de44ba236c04d08d9205e5dd822f178d1a2e345802680e301c40dd481383c2403a3dccc53049232a231dd0bd11f107be25d81ee87c70f8c31d477ba092049440b43bd86821e6c3bd83bd0f4a215c8fd468d88363a9a201c40310dd19661a083a128750e5e34a839689a70d0c9f7441d883a4a1c562868d0f71086640f8406825f04bc09e8022808f2d1c0238df516760864269865915be0a5492f8a510faa4e7c1d286190a5213dc0a78b0316962c6c59f8b21166e028c368812508a63ee414b90728cb32b7c32c8b4c8e5b14a437044d389a61cb2406c3190df51d463688319072d1c462ed93cc89a7176c9e6821984321f5c9d08b3b04321f5c2698a51167e2c0c39680a310ee030c98283a5166e053c590850d024a14b47d944d3a1de086659d86a7169608642698adf01921f541d28295054e17ac5288b3f16062c84051884d1026484c92f8b1b081a1b4438887af101a29d443c44d3a2221cb210cc819052a1f541d2814f0bee1054812821915be294459f8b4d16062c8428984d30ea2028c092941509ee3eca40cc72d27762d32388c3190a26204c40c8845100a1fac171810b04de1c42396ca51161e07cc58143cd85160f32370d2e5262d0c5e2ed86e0808f2cc40238b4726f22192023cb3b16622d1c0238b4b10f6497c58d887b24be0c5c43e887310b6220443286d10bb63f1c7d080b50e5a21742ed8fa1166e2ca4153943311f21fac441c6950e29)) (q (ReplayFast.packedGroup 6 0xef41db43c58c160aac01b407b8c1601ec06b803681cf100407343bda72e0ef410983c50f860ef21e2c3bd0426102c1ded203077a14cc305803710590ef63e58dcf082e0ef41f8833908790ef6305803707ad0dd68f7811885570ef409682ab06ea00641c443bd8c8e03b41e483f703aa18dc90443758c0204dc09682ab01ba1bba19bc28b07ce0d3c19b8249074608bc1de8ded2016386a1adcb6518290d36034818686630f9c1178330843b0f9c10e433186820e8c3bd43098b5a076a15cc2810ebe1daa12dc24904b50abe1f0830f26ed0a960b681ba84cf14fc3d941e78682079a12dc77109d9051e5918146840710141ea415387e211620a8c3f1054904be12d8c38820306442c340df8e12054201bc203006e2b4c157405185b248740114037806e01441008a9680a3040401bc0df040200dc0288bea81bf2bac01bc0df04ce080c0978375273a1f4c35182810cda0abc1f881b9006e401425e87c10c4100a635980a50051037e157826701be054c100820307e204bc2bf8af104ba0c1c364864f184e08bc86e83a30e55054e09782b881bf014410182af04ce037c5fb83f1025e309c0a9945304ba0c1c3648be70d664374a0483a317a10c1e5ec925d016219ca133c05104cd0ae61008ab0855f0144134c61709f1099e2c591de8407080c02883b6843b0a2c183813e8407080c028841c838f0e845e84049827614e40249252836716942654153845e2f2209fc34107464952098c17728b104060288bbe81cf0ffc5e240df80a204bc5e4409982a6071c99040839922106442e802280a3014492f82b901cd01460738d670a22039c04c8051027623941ad93b680a3144406180990202142409780e70846239406f80d9010603b40408050818f031c8b041018132039c28884230c0604044729025276e0364991825082030264073851124be0cec3e6810080a3118c2ae8dfd00a104063648421054e030c211860501da04048c285850c9e298404087b68203108c07682690a69039e04c80e7054e14e41e240498276177c98985590eca0122073c101013204fc9db93f903b20f0409883c7077e177c0738011007a094209fc4e50203040410681b3027e105447487d30666463401283c11d4e14c45c6833116f106ce2e58101952e04fc09781b304ce105409788e90fa60ccc8c6802507823a9c2988101037e2aec2778aa28203087452c8a5d11ea08bc08087e508f6385a133cab3082a23a43e98333231a2a941e08ea7157a14c4198421d93321b320d9cacb041e140a09fc0990c0a04fc0d98ad30fb2087415786c904ce085c6634267842e306c28d91fd0d66099a157c1d9077e04ec29a84d101d9099e10b8cb2843b06cc09f8af715ea2a5c04c864f276e027c0ec83df15a6179441e925f258600943e68a9b07f22a620d9c21d041a2edc5dc813f043a497c0128601244206cc1a683e70b3e2de20d9c0250bca2da45ba8b87064a1b4414581b30df61c7c5c9421d8c0204fc2f2925f2442009410e81bf07d22bdc13382af152a2a842778ab8855f0d34287925f0d660aba133ca8f0fb62a741e68ab4843b29bc5358a5714c6210c52c413f89ca04fc10e92c304cd0abe2f28d091545087609f85e50a061054300925f2586485c52e8b8f16c632ac5b880c9064a0aba09fd25f004a0c241b98099025e04fc10781bf043a08345648a8b08ee2a6a201d0950ad245da184c373013204bc92f8503027f118409f833928c614c43c782ec827f04fc232855c83cf0e8c7b141b387c20fe4107830882830f841fc4099a4be02640a083f10c7905060d98141042e32ea0d9caeb028315fc153809902574f9c0b985b5002604dc0958140823748840b884030b5a04dc0d981d681eb2f6407a8169096e08a207ac41f03ce168409680f50b6e046a288c4e50131100e91081710ca10ae66e782b887f30e842014099813208341fc820f0a22373c56545118a222b2a1fcc099041a06fc0fb8a7315e2497c012834d15ee2a8c96184ef157507de10782f2813307dc28a8dcf025e0fe43e380988a2b140c288d25f057107de28192c3082a2ee492f86010b42055c0128a73054e07dc5c645038b7a29b2277c7e51d9107de1a083a325b504be09781f709de163454144ef869e0eb209ec13d09a302040de421d843a29bc1078acc843b083410b8b9c825f0d3c09784d124be0872276c6a91331087609781f70d0d04be1a783ad09da209c0fb8be7177e48a42d685af027211541f6834f15061444400811917f22fdc2f38807064a1b9c12d8413043a04bc5968bd1037a06dc1e8840926465144313910089db0d3c1d681f709f10eb692f8024869b2dbc1068a9683ef0d3440081f7069b080c1d641f783fa0804528861703be0d3c1a681f706d3158c097434d8c2e04e422a882704020464327809f0d9248a42d685af07da077c20992c5025e2cb412c8305037a06dc1e8932328a20c0c3678af7277a23d444d8a97055208b41b6878f103d087609c83f503860d0c20c821d268504be09c8455104e4fe4a2484d3031e181a000c36900020d0c933834d025d0e6603693b0869b07243044267841a2aea0cac4b30731051e2f0853b04cd04a61a681470252065210ed345043913460128590897b18c43168786846f1e742ff850283ef07dc0128bef04022bc20fbc4ed04b60094277823709a2) (q (ReplayFast.packedGroup 6 0x314004856300f6046c92f80f501c204b40b381d103fe04540a040f582764edc9fc80f481c30024014925f0a5e038207ad2d7036e51240c7407b80521eec062852f001206d401681b900d6019c03d83fd01ea070436782fd060a050455d81d183fe2f420e0c5eb0f5a23f43f68167002e07fc5fb41b98052499408d802d001206d43dd80c50a5e06ec03d81b9060a03d40a08c990b0232820dcc3fd02ae0e6436780f50bd61eb447b88fd10ae1fb43fe8017195501ee0148009036a1eec062852f1996324c03d8bdc82cf2aec32c8a82825b32c42c08cba823719d401440c58052031491f40f595ee07fc5fc40eb998e306c3598cb281c32fe466581ff15ed031601487bb001219d41618003018a038409d9265037a4fe447740e1801200a406282c30bb64a6c2f986750ac6038407540c5a5ae401c4338137025a0312075c0290bb6002414984190ac6070ca2493f911de06f409b81d109ae0afc88940e18be610642ed81c307ee0a3401682bf07ba006c12780e10a8213c41b740c580460f049334029802a321c00480ad08261aac00a80ad00120fc40758c27018a104c0dc939515e6329c68287bb06820e8c2048029287603d45f940eb8012420c05640c5802a02b4569800907e2420c802807d0666039c3dd8c270372046c6828cf517e6103c01485e124ba2f640588cdb025a01442c08cde80530054618822f0bd6340c67586c9283e00a441d92130f56159c87b40ad802a002406b8af303fe50b2004c0ad27aa002461d80c1815a444406080ad0a5e176c9ea8009018a26a428b8655191a4c3460887bb1916167c42f40c5818202b49ea8009179207fc63540c1815a4f540048ab0815b005462880150012031405680c1063e321a060c1b901820dd400a8bf3194e2bcc6828d030196059a060c015155a31745e38c890196101c45788210da2212c64291ef04063032056c101038203ac1a28015245216b459190c7104e2bcc67a844310de03042c08cdf0d4614ac05641c1802a002464340c5801207040a980c509a507069618101802a2fcc08080d682a70054643410b802a2122080c1ff15e500961df8d6e80130094004810121c60a542ed89a90a5e145c32a8c3f188a1eec62b87cd0281040600a8c5100130404012810b21c60a542ed89a90a5e145c3dd920b0a0e002432a84e5062a054c2f581411956304c3fb8c9c82a7341c61b8cad19e202941d081528013332c66385eb001207042728cb283831bdc1558c1a82a71acc1f1410b802a0404012810b02a60c5468282ab18620ffc21392c3194e0cdc0a04153802a0404012810b09ca33ac6b380151b56329c1d0933502ae0c541ff83e1070e340c3dd8513086221ac43688530fd621a43b68d370d9e1f841558c30821700540858cc51a0a2b4c20a86bb19ea4e5468187bb055630c49ae84e519d5042e00a81b919890406551802501ce176c28b810101ce176c01290e3135214bc55d84390f76050457b4101804a039c14a8aca81cf00545794025804a4de40734025802a040401240e7804a039c55181ff1789039e01280e70382042c2f581ff17ee1b443df81530f59042e012810b040214bc5fc4201838207fc01241c1804a042c5418af50a5e2bdc36887bf277a054e47e87ed055d042e00a810190922bca012c0150202042c01290ef18a100960128101021643bc00a83f115e62fcc06581c123de30c43e99005194e1f9410c410b8216054c2d381010faa054e00a810b241a00942f58af31a062fcc6288c31070e032c368828b0f762032085c101222200540808ad3004a17ac3cd8ceb15e6340c5f98c5119ea17441c386d10632144c0e0840f019614dc3dd93bd0ea2440447a88f910c6201442584c1021609bc171410182020b0c06b4101820200549bc8cc48203035c5ee8acb188a32cc66380cb0632040493293b70d920cec6da8c1b0d6640a2080ccbb0cea160465840d7802a3312012c015004a06e48888d0480ab00547384025802a009201bc015070e2b1a012ccc50a5e332a00ac015042e18a400a8217041e29b41e2842b002b005401282091049009600a860b006e015406b81cb004a09a202ac60b006e015406bd083002a072c24c4055802a182c01b810123de182c01b8153041a035c578805515ea2bdc55186d103ce07f69618aba82a7072c134410185e6005203dc3a304e900563058101042601ec00a882d042a2e6a00ac0150c1600dc8f781fc80f70404109807b0c16054c4168b9b006e420c109882d04d229cc1538bb716f2009436881e725862e320a9c201002b19ec109881b02a610541f882131036005451d42018c1600dc93280d7078a0804a2941fd8c1600dc06b926528a904065368acb046e294408081fd068e1a1a11bc60b006e2b4c06b887280f701ec100821300aa2ee45a683c517f108568f7803683ef149c994415394e6054a03dcaf700ab01541de84be80ab0eb41de805503ee140a02ac05500f60f1410a411586420cb45de407b885601561de860b00aa17ec06b807b006e1784a018423266a2394812870702fa14049c681150a7213a208ac60b006e0d3c45184f7253901561de85ff076e108c1e288e5204a036408a8055061a02dc1c14115877a0edc6b388e5266a0f1421185ff03861e7418685e1241a12cc11b8383022a154c2a0874f016e0dfc33484e0876f) (ReplayFast.packedGroup 6 0x29cc0a880338d6a011a003c2a7001200cca1a8d43016a037c1f883470c020f4c00381d4816b00cc1538009082a0fc40bd867f016a0c242d0417b854e002401994351a860fc408b8111000e10ac1844117822e115206fc033054e002420a83f10cfe08d4568861b0b4100ce20a88ed054e00240bd817f11c60a9c004817b02fe19040238295006611541c493230dfe101c3648845035206847944033882a0fc421d87d307e20b6c06f818b052a05ec0bf8641054e00245498033008e039c9b183af02a5062e0ed85b302fe05ec3f1821e81bf00cc16d817f054e00240bd8641008e0a5406f807303524d8c07340df852a0a9c0bd817f0c820b6c01986c9080e002406f80e701fe037401f8f1681bf0fc48048f9880670fc401986ff01c60ce49b3403385b605fc0bd841507e200cc150873b0e5e1cc2019c2a7001205fc549803302f6190402382950a6a036411c805501be1e340c581ab035a159c7b5418b835a06ac7ba4007882a4b3400385a0822f02bc20a80b50fce0a9c0048cdb057a16b411590250316045c158823a822f10541f881c308624b342d08117000e0f742d98cda886310541f885ad0b761d7466d442b882a42041c44425a41a014a210c4070d92461220fc4a5008611ba1fcc1a707f1107624a9249101d005600a87b8808f0054023440b802a110a151c01505450e1e00a8386880f0054a0f43a9802a0ea2200c015249d0ffe00a92c687f7005470343f9802a334a1f5c01524ad0f8e00a8b0a87c3005458843df802a2a7a1ebc01517fd0f5600a8cea879b00545d943c5802a2b1a1dec01515c10ede00a8594875b00542cb43a1802a166a1ccc0150f890e5e00a8b8a870b005462e437f802a326a1bbc015192d0dbe00a8ca686d300546544345802a2fa219bc015193d0c8e00a8cf4863f005467b4317802a33f210dc01504350c4e00a8b58861b00545f242fd802a2f3a179c015178d0bbe00a8cae85cb005466142e1802a31e2164c01519110afe00a8b48856b00545a342af802a2eea156c01518490a6e00a8c2e852f00545b54293802a2ed2147c015174909d600a8b8284df00545344269802a3102132c01517e9093e00a8cec846f00546294231802a30ca113c01519c108665cd80a31965085e9cd8677216508565428b5f04162f7a109c0932819083e1048bdc841b19344774209802a2b2c66281f903e62cc45cd82038bb648a409542018be2113a0eec79f0f42009a0ecc313061e2b220e8c52925fd04361df810c838f00541c241c1802a31420dcc0151a05063e00a8bf503e62ed20bcc01516ed012600482a702f20c5c095801b15ea0c8c161867515ca116c3648ad9009217340e08aea82f30054579812b81d60b0c09540eb80120a9c09585f10bb64a6c075818f009103ae00482a70256176c00d8025062e045433a85cd23be1b246598cbb1836331c0758453064a06e2095c11501ad009600482a727ce0094156411580120a9c00d81790be2176c30a87d1058619d409580490b9a477c0ff81150d922f9c5f58bf7100e070622981b9867e45c20c7c01b00120a9c0e18dc303b24edc4208463078e135c2a7417980120a9c095810a82cf1ed4118415d802a2fca09dc0151a09046e46a887481f7204c83e40f5802a30c206dc4db052d020e7ab915d01f63f6a016c015102d00a600a8c17063a2b1a00dc009054e005c3888015002e47bc7388009054e005ca04825d23de17b490683f703861eec00d84330052000c29a80db249616bc2d681e305ca15ca014c009054e005ca04825d0bda19cc00c80af0052492c98d85b30059006e00b8009054e47bc2f6920d07ee139c1e580830a6a006c06dc25d015e0e240b683531ca1020e12e85ed0ce6020c0579223053502b600a8c5117e6340c68283eb19d5020e2f683f704ba139c33983cb059100b61fb81c304ba19cc00c82e480430084133401ba48e0a6a00bc3f700120a9c0e181d9241a191c056828d05c2020c06d85f10bb64a6c016852f0c2a141c00c801b02ee1eec3e8867308d6000c2e380f50e0a063c36786e305de005c08d83270f1207fc5f58bc9038e057208dccc70656331c6588bdd072e332a00bc0db005a002415381770be2176c30a8647015a1f4400c801b0ce603d40c786cf0eda070c1fb828d01061eec00185c707f614bc5658ab115ee1ea447e87ed002e2bd206dc0ad00120a9c08d877d0c8e036c00a8009054e05b412e80e501ce111436e411b80120a9c056864701eb036c08d40838c8e0fdc3c2817901061ca405781da815b0aac00482a702761e143be842502ce089c32383f7038602b41a99291253203d2056c64700120a9c147816d0276059c3bb878104ca00c43c283f7037634fca2c80ad0b5e170c0ed82b50481059e00482a702761df41fb81c302ce00b400d875b25da063e0bb85f928b216fc1a9850482cf005422180e68277002415386db027617e43a9856106ed04ee00482a70c8e0a3c08dc16d0af103d6975870105c9038600a8cde818b005462740ad8dba1c9c728402987ee16bc29f81dd0b8500260048029027201ec2098827245218bc22a85ad10ca0024014807b0c5e0da203dc02927aa02b2014c00900524f2c03d80c5001203d492f80e081eb01ec55840e183fe2f22062cc6b00f700a400493cb0052176c94f8029247e00a416180290f76))))) (q (q (q (ReplayFast.packedGroup 6 0x497c06f81c500c2044c1e385fd0b424c0c279852d0e5a04d41ac816f0c1e17242b8812308d21a940944123808e1ad43ca804d05b60cf43d887cd043d037e03081130bfa1684981852d0e5a497c09a800f02de0d64023862d08d215ec0a187d5056e012c046833d043e1f3435a83f307ee053a025c04703460fd422587cd0676012c9ba80df19c633443598c2080974b5c17d804b053a051c0918cd8828f06ac791413582260f1c03081c5028e4c0c27993188237423402693a6822701849818061023614b42948ef302fa044c1ac816f0bfa036406e8135030202dc04681d703ef00cc02680350251075e0b7843b03d506060e2806107b213cc0a3835901b204d40be80dd02de06020d1cad91962082c5d041818faa14a41ac81810a5202320c1c20714d906061e881eb008e1ad4026814f02521e3c9fd41478bae151208dc6e100c1044e089944b00c214a400185b30235044e03083590bfa4c0c2d080d9026a044c3708061028e183c21d41478faa050e03085fd0c2904d62ed844b1ae5044e03086e100c217f4396902527d605bc1ac8047022615b42b985c3261e07ac09993750d1d04ce04686b48227071403085fd0b424c0c279852d0e5a4fac1ee816f06b2011c2b885c90c1e023435a81130cb5038e0d181ad20c2122c83240b78ac2185204dc50d0a3233ba030d25f00c1022600380d680c3039c0b78061008e04cc0038afc80c3038c09980070bfa071425985e10a4e396c09a87bb01121724030853d02861cfa044c1330bc212cc071809b0bfa170493880b1016e02243e7824480c3038c36c86d50a4e04cc2f084b30bfa071439a80610b9104d6071852702661784259816f1caa17f40e2800303ee1cd42e486d50db2018629e8061004e0bac12240e38266001c073840b0efa15e40c08633013617f42b985af01c614040eb40e38266001c07380d702de0844023409b82de039c06d809b01c60efc09985fd026a001c0f48303046a0e0a09ac3bf2846001c04482350605038e0b78133000e039c2fe8147007e01340718e55095a50a41c386a10fb20b2c2d140e381c2051c026803f0252051c01f804d01c6039c1c3878d0266001c0b78579030601e41d4915681c7051c026803f0266001c2fe942902521a6434f8027026a12e4282920501c61ce4133821e828f05bc06d809b28461f9a04dc09b0265050e35e84fa8267039c0b792fa81f7028c0528b6e81b7036c0a580db084605bc2fe80d701ce084402980fb008d036e07380db02de001c97d40db82de17f40e280e708820bdc09983090286089406e81810112485c0a384bb0dde0f3c02381d304221724158934726020b9429580db1db61c8409482ee861305bc2208d0f0bc20c0e57e804685ef2c8c02942eb88ce1d32162c5490839099e20083c5061e0f7a0b9cddf09f905be9f38173037606dc01f80d904ce05ba15ec9990da223c201bc2b10dda0fac01b42b1878a1bb4205405f8b5e017a157c7bf17710aa61bd91ac854341440e68fd6853f159c2b490a885370efc704429787620a561d58c9284eb467c8d984c51fd909863c6931a848716c49c542318e524a6a115c7c90bea40f210fd259092e12348b54171a84e123424f917882371eec83b40fba04a051a067c7d5074900061a18001268501c673c80712675027e0e080e7065e03d410f833302360cbc11580cf04620ad40038009054e027c0a9815d06de08bc1d18fc304ba05c4203864102ee03ea0b8c3a3045e0c1441f90dd023a1b242718cda813f027c052925d07a9033e10f80cf056a0024a0482a6819f087c15a81a927d205c43fa8349019e08ee3f781ba845708ac118423985fa07cc1cb4231879a07cc92f815c8457087c199838702360cbc15a882724524f7400484070d9216bc2d6878f0f120a9c2bb881e843f497c90f41db84ea07cc1794125855e07cc14b402d805a07cc14b822f04e9046e199832f0236039c1c38435184e076c07a847b202e404c9858153080e0f342af80a1064604947da8fb105063c220edc0e7065e046c98593ad08f6404c40c82eb0589046e0738333065e0c1492f81db11ce18b433681a9070e1eec116841302360a6c15781f907c204e4269882706d6101c93c93f9055a4cec28983030d9e1c4c4699213277a1ba4118411b813e0e1c3dd8413037205740fc82b50272134c413836b080e49e49fc83d505524cec289889b0235076e92f81a9218e49740ead21f008d06a60d083cc834f0c340f9828e834307cc0ae40fb86a603ea0cfd00507821a32057c0af02da06da0c5c0090e220a9a0c4cfb7034e3fb20a8c80717cd045e5b68823174d02d63e58054800f001c14a80e6813b0c64185829a8097416c0cf8f60800f012c0038243052a038c0e0404b800e090c5398151008e10542fe85a1053e4fac14a82d501b21bcc0bf80b5022e01340258189066a0e1c04e80751e7a3a843c78261066d062620a80070bfa168437c82430de605fc0a8829507e2062416687b70e5e1a042568534816b105400382430de605fc14a80b501e905fe01f803d08a902d618582f7016a1f4c0038a7302a2011c14a84070d92037e0d58f60816b001c05a82f707e2090c20a80d905aa17f406f85a082f73c5c07f8f9881bf027419c8c270e6e3cf205ac00702a2090c20a86f30fc64c8c003824301b210542fe90250472) (ReplayFast.packedGroup 6 0xf249f7410b813603b408580d681db002406d82a68137071c0d48415013604f407640d981b208a20a3c3cd01be07cc961815c8137071c0a3807b014a030c36484070a6a026c7fe40f9a5c64c5a041c08301f248aa0bac32702e9005657c801514ee07c452f417586560c446214033837a00ca0b5c755096201ea0a1c50b00f504fe2638df2825f1eec02a41078dbe113207cc10701f23fa2094c2751fce130c7f44125825201ea08cc45300f5038600780f480f7038403d4105a82a505a070c0e125a214b48ef8105087e51bc1f79436820b1f5407040b98fa20ba2057c53911a101ee65891df00f605bc21381eb015e038405c91de80f7477c070842700f607ac56c821101731664023407b884e0a9c03d8ba104162b62057c21115b102ae2d3804680a316e430a4017a7aa005a01dc1f514d900560fd820714a9004e0928371001f00ec96180510076050c01d925f03ae02ac028813f007629cc1538415038a02bc073800f0f760fbc23086010026168490b815701920dbc1a083a301724b6c12782370526005405185d5080a0fa41c0885510b2205442581cf109a0b7c08e831f0512118c2ae92a30d5902e629180b926c502ae09f87cb001e0e1409f803b14e60a9c20a80e70f760b244cc877111ee23e442b884b0156497c09740ab8622092430085a1242e055c06484f480a304fc01d8a73054e1054073800f0f760144961838524be180409785a1242e09240ab80c90f960b242f589990ee228f447c83bb0aad014601d84150c0216840ab925f258604fc53982a701ce1eec1f787d30b56503c0dc8305013e02ac1d1837706d21a5402840ab81561a541bb825b044d02ae1ff805106d200541138341070201e4142885880a31b440f38e651d320dda01dc0af01ce003c09f83ef0322076c3e985ab210606e40c781790da200ec11c83a303ce092415387c1226201448ef839d0d2a44b2028c47d074244ac44e92ab255a19dc3b7912d0f1a44d201dc13f0fa606e405780e7210605e41f785ab031e1b44195800f03b61eec2089409054e17ac73288f511ee23e440a884f106e212c3f5803b00a21c5438785190a2603fc35891df034e065405580b383e60f32055c313109a0d12028c1b902f21b44195826d02f900ee0dc832b02f2076c028869523be032c34986d10c860b8c14483b50776091c131803b06c20d7c3ab811d0f2a06dc0de816b071e4fd416c40518da20cac38a870f0a3203cc28981050d62477c32182e3034e0a1c1448247045a0b4405980b900a205ac1ca400f815e039c09f80ab001e11848f781b9034618bc05780e70156003c230817902ea08e41248311027e1b4408c8181037504660ab8177054e17ac3b8811907764eba0c0c6d1080a0c443dd807f23be146434a82f1057a234c153921325ee15e20bac0ab02ea0e7c03581ba8157075c09f818114e60a9c95b809f01561eec19a81b91cca04ea0ebc7cb027d060605780e7027e06040d1c7cb031d060609f87bb015618bc05780e702f21f4c0dc93bf02b902ae05780e70c5e04fc47c884b0fa620040dc80ab034610540bc83110301068e47c884b0156484404f8305027e1f4c0dc80af01ce20040c088d903461b4409d41a3813e0c1431783fb05c5060611c818f04921b440be40ab827e1f4c0dc80af01ce200447c884b0c5e0fbc208936708360c1404f818f0da202ac943824702fb0b8c065c0cb02b902ae1a1837d0f061de43c480ab03ba15346de87f080570d0c208802a8287020423040af8bda006c0048139218e02bc153413f81ce47bc1c34119881a18ec3d740e38bb64b5c9048edb00ce07b206fc143056a039c0dc80df01c605746fc8317001218d40e340e383fe07cc06b847f0799037e1b781b901ce050c15a80df02a60e8c1a081c107f60c4407184270fa647bc07a83e7045e0a2c12a839911fe20a408c815d027e218411f8e228233109c0ef8531043642bc050930b1f9d038e07180df81be47bc08c8147885a06a2014c3270051029607d80a50559050e08d814302ba064400392fb01cd050e0fc80e6826b110422b82f8823f047c02341338bae2cf481e4123a07a053a08fc14f0d69046e06b821101cd044e10882b481c704ac0e340df838e053408040a5814a0ef4053826e814b0294050828e804f2b2c3df8af6800b018400284ff0a523bf42fe850501be004401383bf079205bc1ac804726f6038c83b935b0f12046c9fd814f0265038e80386f91ae500160028061004e1cb40f2816f06b2011c046869a800b0184013872d03ca037c20a83bf007e013402290070af251642d7910d0f76068c002812881bf037c03085fd0a0a12ec26e40df804e079438e4027804e1bcc01385fd03de1412025c0fb06b602845c9402780c21b84007925f00c2044c2fe85a1260614b4396813502de0d6401380df01c6112c364804a81c7018439681a281bf011c00383ed07de053c08f86c901be08145d040df8186193c4558fb6804f4fac007925f01be49b403081130bfa14b43968135078605bc1ac80470246001c1f683ef029e1b246c48027175e410c02186b8804f14b4364814f008e038ca1487d5004e02dc01886710251038ea1486490cbe038a091c12302de0184396808c824701842fe852d0e5a05bc1ac812303ee02da091c06102de0d6402381230f1e1ad402681288247)) (q (ReplayFast.packedGroup 6 0x9ba147c29516610196070824d040602749b78064851708947f842859e2207dc7894283850640bc1239032850707dc10f903084df0cac5ed426b807a372a134c2691fee07dc7f94269843e091c7f8424da78a0386134824d03720c9407042698696093206fc0d7065a037a12dc0db0815065600482a680c706540ff8062825704ac413809a849b0c9c06b420185620b8a0e0c5f326124e4c95c40c5843e07dc8ee409d818a4dbc04e40c5818a497c0ba419b97320c645b940c5a78a027692f819b013a003c062419b860a23a40cb831501ad065e92f81c0818b03140dc831904d102760dc809d064a0f5a0adc32706560c7460c40ff9f2607dc7c24093864e024c10180d68127076492f806585aa0b24196806384162d6a00ec01d1e66430403182832191018e00e8f3300c641ec0cd8065003a3ccc049801d1e66018c83d819b0d461e34869812f218a0aa40554093844a4312031c01d1e6609ac862801d1e66018c1c9828a80cb434415190c480c700740d58f32804306ac023401d8042056c0108191003a010c417402180ca007486284a5219219dc0cb828504b6227200ec01d1f8200f40cb8063011603fc45680670ffe0a9c0498021004503fe0cb806300ca039c5788201262e176c109887e803b430c0cb80630116019407f84c501ce2bc430c805f04024c5c98c85db15ba4b445318547003a2b0486782070f124c540234197a18a15a483d856721a2018c1c981970c321e3412041978ad241ec032856721a20e4c073828f0481018e03284a70946432486290c321820fe481d80630ad2035483d406380ca129c86490c10946430c862867704da42b41fc903b007e4cf406a819120f60a14031826e82b7065c83d4065a18a087c86481f7218629f410c808b0a4e4304862821f219207dc861866102b604bc869878d21a20864045804319ae42b4341806506f20afc1268ddf0afa0b7480642bfa18a087c86481f72186056c09790d30f1a43442b381dd0a8620c493981ad0759056e862821f219207dc8618a7d03ba086404584d50aaa37bc0ad82bf054d056e2f8815a857f0afc862821f219207dc86181dd0ace43443c6878b0ac90afe862821f219207dc86181dd0aa201bc125907b0ad20a9a156c2c3008d0aa611282a9055a15a483d839304d742b413590c0855b016c0c882ac84df411413742ad850a2274955825485530644145428f8d461e341c3428b8546434212dd2ab04b5048609085690551093e2f885d70c2a14e49d3822f8f1215ca0bdc17b1bea039a10ec4c509923e620cfc4c31e2105ee07986c70181051e15f81f904c903ce37680df08221aac07986ed028d03ce15a92fb000e487a060cdf50182087419986ed0fa6037c0cf92fa81830a2c19a80c1043a03ec0618333049e08bc290828f1e2214b478a80f309863c1c0bd943f27650a3e19a822f05163f247df866d0fae1e62117c28b049e08bc19a80c1043a03ec0618f0b051e1f5c19983011d7d0a3e1178335043a030c14592c10a5a022a145c21d035108be6fa822e849f1f5c1808078845f0cd410e8871008e026c016421da1de1bb437f80de834f176c18440c19bea030402381a7000e07e418641a7840a0a3a060c2fb066a37d404d82ad05c20a2c11783e71b9e093c3cd80c1014a0a3c41c81bf107641e41bf92c3034d03066e7824f0f360b8419a82ad000e030418682a7281208741bf4309801241dc1534303840a011a17dcdf5013d0be629484a884b30fb412c42f78286092438b42a18542097c7f542f18e921a2a086c3cb07720432177c4d91f4107d60fa8a8285d717c446682ea83eb07d456542eb80be15d20e7c2b1039e29ea158c1f30561063e00e820b031d0ba683881cd1fe50b960c781ff16a50b8e5ca8b5503fe299216fc2df043207dc8eb42dfa39a04d48f242d9a1ea07dc87542cf87e60b3a028c5b100a10b560ff82c986560652158c20b17ad0a7e8b781f722f10a7610f916a83b305d40ec8a9a8527446c0fb9118851311f434b428788fa0eda142c47d074109be23e847884b711f4956425588fa11d203dc49700f5092634a807a848f125403d407980f201ea122c50d00f508fe28c807a8473124c03d4237893a01ea114c58900f5089e2c0807a844b123403d421f891601ea10dc48900f50866243807a842f120c03d41f7890201ea0f7c49f00f507b624d807a82a30a7c0a841eb800e05720f3c219159502d66e780b48027004c17c4049884e01220f2c693042d076618881d881a71c6406940c185aa03020eec661083d031e1a780c682e301fc25541638cc211b20a6c01f260d052e03d821f208605c209ac49100f5036e322806101ce052c09a80e701b6052c09cc12b02c5036e322814b01b6039c0ee8d0f0bc2035c0ff8211008e05340ae40db8296191409c80db02c504e6322814b0272077609a80e683b74a943c841d78b1e01ea0e7ca6503ea2b0a0d1ca6f03ea2b320cacb9903e62f6a0c7cbd503e62e4a0c0c20b03fe2d720bec5690ace425a0bcd0930ad645fa0a8d0a70ad647b205bc5f1016d01de03b807a8217147c02340ed82a22fda04dc09b218e04e468780ed021605e40be84e7013e0b546da81810e4a1cec88341818136042c0be84e7112e027a0bec09b021605e43dd80ed082e104c0be80ad880e02b20bec09b06ea042a0bcc3f50876) (ReplayFast.packedGroup 6 0xd3c016403780b600da022c061079a054c02d805501ae011415a40618396054c0d4805b01ae015415a800f02024ada02dc055070e109c3ec825b0f4602ac0ca820b0799014e0ae805306dd015610283cd00ee016c0fc8205079a01dc003805500c20a9c09782fd0256001c2c1815917d62c8c1794077842200de01b81b880c3018490f405b80fa01dc02d8075012a042c04dc229054d0256388805a80ef19d402d40758316016a039c1b10ae9016e0038101001e48340ea40218042065403a80ba808b209c007809a804300840228073000e06ac0af804707c6483403e817b013e032c02a812f03721f2c0a340218042025402281ab0569008601080770ac601141f8819101c2003c0838535080e1b24080807322f603bc07b805b04aa40a44428d6f285649cc0e99171050e152482d4077808a01cc1f8810700ee2b4c070800f016208fc0808420816312bc255866108e204dc7a74077808a041c02a8073000e011c03b84af095619840588471030a013434d40b18a72098204ad25d01620fc411a8073054901160bc810b00e606542ed929b034e057c126860d20224214022801b09ae2b4c9ea83f1038606ec0b68023012a3e8414a85c30866052a0bcd2d10a5201da0afd3510329051e18c814703f217bc368851d07c104462fc81950175032e065809e804749745258235016204447d6802302ee06520a1c6670d5d04e665987bf19e104c60a1823f15e9018e0318af4823b2b940c782e48213469c0ee91988203027c0bd8896814f039c35380a681831d0c3ea87690892042412b87990f061b0430886a4814f029c55d80c1020e039c3ea8139020229d49ed864f026204740de866302bd04c607381070faa29d432780c102024f6c0e58131019a057e0e580c315ca039c57580651fea187c08c41398182041c0e5814f02be04c607387d5200a0fbc061864f0d9201947db40c182f22aec053c0e70faa0b1c57580e70faa029c06780c10272011a060c0e7014e2b7c3ea858315e21864002c4f70009029e07387d5014e011c30f81d6814f03041f680a706e6039c3ea81cb25a24f1c080817d1bea0f2c20987670ec606b488685af036a232c12c857d0f2e0494710820d02621d1c14d41b581ce1f5488685ad0b5e04040da822715e106d60da878b0ae506d63cb84471b120c6c75f8124835b1adc07340c18182039c3ea81398c3e04e20c9c281103e09ec3168e78827304040738df50faa01442a181cb15ca046488685af0b5a16cc21b813907de4f1c15c83cb0cca19b4168820d282a0eca09cc0e71bea193c36481cb018601947fa410181ce37d43ea86b70cb5030602381f11505029e07380a704562baa053c801082e039c5728ab1278e0fbc1988a96811305bc023406595ca29b40538a968027019400988e880cb14b40ef8100802714b4073852703be030403282990026022409c40658a4e14b407380c10326077c0328592832714b4073852703f2011a09cc13901cd01262ed8fa10091045682b81f720a9006600c8086809302340ca80490292010c3914049811a006c2ed929f0be61854364819527aa21040d68427022a01243278a8f03262a420d6c1951082006c36487d50406193c5608ac3032704648b8401ba7aa006a029c0292586014c0738007079a081496180ba81e703cc0c981c701cd064e014810082fb05f40738193035a0db43318032832705f40738193035b03343ea9464832738ac0becbaf01ce10bc0cc417984ce039a044c0e7011205e40ca8473013505e604480e700520752095c7cb04c9022601480e7104e2c1c0f581f9056900a60148088823705f40bc40298b32001c0148089002e176c01240d591720a22014c029000e035492f8a868227064c04440d5811203540148113000e1b2c19f4113855a06b415440d5822601a406a88a925ad044e2fb932b0b42019c1df900881130224014800701ce04ac08940298052483400382ab0236011a014c1b526f20fdc1c58007002e483419e8297048a00a4158c1d906522bd2122c007002e3f1c2fb83f70bb64824122920d008e0aa60d58f56852f0a5c02342458ffe03540f4419d8c9a50540c3413f9f7a06747f640df81be04fc10f91c8847f08fc1228cee8547045c0f980ec83eb07d4536429fa2fa07dc8b9429da2b207dc8ad41cf839e0b8a14ac7bb0c1e133a147c7bf17f109d68e582251f0107be13a821f03de3e32125c5f128a2092a13acf9d044a47a2137c26f1f1a07dc7bf426f80f608948e4413f81be476a094c275027e04a208bc11716de1acc5d442678faa211a0adc785250d04263b49420820f05ec47440df848e07dc8f440bb82160ad205cc5d9135102ae5a682b50f9202aa049c22503ee3d62041c29f048e0a72032c09b01d500a601480650a52037a014c093060a020c05c8029051a0bfc58340b980ca024c1828083020e056c14682ff1f42176c57c408380ca0c14200817501062a1a049c0e100ca4c1404940838d4611343e888030f2e1afc37a82f080cb0a5414780b900ca020c02383050176056c0ba828d05fe07e413741038f3248540b1908c817714b40328083060a099c01485350dbe13ac583408380ca020c21280288173040c0848f6c8107149405c815b02ea0a341478295060a020c17f806515f1020e05d8082851f0194214828e852b0194046426f8e82))) (q (q (ReplayFast.packedGroup 6 0xf601e91a680ff072416940738c9e07cc08b40618546193a02cc78b0f1e02da009c05900fe004c06a869300e6018404382390082096c13c808a80e7035402c807300c31a4c030407381aa1a4c03f8013037e01640a18203017e017c0ea807328120044043937102de0914a06804102f203bc0e7805320de466c045812b0f12152c8eb40d580fe004c0df80590286080c05f80d501f2474c03080ef00a503e607b807f002602fc02f825481ab03dc03f801300b202fc02f80d504aa018206ac07f002606fc02c81430406017c0ea808726e205bc122804101aa092c07c80530986041c08e40f9811606948d840d583aa06fc0a182030022503402f824502de02fc03981790f1e03bc1b680530116035483191b50252074206ac08b04be08bc827407f80b201cc07b806906a601fc035857928b24f9c2d780b501aa1c0c14190a7238e07845f585470f1247aa06ac03d048e09b489c403d848e4662009c05900e6064406a8081007a00fc717810920c2158c009869301f1004e0cb9199234e152401a801317d5065e8cc8131016e152406381ce8213042406a4135818e1e5a095c27902624774174913b06f22e32084c03f1c5e00f409880812812010402c807302121214095813520823f148598549039a2fac5c4801306f200d487d4135807e50240848485026a097c826413580b201cc01e8041007e50247178109090a04ac098825f04e2446c2a482f5039e031c05b412ba1ce097c89c4109807e00f4040804100b2158c0c88109048e09e48734109a38e0b6483a8ff706ae15240278809113e0eb207cd199234e0b1483040d580b2021c253806080e703dc29c80730475016607b805902561d84466405980860354337805901f103560ee8043021243d486b80d5010e01ac13690b281ab03dc0ee810921ea010c2b1819100fe128c0cb823f0286017c07c808b0cc606c487b94510c961bf487c904103ca0352084c0f708a2158c0c881350212194c0f6807f0946065c11f814300be469433181b12352514437e91ab20c244ac33c80d483db11440848043010e01ac131912a826b0774021827903da021c035813483db09e40ee80f700fe128c11f805f28a204d612f914281ab152c06a8286803300640f6824e8033006410c8135238d006612b91d28023004400c426584ca07dc123907484cb41c410f906c84bb087c8cc425b848e46c212bc1f723c1093e10f8247238908be2a481ce815f03dc057421b8a7208ea0e8c54b06ba31da057c0f3015d050e092812b0286093c02f80f703a201cc0b541a383462a120f1c7732305074605f878d03a2050c0d880ef024a027c095824f095634ba0a1c05f01ee02fc117821b037a049404f812b028603dc02f81e3017e0db413080411b41086e07b80bf00be086c12ac78d0ae5086e0958125013e02fc077863f02f206f4717814303aa09540e782df0a96151c836906f043641c212ac1bd024a027c0958143095100ee01d8a82849f013426f424d8cbe00c43c9424ba3b604d48fb40c184e209fc16c400f8182003a024c049001d006e00d800e848b092c0074243849e003a11fc2eb001d069e0d3800e847b0bbc00741038206003a11dc7dd001d07060e0800e846b187c00740b98172003a118c5d3001d08ae388800e84531adc0074203a74a003a028c051001d02de05b800e83d74b9c0074017802e003a0ead2dd001d048e091800e826704cc00740e381c6003a0e9d2ff001d0746118800e83971d0c00740cf819e003a07cc0f9001d071e1aa800e80bf017c00741bf8486003a0dcc1d1001d06d6101800e835b173400741ab8a5e003a0c6c18d001d06a622f800e83430d640074197889e003a0c7c611001d062e2b6800e830b1fec007417f8c92003a0bed07f001d05e6968800e82e7169c007416da7aa003a0afd3c7001d057683b800e82a74e7c007414ba07a003a0a3d37d001d04ee886800e826f4c940074131a5ae003a097c835001d04ae98c800e824b4a6c0074111a44a003a085d305001d040679d800e81ef17c400740f58be6003a079c5d7001d03be3e8800e81cf17dc00740e18a52003a06bc525001d032e3e4800e818f1f5400740bf8c32003a05ac615001d02ce309800e8163183c00740ad8c1a003a052c5db001d027e2ec800e812b0b0c0074001881a10245e08001179501de00785c10b6616ec1ed85c500ed024e08b82050c9d01f6296800e80ef18547d0829480eb1974332879480c30be4007405b8af2026a02acbdd051e2fda029c23f02622b92022c4ad024900de7d0800f801e039a016c02d012645aa011c037003a008c362403784e609f405f402d812601ec7ad402384be09dc7a24021853a097c149400f81e6015415a8037070e008c010800f086607cc476815c801f008c0e58021047600dc00780e1008a0d3c230823d0059008e0108037001e03841c380b500aa0f3403a8195022206ec12e817f004612cc92e83070af205cc3c684db0105008e01b83cd09ce104c003812f0159008601b800f01c2011401186c9080e014c1e6807500423d840bf81b1018d014e01b800f080e1b2407081cb014a030c0808fe4804701141a7803700460f3405a8053032e0682029c3cd006e003c059815d14e60a9c0df80450372077c029813b08ee03d2016c02d0039008e1f88ad3004500b601b800f008a) (ReplayFast.packedGroup 6 0x15c00440598006016413c826d2166085c858405985b2097c8a181f72275015e0ba82b08093002c3dd807d00420124064862b02390126018804715ca1eec07a8205020202d2021c3ed08220d0c3c2941302b6076c36b40218f76007607a818c80171eec05f4009801602040108507001201446e584a90086058400e80210a0e00240f5812f0e16015a021c0511b96008428380090952024c01a80430726090404a81988087008428380090f2a02541a8402180a20084004800b01c2019a010c00b094645dc8ae8009006a010c01082a68087017c8ae8009048a078a010c567230e0e4c0f1400b80160144021400b81060026028803100120a9c04a8e2f14fa086c0058021094e01240e7805901a9008601881d522da08bc82c400b8a0e02fc02f82608013002c03b80ab0012046c0398402801301c400582270012014401880212586073c099878f0ab90086242800b00d2021c02080210039002e01a84a70102002405580bf012a02c40f5812f01a61e340dc80b701b2002c030856722f501de055809500a5019e8b6918322ba0fe482c4051836200d201fc227054d00d601f803100ce08f401a80510f1a00fc018857900cf06540844051806a025400080f5007e014415392010292037c01880ab021205b4075801b0c9d0146004803f0062042201fc09526f6039c2d083bf007e029400d8d6e807f4b0c073898f1a7e00c4055833d036e4dec10985a102de094c08682ed054e00d43c6803e806b01441b180bf01c200d202ac0310156015201ac0f5006200d415381a7029602a2028c067027602fc03b8031015606dc05f833d006a0a9c86c803f00e6014203bc0e11d7e3bf2039c4a701a1019e9bd8067258634fc01880ab067a02fc0db9371094e01463cc8365048100fe01880ab067a048408d842903b100d626c815c80171b24030800a806305e40708031012a00d2018c13700e600c40288942806b00d40ca803f00ee019409b807307de0cbc75f841502bd01de0398035032a083407a807f04d100fe0398035032a083401f807701ea01cc03fc17d029101de14180e904d100fe06380f5012a00fa039c09500e6031c3cc81bd019a0112039c0ab018e04dc126822901f21a9201ac073018e05742d780ab045200d498d4073845201dc063815d0b5e51640d8817700fe1e649aa808711de010403983ef02be0f2414d836725c101ce0558077012a01fc063815d0b5e51640bb80870082502411586c904b201cc0c9407f81ee03cc29c815314ce0b5c0d8855a80ef06f404a807704521f7c0224077837605dc03b80f701e614e403f825080ef16cc03b8124812703cc01b8095094101be03e80be80bb1b2404981888063197c01880c70f2500fe0c6805c805f038c01f806f005e4dea032c06501da03ec0508ba881db019407d8c2881cb027c05a40c9827233ba05bc685059a032417380b70dd503763fc8a5e815701f405540c9859a23ac58f40c5818a473c12391ec8183429c12390a2816f0a441674043837a010c6e540b1a59e0702056c4c7033d02ae07780be814f02ac3df8b4a80bb029c536400d80ba043c006845c813302b411280ad013208dc8f140ad81323e3410c8f98813307bc13780d70113058c0194071812a29f2035c14303ee09d201ec0ed03e2045a000c0ef0001004e00f92a6800702dc01e400182fe01c40d0800126f6019c9b881b6800301c40d09019056e031c065806b00020a9c3c38d2f0d92006c031824902a1000606386c90342006c0bf873d011201c408e80cb011601ac05880ad00a61ac43dd80030af2516490080130eda1e343c481b70b7e073c05b803f0232174404c83f3019203041fe840f0001032638d806300a60adc35880c901ca1b7436781810e25032697e8ebf0db9030646988d5242622340d987aa80d70684a0482a7011201c40db86c9003602c4056817f018e032c3dd808b0bd6018c01f80530d624dc46ef806b018209241cd86cf0eda1c343d340c186364c0436193f10153089c0e7407182fe01c40464075965e08445cc407180e205fc0348089015a406415b80c7019602a492f8169244249b43c380750d860c6c06e80411a5e0cf412040a980e205fc04480ad018e032c3dd86c9003601bc39e82b7000634bc1068dcb032e01040458063023a02a412482d9019251a41c68391051a0f741608083018202dc8d340c9849234bc0ab86c90d62000c12082a1060a0acc160833d05ee106446983dd103a0e3c03a86c3063603242478b5c80e305fc037873d056e1b240638243034238bc00d8013281234bc6e58071016e0104031811d039e046412490eb04be44ea0d0c08d02fd02260bf873d011105fe019903502fd0606214820e82ff34bc022410d877e0432044c01901a607aa042c0f701e60212039c0730126022407641158422083a00ac0151321015602a87bf041103e607c8051067a0cfc92f801b021307d40c0820e80a303e4342862d0c72031c02881a70cb6042407a81a10a0a05fc697820d0229065e034885b010d042607c80c70cb61a1431686390211050e13a807b1f1d04260de83650376031c02880f5034214140bf8d2f05b60422095c20b1755045685b810984b20a6c9e1410781ea052a07cc7370e7202fa05bc0b703ee4672045c08b0345035614f854b022902de10b825c811708540ff81f31739)) (q (ReplayFast.packedGroup 6 0x543cb824d02e6003c021802b0d0a01ac02f8001013203fc37887a5005100463dd80150f2e0934008808d01f2010a008c0150f7600443cb824d011a010c344805680231eec3cb817300be1eec0b98797049a0efc021808d0022005c02b940d01f248ca00ac7bb02e600840118025002a036c001824d017a017c0aa402580e61b04a2040238f7605cc011810700e5008e01087bb02e6003c022824d005a06a43ba80bd059612e4011928b03ce0092016c02100290096142807b0515007600287bb004a00740058015005a00ac06d87bb02e601cc001824d00850056020800f002900960028025003500b63dd810680170384005401b801e1eec089801b005d007e03e8031003d0036006802d009500e6055804e806f02ac01c40358156014a000c079000100ce07d8000806302ac37b402f815601a2016c321000100a60558cc8804f02ac364402381ea141200fc0ab1831006e1058000803302ac19d400d865a0002003c6b31835001600780ab000e001405280630032003400080ab014a027c03a8046803302ac00080f3014a04ac65c400d8002497c961816f054e027411380e1003e016c00d8051001a4cdc0118018803f03cc04f801b00a20134399401b813e015c01940078002001407980a5000e006c1058bb9000200940e980db0402038401f401b800e332c012820e800f000400280a5000e082c0ff8b5d0002001404f80070422011c196820b02de0a9c961800501e602945c68bad02822e1401a801b044d001e002809f000e007c023400780020814003401f8002083c92f87a3000a03cc04f8cb3013a05bc96180310a260a9c00380a3188a399447a8815109a31ac01a80270037038409e80d910fd001e0528b9a800b003c00d820f0036003c0028b9b000202ac92f801f0036001c04a803700a6051c0078205008e00d40b792c3054e331c013c1571996000405185d50bd631146498e650ee20af447a88f7111a1fa412384cd0b52087c2b7401f8156000400d8095001e0014107925f013a0c0c0cd401b800202ac04a8005041607fc108804700360cb404e8b5a803700dc04a8147000a31d400081ff04162d740008211008e05bc15392c304162e340a08b850126089c5d64007800a0254000800f1966082c5d4400581ea001400380d70221001e000801f008e003c0148114800b000400f8037012a011c002802f001e0452002c001000e00dc04a801f008e06b4007811501ea02cc01b925f000a16740f486f90059001e04a80270002007c023801b17d6001c1088cba804f00dc01f401b83f200060078acb015602540008047007605bc57881df00ca006c1f2842715ea497c0128aa3004e0e9c57b402591ca071c27b81d28037029400d8024807702540008047002e00ea000c0ab00ce064404a8aeb01e6016455d820714da07ec54181130462193c0004059830601640338aeb00da02ac0d58af70386064404a8b23156205641538145015e025c32780850131016607a806700b22baa033c20700ce29b2036c1fb1505019e052803703ad000601b8001005e0262032c1fd150500b605587cd067600b2030c0f30205017e0558d2e80bb03cc0b3405b81c205c202ac0ab014d00c60188cba809702ac61a404381561a9201ec031196500ae065867c804702ac19e401f806206d200bc031002e02ac0d38095036a029401b805500a209ac0984019824e008a009c04b01ba2b92007c0f5018e052c11480f50032003c063818d0062004c055801f029e4ff4067926b01a2016a00fc01900be1ad2009c0c7002601cc030401381ea031c072400f818e003c3c28135049a1e4c05582290086062c15c400f818e05cc063800f00de007a007c0f50026003c00c80c7031a00c4061864d210e00ac45481050d35007e0638a7501ea004c0078019018e06343648065007a04fa009c0f500321044063818d00622ce403381cb019e10ec055811f02460fbc43b806500b9003e00980c702e6042c070818f003e0614036807f1196003a036c03100ed007e0638173006201b40c39291210e004c070818f0d9201dc007c0f5018e0634018819d001e007c00c807f02ca11c40248129035e01c2009c0310026006400786b480ff031c12687990cd60112007c0f50062007c063818d029a4a5c30e817b001d00d601a81ba80fb02ac6774009806202ac92d833b0f9a069c06180091e1a03841128fde80ef50141a64073a08610dc3cc40719ede02b478b821d1efd01a65cd82af176d019e06380b880b31eec0a540558002193c04c404f83ae00e2020c0310156018c02a808a807333ec67c87bf1975006601880ba801b01440b5400380720114132808d001a00640ca804f001a011400184290062065401a80690081013e02280f101fa0a0c13480d70425010652f81cd008100e601c8044801b0114001800d00730144046400d80ce099400c8061054e01140418227001a07dc2b490a500d200e486d82d880730064041806100ce09941538227001a07dc2b490a50ace0314116839300b10036022807d238e003416c8357007220ac4058811018201a4027804191de09a201cc35704660882006d1c70072011425a8cbf0082450c8f4833f216e021c111865705760a0c034826901220304264800c80cf0114123821f04f2439c020808e80c3011402fc0310119015e01880ab067a) (q (ReplayFast.packedGroup 3 0xc01a800b0066002400d8017008100260b980170186003c0d48009001a00647f0400b8f7605cc0244007800e000c02a800f001600e2003c00300aa1eec11a80db0135000e3dd8235001e000c09682a680071eec11a800f197605cc010800f01b61eec11a817300e6005c00980c3007a009c01b81191fea001c00f4001800a1eec0b9800f003a00040e28011000605bc00a8cbb0043075c023401582e6017403040038f76041c3dd800f054e000c1138036800705cc06d81c711be1dd4165824d0d8201cc001401180160012000c0050f7608d400e80050f7605cc00a8797049a0004a2080888003001400e80110f76) (ReplayFast.packedGroup 0 0x143dd8107000a1eec11a8001000a1eec0b98007002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32184 : (runProg 6 (evenMask 217) (s32184,get4 s32184 0) p32184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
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
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h16 h20 h44 h62 h72 h80 h84 h92 h99 h103 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32184 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3390,Z7027,(R u1 Z3 1)⟩,⟨(R u16 Z786 16),Z4564,Z7835,(R u16 Z786 16)⟩,⟨(R u29 Z1556 29),Z5427,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6367 u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z182,Z3644,(R Z7311 u99 99),Z182⟩,⟨(R u20 Z1008 20),(R Z4780 u72 72),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u44 Z1820 44),Z5639,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2590 49),(R Z6514 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z369,(R Z3974 u72 72),Z7542,Z369⟩,⟨Z1199,Z4916,Z1199,Z1199⟩,⟨(R u103 Z2027 103),(R (R Z5862 u62 62) u126 126),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2854,Z6702,Z2854,Z2854⟩⟩,⟨⟨Z556,Z4234,(R Z7659 u99 99),Z556⟩,⟨Z1381,Z5120,Z1381,Z1381⟩,⟨(R u44 Z2244 44),Z6108,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z3033 124),Z6844,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3464,Z7103,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4686 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z5471 u62 62) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2493 49),(R Z6406 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z261,Z3727,(R Z7352 u92 92),Z261⟩,⟨Z1109,(R Z4822 u72 72),Z1109,Z1109⟩,⟨Z1856,(R (R Z5691 u62 62) u126 126),Z1856,Z1856⟩,⟨(R u124 Z2668 124),Z6554,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z472,(R Z4030 u72 72),Z7573,Z472⟩,⟨Z1215,(R (R Z4989 u62 62) u126 126),Z1215,Z1215⟩,⟨(R Z2055 u39 39),Z5984,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2872,Z6751,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z577 16),Z4348,(R Z7694 u92 92),(R u16 Z577 16)⟩,⟨Z1414,(R (R Z5155 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u45 Z2299 45),Z6178,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6876,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,(R Z7206 u99 99),(R u65 Z64 65)⟩,⟨(R Z932 u84 84),(R Z4737 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1658 u80 80) u92 92),Z5537,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2516 113),Z6444,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3813,(R Z7501 u92 92),(R Z296 u72 72)⟩,⟨Z1136,(R Z4850 u72 72),Z1136,Z1136⟩,⟨Z1934,(R (R Z5741 u62 62) u126 126),Z1934,Z1934⟩,⟨Z2776,(R Z6592 u99 99),Z2776,Z2776⟩⟩,⟨⟨Z501,Z4102,Z7596,Z501⟩,⟨(R u29 Z1255 29),Z5042,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,Z6020,Z2133,Z2133⟩,⟨Z2891,Z6803,Z2891,Z2891⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4416 u62 62) u126 126),(R Z7729 u92 92),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),Z5224,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z6224,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3274,Z6947,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,(R (R Z7239 u92 92) u99 99),(R u1 Z101 1)⟩,⟨(R u20 Z992 20),(R Z4758 u72 72),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1751,Z5598,Z1751,Z1751⟩,⟨(R u113 Z2551 113),Z6478,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3849,(R Z7519 u92 92),(R u103 Z345 103)⟩,⟨Z1170,(R Z4871 u72 72),Z1170,Z1170⟩,⟨Z1969,Z5782,Z1969,Z1969⟩,⟨(R u103 Z2827 103),Z6660,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z534,Z4168,(R Z7638 u92 92),Z534⟩,⟨Z1329,Z5089,Z1329,Z1329⟩,⟨(R Z2188 u108 108),(R Z6060 u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2975 124),Z6824,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4514,(R Z7770 u99 99),(R u16 Z729 16)⟩,⟨(R u29 Z1501 29),Z5271,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),Z6276,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3324,Z6974,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3413,Z7056,(R u1 Z11 1)⟩,⟨(R u16 Z790 16),(R (R Z4584 u62 62) u126 126),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1566 29),Z5436,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6378,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨(R Z191 u84 84),Z3651,Z7316,(R Z191 u84 84)⟩,⟨Z1042,(R Z4800 u72 72),Z1042,Z1042⟩,⟨Z1824,Z5646,Z1824,Z1824⟩,⟨(R u113 Z2605 113),(R Z6524 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z373 16),(R Z3982 u72 72),Z7552,(R u16 Z373 16)⟩,⟨Z1203,Z4931,Z1203,Z1203⟩,⟨Z2041,Z5954,Z2041,Z2041⟩,⟨Z2859,Z6714,Z2859,Z2859⟩⟩,⟨⟨Z561,(R (R Z4248 u62 62) u126 126),Z7666,Z561⟩,⟨Z1385,Z5131,Z1385,Z1385⟩,⟨(R u44 Z2251 44),Z6122,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u124 Z3079 124),(R Z6848 u99 99),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3475,Z7113,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4702 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1623 16),(R (R Z5479 u62 62) u126 126),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2499 49),Z6412,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z268,Z3733,Z7386,Z268⟩,⟨Z1118,(R Z4827 u72 72),Z1118,Z1118⟩,⟨(R (R Z1865 u99 99) u108 108),Z5701,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u113 Z2708 113),Z6564,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z483,(R (R (R Z4043 u62 62) u72 72) u126 126),(R Z7578 u92 92),Z483⟩,⟨(R u20 Z1219 20),(R (R Z5000 u62 62) u126 126),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u103 Z2061 103),Z5992,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2877,Z6759,Z2877,Z2877⟩⟩,⟨⟨(R u16 Z582 16),Z4356,(R (R Z7700 u92 92) u99 99),(R u16 Z582 16)⟩,⟨Z1419,(R (R Z5163 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u45 Z2306 45),Z6188,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3233,Z6887,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3539,Z7213,(R u65 Z68 65)⟩,⟨(R u20 Z941 20),(R Z4741 u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5549 u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z6454,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z3818,Z7506,Z300⟩,⟨Z1142,(R Z4855 u72 72),Z1142,Z1142⟩,⟨Z1943,Z5749,Z1943,Z1943⟩,⟨(R Z2784 u126 126),Z6606,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z505,(R (R Z4116 u62 62) u126 126),(R Z7604 u99 99),Z505⟩,⟨(R u93 Z1292 93),Z5050,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2151 44),Z6028,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2921 113),Z6808,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4450,(R Z7736 u99 99),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z5245 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z6240,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3296 124),Z6953,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R Z7245 u92 92),(R u65 Z116 65)⟩,⟨(R u20 Z996 20),(R Z4763 u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1759,Z5604,Z1759,Z1759⟩,⟨(R u113 Z2555 113),Z6486,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3861,Z7523,(R u16 Z355 16)⟩,⟨Z1175,(R Z4885 u72 72),Z1175,Z1175⟩,⟨Z1973,(R (R Z5805 u62 62) u126 126),Z1973,Z1973⟩,⟨(R u103 Z2833 103),Z6676,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z539,(R (R Z4182 u62 62) u126 126),(R Z7642 u92 92),Z539⟩,⟨(R Z1355 u92 92),Z5093,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2198 44),(R Z6068 u99 99),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z2988 124),(R Z6829 u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4519,(R Z7782 u99 99),(R Z772 u80 80)⟩,⟨(R u29 Z1506 29),Z5293,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),Z6350,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3333,(R Z6984 u92 92),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3430,Z7085,(R u65 Z20 65)⟩,⟨(R u16 Z794 16),(R (R Z4615 u62 62) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1580 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2482 u108 108),Z6386,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3689,(R Z7332 u92 92),(R u1 Z195 1)⟩,⟨(R u93 Z1077 93),(R Z4806 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1829 44),Z5658,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2626 u99 99),(R Z6534 u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3996 u72 72),Z7559,(R u65 Z434 65)⟩,⟨(R u20 Z1207 20),Z4961,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2045,Z5964,Z2045,Z2045⟩,⟨Z2863,Z6721,Z2863,Z2863⟩⟩,⟨⟨Z565,Z4316,Z7679,Z565⟩,⟨Z1403,Z5138,Z1403,Z1403⟩,⟨(R u44 Z2260 44),(R Z6136 u99 99),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z6853 u99 99),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,Z7131,(R u1 Z38 1)⟩,⟨(R u20 Z895 20),(R (R Z4715 u62 62) u126 126),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1628,(R (R Z5501 u62 62) u126 126),Z1628,Z1628⟩,⟨(R u113 Z2508 113),Z6420,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z282,Z3765,Z7491,Z282⟩,⟨Z1124,(R (R (R Z4836 u62 62) u72 72) u126 126),Z1124,Z1124⟩,⟨(R Z1870 u108 108),(R (R Z5715 u62 62) u126 126),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2734,(R Z6572 u99 99),Z2734,Z2734⟩⟩,⟨⟨Z489,Z4054,(R Z7584 u92 92),Z489⟩,⟨Z1231,(R (R Z5010 u62 62) u126 126),Z1231,Z1231⟩,⟨Z2070,Z6000,Z2070,Z2070⟩,⟨Z2881,Z6793,Z2881,Z2881⟩⟩,⟨⟨Z593,Z4366,(R Z7706 u92 92),Z593⟩,⟨(R u20 Z1430 20),(R (R Z5181 u62 62) u126 126),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2315 109),(R Z6200 u99 99),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3246,(R Z6906 u92 92),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z87,Z3566,Z7221,Z87⟩,⟨Z980,(R (R (R Z4749 u62 62) u72 72) u126 126),Z980,Z980⟩,⟨Z1712,(R (R Z5579 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6462,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3825,Z7510,(R Z323 u39 39)⟩,⟨Z1146,(R Z4861 u72 72),Z1146,Z1146⟩,⟨Z1948,(R (R Z5759 u62 62) u126 126),Z1948,Z1948⟩,⟨Z2796,Z6616,Z2796,Z2796⟩⟩,⟨⟨Z509,Z4130,Z7622,Z509⟩,⟨Z1309,Z5062,Z1309,Z1309⟩,⟨Z2171,Z6036,Z2171,Z2171⟩,⟨(R u113 Z2934 113),Z6813,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z714,Z4470,(R Z7740 u99 99),Z714⟩,⟨(R u93 Z1493 93),(R (R Z5256 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),Z6248,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3307 124),Z6961,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,Z7251,(R u65 Z128 65)⟩,⟨(R u20 Z1000 20),(R Z4769 u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1763,Z5612,Z1763,Z1763⟩,⟨Z2574,(R Z6494 u92 92),Z2574,Z2574⟩⟩,⟨⟨(R u16 Z361 16),Z3880,Z7530,(R u16 Z361 16)⟩,⟨Z1184,(R (R (R Z4892 u62 62) u72 72) u126 126),Z1184,Z1184⟩,⟨(R u103 Z2006 103),(R (R Z5816 u62 62) u126 126),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2842,Z6682,Z2842,Z2842⟩⟩,⟨⟨Z544,Z4194,Z7647,Z544⟩,⟨(R Z1359 u92 92),Z5103,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2231,Z6080,Z2231,Z2231⟩,⟨Z3018,(R Z6834 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u16 Z778 16),Z4536,(R Z7790 u99 99),(R u16 Z778 16)⟩,⟨(R u93 Z1529 93),Z5303,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),Z6356,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3352,(R Z6992 u99 99),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,Z7093,(R u65 Z24 65)⟩,⟨(R u16 Z799 16),(R (R Z4667 u62 62) u126 126),(R u16 Z799 16),(R u16 Z799 16)⟩,⟨(R u93 Z1590 93),Z5460,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6400,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3718,(R Z7343 u92 92),(R u65 Z232 65)⟩,⟨Z1095,(R Z4814 u72 72),Z1095,Z1095⟩,⟨Z1834,(R (R Z5670 u62 62) u126 126),Z1834,Z1834⟩,⟨(R u124 Z2659 124),Z6546,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4012 u72 72),Z7568,(R u65 Z447 65)⟩,⟨Z1211,Z4975,Z1211,Z1211⟩,⟨Z2049,Z5976,Z2049,Z2049⟩,⟨Z2867,Z6730,Z2867,Z2867⟩⟩,⟨⟨Z573,Z4333,(R (R Z7688 u92 92) u99 99),Z573⟩,⟨(R Z1409 u92 92),Z5144,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6150,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),Z6858,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,Z7202,(R u1 Z44 1)⟩,⟨Z927,(R (R Z4732 u62 62) u126 126),Z927,Z927⟩,⟨(R Z1654 u92 92),Z5516,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2512 113),Z6432,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z292,Z3797,Z7496,Z292⟩,⟨Z1132,(R Z4845 u72 72),Z1132,Z1132⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5734,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2763,(R Z6584 u99 99),Z2763,Z2763⟩⟩,⟨⟨Z497,Z4078,(R Z7588 u99 99),Z497⟩,⟨(R (R Z1250 u72 72) u84 84),Z5024,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u109 Z2110 109),Z6012,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2885,(R Z6797 u99 99),Z2885,Z2885⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4402,(R Z7718 u92 92),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1474 29),(R (R Z5192 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z6214,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,Z6913,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3577,Z7230,(R u1 Z91 1)⟩,⟨(R Z986 u84 84),(R Z4754 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1735,Z5588,Z1735,Z1735⟩,⟨(R u49 Z2530 49),Z6473,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3830,(R Z7514 u92 92),(R u103 Z341 103)⟩,⟨Z1155,(R (R (R Z4866 u62 62) u72 72) u126 126),Z1155,Z1155⟩,⟨Z1962,(R (R Z5772 u62 62) u126 126),Z1962,Z1962⟩,⟨(R u103 Z2819 103),Z6628,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z522,Z4148,(R Z7633 u92 92),Z522⟩,⟨Z1322,Z5068,Z1322,Z1322⟩,⟨(R Z2184 u108 108),Z6052,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z2967 u60 60) u62 62),Z6819,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R Z720 u80 80),Z4500,Z7747,(R Z720 u80 80)⟩,⟨(R u93 Z1497 93),Z5263,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),Z6256,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3314 u126 126),Z6966,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3637,Z7307,(R u20 Z160 20)⟩,⟨(R u20 Z1004 20),(R Z4775 u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1789,Z5620,Z1789,Z1789⟩,⟨(R u49 Z2579 49),(R Z6502 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z365,Z3884,(R Z7536 u99 99),Z365⟩,⟨Z1195,Z4904,Z1195,Z1195⟩,⟨(R u103 Z2019 103),(R (R Z5848 u62 62) u126 126),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2849,Z6690,Z2849,Z2849⟩⟩,⟨⟨Z548,Z4215,(R Z7654 u99 99),Z548⟩,⟨Z1369,(R (R Z5113 u62 62) u126 126),Z1369,Z1369⟩,⟨(R (R Z2239 u99 99) u108 108),Z6088,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u124 Z3029 124),(R Z6839 u99 99),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4547 u62 62) u126 126),Z7809,(R u16 Z782 16)⟩,⟨(R Z1552 u126 126),(R (R Z5312 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6362,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3380,(R Z7008 u99 99),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3392,Z7029,(R u1 Z4 1)⟩,⟨(R u16 Z787 16),Z4568,Z7844,(R u16 Z787 16)⟩,⟨(R u29 Z1557 29),Z5432,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2424 109),(R Z6368 u99 99),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3645,Z7312,(R (R Z188 u72 72) u84 84)⟩,⟨(R u20 Z1009 20),(R (R (R Z4782 u62 62) u72 72) u126 126),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1821,(R (R Z5641 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u49 Z2591 49),(R Z6516 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 Z370 16),(R Z3976 u72 72),Z7543,(R u16 Z370 16)⟩,⟨Z1200,(R (R Z4919 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u103 (R Z2028 u99 99) 103),(R (R Z5864 u62 62) u126 126),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2855,Z6704,Z2855,Z2855⟩⟩,⟨⟨Z557,Z4236,Z7661,Z557⟩,⟨Z1382,Z5122,Z1382,Z1382⟩,⟨(R u44 Z2246 44),Z6114,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z3034 124),Z6845,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,Z7106,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4687 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1595 93),Z5474,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2495 49),(R Z6407 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z262,Z3729,(R Z7353 u99 99),Z262⟩,⟨Z1111,(R (R (R Z4824 u62 62) u72 72) u126 126),Z1111,Z1111⟩,⟨Z1857,Z5694,Z1857,Z1857⟩,⟨(R u124 Z2671 124),Z6556,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z475,(R Z4032 u72 72),Z7575,Z475⟩,⟨Z1216,Z4995,Z1216,Z1216⟩,⟨(R u103 Z2057 103),(R Z5986 u92 92),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2873,Z6752,Z2873,Z2873⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4350,(R Z7696 u92 92),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u20 Z1415 20),Z5158,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2300 45),Z6180,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3211,Z6877,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3534,Z7207,(R u65 Z65 65)⟩,⟨(R Z933 u84 84),(R Z4738 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5538,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z6448,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3814,Z7502,(R Z297 u72 72)⟩,⟨Z1137,(R Z4852 u72 72),Z1137,Z1137⟩,⟨Z1936,Z5743,Z1936,Z1936⟩,⟨(R Z2781 u126 126),(R Z6596 u99 99),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z502,Z4104,(R Z7599 u99 99),Z502⟩,⟨(R u93 Z1281 93),(R (R Z5045 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,Z6022,Z2136,Z2136⟩,⟨Z2892,Z6805,Z2892,Z2892⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4422,(R Z7731 u92 92),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z5230,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z6230,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3284,(R Z6948 u92 92),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3593,(R Z7240 u92 92),(R u1 Z103 1)⟩,⟨(R u20 Z993 20),(R Z4759 u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1753,Z5601,Z1753,Z1753⟩,⟨(R u113 Z2552 113),Z6480,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3854,(R Z7520 u92 92),(R u103 Z346 103)⟩,⟨Z1171,(R Z4872 u72 72),Z1171,Z1171⟩,⟨Z1970,(R (R Z5784 u62 62) u126 126),Z1970,Z1970⟩,⟨(R u103 Z2829 103),Z6664,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z535,Z4170,(R Z7639 u92 92),Z535⟩,⟨Z1343,Z5090,Z1343,Z1343⟩,⟨Z2189,Z6062,Z2189,Z2189⟩,⟨(R u124 Z2976 124),Z6825,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z750,Z4515,(R Z7771 u99 99),Z750⟩,⟨(R u29 Z1502 29),(R (R Z5275 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2381 u126 126),Z6280,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3326,Z6976,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,Z7082,(R u1 Z12 1)⟩,⟨(R u16 Z791 16),Z4587,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1567 29),Z5437,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6380,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3671,Z7317,(R (R Z192 u72 72) u84 84)⟩,⟨(R u29 Z1044 29),(R Z4802 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1826 44),(R (R Z5648 u62 62) u126 126),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2612 113),(R Z6528 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z376,(R Z3984 u72 72),Z7554,Z376⟩,⟨Z1204,Z4932,Z1204,Z1204⟩,⟨Z2042,Z5956,Z2042,Z2042⟩,⟨Z2860,Z6717,Z2860,Z2860⟩⟩,⟨⟨Z562,Z4251,Z7673,Z562⟩,⟨Z1386,Z5133,Z1386,Z1386⟩,⟨(R u44 Z2253 44),(R Z6126 u92 92),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z3080 124),(R Z6850 u99 99),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,Z7117,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4703 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1624,(R (R Z5492 u62 62) u126 126),Z1624,Z1624⟩,⟨(R u49 Z2505 49),(R Z6414 u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z269,Z3735,Z7390,Z269⟩,⟨Z1119,(R Z4831 u72 72),Z1119,Z1119⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5703 u62 62) u126 126),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u113 Z2713 113),Z6566,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z485,(R (R (R Z4044 u62 62) u72 72) u126 126),(R (R Z7579 u92 92) u99 99),Z485⟩,⟨(R u20 Z1220 20),Z5002,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u103 Z2062 103),(R Z5994 u99 99),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2878,Z6763,Z2878,Z2878⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R Z4362 u62 62) u126 126),(R (R Z7702 u92 92) u99 99),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u20 Z1421 20),Z5174,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2312 45),(R Z6190 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3234,Z6889,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,Z7215,(R u65 Z69 65)⟩,⟨(R u20 Z945 20),(R Z4745 u72 72),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5566,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z6456,Z2522,Z2522⟩⟩,⟨⟨Z308,Z3821,Z7507,Z308⟩,⟨Z1143,(R (R (R Z4857 u62 62) u72 72) u126 126),Z1143,Z1143⟩,⟨Z1945,(R (R Z5752 u62 62) u126 126),Z1945,Z1945⟩,⟨(R Z2785 u126 126),Z6608,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z506,Z4119,Z7606,Z506⟩,⟨(R u93 Z1293 93),(R (R Z5052 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2152 44),Z6030,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2927 113),(R Z6809 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z671,Z4456,(R Z7737 u99 99),Z671⟩,⟨(R u93 Z1490 93),Z5247,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z6242,Z2329,Z2329⟩,⟨(R u124 Z3297 124),Z6955,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,(R Z7247 u92 92),(R u65 Z117 65)⟩,⟨(R u20 Z997 20),(R Z4764 u72 72),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1760,(R (R Z5606 u62 62) u126 126),Z1760,Z1760⟩,⟨(R u113 Z2556 113),Z6488,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z356,Z3866,Z7525,Z356⟩,⟨Z1180,(R (R (R Z4887 u62 62) u72 72) u126 126),Z1180,Z1180⟩,⟨Z1974,(R (R Z5809 u62 62) u126 126),Z1974,Z1974⟩,⟨Z2835,Z6678,Z2835,Z2835⟩⟩,⟨⟨Z541,(R (R Z4183 u62 62) u126 126),(R Z7643 u99 99),Z541⟩,⟨(R Z1356 u92 92),Z5097,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2199 44),Z6070,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z2997 u126 126),(R (R Z6830 u92 92) u99 99),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z773 u80 80),Z4520,(R Z7784 u99 99),(R Z773 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5296 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),Z6352,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3335,(R Z6986 u92 92),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R Z7086 u99 99),(R u65 Z21 65)⟩,⟨(R u16 Z795 16),(R (R Z4616 u62 62) u126 126),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1581 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6388,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3690,(R Z7334 u99 99),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),(R Z4807 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,(R (R Z5661 u62 62) u126 126),Z1830,Z1830⟩,⟨Z2628,(R Z6536 u99 99),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),(R Z3998 u72 72),Z7562,(R u65 Z440 65)⟩,⟨(R u20 Z1208 20),(R (R Z4964 u62 62) u126 126),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2046,Z5966,Z2046,Z2046⟩,⟨Z2864,(R Z6722 u99 99),Z2864,Z2864⟩⟩,⟨⟨Z568,Z4318,Z7680,Z568⟩,⟨Z1406,Z5139,Z1406,Z1406⟩,⟨(R (R u44 Z2263 44) u60 60),Z6140,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z6854 u99 99),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R Z7139 u99 99),(R u1 Z39 1)⟩,⟨(R u20 Z897 20),(R (R Z4716 u62 62) u126 126),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1641,Z5502,Z1641,Z1641⟩,⟨(R u113 Z2509 113),Z6426,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z283,Z3767,(R Z7492 u99 99),Z283⟩,⟨Z1125,(R Z4837 u72 72),Z1125,Z1125⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5723 u62 62) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2750,(R Z6578 u99 99),Z2750,Z2750⟩⟩,⟨⟨Z491,Z4056,(R Z7585 u92 92),Z491⟩,⟨Z1236,Z5014,Z1236,Z1236⟩,⟨Z2073,Z6006,Z2073,Z2073⟩,⟨Z2882,Z6794,Z2882,Z2882⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4376,(R Z7707 u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1436 u60 60),(R (R Z5185 u62 62) u126 126),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 Z2316 109),Z6204,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3258,Z6909,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R Z7227 u92 92),Z88⟩,⟨(R Z983 u84 84),(R Z4750 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1723,Z5580,Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z6464,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3826,Z7511,(R Z325 u39 39)⟩,⟨Z1147,(R Z4862 u72 72),Z1147,Z1147⟩,⟨Z1950,Z5760,Z1950,Z1950⟩,⟨(R Z2810 u39 39),Z6620,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z510,Z4134,Z7625,Z510⟩,⟨Z1310,Z5064,Z1310,Z1310⟩,⟨Z2179,Z6046,Z2179,Z2179⟩,⟨(R u113 Z2939 113),Z6815,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z715,Z4475,Z7742,Z715⟩,⟨(R u93 Z1494 93),Z5257,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),(R Z6250 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3308 124),(R Z6962 u99 99),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨Z141,Z3632,Z7253,Z141⟩,⟨(R u20 Z1001 20),(R Z4770 u72 72),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1786 u39 39),Z5613,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2575,(R Z6496 u92 92),Z2575,Z2575⟩⟩,⟨⟨(R u16 Z362 16),Z3881,(R Z7531 u99 99),(R u16 Z362 16)⟩,⟨Z1186,(R (R (R Z4896 u62 62) u72 72) u126 126),Z1186,Z1186⟩,⟨(R u103 Z2007 103),(R (R Z5841 u62 62) u126 126),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2843,Z6683,Z2843,Z2843⟩⟩,⟨⟨Z545,Z4210,Z7649,Z545⟩,⟨Z1360,Z5104,Z1360,Z1360⟩,⟨(R (R Z2236 u99 99) u108 108),Z6082,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R Z3023 u60 60),(R Z6836 u92 92),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z779 16),Z4538,(R Z7793 u99 99),(R u16 Z779 16)⟩,⟨(R u93 Z1531 93),(R (R Z5305 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6358 u92 92),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3359,Z6995,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,Z7095,(R u65 Z25 65)⟩,⟨(R u16 Z800 16),(R (R Z4668 u62 62) u126 126),(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u93 Z1591 93),(R (R Z5462 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6401,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R (R Z7344 u92 92) u99 99),(R u65 Z233 65)⟩,⟨Z1098,(R Z4815 u72 72),Z1098,Z1098⟩,⟨(R u44 Z1835 44),Z5675,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2660,Z6548,Z2660,Z2660⟩⟩,⟨⟨Z455,(R Z4016 u72 72),(R Z7569 u99 99),Z455⟩,⟨(R u20 Z1212 20),(R (R Z4977 u62 62) u126 126),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2050,Z5978,Z2050,Z2050⟩,⟨Z2868,Z6743,Z2868,Z2868⟩⟩,⟨⟨(R u44 Z574 44),Z4334,(R Z7689 u92 92),(R u44 Z574 44)⟩,⟨(R Z1410 u92 92),(R (R Z5146 u62 62) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6152,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6862,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3527,Z7203,(R u1 Z45 1)⟩,⟨Z928,(R Z4733 u72 72),Z928,Z928⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z5519 u62 62) u126 126),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2513 113),Z6434,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z293,Z3799,Z7498,Z293⟩,⟨Z1133,(R (R (R Z4847 u62 62) u72 72) u126 126),Z1133,Z1133⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5736 u62 62) u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2764,(R Z6586 u99 99),Z2764,Z2764⟩⟩,⟨⟨Z498,Z4079,Z7591,Z498⟩,⟨(R Z1251 u72 72),(R (R Z5027 u62 62) u126 126),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z2116 109),Z6014,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2886,Z6798,Z2886,Z2886⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4406,(R Z7722 u92 92),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1477 29),Z5217,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z6216,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3264,Z6918,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3585,Z7233,(R u1 Z92 1)⟩,⟨Z988,(R Z4755 u72 72),Z988,Z988⟩,⟨Z1736,Z5592,Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z6474,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3843,(R Z7516 u92 92),(R u103 Z342 103)⟩,⟨Z1158,(R Z4867 u72 72),Z1158,Z1158⟩,⟨Z1963,Z5774,Z1963,Z1963⟩,⟨(R u103 Z2821 103),Z6654,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z525,Z4152,(R (R Z7634 u92 92) u99 99),Z525⟩,⟨Z1323,Z5069,Z1323,Z1323⟩,⟨(R Z2185 u108 108),Z6054,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z6820 u99 99),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4506 u62 62) u126 126),Z7754,(R Z721 u80 80)⟩,⟨(R u93 Z1498 93),Z5264,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z6264,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3318,(R Z6971 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3639,Z7308,(R u20 Z161 20)⟩,⟨(R u20 Z1005 20),(R Z4777 u72 72),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1791 u39 39),(R (R Z5623 u62 62) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2587 49),(R Z6504 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z366,Z3885,(R Z7537 u99 99),Z366⟩,⟨Z1196,Z4908,Z1196,Z1196⟩,⟨(R u103 (R Z2024 u99 99) 103),(R (R Z5852 u62 62) u126 126),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2851,Z6692,Z2851,Z2851⟩⟩,⟨⟨Z550,Z4220,(R Z7655 u99 99),Z550⟩,⟨Z1370,Z5116,Z1370,Z1370⟩,⟨(R (R Z2240 u99 99) u108 108),Z6090,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u124 Z3030 124),Z6840,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4548 u62 62) u126 126),Z7810,(R u16 Z783 16)⟩,⟨Z1553,Z5420,Z1553,Z1553⟩,⟨(R u109 Z2420 109),Z6364,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3382,Z7010,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3395,Z7039,(R u1 Z5 1)⟩,⟨(R u16 Z788 16),(R (R Z4582 u62 62) u126 126),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 Z1564 29),Z5433,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z6370,Z2435,Z2435⟩⟩,⟨⟨(R Z189 u72 72),Z3647,Z7314,(R Z189 u72 72)⟩,⟨(R u20 Z1014 20),(R Z4783 u72 72),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1822,Z5643,Z1822,Z1822⟩,⟨(R u113 Z2602 113),(R Z6518 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z371 16),(R Z3978 u72 72),Z7544,(R u16 Z371 16)⟩,⟨Z1201,Z4922,Z1201,Z1201⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5868 u62 62) u126 126),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2856,Z6708,Z2856,Z2856⟩⟩,⟨⟨Z559,(R (R Z4246 u62 62) u126 126),Z7662,Z559⟩,⟨Z1383,(R (R Z5125 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u44 Z2247 44),Z6118,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z3035 124),Z6846,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3469,(R Z7107 u92 92),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4688 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1604,Z5476,Z1604,Z1604⟩,⟨(R u49 Z2496 49),(R Z6408 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z263,Z3730,Z7356,Z263⟩,⟨Z1114,(R Z4825 u72 72),Z1114,Z1114⟩,⟨Z1860,(R (R Z5696 u62 62) u126 126),Z1860,Z1860⟩,⟨(R Z2677 u84 84),Z6560,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z478,(R Z4036 u72 72),Z7576,Z478⟩,⟨Z1217,Z4996,Z1217,Z1217⟩,⟨(R u103 Z2058 103),(R Z5988 u92 92),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2875,(R Z6753 u92 92),Z2875,Z2875⟩⟩,⟨⟨(R u44 Z580 44),Z4352,(R (R Z7697 u92 92) u99 99),(R u44 Z580 44)⟩,⟨Z1416,Z5160,Z1416,Z1416⟩,⟨(R u45 Z2303 45),Z6184,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3216,Z6880,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,Z7209,(R u65 Z66 65)⟩,⟨Z934,(R Z4739 u72 72),Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5540 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6450 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z298,Z3816,(R Z7503 u99 99),Z298⟩,⟨Z1140,(R Z4853 u72 72),Z1140,Z1140⟩,⟨Z1937,(R (R Z5745 u62 62) u126 126),Z1937,Z1937⟩,⟨(R Z2782 u126 126),(R Z6597 u99 99),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z503,(R (R Z4114 u62 62) u126 126),(R Z7600 u99 99),Z503⟩,⟨(R u93 Z1286 93),Z5047,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2138 44),Z6024,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2893,Z6806,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4426,(R Z7733 u99 99),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z5233 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z6232,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3290 u60 60) u62 62),(R Z6950 u99 99),(R (R Z3290 u60 60) u62 62),(R (R Z3290 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3594,(R Z7242 u92 92),(R u1 Z104 1)⟩,⟨(R u20 Z994 20),(R Z4761 u72 72),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1756,Z5602,Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z6482,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3855,(R Z7521 u92 92),(R Z347 u72 72)⟩,⟨Z1172,(R (R (R Z4874 u62 62) u72 72) u126 126),Z1172,Z1172⟩,⟨Z1971,Z5785,Z1971,Z1971⟩,⟨(R u103 Z2830 103),Z6668,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z536,Z4172,(R Z7640 u92 92),Z536⟩,⟨Z1353,Z5091,Z1353,Z1353⟩,⟨(R u44 Z2196 44),Z6064,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u124 Z2986 124),Z6826,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z767,Z4516,(R Z7773 u99 99),Z767⟩,⟨(R u29 Z1503 29),Z5280,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2383 45),Z6282,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3327,Z6977,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3422,Z7083,(R u1 Z18 1)⟩,⟨(R u16 Z792 16),Z4604,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1568 29),Z5438,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2469,Z6382,Z2469,Z2469⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3672,Z7318,(R (R Z193 u72 72) u84 84)⟩,⟨(R u93 Z1070 93),(R Z4803 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1827 44),(R (R Z5652 u62 62) u126 126),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2614 113),(R Z6530 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,(R Z3990 u72 72),Z7555,Z406⟩,⟨Z1205,Z4933,Z1205,Z1205⟩,⟨Z2043,Z5958,Z2043,Z2043⟩,⟨Z2861,Z6719,Z2861,Z2861⟩⟩,⟨⟨Z563,Z4252,Z7674,Z563⟩,⟨Z1400,(R (R Z5136 u62 62) u126 126),Z1400,Z1400⟩,⟨(R u44 Z2255 44),(R Z6128 u92 92),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 Z3083 124),(R Z6851 u99 99),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨Z35,Z3496,(R Z7127 u92 92),Z35⟩,⟨Z883,(R (R Z4704 u62 62) u126 126),Z883,Z883⟩,⟨(R u16 Z1625 16),(R (R Z5497 u62 62) u126 126),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2506 113),(R Z6416 u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z270,Z3756,Z7489,Z270⟩,⟨Z1121,(R Z4833 u72 72),Z1121,Z1121⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5707 u62 62) u126 126),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u113 Z2720 113),Z6568,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z486,(R Z4048 u72 72),(R Z7582 u92 92),Z486⟩,⟨Z1221,Z5007,Z1221,Z1221⟩,⟨(R u103 Z2064 103),(R Z5996 u99 99),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2879,Z6769,Z2879,Z2879⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z4363 u62 62) u126 126),(R (R Z7703 u92 92) u99 99),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u20 Z1424 20),(R (R Z5176 u62 62) u126 126),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2313 109),(R Z6192 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3235,Z6893,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,(R Z7218 u99 99),(R u65 Z70 65)⟩,⟨Z962,(R Z4746 u72 72),Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5575 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6458 u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z321,Z3823,Z7508,Z321⟩,⟨Z1144,(R Z4858 u72 72),Z1144,Z1144⟩,⟨Z1946,Z5754,Z1946,Z1946⟩,⟨(R Z2786 u126 126),Z6610,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z507,Z4122,Z7611,Z507⟩,⟨Z1304,(R (R Z5056 u62 62) u126 126),Z1304,Z1304⟩,⟨Z2156,Z6032,Z2156,Z2156⟩,⟨(R u113 Z2928 113),Z6810,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4462 u62 62) u126 126),(R Z7738 u99 99),(R u16 Z682 16)⟩,⟨(R u93 Z1491 93),Z5252,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z6244,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3299,Z6959,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3617,(R Z7248 u99 99),(R u65 Z125 65)⟩,⟨(R u20 Z998 20),(R (R (R Z4766 u62 62) u72 72) u126 126),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1761,Z5607,Z1761,Z1761⟩,⟨(R u113 Z2557 113),Z6490,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z357,Z3868,Z7528,Z357⟩,⟨Z1181,(R Z4889 u72 72),Z1181,Z1181⟩,⟨Z1975,Z5810,Z1975,Z1975⟩,⟨Z2840,Z6680,Z2840,Z2840⟩⟩,⟨⟨Z542,(R (R Z4184 u62 62) u126 126),Z7644,Z542⟩,⟨(R Z1357 u92 92),Z5098,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2209,Z6072,Z2209,Z2209⟩,⟨Z2999,(R Z6831 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R Z774 u80 80),Z4526,(R Z7785 u99 99),(R Z774 u80 80)⟩,⟨(R u93 Z1527 93),Z5298,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z6353,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3339,(R Z6987 u92 92),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,Z7087,(R u65 Z22 65)⟩,⟨(R u16 Z796 16),Z4652,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1582 93),Z5455,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6392,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3691,Z7335,(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),(R Z4809 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1832 44),Z5666,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u20 Z2647 20),Z6538,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4006 u72 72),Z7565,(R u65 Z441 65)⟩,⟨Z1209,Z4968,Z1209,Z1209⟩,⟨Z2047,Z5968,Z2047,Z2047⟩,⟨Z2865,Z6723,Z2865,Z2865⟩⟩,⟨⟨(R u44 Z569 44),Z4322,Z7684,(R u44 Z569 44)⟩,⟨(R Z1407 u92 92),Z5141,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u44 Z2264 44),Z6146,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z6855 u99 99),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,Z7165,(R u1 Z40 1)⟩,⟨Z908,(R (R Z4730 u62 62) u126 126),Z908,Z908⟩,⟨Z1647,(R (R Z5504 u62 62) u126 126),Z1647,Z1647⟩,⟨(R u113 Z2510 113),Z6428,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z290,Z3793,Z7493,Z290⟩,⟨Z1127,(R Z4840 u72 72),Z1127,Z1127⟩,⟨(R u109 Z1905 109),Z5732,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,(R Z6580 u99 99),Z2757,Z2757⟩⟩,⟨⟨Z492,Z4066,(R Z7586 u92 92),Z492⟩,⟨Z1242,Z5015,Z1242,Z1242⟩,⟨(R Z2082 u72 72),Z6008,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2883,(R Z6795 u92 92),Z2883,Z2883⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4378,(R Z7709 u92 92),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1470 29),Z5186,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),Z6210,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3260,Z6911,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3574,Z7228,(R u1 Z89 1)⟩,⟨(R Z984 u84 84),(R Z4751 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1733,(R (R Z5582 u62 62) u126 126),Z1733,Z1733⟩,⟨(R u49 Z2527 49),Z6470,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3827,(R Z7512 u92 92),(R Z326 u39 39)⟩,⟨Z1148,(R Z4863 u72 72),Z1148,Z1148⟩,⟨Z1951,Z5768,Z1951,Z1951⟩,⟨(R u103 Z2816 103),Z6624,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z511,Z4146,Z7629,Z511⟩,⟨Z1315,Z5066,Z1315,Z1315⟩,⟨Z2182,Z6048,Z2182,Z2182⟩,⟨Z2942,Z6817,Z2942,Z2942⟩⟩,⟨⟨(R Z718 u80 80),Z4488,Z7743,(R Z718 u80 80)⟩,⟨(R u93 Z1495 93),Z5259,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),(R Z6252 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3309 124),Z6963,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3633,(R Z7259 u99 99),(R u20 Z158 20)⟩,⟨(R u20 Z1002 20),(R Z4772 u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1787 u39 39),(R (R Z5615 u62 62) u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2576 49),(R (R Z6498 u92 92) u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z363,Z3882,(R Z7533 u99 99),Z363⟩,⟨Z1190,(R (R (R Z4899 u62 62) u72 72) u126 126),Z1190,Z1190⟩,⟨(R u103 Z2012 103),(R (R Z5845 u62 62) u126 126),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2844,Z6684,Z2844,Z2844⟩⟩,⟨⟨Z546,Z4211,Z7651,Z546⟩,⟨Z1363,Z5106,Z1363,Z1363⟩,⟨(R (R Z2237 u99 99) u108 108),Z6084,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u124 Z3026 124),(R Z6837 u92 92),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4539,(R Z7795 u99 99),(R u16 Z780 16)⟩,⟨(R u93 Z1532 93),Z5306,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2411 109),(R Z6359 u92 92),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3373,Z6996,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,Z7097,(R u65 Z26 65)⟩,⟨(R u16 Z802 16),Z4672,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u93 Z1592 93),Z5464,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),Z6402,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3725,(R Z7350 u92 92),Z244⟩,⟨Z1107,(R Z4817 u72 72),Z1107,Z1107⟩,⟨(R u44 Z1836 44),(R (R Z5678 u62 62) u126 126),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u124 Z2662 124),Z6550,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z459,(R Z4024 u72 72),Z7570,Z459⟩,⟨(R u20 Z1213 20),Z4981,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R Z2052 u39 39),Z5980,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2869,Z6748,Z2869,Z2869⟩⟩,⟨⟨(R u44 Z575 44),Z4336,(R Z7691 u92 92),(R u44 Z575 44)⟩,⟨(R Z1411 u92 92),Z5147,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6154,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6869,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R Z7204 u92 92),(R u65 Z62 65)⟩,⟨(R Z930 u84 84),(R Z4734 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1656 u80 80),Z5526,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2514 113),Z6436,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3810,Z7499,(R Z294 u72 72)⟩,⟨Z1134,(R Z4848 u72 72),Z1134,Z1134⟩,⟨Z1924,Z5738,Z1924,Z1924⟩,⟨Z2772,(R Z6588 u99 99),Z2772,Z2772⟩⟩,⟨⟨Z499,Z4080,Z7592,Z499⟩,⟨(R (R Z1252 u72 72) u84 84),Z5037,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u109 Z2121 109),Z6016,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2887,Z6800,Z2887,Z2887⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z4414 u62 62) u126 126),(R Z7725 u92 92),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1483 29),Z5218,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),Z6218,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3272,Z6927,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3587,Z7235,(R u1 Z99 1)⟩,⟨(R u20 Z990 20),(R Z4756 u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1737,Z5593,Z1737,Z1737⟩,⟨(R u113 Z2549 113),Z6475,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z343,Z3847,(R Z7517 u92 92),Z343⟩,⟨Z1167,(R Z4869 u72 72),Z1167,Z1167⟩,⟨Z1966,(R (R Z5777 u62 62) u126 126),Z1966,Z1966⟩,⟨Z2822,Z6656,Z2822,Z2822⟩⟩,⟨⟨Z531,Z4162,(R Z7635 u92 92),Z531⟩,⟨Z1327,(R (R Z5071 u62 62) u126 126),Z1327,Z1327⟩,⟨(R Z2186 u108 108),Z6056,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2970 u60 60),Z6821,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z722,(R (R Z4507 u62 62) u126 126),Z7757,Z722⟩,⟨(R u93 Z1499 93),(R (R Z5266 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2360 109),Z6272,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3319,Z6972,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z163,Z3641,(R Z7309 u92 92),Z163⟩,⟨(R u20 Z1006 20),(R Z4778 u72 72),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1818,Z5633,Z1818,Z1818⟩,⟨(R u49 Z2588 49),(R Z6510 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3886,(R Z7538 u99 99),(R u16 Z367 16)⟩,⟨Z1197,Z4910,Z1197,Z1197⟩,⟨(R u103 (R Z2025 u99 99) 103),(R (R Z5855 u62 62) u126 126),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2852,Z6694,Z2852,Z2852⟩⟩,⟨⟨Z551,Z4230,(R Z7657 u99 99),Z551⟩,⟨Z1375,Z5117,Z1375,Z1375⟩,⟨(R Z2241 u99 99),Z6098,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u124 Z3031 124),Z6842,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z784 16),Z4551,Z7811,(R u16 Z784 16)⟩,⟨(R u29 Z1554 29),Z5422,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),(R Z6365 u99 99),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3385,Z7011,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3399,Z7054,(R u1 Z9 1)⟩,⟨(R u16 Z789 16),(R (R Z4583 u62 62) u126 126),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1565 29),Z5434,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u44 Z2452 44),Z6372,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3649,Z7315,(R (R Z190 u72 72) u84 84)⟩,⟨(R u20 Z1015 20),(R Z4799 u72 72),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u44 Z1823 44),(R (R Z5645 u62 62) u126 126),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2603 113),(R Z6520 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z372,(R Z3980 u72 72),Z7545,Z372⟩,⟨(R u20 Z1202 20),Z4926,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2030,(R (R Z5871 u62 62) u126 126),Z2030,Z2030⟩,⟨Z2857,Z6713,Z2857,Z2857⟩⟩,⟨⟨Z560,(R (R Z4247 u62 62) u126 126),Z7665,Z560⟩,⟨Z1384,Z5129,Z1384,Z1384⟩,⟨(R u44 Z2249 44),Z6120,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3051,Z6847,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3471,Z7110,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4692,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5477,Z1606,Z1606⟩,⟨(R u49 Z2498 49),Z6410,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z267,Z3732,(R Z7364 u99 99),Z267⟩,⟨Z1116,(R Z4826 u72 72),Z1116,Z1116⟩,⟨Z1863,(R (R Z5700 u62 62) u126 126),Z1863,Z1863⟩,⟨(R u49 Z2682 49),Z6562,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z482,(R (R (R Z4042 u62 62) u72 72) u126 126),Z7577,Z482⟩,⟨(R u20 Z1218 20),Z4997,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 Z2059 103),Z5990,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2876,Z6758,Z2876,Z2876⟩⟩,⟨⟨(R u44 Z581 44),Z4354,(R (R Z7699 u92 92) u99 99),(R u44 Z581 44)⟩,⟨(R u20 Z1418 20),Z5161,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2305 45),Z6186,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3232,Z6882,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3538,Z7212,(R u65 Z67 65)⟩,⟨Z936,(R Z4740 u72 72),Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5544,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6452 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3817,Z7504,(R Z299 u72 72)⟩,⟨Z1141,(R Z4854 u72 72),Z1141,Z1141⟩,⟨Z1940,(R (R Z5748 u62 62) u126 126),Z1940,Z1940⟩,⟨Z2783,(R Z6600 u99 99),Z2783,Z2783⟩⟩,⟨⟨Z504,(R (R Z4115 u62 62) u126 126),(R Z7601 u99 99),Z504⟩,⟨(R u93 Z1287 93),(R (R Z5049 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2150 44),Z6026,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u49 Z2895 49),(R Z6807 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4448,(R Z7735 u99 99),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),Z5242,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z6238,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3295 124),Z6951,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R Z7243 u92 92),(R u65 Z115 65)⟩,⟨(R u20 Z995 20),(R Z4762 u72 72),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1757,Z5603,Z1757,Z1757⟩,⟨(R u113 Z2554 113),Z6484,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z354,Z3856,(R Z7522 u99 99),Z354⟩,⟨Z1173,(R Z4875 u72 72),Z1173,Z1173⟩,⟨Z1972,(R (R Z5788 u62 62) u126 126),Z1972,Z1972⟩,⟨(R u103 Z2832 103),Z6672,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z537,Z4176,(R Z7641 u92 92),Z537⟩,⟨(R Z1354 u92 92),Z5092,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2197 44),(R Z6066 u99 99),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z2987 124),Z6828,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4518,(R Z7775 u99 99),(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5283 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),Z6284,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3328,(R Z6982 u92 92),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3427,(R Z7084 u92 92),(R u65 Z19 65)⟩,⟨(R u16 Z793 16),Z4608,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1569 29),Z5439,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2475,Z6384,Z2475,Z2475⟩⟩,⟨⟨Z194,Z3679,Z7320,Z194⟩,⟨(R u93 Z1076 93),(R Z4804 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,Z5657,Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R Z6532 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3994 u72 72),Z7556,(R u1 Z408 1)⟩,⟨(R u20 Z1206 20),(R (R Z4935 u62 62) u126 126),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2044,Z5962,Z2044,Z2044⟩,⟨Z2862,(R Z6720 u92 92),Z2862,Z2862⟩⟩,⟨⟨Z564,Z4314,Z7677,Z564⟩,⟨Z1402,Z5137,Z1402,Z1402⟩,⟨(R u44 Z2257 44),Z6132,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u124 Z3089 124),(R Z6852 u99 99),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R Z7128 u99 99),(R u1 Z36 1)⟩,⟨(R u20 Z894 20),(R (R Z4714 u62 62) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u16 Z1626 16),Z5499,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2507 113),Z6418,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z281,Z3763,(R Z7490 u92 92),Z281⟩,⟨Z1122,(R Z4834 u72 72),Z1122,Z1122⟩,⟨(R (R Z1869 u99 99) u108 108),Z5712,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2731,(R Z6569 u99 99),Z2731,Z2731⟩⟩,⟨⟨Z488,Z4052,(R Z7583 u92 92),Z488⟩,⟨Z1229,Z5008,Z1229,Z1229⟩,⟨Z2067,Z5998,Z2067,Z2067⟩,⟨Z2880,(R Z6770 u99 99),Z2880,Z2880⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4364 u62 62) u126 126),(R (R Z7704 u92 92) u99 99),(R u44 Z585 44)⟩,⟨(R u20 Z1427 20),Z5178,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2314 109),(R Z6198 u99 99),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3237,Z6896,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,Z7219,(R u65 Z71 65)⟩,⟨Z979,(R Z4747 u72 72),Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5577,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6460 u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3824,Z7509,(R Z322 u39 39)⟩,⟨Z1145,(R Z4859 u72 72),Z1145,Z1145⟩,⟨Z1947,Z5757,Z1947,Z1947⟩,⟨Z2787,Z6612,Z2787,Z2787⟩⟩,⟨⟨Z508,Z4124,Z7618,Z508⟩,⟨Z1307,Z5058,Z1307,Z1307⟩,⟨Z2170,Z6034,Z2170,Z2170⟩,⟨(R u113 Z2933 113),Z6812,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z696,(R (R Z4464 u62 62) u126 126),(R Z7739 u99 99),Z696⟩,⟨(R u93 Z1492 93),Z5253,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z6246,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3300,(R Z6960 u92 92),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,Z7249,(R u65 Z126 65)⟩,⟨(R u20 Z999 20),(R Z4767 u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1762,Z5610,Z1762,Z1762⟩,⟨(R u113 Z2558 113),Z6492,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3875,Z7529,(R u16 Z358 16)⟩,⟨Z1183,(R Z4890 u72 72),Z1183,Z1183⟩,⟨Z1976,(R (R Z5812 u62 62) u126 126),Z1976,Z1976⟩,⟨Z2841,Z6681,Z2841,Z2841⟩⟩,⟨⟨Z543,Z4187,Z7646,Z543⟩,⟨Z1358,(R (R Z5100 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2215,Z6078,Z2215,Z2215⟩,⟨Z3017,(R Z6833 u92 92),Z3017,Z3017⟩⟩,⟨⟨Z776,Z4534,(R Z7789 u99 99),Z776⟩,⟨(R u93 Z1528 93),(R (R Z5301 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2398 45),Z6354,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3351,(R Z6991 u92 92),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,Z7089,(R u65 Z23 65)⟩,⟨(R u16 Z797 16),(R (R Z4666 u62 62) u126 126),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1583 93),Z5459,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2485 u80 80),Z6397,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3696,Z7341,(R u65 Z227 65)⟩,⟨Z1091,(R (R (R Z4811 u62 62) u72 72) u126 126),Z1091,Z1091⟩,⟨(R u44 Z1833 44),Z5667,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2649 u60 60),Z6540,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4008 u72 72),(R Z7567 u92 92),(R u65 Z446 65)⟩,⟨Z1210,Z4974,Z1210,Z1210⟩,⟨Z2048,Z5974,Z2048,Z2048⟩,⟨Z2866,Z6726,Z2866,Z2866⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4326,Z7686,(R u44 (R u16 Z572 16) 44)⟩,⟨(R Z1408 u92 92),Z5143,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6148,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z6857,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3510,Z7169,(R u1 Z42 1)⟩,⟨Z926,(R (R Z4731 u62 62) u126 126),Z926,Z926⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z5508 u62 62) u126 126),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2511 113),Z6430,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z291,Z3794,Z7495,Z291⟩,⟨Z1131,(R Z4843 u72 72),Z1131,Z1131⟩,⟨(R u109 Z1906 109),Z5733,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2759 u62 62),(R Z6582 u99 99),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z496,Z4074,(R Z7587 u92 92),Z496⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5019 u62 62) u126 126),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u45 Z2084 45),Z6010,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2884,Z6796,Z2884,Z2884⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4379,(R Z7711 u92 92),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1473 29),(R (R Z5188 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z6212,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3261,Z6912,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R Z7229 u99 99),(R u1 Z90 1)⟩,⟨(R Z985 u84 84),(R Z4753 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1734,(R (R Z5586 u62 62) u126 126),Z1734,Z1734⟩,⟨(R u49 Z2528 49),Z6472,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z340,Z3829,(R (R Z7513 u92 92) u99 99),Z340⟩,⟨Z1154,(R Z4864 u72 72),Z1154,Z1154⟩,⟨Z1954,Z5770,Z1954,Z1954⟩,⟨Z2817,Z6626,Z2817,Z2817⟩⟩,⟨⟨Z512,Z4147,Z7631,Z512⟩,⟨Z1321,Z5067,Z1321,Z1321⟩,⟨(R Z2183 u108 108),Z6050,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2946,(R Z6818 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z719 u80 80),Z4492,Z7745,(R Z719 u80 80)⟩,⟨(R u93 Z1496 93),Z5261,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),Z6254,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3310,Z6965,Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z159,Z3635,Z7285,Z159⟩,⟨(R u20 Z1003 20),(R Z4773 u72 72),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1788 u39 39),Z5618,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2578 49),(R (R Z6500 u92 92) u99 99),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3883,(R Z7534 u99 99),(R u16 Z364 16)⟩,⟨Z1193,(R (R (R Z4903 u62 62) u72 72) u126 126),Z1193,Z1193⟩,⟨(R u103 Z2013 103),Z5846,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2846,Z6688,Z2846,Z2846⟩⟩,⟨⟨Z547,Z4212,(R Z7652 u99 99),Z547⟩,⟨Z1368,Z5110,Z1368,Z1368⟩,⟨(R Z2238 u108 108),Z6086,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3028 124),(R Z6838 u92 92),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4546 u62 62) u126 126),Z7803,(R u16 Z781 16)⟩,⟨(R u93 Z1534 93),(R (R Z5308 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),(R Z6360 u92 92),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3375,(R Z7003 u99 99),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,(R Z7098 u99 99),(R u65 Z27 65)⟩,⟨(R u16 Z803 16),Z4680,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u93 Z1593 93),Z5466,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2492 49),Z6404,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z247,Z3726,(R Z7351 u92 92),Z247⟩,⟨Z1108,(R Z4821 u72 72),Z1108,Z1108⟩,⟨(R u44 Z1838 44),Z5688,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u124 Z2665 124),Z6552,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z471,(R Z4028 u72 72),Z7572,Z471⟩,⟨(R u20 Z1214 20),Z4984,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z2053 u39 39),Z5982,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2871,Z6750,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z576 16),Z4346,(R Z7692 u92 92),(R u16 Z576 16)⟩,⟨Z1412,Z5150,Z1412,Z1412⟩,⟨(R u45 Z2297 45),Z6156,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6873,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3530,Z7205,(R u65 Z63 65)⟩,⟨(R Z931 u84 84),(R Z4736 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z5530 u62 62) u126 126),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2515 113),Z6440,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3811,Z7500,(R Z295 u72 72)⟩,⟨Z1135,(R Z4849 u72 72),Z1135,Z1135⟩,⟨Z1925,Z5739,Z1925,Z1925⟩,⟨Z2773,(R Z6590 u99 99),Z2773,Z2773⟩⟩,⟨⟨Z500,Z4083,Z7593,Z500⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5040 u62 62) u126 126),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 Z2122 109),Z6018,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2890,Z6801,Z2890,Z2890⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4415 u62 62) u126 126),(R Z7726 u92 92),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z5220 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z6220,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3273,Z6946,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,(R Z7238 u92 92),(R u1 Z100 1)⟩,⟨(R u20 Z991 20),(R Z4757 u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1749,(R (R Z5596 u62 62) u126 126),Z1749,Z1749⟩,⟨(R u113 Z2550 113),Z6476,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3848,(R Z7518 u92 92),(R u103 Z344 103)⟩,⟨Z1169,(R Z4870 u72 72),Z1169,Z1169⟩,⟨Z1967,(R (R Z5781 u62 62) u126 126),Z1967,Z1967⟩,⟨(R u103 Z2823 103),Z6658,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z533,Z4164,(R Z7637 u92 92),Z533⟩,⟨Z1328,Z5072,Z1328,Z1328⟩,⟨Z2187,(R Z6058 u92 92),Z2187,Z2187⟩,⟨(R (R Z2972 u60 60) u62 62),Z6823,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z724,(R (R Z4508 u62 62) u126 126),Z7761,Z724⟩,⟨Z1500,Z5267,Z1500,Z1500⟩,⟨(R u109 Z2362 109),Z6274,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3320,(R Z6973 u99 99),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z176,Z3642,Z7310,Z176⟩,⟨(R u20 Z1007 20),(R Z4779 u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1819,(R (R Z5636 u62 62) u126 126),Z1819,Z1819⟩,⟨(R u49 Z2589 49),(R Z6512 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3892,Z7540,(R u16 Z368 16)⟩,⟨Z1198,Z4911,Z1198,Z1198⟩,⟨(R u103 (R Z2026 u99 99) 103),(R (R Z5858 u62 62) u126 126),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2853,Z6696,Z2853,Z2853⟩⟩,⟨⟨Z555,Z4232,(R Z7658 u99 99),Z555⟩,⟨Z1380,Z5118,Z1380,Z1380⟩,⟨(R u44 Z2243 44),Z6100,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3032 124),Z6843,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z785 16),Z4556,Z7816,(R u16 Z785 16)⟩,⟨(R u29 Z1555 29),Z5426,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6366 u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3386,Z7012,Z3386,Z3386⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32184 ok32184)
