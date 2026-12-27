import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s19464 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131952938975276) (lf 90117) (lf 90117)) (node (lf 126456052433063) (lf 14496235568) (lf 126456052433063) (lf 126456052433063)) (lf 13624729743) (lf 16443662549)) (node (node (lf 7453250302387237781643) (lf 8265105231896812109908) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362477615) (lf 882806686598234160) (lf 4362477615) (lf 4362477615)) (lf 119311441649815) (lf 3424565)) (node (node (lf 14161207443) (lf 91269867372582) (lf 14161207443) (lf 14161207443)) (lf 3825655833) (lf 15101321431) (lf 86871082516496)) (node (node (lf 31337759301653) (lf 140746884644876) (lf 31337759301653) (lf 31337759301653)) (lf 117111478853765) (lf 9076870068535266164902) (lf 95667980976156))) (node (node (node (lf 13221568645) (lf 1425454) (lf 13221568645) (lf 13221568645)) (node (lf 7046832165) (lf 129755526299716) (lf 7046832165) (lf 7046832165)) (lf 925713) (lf 135805122822326)) (node (node (lf 774704907479523466) (lf 738675560167014408) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16308936883) (lf 8560262135479863541828) (lf 16308936883) (lf 16308936883)) (lf 53332287234073) (lf 3227975)) (node (node (lf 117108525670547) (lf 1044943975603830854) (lf 117108525670547) (lf 117108525670547)) (lf 516139) (lf 1153045214564942040) (lf 98965710602256)) (node (node (lf 119307280490633) (lf 9932505108) (lf 119307280490633) (lf 119307280490633)) (lf 15503909063) (lf 16040943819) (lf 117658213859356))) (node (node (node (lf 9597689991) (lf 116560447045686) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238059478307651620) (lf 135255768875116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 102762974726248130400632900) (lf 3162371)) (node (node (lf 96217938911371) (lf 1107970729880502284) (lf 96217938911371) (lf 96217938911371)) (lf 134702591025301) (lf 1008925627905540248) (lf 3490145)) (node (node (lf 7822230220957683957892) (lf 135249057988616) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4094009373) (lf 7047258181) (lf 123154966773776)) (node (node (lf 85837127663780156267462668) (lf 107762206408726) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 4899512329) (lf 16175194343) (lf 100066161770526))) (node (node (node (lf 84122371432581) (lf 8855446067257749012544) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026184060967) (lf 7969876235535350530084) (lf 61026184060967) (lf 61026184060967)) (lf 8117540287063797563540) (lf 3424537)) (node (node (lf 1140957193) (lf 11141079078) (lf 1140957193) (lf 1140957193)) (lf 135802102669463) (lf 999920077649821850) (lf 3449251)) (node (node (lf 118209782161559) (lf 8560172030501967134728) (lf 118209782161559) (lf 118209782161559)) (lf 11806208975238779568176) (lf 7986815079) (lf 7896107267041817853976)) (node (node (lf 8191210140077751713934) (lf 118758262374436) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 128107668906121) (lf 141303419363561) (lf 8264925065921484406828)))) (node (node (node (node (lf 1204357) (lf 100067235512366) (lf 1204357) (lf 1204357)) (node (lf 3288653861) (lf 16375513136) (lf 3288653861) (lf 3288653861)) (lf 16040845455) (lf 16443547829)) (node (node (lf 3020038157) (lf 131955623329876) (lf 3020038157) (lf 3020038157)) (node (lf 62126769446959) (lf 1071957873766367280) (lf 62126769446959) (lf 62126769446959)) (lf 8191327264458147414166) (lf 3350935)) (node (node (lf 46731190509587) (lf 107762541953072) (lf 46731190509587) (lf 46731190509587)) (lf 4362543129) (lf 14967038111) (lf 7084324422609508073488)) (node (node (lf 48929945329673) (lf 90169483231246) (lf 48929945329673) (lf 48929945329673)) (lf 1026937276696404100) (lf 132506789404873) (lf 7084369465202851627036))) (node (node (node (lf 11074183301) (lf 7822320306140008218676) (lf 11074183301) (lf 11074183301)) (node (lf 3825606665) (lf 129755660517446) (lf 3825606665) (lf 3825606665)) (lf 5839167571) (lf 140753864851676)) (node (node (lf 25840603766799) (lf 882790748243132424) (lf 25840603766799) (lf 25840603766799)) (lf 1089971177462849682) (lf 119311441764553) (lf 3391821)) (node (node (lf 117108525703317) (lf 639585917098639368) (lf 117108525703317) (lf 117108525703317)) (lf 1564851) (lf 942181) (lf 7379562399781945344016)) (node (node (lf 972861642219094152) (lf 129752305074196) (lf 972861642219094152) (lf 972861642219094152)) (lf 4899528773) (lf 7584194605) (lf 6420241643651337650206))) (node (node (node (lf 10134610055) (lf 123157516910646) (lf 10134610055) (lf 10134610055)) (node (lf 95119232770189) (lf 7231871364596804927524) (lf 95119232770189) (lf 95119232770189)) (lf 102762974726248130400518164) (lf 3547567)) (node (node (lf 10671480967) (lf 85222083657748) (lf 10671480967) (lf 10671480967)) (lf 1098979476296319124) (lf 680011) (lf 3178857)) (node (node (lf 47830836387863) (lf 8707601867903835865096) (lf 47830836387863) (lf 47830836387863)) (lf 4362592287) (lf 15906709733) (lf 85772107743256)) (node (node (lf 120956816408716) (lf 135249997512726) (lf 120956816408716) (lf 120956816408716)) (lf 7047159881) (lf 16040911023) (lf 105563719991326))) (node (node (node (lf 684626317392527492) (lf 131954281152576) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403384971407) (lf 9076770951952484466724) (lf 131403384971407) (lf 131403384971407)) (lf 9003002018649834291348) (lf 3473693)) (node (node (lf 79724123619464) (lf 13288824902) (lf 79724123619464) (lf 79724123619464)) (lf 135801968320663) (lf 761941) (lf 3383707)) (node (node (lf 100615985488007) (lf 78074720927756) (lf 100615985488007) (lf 100615985488007)) (lf 11806492703664705568816) (lf 7986798663) (lf 116558433779736)) (node (node (lf 125906229502117) (lf 134151425392676) (lf 125906229502117) (lf 125906229502117)) (lf 8560262138234951729288) (lf 140753663541484) (lf 98967589650476)))) (node (node (node (node (lf 80273610948740) (lf 109962840309806) (lf 80273610948740) (lf 80273610948740)) (node (lf 3825606695) (lf 108863999754296) (lf 3825606695) (lf 3825606695)) (lf 130856783528078) (lf 1684411689229533238)) (node (node (lf 95118293049483) (lf 131955757547606) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416605713) (lf 1062977062656868400) (lf 35737416605713) (lf 35737416605713)) (lf 9076798001593970114710) (lf 3506497)) (node (node (lf 46731190509573) (lf 130852286480432) (lf 46731190509573) (lf 46731190509573)) (lf 106115288703129) (lf 8657838175) (lf 94567664025616)) (node (node (lf 10330573028832560971784) (lf 135249460641806) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1468220762355195910) (lf 1080992019110461640) (lf 7822284264148849655836))) (node (node (node (lf 1543577607) (lf 117659824472116) (lf 1543577607) (lf 1543577607)) (node (lf 3154485291) (lf 130856380121176) (lf 3154485291) (lf 3154485291)) (lf 14430134419) (lf 16376496348)) (node (node (lf 96216999387275) (lf 698140415009931276) (lf 96216999387275) (lf 96216999387275)) (lf 93091568025198314593222676) (lf 119311441666201) (lf 3424597)) (node (node (lf 99516339626117) (lf 91268592222216) (lf 99516339626117) (lf 99516339626117)) (lf 1466523) (lf 1925349) (lf 7822320286348798918672)) (node (node (lf 253979) (lf 7969732111551181389844) (lf 253979) (lf 253979)) (lf 5973286983) (lf 16175177957) (lf 94568603549726))) (node (node (node (lf 13355901063) (lf 8265042170506912530496) (lf 13355901063) (lf 13355901063)) (node (lf 95119165653132) (lf 8707610890496253411364) (lf 95119165653132) (lf 95119165653132)) (lf 117112149942421) (lf 3162383)) (node (node (lf 1187857) (lf 738675561106538518) (lf 1187857) (lf 1187857)) (lf 65424633159703) (lf 1810635) (lf 3244399)) (node (node (lf 87421443301523) (lf 8707610875103090622472) (lf 87421443301523) (lf 87421443301523)) (lf 12953575599) (lf 16443613413) (lf 6420241640352802766872)) (node (node (lf 10551960965571011592206) (lf 1062931982679670806) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 128106595147973) (lf 7584211049) (lf 117658348077086))) (node (node (node (lf 900803498022609028) (lf 116561655005256) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 855780147877691534) (lf 972868784883105830) (lf 855780147877691534) (lf 855780147877691534)) (lf 48934106488855) (lf 3408159)) (node (node (lf 9731948680) (lf 16510050422) (lf 9731948680) (lf 9731948680)) (lf 9076626847213796245654) (lf 1843421) (lf 7379400270195359711248)) (node (node (lf 6715326495144419672198) (lf 91268860657676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 140750441922744) (lf 15638257863) (lf 7084261378811794538524)) (node (node (lf 125356406513796) (lf 101166210285606) (lf 125356406513796) (lf 125356406513796)) (lf 1925323) (lf 16577896691) (lf 7896071249239915102252)))) (node (node (node (node (lf 4630814725) (lf 117659421818926) (lf 4630814725) (lf 4630814725)) (node (lf 7046897703) (lf 140749837434936) (lf 7046897703) (lf 7046897703)) (lf 925769) (lf 135805928259798)) (node (node (lf 95118293049477) (lf 1966192) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446929) (lf 8707755016679445807160) (lf 62126769446929) (lf 62126769446929)) (lf 53332287348809) (lf 3195205)) (node (node (lf 86321931657363) (lf 1044936279022436408) (lf 86321931657363) (lf 86321931657363)) (lf 105565532897432) (lf 141302345490649) (lf 95667175669776)) (node (node (lf 101715094462601) (lf 8560027918612425900046) (lf 101715094462601) (lf 101715094462601)) (lf 14430052551) (lf 1925227) (lf 8855392004271011168284))) (node (node (node (lf 2617368583) (lf 105565330604086) (lf 2617368583) (lf 2617368583)) (node (lf 11745452171) (lf 130857453863016) (lf 11745452171) (lf 11745452171)) (lf 64327403610181) (lf 17248952513)) (node (node (lf 9731956871) (lf 85221546786828) (lf 9731956871) (lf 9731956871)) (lf 134702322573477) (lf 123709622395033) (lf 3318163)) (node (node (lf 6641530511650192507012) (lf 108860778528776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362575917) (lf 1990891) (lf 116557896908816)) (node (node (lf 1269899) (lf 8707836061681529323540) (lf 1269899) (lf 1269899)) (lf 48933166964745) (lf 1080994218402152620) (lf 95668115193886))) (node (node (node (lf 79791760533807327459983364) (lf 116561118134336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129753983254668) (lf 1044925280483147812) (lf 129753983254668) (lf 129753983254668)) (lf 134704738771093) (lf 3293461)) (node (node (lf 26939175854089) (lf 11006148635) (lf 26939175854089) (lf 26939175854089)) (lf 105015777091751) (lf 1826971) (lf 3309941)) (node (node (lf 100615985504407) (lf 1071931485487235080) (lf 100615985504407) (lf 100615985504407)) (lf 12819226783) (lf 16443547813) (lf 98966247473176)) (node (node (lf 855771350710796430) (lf 11006246948) (lf 855771350710796430) (lf 855771350710796430)) (lf 128106595147913) (lf 7584194609) (lf 131951999451166))) (node (node (node (lf 9597722763) (lf 117661166649416) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664227982) (lf 8560118003799113007142) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 119311441748119) (lf 3326247)) (node (node (lf 10134659219) (lf 882795697320525860) (lf 10134659219) (lf 10134659219)) (lf 3825655861) (lf 1810589) (lf 6346391609265000529936)) (node (node (lf 7896026205551489900678) (lf 108861046964236) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1613893) (lf 16040911015) (lf 6420241642551826022428)) (node (node (lf 10847144912193109417990) (lf 135251071254566) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 565261) (lf 1108019665060905138) (lf 116559775957036))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1409068) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 126455515504774) (lf 15570108464) (lf 126455515504774) (lf 126455515504774)) (lf 16040681615) (lf 16443662517)) (node (node (lf 1155085) (lf 117661971955796) (lf 1155085) (lf 1155085)) (node (lf 3288719377) (lf 972878680487821360) (lf 3288719377) (lf 3288719377)) (lf 135804250415255) (lf 3359031)) (node (node (lf 14161436819) (lf 882796796832153638) (lf 14161436819) (lf 14161436819)) (lf 4362543157) (lf 1843423) (lf 86871082516496)) (node (node (lf 48929945346069) (lf 7231952416195958210572) (lf 48929945346069) (lf 48929945346069)) (lf 125358554284229) (lf 1908841) (lf 95667980976156))) (node (node (node (lf 10000375941) (lf 100067638165556) (lf 10000375941) (lf 10000375941)) (node (lf 3825508361) (lf 135253084520516) (lf 3825508361) (lf 3825508361)) (lf 7583899665) (lf 17248985325)) (node (node (lf 774704907278172292) (lf 747682759421771784) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388627) (lf 8560262136579375169606) (lf 12282388627) (lf 12282388627)) (lf 12691760790363645214744) (lf 3260743)) (node (node (lf 117110136283283) (lf 76974940848136) (lf 117110136283283) (lf 117110136283283)) (lf 1007679) (lf 140752589668572) (lf 7084369458605781860368)) (node (node (lf 119309428007061) (lf 101165002326036) (lf 119309428007061) (lf 119309428007061)) (lf 14430036103) (lf 16040943787) (lf 131951865233436))) (node (node (node (lf 10134560903) (lf 116560447045686) (lf 10134560903) (lf 10134560903)) (node (lf 90673421238059478307651596) (lf 135255903092846) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 102762089264516544363790356) (lf 3227907)) (node (node (lf 10671480971) (lf 10403037198) (lf 10671480971) (lf 10671480971)) (lf 134702322458773) (lf 1008925627771322520) (lf 3514795)) (node (node (lf 7822230220957885309060) (lf 140746616209416) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1564735) (lf 7852564549) (lf 131951059927056)) (node (node (lf 121506572181645) (lf 108861718052886) (lf 121506572181645) (lf 121506572181645)) (lf 57730333745221) (lf 132507192058031) (lf 100066161770526))) (node (node (node (lf 110510650499205) (lf 123158187999296) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026184060943) (lf 7969885242734605287460) (lf 61026184060943) (lf 61026184060943)) (lf 9003002018649834406036) (lf 3375389)) (node (node (lf 3288473613) (lf 1269808) (lf 3288473613) (lf 3288473613)) (lf 100617327796375) (lf 6510321749) (lf 3187075)) (node (node (lf 100615985488019) (lf 7969885227341442498568) (lf 100615985488019) (lf 100615985488019)) (lf 96718788228421268288241712) (lf 7047274567) (lf 109961363914776)) (node (node (lf 1351717) (lf 127554355527716) (lf 1351717) (lf 1351717)) (lf 1044953874296258756) (lf 141303419347177) (lf 95669054717996)))) (node (node (node (node (lf 1138823) (lf 105564793733166) (lf 1138823) (lf 1138823)) (node (lf 3825524773) (lf 16509747248) (lf 3825524773) (lf 3825524773)) (lf 130856783528134) (lf 16443416757)) (node (node (lf 3020136461) (lf 1736788) (lf 3020136461) (lf 3020136461)) (node (lf 4362477613) (lf 891820483057057840) (lf 4362477613) (lf 4362477613)) (lf 9076798002144061571222) (lf 3375425)) (node (node (lf 29139004497941) (lf 108862053597232) (lf 29139004497941) (lf 29139004497941)) (lf 106115288719541) (lf 1826975) (lf 7379472327789397770256)) (node (node (lf 48932092846101) (lf 9529851918) (lf 48932092846101) (lf 48932092846101)) (lf 125358554259588) (lf 132506789388489) (lf 7822239228152575868956))) (node (node (node (lf 13221666949) (lf 109963242962996) (lf 13221666949) (lf 13221666949)) (node (lf 7046897713) (lf 135253218738246) (lf 7046897713) (lf 7046897713)) (lf 14430150867) (lf 17181868268)) (node (node (lf 9961448974183116652550) (lf 972862740790706184) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1482805) (lf 119311441764505) (lf 3178833)) (node (node (lf 99516071190661) (lf 81372987424776) (lf 99516071190661) (lf 99516071190661)) (lf 1564843) (lf 942183) (lf 7896071233846752313360)) (node (node (lf 972878684850667656) (lf 135249863294996) (lf 972878684850667656) (lf 972878684850667656)) (lf 48933166964805) (lf 16175177963) (lf 7084324430306089467934))) (node (node (node (lf 11208351879) (lf 131953610063926) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 7305658340891777351716) (lf 130303739125925) (lf 130303739125925)) (lf 119311307530437) (lf 3178761)) (node (node (lf 11745222791) (lf 972858891627593748) (lf 11745222791) (lf 11745222791)) (lf 1098977826827436180) (lf 104576584825608356753915930) (lf 3211625)) (node (node (lf 47832447000599) (lf 747672308155727880) (lf 47832447000599) (lf 47832447000599)) (lf 4228309023) (lf 16443580645) (lf 85772107743256)) (node (node (lf 990878240020267148) (lf 7231862349700968775702) (lf 990878240020267148) (lf 990878240020267148)) (lf 5973286921) (lf 1080995317913796782) (lf 7896107270340352737310))) (node (node (node (lf 900799099506311300) (lf 1572928) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015105872015) (lf 9445705833427346587684) (lf 105015105872015) (lf 105015105872015)) (lf 1761367) (lf 3490077)) (node (node (lf 79724123619464) (lf 14496784472) (lf 79724123619464) (lf 79724123619464)) (lf 7010591510958326464662) (lf 6241820701) (lf 83572547584016)) (node (node (lf 118208171532423) (lf 639588116121894924) (lf 118208171532423) (lf 118208171532423)) (lf 11806492703664571351088) (lf 6912794663) (lf 117657945423896)) (node (node (lf 98967590576260) (lf 135250937036836) (lf 98967590576260) (lf 98967590576260)) (lf 1044953874296258696) (lf 140753663541480) (lf 7084369473998944649260)))) (node (node (node (node (lf 872488965) (lf 109962840309806) (lf 872488965) (lf 872488965)) (node (lf 3288653833) (lf 118759604551736) (lf 3288653833) (lf 3288653833)) (lf 130856783495310) (lf 1684411688424226870)) (node (node (lf 86321394720901) (lf 1753174) (lf 86321394720901) (lf 86321394720901)) (node (lf 62126769446957) (lf 1071984262045827120) (lf 62126769446957) (lf 62126769446957)) (lf 1777753) (lf 3522881)) (node (node (lf 46732801187861) (lf 134150821412912) (lf 46732801187861) (lf 46732801187861)) (lf 864792845495992472) (lf 8657838173) (lf 7084333429808762830864)) (node (node (lf 84122774184073) (lf 140747018862606) (lf 84122774184073) (lf 84122774184073)) (lf 1468229558448218118) (lf 128108541542600) (lf 105563585773596))) (node (node (node (lf 2617319431) (lf 131953475846196) (lf 2617319431) (lf 2617319431)) (node (lf 11745468587) (lf 135254426697816) (lf 11745468587) (lf 11745468587)) (lf 16309182611) (lf 2105473)) (node (node (lf 9731956875) (lf 10403020812) (lf 9731956875) (lf 9731956875)) (lf 101716973740197) (lf 123709622493385) (lf 3539285)) (node (node (lf 117108525670533) (lf 9127198728) (lf 117108525670533) (lf 117108525670533)) (lf 1400987) (lf 1990885) (lf 7896107262643771342864)) (node (node (lf 1286299) (lf 8707601874500905631764) (lf 1286299) (lf 1286299)) (lf 7047028807) (lf 132507057823917) (lf 7084333437505344225310))) (node (node (node (lf 13356032135) (lf 109964048269376) (lf 13356032135) (lf 13356032135)) (node (lf 129753983303844) (lf 9445480653445977653284) (lf 129753983303844) (lf 129753983303844)) (lf 121510599237781) (lf 3244303)) (node (node (lf 9346855575561) (lf 85222217875478) (lf 9346855575561) (lf 9346855575561)) (lf 93694038668630720082395158) (lf 1810587) (lf 3285391)) (node (node (lf 100615582834835) (lf 9445480638052814864392) (lf 100615582834835) (lf 100615582834835)) (lf 12953575583) (lf 15906676933) (lf 94568200896536)) (node (node (lf 10551960982613777399830) (lf 7231952421693516349462) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 110514274869385) (lf 7584210993) (lf 123155906297886))) (node (node (node (lf 1138699) (lf 8265105225299742343240) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 1044926379994775590) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 65426915254295) (lf 3440927)) (node (node (lf 9731932296) (lf 747687708499165220) (lf 9731932296) (lf 9731932296)) (lf 9076653869361651826838) (lf 15101304989) (lf 7822122127965194256400)) (node (node (lf 7895918115861830975622) (lf 9395634188) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 140750441922744) (lf 15638257831) (lf 7822131141761518780444)) (node (node (lf 1026919682631049348) (lf 107763280150566) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1663115) (lf 16443662547) (lf 105564659515436)))) (node (node (node (node (lf 9463472261) (lf 123156980039726) (lf 9463472261) (lf 9463472261)) (node (lf 7046750217) (lf 108864805060676) (lf 7046750217) (lf 7046750217)) (lf 598033) (lf 135805928259766)) (node (node (lf 6346382602072256233604) (lf 698134917183275016) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 8560262128882793775160) (lf 3691421747) (lf 3691421747)) (lf 53332287348761) (lf 3260741)) (node (node (lf 99516071190675) (lf 972885282054144068) (lf 99516071190675) (lf 99516071190675)) (lf 105565532881048) (lf 141302345474265) (lf 95667175669776)) (node (node (lf 119307280507017) (lf 8707691943194918322190) (lf 119307280507017) (lf 119307280507017)) (lf 15503794375) (lf 7449976939) (lf 116558702215196))) (node (node (node (lf 4764852231) (lf 105565330604086) (lf 4764852231) (lf 4764852231)) (node (lf 15772016811) (lf 135255500439656) (lf 15772016811) (lf 15772016811)) (lf 48933972254741) (lf 17248821441)) (node (node (lf 96217938927759) (lf 972862741059141644) (lf 96217938927759) (lf 96217938927759)) (lf 134702322573461) (lf 1008925627905638600) (lf 3375457)) (node (node (lf 7822122132367603810436) (lf 118756383326216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362575901) (lf 133056612319460) (lf 117657408552976)) (node (node (lf 1286173) (lf 90170020102166) (lf 1286173) (lf 1286173)) (lf 57729259986953) (lf 13503521126143666995246) (lf 98966650126366))) (node (node (node (lf 84122371432583) (lf 116561118134336) (lf 84122371432583) (lf 84122371432583)) (node (lf 1433647) (lf 1153011673150652452) (lf 1433647) (lf 1433647)) (lf 121510330671253) (lf 3162391)) (node (node (lf 1140973577) (lf 11007123492) (lf 1140973577) (lf 1140973577)) (lf 135802505339063) (lf 1728715) (lf 3211639)) (node (node (lf 118208171548823) (lf 1152996279987863560) (lf 118208171548823) (lf 118208171548823)) (lf 864796144030826654) (lf 15369543845) (lf 98966247473176)) (node (node (lf 999886538786652302) (lf 101166076067876) (lf 999886538786652302) (lf 999886538786652302)) (lf 128107668906181) (lf 7584161841) (lf 1294366))) (node (node (node (lf 11476770955) (lf 123158724870216) (lf 11476770955) (lf 11476770955)) (node (lf 3288719405) (lf 8560262118987189125158) (lf 3288719405) (lf 3288719405)) (lf 122610110881991) (lf 3391789)) (node (node (lf 12013707411) (lf 972867689868099620) (lf 12013707411) (lf 12013707411)) (lf 31339772813337) (lf 6510338135) (lf 6641539514444890226704)) (node (node (lf 7896026205551422750854) (lf 118756651761676) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 5704851525) (lf 16577781959) (lf 6715389547731715719196)) (node (node (lf 100617059360903) (lf 140748629475366) (lf 100617059360903) (lf 100617059360903)) (lf 892941) (lf 2007157) (lf 116559775957036))))) (node (node (node (node (node (lf 1106053) (lf 98967723868206) (lf 1106053) (lf 1106053)) (node (lf 126456052375686) (lf 15838576688) (lf 126456052375686) (lf 126456052375686)) (lf 14966907023) (lf 134706483601589)) (node (node (lf 24740957921293) (lf 117661971955796) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703087) (lf 1044936275599491120) (lf 7583703087) (lf 7583703087)) (lf 135804116066455) (lf 3424567)) (node (node (lf 7748434236364146507923) (lf 1044926383417786406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737953542169) (lf 15101321375) (lf 6420241635954756255760)) (node (node (lf 48932092846103) (lf 8707691942095406694412) (lf 48932092846103) (lf 48932092846103)) (lf 116561655931012) (lf 7584161865) (lf 98966515908636))) (node (node (node (lf 11074117765) (lf 105565196386356) (lf 11074117765) (lf 11074117765)) (node (lf 7046897701) (lf 118760544075846) (lf 7046897701) (lf 7046897701)) (lf 7584096273) (lf 17248985309)) (node (node (lf 774704907479523460) (lf 85221278351368) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16308953267) (lf 8781713156148537688168) (lf 16308953267) (lf 16308953267)) (lf 12691792317210304249880) (lf 3293511)) (node (node (lf 86321931657349) (lf 630578717843881992) (lf 86321931657349) (lf 86321931657349)) (lf 417835) (lf 140752589668568) (lf 100065222246416)) (node (node (lf 119309428007049) (lf 107762072190996) (lf 119309428007049) (lf 119309428007049)) (lf 1035945575462789254) (lf 1071986469458493610) (lf 131951865233436))) (node (node (node (lf 11208302727) (lf 117659958689846) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238057828838834188) (lf 135256305746036) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 102762974726248130400632852) (lf 3318163)) (node (node (lf 11745222795) (lf 1044920335231418382) (lf 11745222795) (lf 11745222795)) (lf 828761849185206420) (lf 761939) (lf 3539297)) (node (node (lf 1237015) (lf 738665108900970504) (lf 1237015) (lf 1237015)) (lf 4362592311) (lf 7852564517) (lf 131951059927056)) (node (node (lf 86321998758028) (lf 118757322850326) (lf 86321998758028) (lf 86321998758028)) (lf 48933166948361) (lf 16175194287) (lf 8855301933377975222302))) (node (node (node (lf 110511187370117) (lf 123158187999296) (lf 110511187370117) (lf 110511187370117)) (node (lf 96218744414351) (lf 8560181053094384680996) (lf 96218744414351) (lf 96218744414351)) (lf 9002984002601856041108) (lf 3391773)) (node (node (lf 3288473609) (lf 12349300792) (lf 3288473609) (lf 3288473609)) (lf 105015642742935) (lf 794717) (lf 3219847)) (node (node (lf 118208171532435) (lf 8560181037701221892104) (lf 118208171532435) (lf 118208171532435)) (lf 11806492703664705601592) (lf 7986864231) (lf 109961363914776)) (node (node (lf 3557138469) (lf 129753378816036) (lf 3557138469) (lf 3557138469)) (lf 972888033719779464) (lf 1153054011731837160) (lf 95669054717996)))) (node (node (node (node (lf 1204359) (lf 105564793733166) (lf 1204359) (lf 1204359)) (node (lf 2617548809) (lf 17180917808) (lf 2617548809) (lf 2617548809)) (lf 122059348295822) (lf 1103514964915290292)) (node (node (lf 86321394720907) (lf 123159664394326) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288702993) (lf 1044953867785797680) (lf 3288702993) (lf 3288702993)) (lf 9076770979996205891734) (lf 3408193)) (node (node (lf 46731190542357) (lf 118757658394672) (lf 46731190542357) (lf 46731190542357)) (lf 101717107974297) (lf 1843297) (lf 7822194185559232315408)) (node (node (lf 48932092846089) (lf 101164599672846) (lf 48932092846089) (lf 48932092846089)) (lf 1630279) (lf 1080992019110461640) (lf 100066027552796))) (node (node (node (lf 13221798021) (lf 116560312827956) (lf 13221798021) (lf 13221798021)) (node (lf 7046832137) (lf 127557845188696) (lf 7046832137) (lf 7046832137)) (lf 16309199059) (lf 17181868252)) (node (node (lf 9961448981879765196806) (lf 1044920334828765192) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 64325255864341) (lf 123709622509769) (lf 3244369)) (node (node (lf 117108257235077) (lf 666607514862911496) (lf 117108257235077) (lf 117108257235077)) (lf 1564827) (lf 1594336947366314084) (lf 105562780467216)) (node (node (lf 972878684850651272) (lf 738671705970737172) (lf 972878684850651272) (lf 972878684850651272)) (lf 57729259987013) (lf 132507057873069) (lf 8855211861385427648542))) (node (node (node (lf 13355835527) (lf 1490998) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125901) (lf 7969741127546529169444) (lf 130303739125901) (lf 130303739125901)) (lf 134704738771155) (lf 3211529)) (node (node (lf 11745353871) (lf 1044920335634071572) (lf 11745353871) (lf 11745353871)) (lf 1098979476296204436) (lf 1827037) (lf 3228009)) (node (node (lf 47832447049751) (lf 7231871349203642138632) (lf 47832447049751) (lf 47832447049751)) (lf 4228243487) (lf 15638241477) (lf 7379409281792660979736)) (node (node (lf 1302559) (lf 7305649325995941199894) (lf 1302559) (lf 1302559)) (lf 7047028745) (lf 7584211053) (lf 109961766567966))) (node (node (node (lf 900803497552822404) (lf 7896161336625625464904) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131404458746023) (lf 9003074047650059616292) (lf 131404458746023) (lf 131404458746023)) (lf 48934106587159) (lf 3522845)) (node (node (lf 79724123619464) (lf 15570526312) (lf 79724123619464) (lf 79724123619464)) (lf 9076653869361651925158) (lf 761885) (lf 5829873768000938803216)) (node (node (lf 118209782210711) (lf 82472767504396) (lf 118209782210711) (lf 118209782210711)) (lf 141300197744825) (lf 16040927463) (lf 131951596797976)) (node (node (lf 125356406571173) (lf 140748495257636) (lf 125356406571173) (lf 125356406571173)) (lf 1044953874296242312) (lf 140753663525096) (lf 100067101294636)))) (node (node (node (node (lf 1409359877) (lf 8855392014166615818286) (lf 1409359877) (lf 1409359877)) (node (lf 7046832167) (lf 127555697705016) (lf 7046832167) (lf 7046832167)) (lf 1071978770662473870) (lf 135805995245751)) (node (node (lf 95117487743109) (lf 131956428636256) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362477585) (lf 7305793459875714990136) (lf 4362477585) (lf 4362477585)) (lf 53332287348821) (lf 3547567)) (node (node (lf 83418980732527781374738436) (lf 135250333057072) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 864792845495992472) (lf 8657838169) (lf 7379481334988652527632)) (node (node (lf 101715094462613) (lf 7231862345302922264590) (lf 101715094462613) (lf 101715094462613)) (lf 12027736550504451858438) (lf 131957033582792) (lf 105563585773596))) (node (node (node (lf 4764803079) (lf 131953475846196) (lf 4764803079) (lf 4764803079)) (node (lf 11611234443) (lf 140751984918616) (lf 11611234443) (lf 11611234443)) (lf 1089988771796639890) (lf 70926084087873)) (node (node (lf 87420906365063) (lf 738675560435449868) (lf 87420906365063) (lf 87420906365063)) (lf 134702591025331) (lf 123709622493337) (lf 3277145)) (node (node (lf 117110136348821) (lf 101164197019656) (lf 117110136348821) (lf 117110136348821)) (lf 104465551409306) (lf 1925351) (lf 8265042144118633463824)) (node (node (lf 1302683) (lf 882786895388868628) (lf 1302683) (lf 1302683)) (lf 4899528713) (lf 16175177901) (lf 8855220868584682405918))) (node (node (node (lf 7305658333200028598407) (lf 109964048269376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129753983303820) (lf 891802890870849572) (lf 129753983303820) (lf 129753983303820)) (lf 134704738771141) (lf 3326223)) (node (node (lf 26939175854093) (lf 882790749182656534) (lf 26939175854093) (lf 26939175854093)) (lf 101717107957927) (lf 1827027) (lf 3342703)) (node (node (lf 118207768879251) (lf 972852292208689160) (lf 118207768879251) (lf 118207768879251)) (lf 12819292335) (lf 15906676901) (lf 94568200896536)) (node (node (lf 10551960982613777399822) (lf 8781713111068560949270) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 128107668906183) (lf 7584194665) (lf 123155906297886))) (node (node (node (lf 1006739467) (lf 8855401035659521736776) (lf 1006739467) (lf 1006739467)) (node (lf 1071952929991475342) (lf 1153012772662280230) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 65426780905495) (lf 3227943)) (node (node (lf 1204243) (lf 90170355744804) (lf 1204243) (lf 1204243)) (lf 1515577) (lf 1810645) (lf 85771570872336)) (node (node (lf 7896026205551489900690) (lf 101164465455116) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 17181450430) (lf 16577847527) (lf 86871887822876)) (node (node (lf 1368103) (lf 118758396592166) (lf 1368103) (lf 1368103)) (lf 614469) (lf 16443662515) (lf 105564659515436)))) (node (node (node (node (lf 10000343173) (lf 123156980039726) (lf 10000343173) (lf 10000343173)) (node (lf 3825606693) (lf 118760409858116) (lf 3825606693) (lf 3825606693)) (lf 925793) (lf 135805928128694)) (node (node (lf 702640716170477700) (lf 698140414741495816) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12282405043) (lf 8707908139066776682552) (lf 12282405043) (lf 12282405043)) (lf 53332287332425) (lf 3162439)) (node (node (lf 117108257235091) (lf 1044942876092203076) (lf 117108257235091) (lf 117108257235091)) (lf 516157) (lf 1153045214564942040) (lf 7379508356586416799760)) (node (node (lf 119309428007063) (lf 82473304375316) (lf 119309428007063) (lf 119309428007063)) (lf 13490512007) (lf 16040960235) (lf 116558702215196))) (node (node (node (lf 4764917767) (lf 7896107283534492270646) (lf 4764917767) (lf 4764917767)) (node (lf 1053937981860438154) (lf 140753058660456) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 64327403610133) (lf 141303419248833)) (node (node (lf 10671497359) (lf 972854493581082636) (lf 10671497359) (lf 10671497359)) (lf 101716973625493) (lf 1008925627905638552) (lf 3408225)) (node (node (lf 7822230220957885309074) (lf 127552476479496) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4094074925) (lf 7315726437) (lf 117657408552976)) (node (node (lf 10478164998020038606868) (lf 10066722838) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 5973286981) (lf 16175194347) (lf 98966650126366))) (node (node (node (lf 110510650499207) (lf 117660629778496) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941189349391) (lf 7305739405685070168100) (lf 26941189349391) (lf 26941189349391)) (lf 134704470204565) (lf 3277079)) (node (node (lf 3288473615) (lf 11006861348) (lf 3288473615) (lf 3288473615)) (lf 101717107859607) (lf 1728667) (lf 3252619)) (node (node (lf 100615582834823) (lf 7969822176946659196936) (lf 100615582834823) (lf 100615582834823)) (lf 1581121) (lf 9003074085041038983332) (lf 100065759117336)) (node (node (lf 999903581552459926) (lf 107763145932836) (lf 999903581552459926) (lf 999903581552459926)) (lf 119310502109321) (lf 132507192107241) (lf 7084333445201925619756))) (node (node (node (lf 13624254603) (lf 131954818023496) (lf 13624254603) (lf 13624254603)) (node (lf 35737416622125) (lf 9445705834526858215462) (lf 35737416622125) (lf 35737416622125)) (lf 122610110881943) (lf 3440941)) (node (node (lf 14161191059) (lf 1044925283906158628) (lf 14161191059) (lf 14161191059)) (lf 4362543159) (lf 6510338079) (lf 7084261372214724771856)) (node (node (lf 1253401) (lf 129751768203276) (lf 1253401) (lf 1253401)) (lf 11953940565910847266820) (lf 16577781927) (lf 94568469331996)) (node (node (lf 127005875364007) (lf 12348489776) (lf 127005875364007) (lf 127005875364007)) (lf 12249124504285399777292) (lf 1675403390463148084) (lf 117659287601196))))) (node (node (node (node (node (lf 1138821) (lf 7084369475098456277038) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 15972810800) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 16040648847) (lf 16443547861)) (node (node (lf 1946296333) (lf 131955623329876) (lf 1946296333) (lf 1946296333)) (node (lf 35737416622097) (lf 1062950674377408560) (lf 35737416622097) (lf 35737416622097)) (lf 9076798002144061571270) (lf 3359035)) (node (node (lf 1220629) (lf 101165472088112) (lf 1220629) (lf 1220629)) (lf 3825639449) (lf 1827031) (lf 6715389541134645952528)) (node (node (lf 31337759285257) (lf 8560181039900245147660) (lf 31337759285257) (lf 31337759285257)) (lf 125357748953220) (lf 13282160193960349040712) (lf 98966515908636))) (node (node (node (lf 13221601413) (lf 105565196386356) (lf 13221601413) (lf 13221601413)) (node (lf 7046733833) (lf 127556637229126) (lf 7046733833) (lf 7046733833)) (lf 1513271053890682896) (lf 17248919773)) (node (node (lf 1171471) (lf 828747552714588168) (lf 1171471) (lf 1171471)) (lf 16308920467) (lf 123709622509781) (lf 3342663)) (node (node (lf 99516339658901) (lf 78074452492296) (lf 99516339658901) (lf 99516339658901)) (lf 94905178124558540946620442) (lf 140752589652184) (lf 100065222246416)) (node (node (lf 828746454143238280) (lf 118757188632596) (lf 828746454143238280) (lf 828746454143238280)) (lf 1646665) (lf 1941613) (lf 1277980))) (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238059478307602444) (lf 747687701318516772) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 102762974708232082422267924) (lf 3514795)) (node (node (lf 96217938911367) (lf 10403086356) (lf 96217938911367) (lf 96217938911367)) (lf 1098979476296319140) (lf 761931) (lf 3195235)) (node (node (lf 30238650343447) (lf 7969732104954111623176) (lf 30238650343447) (lf 30238650343447)) (lf 4362592303) (lf 6778560549) (lf 1179664)) (node (node (lf 120956816408724) (lf 129752439291926) (lf 120956816408724) (lf 120956816408724)) (lf 57729259970569) (lf 16040943791) (lf 105563719991326))) (node (node (node (lf 110511187435657) (lf 131954281152576) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403384971431) (lf 8560262117887677497380) (lf 131403384971431) (lf 131403384971431)) (lf 9003002017000365523092) (lf 3440925)) (node (node (lf 79724190736521) (lf 13154607172) (lf 79724190736521) (lf 79724190736521)) (lf 135802505322647) (lf 6510321693) (lf 3416479)) (node (node (lf 118209782145171) (lf 8560262102494514708488) (lf 118209782145171) (lf 118209782145171)) (lf 11806492703664705601584) (lf 7449927751) (lf 116558433779736)) (node (node (lf 99517413499013) (lf 130852890460196) (lf 99517413499013) (lf 99517413499013)) (lf 1044945627757707400) (lf 132507124990184) (lf 98967589650476)))) (node (node (node (node (lf 1204363) (lf 7896107279136445759534) (lf 1204363) (lf 1204363)) (node (lf 7046750245) (lf 107764488110136) (lf 7046750245) (lf 7046750245)) (lf 130855441318030) (lf 1684411689229664342)) (node (node (lf 95117487743115) (lf 131955757547606) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703085) (lf 1153040260453302320) (lf 7583703085) (lf 7583703085)) (lf 9076798002144061472918) (lf 3473729)) (node (node (lf 46732801155093) (lf 127553751547952) (lf 46732801155093) (lf 46732801155093)) (lf 106115288719513) (lf 6510338137) (lf 94567664025616)) (node (node (lf 10330573028832560988180) (lf 118756785979406) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1468229559387750471) (lf 131957033582820) (lf 100066027552796))) (node (node (node (lf 7231862348606289805445) (lf 117659824472116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046897673) (lf 129756868477016) (lf 7046897673) (lf 7046897673)) (lf 14295916691) (lf 17181802716)) (node (node (lf 87420906365067) (lf 1107970729612066824) (lf 87420906365067) (lf 87420906365067)) (lf 93089501971846011145191444) (lf 123709622509721) (lf 3391829)) (node (node (lf 117110136316053) (lf 90169080578056) (lf 117110136316053) (lf 117110136316053)) (lf 1466539) (lf 1892581) (lf 105562780467216)) (node (node (lf 237595) (lf 6789140490831622602772) (lf 237595) (lf 237595)) (lf 40136939708425) (lf 15906726061) (lf 94568603549726))) (node (node (node (lf 11208417415) (lf 7896107289032050409536) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 8560036937906308562980) (lf 130303739076749) (lf 130303739076749)) (lf 119311307530389) (lf 3326217)) (node (node (lf 6420178585566483398790) (lf 10403102742) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1499191) (lf 1810643) (lf 3309929)) (node (node (lf 84023517546404981246148614) (lf 7969741112153366380552) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12953575607) (lf 15638241445) (lf 86871619387416)) (node (node (lf 10551816850382935736334) (lf 882787994900496406) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 119310502125765) (lf 62129856946225) (lf 116558836432926))) (node (node (node (lf 900803498022609030) (lf 8855392028460266979400) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 131403384938639) (lf 828753594659766310) (lf 131403384938639) (lf 131403384938639)) (lf 65426915254343) (lf 3359007)) (node (node (lf 9731948684) (lf 15838961772) (lf 9731948684) (lf 9731948684)) (lf 9076653869361651925142) (lf 15101305045) (lf 6346382602065745772560)) (node (node (lf 118209782145159) (lf 90169349013516) (lf 118209782145159) (lf 118209782145159)) (lf 12953567416) (lf 16577798375) (lf 1245208)) (node (node (lf 125355869642884) (lf 11140464678) (lf 125355869642884) (lf 125355869642884)) (lf 1663051) (lf 7986913395) (lf 100067101294636)))) (node (node (node (node (lf 4630683653) (lf 116559910174766) (lf 4630683653) (lf 4630683653)) (node (lf 3825524745) (lf 135252279214136) (lf 3825524745) (lf 3825524745)) (lf 794697) (lf 135805189939383)) (node (node (lf 95118293082253) (lf 1835104) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583834161) (lf 8707746009480191049784) (lf 7583834161) (lf 7583834161)) (lf 48934106603545) (lf 3178821)) (node (node (lf 83418980840614172431630340) (lf 140747891277872) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 101717040857240) (lf 12987084341976450695256) (lf 7822203192758487072784)) (node (node (lf 119307280507029) (lf 7305649321597894688782) (lf 119307280507029) (lf 119307280507029)) (lf 1468229559387742214) (lf 131957033566408) (lf 109961632350236))) (node (node (node (lf 1543626759) (lf 1474612) (lf 1543626759) (lf 1543626759)) (node (lf 15772000427) (lf 129757942218856) (lf 15772000427) (lf 15772000427)) (lf 1744981) (lf 17248952545)) (node (node (lf 96216999387271) (lf 747682759690207244) (lf 96216999387271) (lf 96216999387271)) (lf 99517816152213) (lf 119311307448473) (lf 3359067)) (node (node (lf 117110136283269) (lf 107761266884616) (lf 117110136283269) (lf 117110136283269)) (lf 4362575925) (lf 1990887) (lf 109960827043856)) (node (node (lf 1269907) (lf 1044916484390125588) (lf 1269907) (lf 1269907)) (lf 57730333745223) (lf 15906676909) (lf 95668115193886))) (node (node (node (lf 1122313) (lf 8855392024062220468288) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 972867685371478052) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 119311307415701) (lf 3277077)) (node (node (lf 1140973581) (lf 1044920335768289302) (lf 1140973581) (lf 1140973581)) (lf 135802102669491) (lf 1827019) (lf 3482023)) (node (node (lf 87421443301511) (lf 1044909887320358920) (lf 87421443301511) (lf 87421443301511)) (lf 12819292319) (lf 16443547845) (lf 95667712540696)) (node (node (lf 105014031999119) (lf 91270471270436) (lf 105014031999119) (lf 105014031999119)) (lf 119310502125705) (lf 8657969261) (lf 131951999451166))) (node (node (node (lf 5033287691) (lf 117661166649416) (lf 5033287691) (lf 5033287691)) (node (lf 1071961176664260750) (lf 7231952430489609371686) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 119311441748167) (lf 3309863)) (node (node (lf 1543675923) (lf 828752501791981604) (lf 1543675923) (lf 1543675923)) (lf 35737953558581) (lf 14832803997) (lf 85771570872336)) (node (node (lf 7896026202252887867526) (lf 107761535320076) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 17181450424) (lf 16040911047) (lf 86871887822876)) (node (node (lf 3691372583) (lf 127554489745446) (lf 3691372583) (lf 3691372583)) (lf 892997) (lf 16577880243) (lf 109962706092076)))) (node (node (node (node (lf 11074084997) (lf 131953073193006) (lf 11074084997) (lf 11074084997)) (node (lf 3288637449) (lf 127556503011396) (lf 3288637449) (lf 3288637449)) (lf 794641) (lf 1112522164304265398)) (node (node (lf 774698310208405636) (lf 10402988040) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170899) (lf 8781695115361749106744) (lf 12148170899) (lf 12148170899)) (lf 53332287332377) (lf 3211591)) (node (node (lf 99516339626131) (lf 1107993270875504708) (lf 99516339626131) (lf 99516339626131)) (lf 499763) (lf 123709958095064) (lf 98965710602256)) (node (node (lf 101715094446217) (lf 90169885884436) (lf 101715094446217) (lf 101715094446217)) (lf 118210990497927) (lf 15906726059) (lf 117658213859356))) (node (node (node (lf 4765048839) (lf 109963377180726) (lf 4765048839) (lf 4765048839)) (node (lf 90671650296583557193433100) (lf 130857722298476) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 64327135043605) (lf 141303352131776)) (node (node (lf 11745239183) (lf 1044920335097200652) (lf 11745239183) (lf 11745239183)) (lf 134702591025317) (lf 977398781112287384) (lf 3440993)) (node (node (lf 7822230218758660702340) (lf 129751499767816) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4094074909) (lf 7852597349) (lf 123154966773776)) (node (node (lf 10478164998020038606860) (lf 101165136543766) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 7047028805) (lf 132507192090799) (lf 7379517371482252951582))) (node (node (node (lf 110511187370119) (lf 117660629778496) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941189316623) (lf 7305793448880598712356) (lf 26941189316623) (lf 26941189316623)) (lf 9003002018649834406084) (lf 3408153)) (node (node (lf 26939175837705) (lf 11141341222) (lf 26939175837705) (lf 26939175837705)) (lf 135802102669479) (lf 1663131) (lf 3277175)) (node (node (lf 118207768879239) (lf 7969876220142187741192) (lf 118207768879239) (lf 118207768879239)) (lf 70922862534705) (lf 7449944167) (lf 105563317338136)) (node (node (lf 999903581552459918) (lf 108862657576996) (lf 999903581552459918) (lf 999903581552459918)) (lf 128106595131529) (lf 141303419363565) (lf 7379481350381815316524))) (node (node (node (lf 11476787339) (lf 1638472) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688749) (lf 8707908129171172032550) (lf 62125695688749) (lf 62125695688749)) (lf 135804250415303) (lf 3457325)) (node (node (lf 12013723795) (lf 1107975678689460260) (lf 12013723795) (lf 12013723795)) (lf 35737953558553) (lf 6376054815) (lf 7379409277394614468624)) (node (node (lf 13745439023113) (lf 135249326424076) (lf 13745439023113) (lf 13745439023113)) (lf 125908377215173) (lf 15503777959) (lf 94568469331996)) (node (node (lf 100067236438150) (lf 13153894448) (lf 100067236438150) (lf 100067236438150)) (lf 16040681671) (lf 1675403389523623988) (lf 123156845821996))))))
set_option maxRecDepth 524288 in
private def p19464 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x118a527ca6314b208445274a63843208ac5234a5f8af2080a374c6e914c60ea453046e9877a0ec452f46e789de14b2371c2cf02e91b860b9817706ae142c55946df8afe0e9236ec57107491b4e57f850317191b0e0c18b628d83013c5cb44138072104a35cc1b51671116e2ba845a8d6f068c562469586ba2d0a09cc0fb027106f60d781bc839f06c40e741d5836207520dfc1af037d07060d781c083a706c40e941d1836207421e1c3c316a519b634a866c8d131b0c360464f8d12193a352c6b90d491a0637086808d531b9c35444cb8dd2132a341c6e90d051ab636986de8c871b7435646418dc61902265c6b70995000e32180028c8319040014b1b80762d7a363c4a70d8d15ee01f8b1a839306cc0e44105836e04120e2c1b30389072e0d981ca83b706d40ed41e1836a07820ecc1b503b105c60278170890b15ec2424b57809e2d5a568c05315a12e66197832b05d92e5e0ba80bb03fd2e560a88010972713442084b53802e2d4a5c8c0bf01dd2d1e1eb847f168d2e3e2668b8d89a21032241c55309052e2e28284c0957b0d5455e4b87808a2c4c2bc826704da2e1a5c4c0450c2519e63448678970f08145c2c2d506692d3e2ce8aa685d303dc5a7417185d205c259ccb3903b12e0e26d849085bf0b7c5c0c57d04011abe37386ae96a715045a94b7f957e0d825becafd09c2040421a445b88fa1862228c45b08a12dee2b1839296f303140084b7788e20e5236ac2dd0c1d184e2be86128da303dc0c1814e8d0f067c3434675889e138232ac40509c1121602884850749104e12f856b08261b4436a86dd0d121a8433a8655072e07e40a680ac8827166c2e785ba881f103c26b84128ca31b8c3284b758dba1b42170c19d05c12dce0d08687803a01b2193c6e90d0e0c9a5b8c0f7030610ec00b811696df17c430c44698a9216742ee85b888cb1194267846896db152c2f08b0c95bb15bc56e4b6b87262da605586530d412d9e2b7858e96cb15cc5acc3df16b12d8e00b843b01ee0df40a786970cb71b8c32d4483804e0e1a170c48305c205d25b0c43109152d7e2b3839296bb17d419a4b5b8ae20f445acc54d0b25184e16f82048c231994338452b8c2614ac3084b578ae619625aac56908de0e52562c459058204fa247c575158a11f629c85ca88f311f423c84e08873150c21c837c891b123426a848e96a710ec1be4b4f807a0eb423a8b4d169e053a5a8c4c3073212f2587c55708aa2c3a5a7c65d0d452d362b4847507292d2e0cd8b49808601b25a3c57b05e7011c1d242f185e20ca41794b458036039c3104acd8a96164a329c6dd0ca51b9600281728cbb1b4c32e46db8a0e0e6424346c789de140428f460f80a62b32296c5030a4505e6296860f0d8e1b9436d417582f200340ba4b438606062a5a0cb411686278c1118a149687089c11789da968324f449a8225125d2cfe01281ea933b0d2427e8af083171d6418488248303062c4d38a13030227120c5c18b134606144ce418b8316060c4df4b3d89de12cc28f46d789e218dc291467f8dae19fa0f9c55b03e5114622884e0813701e404d4b3b8186004259cc35706b2081a59bc35505d52cd607c8172966714bc598c5310b9504e615d8138965f03e409f4b2d80f2033a595c50709c1188603c809e8c3b187429b862096531334268840a8a4f13bc1c545258a4e133429246858dc21a12593c25304b208d404e41df86b2077a592c07901392c8e21685f8964308d40084b1f86a20dba58ec0b901e12c6e2b5839296330a7419a4b17820211e421a4b158a061032589c5791623011410146ab8d3a1aaa358c6e10d612c3e1ee802107112c362b6858e8d3b1b8c34e4b0b96162c344fb820913c52c36110821513ad2c2e4ec8a03041e27ba584c041160f011c2064b058ada1632581c05308192c062bc853a95ff140c28f4afd8be6138257dc23300fe033a57cc0e301ba25a257bc60b0c59029607c813a8143028400380a48d270d5c3494af195e2145a57ac1b10696051c0e94af38c0e180429d4af186ce2bbe36086c30d2107760da81dc828718b431785f10aa214ea09ec13d0012050a038c01f0ab20afc0f8406f80e200140374aed80560e12330c6e10cc12bae2a683828cb30b7410246458c8a1962574c54b0b1d2b9e152833495cb00b40084ae38aa60e0a570c55307152b7e2ad802d070d2b762f8861e95b303ec19a40818372020235ac6d30d6919be56c866e82e315f410240ff81fe05c256dc0f902e1072627981c895b31ba435d4ad782660484008412d823a04b40084ad5846609da094c4f702512b4e17a837083bf142c0da80cd03bd2b462bf8206959f06cc0e446578da6195a34cc6e50d312b362bf82049597199435e467b8dce19ea564c1b309f20722563c6990dca1b2a2cbc23304e516562ca852f0b2d2b162ba861a95870c441b74ac18466095255fc68d0ccb1b9c3324abd853a2aee11983349573049c1b54ab7825e06b2349c1b502b20772324c6490d252ad607c8010956706d40ef4ab18856118a14cc1b105320d241b381d5155f1a2c335c6e90cdd191e1a3833b035e09f41b380850d2206fc323866a955b022c043870e838f14e429884f906d604a431881270c1904a60d98129038d0dae0d981c686d30dac18e8368955706bc273833b03792aa60d884fd0692074a553c3f10815) (ReplayFast.packedGroup 6 0x276c0228573040a0b3c249838d074e04544f58171174e26ec39d818500ce1daa08ac03b16aa11bc35186ad0a5503d607a806f13ba0f7c4f140f58926000401d838d0072011403783a70b06158c1f1839300421a84351869d0c861ad4364811501ea2e240c180d100d227ac0be819f08de1094251418380722e2403783a70ac604541c680ab084e14544f289eb13da11bc44785df081d053e1c6840e81eb276411589da8157176c4ec40018002143c4ef407b80f608f2000c001055a277a000c9df13b2176c06e803900de0e9c1e981830002109c32186cd045627742a085870ac2276c5c489ea80030f4c2bf80450c1e080c1aa82cf0bb603744ee80010b8a10f2000c54104b60e9c1af89e704ee006c2af82390b0e004436586c901ea1a64328865b0786267c5cb89bb006e02ac000837d093e053a0c1c039008a15fc03789d90406019c2ed80dd030617143a1418384be00dc0c1450f80de0f5c4f0414f892a053a1afc9df07a60d7c4ee42ad80de0f644f1425f874e277c1e989e713ba26ec2af85410326267c1e18ac70b0d060e0328067008a0e9c4ef83d30afe279c4ee82030abe150412d85870d961b2434c865107f20f0c055896f133e01cc0088119013902b61a98374807326244eb884f055a00e403783a703060f841ef89d913ba278401d857b0d4e19e42b5825f03f20b3c3508653015a02ac000869f0d3210e44dd82d10a1d060e4ec821513c502b60c180ac887b1db424d888e855b01bc21e8b0a8307073437181f880ef15b42a485dd0b1d00e64eb807700de0e9c2bd86a30d6a203c0d28199033e00e41ef89e1074e27744dd84710306267a01cc1a5071a00e4399407780de275c03b83e107ae06945a9407780de14f421e873314ca01dc156453d94960f644cb450f93d62b744f441838876060c25144a58a92163a236c41d0e8510f61ec89de884b10dc1c585530aae26cc21e8a6c807301bc0cc819f0071104e29f8586807300e424983a713be267c5d389bb0af61a8c32e86d1059e0b4430e89ea822b14f42ea858680ef01bc0cc819f13c600e40be83a706be020c4dd88dd11b2267c00b83c3087603dc34b869b0c82195c35a807702290d7e1fc896e855b01bc1e989dc822b2dc408a84a509460cfc27381bf0a1e11b4265866280df0d7c02282ad00dd0d7e4c489d70e6a0ab41af8413137615ec35386790ad600ec21286e90e3a0b3c3a645438a860df2212c761084a05343a6c1f904be276239acb0b174a277a38ec71d0f96051c41e471d829605243df44258dd21d32209c413055a10945d28a5d132910964cc8b4b008e00840364413855a104c022806f80da006c077806e8007000c0554413855a1c74212835f10da0ea439a841317462922209c06f01de03444d689d916b2120c2b689e50826279a39aca5d0e6921b621289de909f03744ec482989ae148a38ecb63084b011c36e83a50a5e2d7c010838685d315bc2c942ad85d206945d682ad0036109438e805b10e6213a38ec1a51716213a212c1a510510ba64c482e9175a1c741af842500b621b4439c5730406272c207486d86be1c745d682e9109e067c4ef89bb13c211c42078b8f139a15b44368acd133e10f44f4484f93ae203e4ed821113b10ba64c48b0b06be1c745d68045055a20a45c4819f003605f42078b8d0af22c4c10285c5059e0b5418789bb020a00dc53189df109e26c45338a6905d22982399ca67042a295a212c40f0da61ba43998bb101522e9c40788730b8a109443a4bb386ae07625d8cba70f952ebe14f8104975b011c36f86dd13c6275c10a89d8939717142ca471d93961c725d5c5e10b192e2e022806a94ab15bc5b749cb94aa272c5d14b0f8af208140088a4f854604124e6c40f171a15b456684629397011c36e8a4e855b25bc15683f913b91c7638e89ad93be0ea44ee4735939a0ea44e5471d808e1b745af40038ca6000a230c4d70a3d0ab65c5846103420694587873501de0b3438e89db133e0ab44f4484f88e20e4442788750d460a5c32e86d113592ea628281da88c31cd42308b8b01de0d7c399c733174f277c4f0847113751186010804708c12e9602386dc9747103c2b68b589717295452ec0211741295652a804716c529565b18a4f8dbe292c0d285909497293c4ed46e98a16076a230c3a50a5e0e1a1afcba50dd2010c5d186dd06be007400d802108c11ba60218ba30dba0d7c01080090dd2066c0b9817706ae2e2c5594997949629741088a54932b265c1d48994974b010c1af80090dc12d4e5a98a5c94cb2994525821514a911860cd806108c21cd64c480d712dd11863998b8f171a1b4c23087350e6212544f04ba386be002402186e1033220a65ce89da86bf0d7c0218828974315341c346ab8d5615ea5cfc577074926664cc83b3132d2d7e4f183bf13b92d2e4cc83bf132921462b185db07261aae3558426905301b40cc89da8b23278c1e489e086bf0bd4021806d1696064c4f08b9d0dba103c5c78b5f171a1b4c2b688290b2227642f089ed06ee14541af88509053267c4f082f50a9a152c4ee8461059a27a421d82ad10512e764f1822b13b12e6e2a98386972f03e43704b8d89aa136c2064b6393c60ecc4ef4b5f93c20ec44ef4b5394aa08ac5324b43811a004259cc50515652b1627981ca94c72e3c00883f3070e0e14206855709aa)) (q (ReplayFast.packedGroup 6 0x11a403b88b307f22472234c427036e06e445488e3084e11a438588b107f2247411088f8916322d411088be88d3137c213846917d213642a485731162102a456c5e30b1d11a621388e317d222b42348bf317c6152433b88b187b2164a234c4691162101c474470b836e06e4010801088d3238c19988ad04a22fa426f84d917c611a420846f18de2022c38548b1866622b41288be911c60e3426f84d9081611a45f148ad837206dc21388a9803e004244dc5490bba2c12213c8e317ea109c44d8be909be136403b840a913722fc45681b703720fe448e8ae50e7b087c47e442797ea23b45f4807717d2152445b88e306660cb45ad88a90daa196c34b861304ee109c44d80e509b2137424588b11236247c39e88d49163136426e848b11620fe445d48b191620fe446048b187f222c439ec4730e7922a65ad88e5113722a444d48e591c608a447248b7916e226c47181b70372228c57288a987f222a245bc8e3036e06e410988a3116e2b941fc890297f32fd447188ad0426241248cc22912312fde2b9858e91ef087c11488f697eb238c116889e97e7137c26c840a84bf01d406a825e96d700ec5b54bf18b3a2c025f7c1b7036a12040b94bed83ce0942019c035006600c448589010daa234a5f5c22f044e241c35a88f48cef137c26c856d0ae2102a1cbc6770d4a0e5a5f4c8ef07f622ca5f3c4fd17852f962b9820291e70d241b248a391e6082410f88a291e723cc10988a097c72f8c110821511e52f8e47e820912092f860db81b900212f7e0a481d095ef13d457b474d8afe014c3a641ed857e07b25eec08b037d2f6e24e87368e2f1c5c24e87148b4316842704bd989ce26ea5ebcac900462ef20b5c16502d600425eac23904ed2f4e2d885ab0a752f4630186090a752f3e1ab850902da07725e6c5370a5e18325e5c35702b207620adc50902b6076a5e4c50902b607725e3c35702d207625e2c4e7010a2b2e565851697870754337c66f0a2d2e0e2838b83082902161a08085037d2f0605c83a3081d125e214849708892efe27c862e977b13e41b54bb9867209f45dc44c989f22ae213cc4c907ea110a13ac279065609d25ddc27b177308c41214afd95fa10d25dbc6330a592ed62798ab896a713c45a94b8989e22e22123c27b048d2ec62188104975b012c0ff4bab84fe08c42d4808b04852e9e278852c974b183c2074ba387e602025cec12703892e5e1a88ac28edb15443b685b8971318ec317447d8a6e11f25bbc4f315fd2dc6278863b0a590c7e18f82d28cfb013c0ff4247867a0a6c17c81e5055e19f41234b698aaa07b25b1c4f30a592656277899496bf18e41bb4b5983da15642aa86308cfb1a0433e4b558b8a02fc2084b538c6e14b2589c3f316252cde0fd8b36969716cc2d6853a965701840794371869e0dc2176c2eb05da058422d4a61812e071408c812500b62c845304b1b812a023c0084b138166020256ec29d05912b1e0978462956b13cc0e4836b0046024408c80108d0b1a143394a6589e22992558c579040129b6025827694d310bc08246b3841a29ca336c66d0d65299631b89de94c718dc29248dd89e62372530c097038a095412881250aaa07c252fc62304a5295e04b8ac894930e8429d49e9895e2bfa4f3c12f0591279625a8afe93c7012c008463d89e618f24efc5b50c5d18f631e852c939b1414349499786b2265a4ddc10b037926ce16589b1865e094a4d6c13506d5267e1a88374933313cc1b549958a0226520e0c33d09d2022c08981c0932f02ec59c4995894e14824c4c573040125be2ac81ec91bb025c56748d988c621d622f802b173521ce1a7830b06dd21b601481ea909f153c0f6483d869e0c3c1b9480f83262cd23e5c54f0f7f007c0f741c387b22e920a0c023028206cc0e184e08a87012455a42a981f60aa2103c04b040d10fe21f8542884b012c212476d8a721832368c55b0da11b2e01486ca8ec300140f845f58bea0aa23a6c55b005a14f239ac203157a081232cc04f0cb11cce01383848e3b156c016838a8dc708f419a45a38b4608f2298c5390a621832368c02d071111ee23d847709c11b3622b8aec8a8300b42a0465d8a9a197232ac4010ca91b2e2a786b5857a07c2356c54b0b191a8e14e82ee8d3703e40ee46978ae219d61ea85928cbb0f441c3465b8afe080a32bc04500d9194e2ac81f08ca314bc0f74643825e2ac2320c155020917de00f80450a81167e2a781ee8ad310ac595456189aa147a1cac47107620e522afc56d175515062b9854f0a7b081410181f1157a07ba295c55b03e1143e2ad81ee8947010c0cc806888bb007c0f544538a0e121a21ec04707b201aa213c57f017e080a137c73b0e7e125439c420784de15e4103442584de297a1f1c4330bee04121e1c4530ce90df601e8b7686e30c3c1b74001800226221afc24d00f7167c03d42ad869e0dc212fc03b1636098c5b44185853a0b120b8c57d040503d624d873a815708ec29d406f84ee0cbc11c8011020a00e626a84db08210006000803b007201bc07a817117120e9c4f089eb07c20f742b489e313ba0e4c2a0869d0d9202ac2c3418389b2137c206417181ea01bc4ed89e107c22e7208ac45d071503d6000838d0072011403783a7092603d41bc83e30ae60814167884f02e22e2408a89ea82e301bc01c8001071a124c07a837907c6) (q (ReplayFast.packedGroup 6 0xd9244ac42111292cde2758b36981f2cb40028b24948f13e45de82c10c6125160ab86e88d67251452c86b312ad25164a2821b044e291a606c4eb06762cde08681bc9297057459b42b9865e0ae412948cd919a094c26982bf0c610ace1598bfc928b2514107894a972b079c5ca4be383ce2f8a605c5790b95302630485b70c55301e06486e8980b0e6c2074c03969630062d2853a97ff07dc40d4bfd84960cd25fdc01d038925ae00d8068925324a4070896a882b13342688414924b24a406b892495f72bec596825497f30cbc1284bf5845e280a530c50714c12fce0f4854b058d2fbe025820297d710d4270421797d6088c10b89d697d724c4105892e97d32fa410c821712792fa64fb822f12612ab628581dd155a2aca5f1c01b04a12f7e0f4847e97bb00240bb4bb386a60dba5cec27704e215e455dc045040921461ac8aba8b6716cc4284b958132094243dc41b10f5231627b88c496132ac45844b8385be2ac456881ff175a2de60278b82969b2e342444b3b97022b440ff804f09192c265688bad081d2c1e1a282ff06c92c1619782ca960703245594af9899a18c2557c12f059922b645682c4955b05440644a6d8c6208ee5e8823b0b49298647e848894bb0e641f249e3808201240d449bb84720cd24d8c399081d26b634683668b2f07f42cb492182ae2e52064c0c91675247e1a681d4923b032c5bc491b836e0a7c55d4919896206aa060c0c70181245e0f3812b0599230e054834d118524564c68bad13e1244e5dc88bf8cfe19a226bc4d7117d24460f38b2488a31144164490f823e04c4008490d957e0d9a485caaf06cd242655781d481830304008490782360042482c2a10bf1240e16382c9120300a40f745a587e2169247fc29f002123f626d840a815702ac19a48fb8096081247ccacf06d6008c31048f7957e0da247acaf912e6035c4c548ed81c225ca474c2a10669073e0a681ce8c3f14cc297861e91cb0a8416548e3866a08dc29d48df804e0e2a46dc00f02ed235e02281fe91a701fc11e48d183ce0962466c25311930acc19a48c5826a072a2f7c4f70bdd230e27f81d491830d5c19a48bf846e169245cc14d09fe074a459c50f03de007c1f648af86120da2456c32f04ad22ae2de85c10a75229e283841090a307a411982528b7f16fc2e1853a8acb159453044c781ba214213cc4c704f1229627f8bde901f0cfc4dd4395807a0e5239ec3410e7900ce2ba80328b9f01445f741ed8ab207b221fc017087d16ee021880e8b3713dc4d64567807a2d32234c5cf0ace098c2cd85ba83c3142c0f042bb857611a208ac5570229143e016850e914313e4316489d87be297236fc0530dbd07ce01681f291030d4c5e4473d89da2f7234bc4ed16fe2f7233bc505096a1482327c4ed06ca2afc5ee45f5959e2f5c04f45ef86d62b3c03c8ad6826704cc0e545ad825e182c164459989d602120f0c359019a07822b2c0971739151627d84e70a2d05b60b68bb28a3b0bf41b444df89fe05240e944dd8c720dd226cc50b091702f4559427384e609dc03c89e288ff26c4163446981f617d208ac02b02290e4e1ec8a5c82f3010c07c819302ed037e0db81b90069036623f861c81ab009c05140778082230201ac025002100ce2ce85df0b95004e477807711b611a4019832d084e014c03b88db00660cb421384690096004a019c033121e089c47a4033845a1cf2009c8db09be136420a859d00ee0cc426e84690af2037c32c8033045a087c49088c511ae23f401a80d90aaa0cb421388bf000a004c03a8b0103e20af415f88cd0bf203dc16f825b000500ce03b80df1166234c485890f0066089c2b188f50726155419686a7084e035445c864f000a004c02c8beb02fe232206fc0df045e08b448340df9232243a03bc0770a9205e419680df16cd01de33b8077066213740bc832d084e00142cf854903e222ec2c785930b5a14ec2fc86050e3a0e741f240778a92137c26c80770b260f54205432d804a230a0bcc5491176137c26c88a302f22294450821d114e2d5c03b832d09161a5c205448b915e227426c84dd0916237c45541799176228c0bc88f511ee2d5c468854909b2137403b832d11fe2fcc34b848b11be23ea21dc549115905e62b985490446087c4838077065a22b40bc432d86660cb416f8a6d0c2505e603b891116ae234c2b985490662137448a843b11c6159448589130bf211d42f7854502f2166429d443b922e1364471891516ae234c2a484d309ba014c34b88b5084e24342458027004610ec23985150a3a117c44048e3922a2d5c46985730a92136426e858f159a17745f983d5121a122c46fc4731125228e451890111ea083445248db9176227a46ac19300d1230e2aa824f03dd10ee464843b121123060738426917722ec002801b084d22ee5f084df09b22c2245ac1b70372014c008470b8046028a06fc0df0e1622d245bcaaf06c922d6213804d17e522ce48783bb1215196e029865a8d1f19fc34748b1955a1bd206fc70b01bd21461d988508e171c2c2ee842709be1364458889f160611a2458c4df09b22c1a454c8e311da085446f470b8bba109c025804117f111a62348901045a2412234c2130436243a06fc4df09b2104206ac42711c622cc06a80df1186010444f442791c611a421381b70372004400f822111b511a65f484270e16) (ReplayFast.packedGroup 6 0x2ca4003850b15fb2a9c4c5cbd10c611016594813106d503860708ae115fa0e6420284011316179c2d385b50b62189c311801303de2fac481838b0596068c1f6498b87aa2d6c592898b11db329447640e195c20e6402680090256038418883711586069c1a9817a81c32b840958afd0732101420080a70c6603842f385a70b6a16c43138623002602845f5890305960c34459860f0926327c38280cd194a1cac27384e30de50386570812b00122bf41cc839b009a101420085e307aa06b40d4830d02f603340eb8cd90e0a02841cc8cd5126625cc070871299b3079c466823717a226ca5f5c29f17d52b862028401073214345a8876719aa32fc5704cd78b620e2a66ac8eb001232fc2f383ed0c4e188c015802d17d60b2a65fc5e316b628be51783f714392fae1508bea95fb13242868b51197e2bf4570c5e715c20fb257ec399080a10042f18afd09f2047c1b54cbf8a1a2d440988cbf0bce0fb446f81c4997f00241cc84050802178c57ec1b3197e13e457e8630997f06cc27c84e0857b0af465f4cd387f60fe45104cd195be0b32376c70f0e7a1bb2667c4170e6d333625086ea99970284501897312660f3407086f092f70284500893b12f628b465283cd0de1311662280a299931af436286650c920da43d5873d0ee132fe56f8cbe998f0c6448ac807191624d448a821313f933161868ab6998715543df4641853e1902660ca2d140208544fa466f842627d20e8c4fd0cde074265fc2bf08cd32f612c8253164e0cbc622421b940624cc10d89ee997703742ff48778df20a2c64d40cf8ec6126c2508876800f001c00280ce81eb03d43754cb984b21c141064217842e24d44ed821f13f929c65468a710436255265bc1ad0356046c0bd4c5f82a6317a65ac7f30e7a1e4a659c4170f2d241e011890699632d4407988df07cd32be332873c995b03f432a4c47988e028a46fc55311bd32ae00e890700d932a600e82ca841b27bc4ec820d1265329e07988df07c9325650089f504122782645cc950f8d321e4038c8a92d3325c14a82810e2d248e1a38c8281b725a406b80db124525a64b480e1124d23d605088f513171c4c64c45ff8bfe262a3f5c65b0fd62d6c5854c7589fa19bc0e947eb81421c144b983f913fd1e263f58723178a1e22533c1a9057a06aa526c50f18ea0fb2064c12b023603224a3ca67128e083c113894e928f251c10d8a4c94cf299c4b3820d14f51d9e643876b092a1d9a652c0e301ca248a64fc9ef193e24ca476c8ed12651fc63f8885c99470e9429b843499432c9c12c825300462c1264cc97b07f22872384cc8919311c1638287088fbb23fc19a47138e260e643e7cbdb0e711c4e286826e8e131c243ee828d0e251c1614a87048e9f1d3c24f87ce900f2f9c644834d0696201a645cc8b0f6609ec3d54c9f87aa086c5014c9d84fa0a4438b4c9b8f560a3437e4c9985161be264bc859093a214a64ac2fd0f81324e6498be70696107c3914c93883e1bf2648c75f093e21623a8c7df09421d425e1cbdb0e191fc624a88588e571cac64887eb0fe22f0c3d54c9199120a5437c472b85160a34391872b0dfa2f0e27f834b1785323e04b80f2991b27d449d82131401322e644828105161ea2644c4fd06922f0a3b1c76b09321d8a643c49b093e220a382c28105161c1246dc00b11b51c26141827b0e11321605e815a987330e42084c838e7a2afc6114c8186ae136263fc34f06e931f65e685ca966313d4579862c961b2c342b68b3098f7052433984de8917142c1a9848a90db2cfc43681c498f313e40a14c77813204940e246538ca607c42aa862a98eb007c0344c7389ea18ba099c4f7013204ca638c1e513d92da64f6896f92de2da43154c6f83ca2762636c975167e276a635c5390b7131a61d18054928b03244a28010892f043c24b4c6787e216e2632cbbd17ae04fa631c33f02160abc4074b93899a2e4a630c4330bf1317e219810498bb0a9c19a4c399872171a62dc39907d531661828c11101d315e09e810d1345186e00d809c8be30a8c17744dd8be22f3430d426986a6137203fc26900fd31462aa8c5098ab0a8c19a4c538a9e07c2628c01f03e1313e19f84eb022606f2626c34506c922e61a588b88a5700b429542af8cce1a041574c4b84aa094c624c0250ca5311e01182ca988b009401182c4988724ec06d898e88f311e45004c418c221cf22ffc0db126517f61a884dc8a5317fc29485fc987f05ec0d44241867209025eecc3717ba027a61ec005027530ee5e882c900520b1a61cc42d09c130de0058005013d30d630584f50c6130ce2c4839b07cd30c62e4801f058930be474853a985b0e645a6c50716992e965d28274974708e45d1468587e215a2169c68505a51726162855903dd171e2e385c90a7505a60b48163002130ae0118025059930562bc820497ff13441f985f492532ffc42445a3982a228203fc07f0b45249649280db125130a62d3862a984f10ac23384630952120a612c43109c12c0e2858b0298470ce41b346738ce619840c74a498822103c1f88a488ab30b142ac82c891830a744604c218cc2307e0c781071779240e16385551205090e45f8242983b01040344b2d965a001404d4c1b86a62aca60cc65b081d305e45f823e94e708945394be997d224d44f8821b142930561608bbc982718fc57b4c11957e)))) (q (q (ReplayFast.packedGroup 6 0x259c10a894e857b026c2da80070a16104426883f10c6216d42f3857117a1026e04d82bd079f177c61a42bd800e142c60d80070a1612141e7809b0a1a30d430584f50bc6104420784db057a120409785a599a2119a240c50b098212040ed42bd8a16104426d840f09ea0af40ef85a50e0a1aca35cc52f07491216003850b01360f3c091cc350c1613d42ef841109b621d409143cf8136001c061412389b6134423140c38a1630d430584f50bbe104420784db07320e740618463079e119a061c12f02461b84374409b800e143406187170136143400380c30e2e177c285841109b6103c31186d50afe014c35c8bd3090a241236ac6d50186178c5f446d5800e142c60d80c30bbe143438b841107e60fc420785e30daa077c05085a511da1c4c66046d5899221dc13a86d503c121de11e88c08e2f177c2f18c050e2e0fb42ef840f16a2177c2078bcb01b2142c20884db0c4624145e947178c461bfe66b871d005623945e946f1890a076a349c2a111551696568816d0dbd030e2d285bd0b8a178406180070cb22e3c32d8be88cb318c4304860316022fa2061c0070a16306c2d285c10bc2291c0ef87050d261ba437886590da2030a379c705014229c449286f28d27142c60d81df15661ba41ab8659063206741f6850f01851696285800715660cac2d28411081e179c26885711315026e261815b0975001e04d85df186a18e4003440981fa04ea066c71d08fd001e04d8007019717842128be8800f033404d84090b7a170420385c50bc2177c0538633148e115c1f384e501961a4c60788ed014e001c4b486fe81971434523871706560774065819d09851c5e129891104a9032e52388cd17a232840f38aad049223b406544578e3a094c593832b0056336222ac4f90c610e061f583e708ae11541c088ff0591033631c80cd013617142f088d2840f13e44c540cd8136177c61a8639019a026c20385c50bc2177c0538633148e2cb427288ed193e124c1f580e11995033631c809b00fe101c2e285e10bbe18cc52388770142081c47680c30e3a0f9c47d40cb92d23262061c0a11971026e04d866f0136166c05089230196033406180a70c6623b421384e5163e327c61a84930bc61c5a491c6390136166c0668b2d12e623b427285a70026248c06180a70c66327c249871692e730d404d49238136178c61a40cd81862ecc04d80cd018630d433785e311a71c144b947178c1619bc49188ed186a166c55b871711a625ea061c6390185299e07a8c5b12d3333439b40c38136030c2cd80a70c6630d430584f50cde178c05088ed09ca327c24988d3198a04bc4f18463035210ac217817a91a7124c2d38013199a1c5c39b40c381360334061859b11a604bc1888c350cde178c3828ccb096e0fb40d483811241234e04d866f0c72234a38acc8d04360a361468ccd0e1e09ec38a48d38136033461a85ab11a6230618c8877836a2302327c3410c9d1c5e27a83eb0caa0e6c2168bd28cdf16d461a409b8c72026a064c90f06d50276186835b0e2d026e33785b50136029c319887709921394064809d000e1a4e24986fe813b0314119809d1581001e57d80070092299c59340c98a1a21dc264866f0b6a026c06180c909762f241958255013b094c012809c8193026c33788770a1603343498bad018632344b480c9041a06a40f3892094f70cec0df48778cde16d404d850d0986179c5758a2f0e63107c3984771978a1dc2394cc9b052a21da37fc41f082e1bfc644872892e727f45fa8932924730ac31046f38de6325a384cc97193a2f0a320c4310c8119be04d870914f618e433786330992028447688fb8de213940538705019a23ec64f4717836613e419a82b50c611c26337830d0c72026c31984c909ca028447687170e1223ee47d8c968e2f332c57586f08e13029c38280cd0e12324a378c0a111da25cc4ff893307821bc2379cbc317b61c5c49186f291fb23f42484a7b95be0e0c5768557059925764ae82290456259a4aec95d045a2a6a337c72b0cde143404d84c3014223b43988a13140208a449d454f8a96153c1634751842608b453d473197b63334398428d85060a343a8466f8c7219ba397c50d0986280449d8a2501ca0ed439b43898a9a0e22337c09b0c661cbc18c829d05ea143426180a7179e19bc64b874f09fa0d240ea866b0d160da414a88fb85162f0a397c3190a1a026c26180cf053a19be50088eb12761c141aa833504ca19ba395cac917ae1882202c33b06721df2070c7110e3609f4397409b813610140708b290e5616d459486310c0618242c482b911f62c9412a832b0666238a47dcb290c620ae4301860903660dac16182530656238a04dc40501c22ca404d872b87ce08ee66b86310c120e2a04dc40519b603842f185890b1618e404d8b2907160f94249859f0c6618c43018cdf096229543958bef11f608ec65c4bef853a17240cb82ef05e20d545f7472b91da029c18688fb0dea139c670872b19a625ca670c0cd1971337e28684bd0a0e2a9e553853a99bb0d04145869699b710140708b290c422b3a66ac893092a222a5adc5b50bcd10160708405000a2d6c1f38027005600b431c8cd5059a188c2f34cd587d6124c05386330bce23b431182cb053a0a8418c8bd3096218742c081ff019a1bd42738c9f8e0632243974b5b81c22ca42f1858914da) (q (ReplayFast.packedGroup 6 0x2974646820d03d2325a1e8cc11037d0f3e31c807b000e03cc26480f100f2035405e80bf06b602e40538633196e0bd41e785e307a2028c466833304920fb448389b287db03c405e80b9017e32dc5d6854b0c4a0b040d48c8d02f604043f88655194e105c106828110210f460048023187d0f3e2f385b505690356097860b0cde035423242b58186139466a8517100e321c6644263823619020f4c2810516105c3ef407b800e03cc26480f100f207a403d829d061a31142da85e7061a0a742a780db096205841f6859281b7143414e854f0b6a12ec1ea85891652098a03dc1e90c72001c27280f1017e02f405380f3092618cc1ad80db0b4e16d446f807b002623a45e98c330569036e31c800701e202f405f835b03d2132427280b9014e03cc24986330bce2eb41e781a301b612c43208aeb07a20ad21f6c5070ae215bc47e42b5900e321c15a87cc87a3025459088cc856b24cc1e089fe81b7179c28684e50976030c1ea8b290c62180c15f82b50b1616241ad84930c66145c06d88a311c50f3e003863901e202f405f84e5014e124c319891483d3001c07880bf01e601e4264812f186a182c25b866f09ea178c24180a308ce009426a84db0816196c58540db892618cc1ea8127014e201c6438c8b1991030e27e84fb0fa1014e61a8b50800f014c06d80c3000e14342de85c10bbe30d45a88b8f1315026e2ab838a80a7132406180070246014c2588cce80a718cc04d80db0b8a001c28681230bbe30d427280c309260f4428b86bd0cca0f3c2e085e1097607a41868cbd0e3a2fa41f3805304050f4627e870283d3030c06d85df08a2001c04d81230b7a17042e285e1092618cc1ad861d07da0f444668ab1065e0ccc585898b057e07a426785f911c5114606d85c50bc221cc18883ed95622fa21bfc34909bd036e1bf80db0186124c04d80070c66143420785e702462d442da859b07a3139438083cf09fa2b2a1bfc0db000e0dfc188830d081e179c5d2865b0b6a1c1410d43cf8e1e1cf437a437f81b6001c20785e70c4616d4481829d0c1e2fa2146c0a9123d036e0618007024e0f542b88b930bc60f3a061c0db0186001c1e885e10b820a3455b81ab02460dfc3e7871307d50dfe4758451009e1cd2146c0db07a21784003812314ce1d4211dcb5b06fe049a06dc3d10b821714003828d024e08ec061812301b60c34100866f0f9e114206dc00707a20a3411d80da87a3001c207828d8186001c14683d10b8a196c091866f0e26114206dc00701b6048c2e085df018625a41f68a2e88a3120450043ed8cde115a1e8c28d16b6030a146c0070bc2178c2b88b93051a0f3e566863086ff17845c985710bc61b5426b898a851b030c2f180070bc22e4c2c582638e2e14e44c5423b87d6049e2f0840e81b7030c2da8a46819b141c24440c38c720334003823b01b6030c0d68127024617141318ab719961c244bd40cd81b6030c11d85bd0b8217142ef8263156e03341f5423b800e030c06d8263035a049c11d8ab7081e048c389897a84772e4c0d6812b156e08ec1f64263800e178420780db01862adc0918713197d03d627e86630cd603740ea40db851a0f3c00380c3051a166c07a826301b625a2131c007188624ec13183d081eb103c1cc837f01ea036e05080da86ff24ec5098cbf045e28b2146c00706fe0a340918968851b0dfc14685e1000e048c49d83d1945a0f3439b437f851a16f42e085c50bc2177c1f580cd10e62b441e8428d851a001c3b3840f0e260e841cc80db01422e4c567840f17fe30dc15ec8a707490a3613180c30ea1098e003840f0bc615c45c9898f02462804518826314da1c6206cc32f05423002061c00701860c44185828d0bc217145588123057a25a406c42bd87d60e641ce8a4d01ea251a146c0c306220c2c003840f0c1e32340918969073203d2091c5ff1976039449340c38186001c61a860b09ea169c2f185df0b62004c2cd828d024625ec26a8507158e033a146c40f073a30142cd88b30fd609d45d283550c260a7459180aa8187030c2f085c5057a0fac1bf831106162ac41f5821b051a1cba1bfc5c50bc2177c523870519950af606185c50bc20dfc188830b15620af21e8c399073a29343b3894686ff030c2de85c10b8a17842ef80cd148e332c050897b194a1c4a066c3ed040e028438e865b1971030e003840f000e030c2f180cd06220c2c5d2860f057b1c541cc87671919033606185e3000e18cc31180cd057a0c342648ba50c1e1bca15ec73101b328b4500822d1275033660286ff07d9030e06180070bce291c57588f48187001c2f383d101860b0406684cd06d623d2066c007180a1212061c00715f2104426886308137026c33782bd0bc2026c2868007018603342de85df01b22e3c32c40d98bbe16f42e08b5101b2065e5e8847f059207a434940d9832e1ba2066c5df0b7a17044c58bd1099e13e45c78ca116a207a4455830d01b22412061c0c3057a026c2ef85bd0b82142c003898b17a2133c27c8b8f194207a445586f11209030e15e809b0bbe16f42e085e10a1606d400383ed07d60ffc06180cd06fe22ac150860508a1033615e85e1000e026c2ef85c10b7a0fb40618bd10199030e10380c308ad1d464ae8a8d12aa08bc54147178a7608dc60146d58b6a15c4242c41109a20fc44c542bd800e0af420744818ea2) (ReplayFast.packedGroup 6 0x303243ac4fd09ce0d940cb868b010619ac0ea80a701d9205613e81e88e5f127c397480783ca09ec52d44d7893e135a3f5c4ff029213aa3efc33f18b11dfe19b829706060d82321c60b0c85021e04480870efd09de13b8bf104e11de61a5884c8183030413b4763916e074a39ac00b000a1cd23b0c29d061a0b223a8c34704fa320a146c349050e242c146474f86b22ce23a6c149093631d2374c0bd0dd11cde1ac80bb03b11cd62828921016a076a36ac4fb0e5d03361cc80cc8ce708cc56a827115821b5412844eb869219cc0e9444589d6044c222406580ca017c008454380f2008c2a14291852223dc042473189e214141b581c917ae2ce40ee80790a8516762ba862f0b3a050a2bbc59d0aee14ea397c4e30a2d1c7601388df07161c562ab86308e2700841e9838683af013c0eb82e515b50bbe010838482e305c417781fe8e130bdc6264177803a010c07c81770d8e04fa37fc04516e51bce2b98aba8c3314bc30c40f586920cec27381bf0cca03d44d6445f8856129c22f42c5865e0b12378c09316851b964df893502fe268a36ac55517e1037e06f84268d830024372421b84361b0449e821313ed1b06116821512611ad618186a785160da2351c29506d11a5e1488c228d2702ec5e5468795ee19bc31f467981760d6456a4677866e0c141b2466d87820ea449c462787f2286a185c34f06161a8a105ca4b04160874110820914f1082e313820b14e5196605f82748c83019c079462794de083c54242798852043413c84ca8c4b0c441bb461387f20fdc4be436386920d8a302c34706cd17fe03380f088af115c35345f995de0d920c7c10b031d17862da862a888b313c33684448b4b13d42cdc63913bd157631c8af6855b0c2c156454f875e24f229cc06703590bae14e830b069e0baa26bc10d134d134e1fd8a20898f0b645c244738a5e14d42dc4471808a1a1a15ec60b057911be23789c308e628aa237c47108de2722260c4ef0a3d12262448a03044a27f2244c221043a28521f6c4f107d9121e01688b50e9909861308814890b069403644818086235223fc2dd0d8100a601486b488af19e40fc4451857e3122225c90d155510b60068c3c828f051c1a58c7487db18ec31643d18c22074a1c0c80f0c22137a1b1c29318450af614e830d13cd033e17b836280ff012c5f2407b857a103a029c20103fe14bc3b0400780a601fc00385e3148d001e029807f000e177c523400780a618e4003807f00f6179c31180cf08a10cce01d84c6839f0d2c0e742a789de19da124c33f17b103160628ba284770a9c63042078666004c2d3825483d30d0434b40cf812602342f38319065a0a7416580f1023e032e05c801080a701fc17a807b000e18cc31c80cb01e6020c33785b509ca014c2f085c10b7a033c07880bd080e10941f581e8819f14345a884c307ce1c744c58253171e0cac21280ce80a7001c065850d0c7201fc2da866f00f603cc04182f50c6608ec2f380bd017e02e45f28053040e162c5708ca6840f13940f4cc8d0e9e32441a481971965032e00380d90195065e19d83d08197032c003807b0c7203c405980bf014e03cc03f82f50c66065c14e81e9186a32443a784fd06920754335868b06ca0da419d833905021de2065c00700f6143407880b3017202fc0798197053a07a461a8207049217845f28c9500a7014c0654249840e179c2128b0a840f009405141e98c460cb462341978c7201ec18c807e81b706dc62e40cf961622a412488c880ff001c03f8c8f019e177c003807f00f619bc079809501b6003409d819681b7033c2f085c10b8a080c5f440d9817a03c2067c07f000e16d42f380d900f603cc3378095071608ec05c80db09261d9c52e80ce81b7001c03f85b50bce143431c823b017202fc5f2807b0cde139405e80a70c66331c64680db00a6130c2838b290b122bf2067c4930b26033c2b8856f0a0e298458d8101090d03662a58bde80ff03642ef85c10b7a081c06c85df0b7a17042f0800703d202cc03f83ed01e50ad61c080a281ff0d1c1a2880881b3001c07f80f301e202e405980d9030313e406440d981b2188c61580a281b3179c2b880a3188a30ac30480d881ff0ad403d8007081e2ca405c80b301e603fc3118c2b0192028a07fc5e7165218c42a58c3501e6103c05980b9017a329c06480a3188a008c14e80d901fe06042b98a610ec632321e7c95f077e259a1c0c00f02750ad615a85a7002607a403d850d070210045a886270caa15a4216844b098230cc5e94381856a001c0f480b3017201ec28685e30c46240c1c08cb109850e065948381098210ac2d2813711fd0ad603d850d0bce014c61a80cb9652130c25e86310b12162c2838603154d02761a081be80f7001c03d85df0b8a17042de80cb06220c3404e80f1017a02e4059835b119a2f440798907049226ca04ec07b0bbe032c2e285bd0b821784003863303d2029c05e80b9016601fc188809d186a0c341ad82f5056a098c00883cf01e511460798006832f16f42e0819687db31140518329079f009c4c5802517a2134c2ae8c2e819701ec06581e981e2001a06ac00b000a028a03dc07b0992035418681ad02360a7400380f1017203cc03c8b1b1889035600380f1017203cc1e7826316360f3c31c84c900f6001c07980f100f2035405f80a30046009c01281ad1706))) (q (ReplayFast.packedGroup 6 0x3d407180d6876f13cc0e4836b0046053e1ab814f00f22ce21cacb4b00690e4e27c859a8723168c1bb438f86a6142c3958ab2871b17842da8c090c0622ac38b85890bc90e1619d814d09fe1d8a1bec58f0a96152422a42e3836615a45e083f315ad05962848164826b10ac27b82e30c1630d409a88c50906119a196c14509210bee0e284f9184e1152171c4f90856182c09a84a908c5059627c80bd03b62b3c5eb808d02d505762188165023e2eba0a9c15302ba1bc215bcbbd159202345eb82208567236c139c0b5015e0042135c26506ae13dc0ec806982c601a2132c0b5178d045627c871d038a00ac08a838b0aa6115212fc4f10c761482112c3850706001435c42218232251210cc33b060a2dfc407421587321b4a066c4cf0199083e28284f30a4507c622384c5089100d611982a304a600d456041ef89ee2b5c23341d783ae0bec17f882483af1d6417b875e8333013436e418989e218c2034c6f1159d00ee01d8068830f0464378414f8a0a05a40ee40f982b22f2c0d380af016a04b2072c90d037d037601f84570af501fe073896a80eb2ff40f7407396ba18b2038c5cd0baa2a4a037c21f12a501ae28286d680d3184c4bb40598606337201ec08b12261cf201dc61309a500de25c8afe8053079c47f401985ca0b8c19a4003806e01d40014017802e28ec0148a23077e00ec4a08017147601ac01e8a41003227e402280591486005c51d88f1065a155400f8cc3141625fc0f8853d049608ac2bf8a1714560acc263825f11ae09ac4c840599416005c51d88f1045a0854115894113f22e1c50b403d80520fdc511403b802e01fc51d403185462ec200bc01713f2006606e802900e6288a00bc03b1282006400b8188803325040728a0a802f00ec4a08b57139200c40148a23078201a400c89ab002e01643268699087e291401e897f08a20662034c03b128200644d5818702fe285c5ab89c8807700ec4bf803d80520fe4511403b8052288c47885f713d6151c0228be50ae62aec1aa82cf003226ac00d803b084a09940738273087a2e2c0348a2b074e0f840a98a33139200f407c403b9322006c0228be50ae62aec1aa8019007601c451583d9139601ba038c9c9006e00a451188f10bee27ac2a3857315760b3c022801913560e341d480f914660f84242807081f311bc361403b91e217dc4f58b57007500662b988f1003211ac0eb89410dfe011455d801d038628cc5f2835508de03e417189bb002101ce1fb83f914820cb44bf401980e61b2c4f5801917ca01140a78940803300a451180730d9627ac00c8b57139215cc0eb89410dfe11c40cf8a33074e0f64515803d07221a7c34c83f708722904522843b0582267c18d41d780e61b2c0ccc14f13d501ce0388189128101c647885f713d600ee50b821d141500a60cc8941005228ec01d8b6513f100ee505803b005228ec10489eb0d96084450b4029805201ae4f58221141500a601d807100d60e9c1078a2b0ac606644a083dd146600a44e4837d0d4a1b3c20985db141500a62ad8199128201ac1d3820f1456158c01d802b11e203e4021819315ca01cc01489f900d207bc0f880d116420adc19a82e503ae235c4c8825b16d500a601d82190052285a107c19912820e4c1e9806b1475066601d807f1476053c4f586cb0313285c1148a0a829f087c50540dd91d627aa03fc22d141501c608a8a4480d700ec0358a17005227ac113820f128211c44fc40298ab600a2035c03b005608bc1128219128227ac4fc86570ab61b4409781f08077282c0358a3b031227ac03f80dd1456158c0a7846b007628cc1db85db071e1a943678413148a01c41ef403b8076264403f8041031227ac016806b033228ea0a7c06b147606244f5802d00fe00ec4c88041029e06661ee822b0cb9053e0358a3b00fe176c06e8a2b14660edc2b1803b132206244f5802d08d201c4522853f0b0e1b2434e83951392128c0cc847f029d11a651d83df8456285a06ec07f031203744f5407f80fe25020c4c06b044228ea01dc06b147600ec11089ea8077156c016806b147623c403f894103120114243853d145615e401d8a4315be0e9c5bd825f0d4225fc5ba832d08d229020c4c06b1476053e10a89f881bb156c389407f80d608b451d406b941601ac5158393128201fc10f89ea80d701ac4c8803b141615344d580dd029e15b42c9838d11e20e9c1ef83db128228cc00a8213031227e402c864b0d3a0e44237804f16ae150450b821d13d5053e0a7806b80d60104025894113f2084c505465d890a285a035c06b141501fe016865c80d701ac4f5889d128223c42a0821313f101ae47589f900fe282c476821f1282008403548ed94160f7c476407f817e01fa476c21f128123ae1048a0a91cb152c2a4862891b7076c2668ace8caf007c32b42d585ba0b5408248d5836e2c6c10348d386aa08cc13881fb11a62c6c0db8c5491a70d5411982070ce72b9c33948cd86762bc2321c4ab0c8521460da885089030074240445f89de117a37fc3e10dfd230646d8bdc916f141c524471791561c5a198c33117d522d621584a901991a5e1a486968bf317e428b419789da065a06bc33b069213f41b380d71211112e19d844a916712b457f408981122ee20cec19d063122a619d84ed0379229e21484448dc302f4370436184fa0d8243bc33b1822) (q (ReplayFast.packedGroup 6 0x12462c3886a826b195c248813489bb1cf43fa8c0d0ff5124605f85c501e203bc2488bc1060f006c036418b860e062a248c0bf13610e560f287ae864b02fc2b642ad8d761af4335866515ea13aa0a1c2fb10060c941568341011619a433388370cfe1a0408581e502860e5223fc41d0fad0e4e05f88d2864b0c9431c82ac864b203c39e87e885c71aec35e866b0cca2bd4158c80f1045064e0418192848b17145ea823f81de03c400d80a2826b04d4410414385620c942fd8c29048904d60a18513083e04d20b3c399069a07540e980a7028a103c0b3859d0a4104d63a38657026a09a43ed8135028618cc286834d047e12441c987550e7a0b8c3a54393872611fc3a5449189fa198c33581d503a6029c0a2864b082e1d9223fc4fd0b4a17842da847f0bf612442bb875a89231da462781130cc6199c33586b103aa074c0f880a7028a192c248423f826a050c319823f09ba0e443d344dd8c660c5a11fc4fd026a050c31984dd047e0ab417dc84d05f6200a11fc837101e19a433f833f10060794118827b011608fa26ec135028618cc2d2859b0bc216d426e85779812180c45585e889bb2f341a6883709fa203c331866b0bda07542bb8acc84871cf40458242898709ec63742fb98822bd2171c8a109f2141c1ba82fb05c60dac1a7837717ae130c160813f165e13745b0431786ea0d3c18b83768c0f18bc31685ab0b62180c5e885ef915616222bbc0a702cd15a63c781470e95155606a80e88287050c298c41710fd144620e887c89d71e3c39e87ee89231d941bd8768828704d432b86390922124c23f84f5085618bc36d85ab0b3a16240a14491826a195c275849085f718e427c836b05c62f5c17d44919042139431c84910fb513ae09a848b09a512461cc834d09222f9c0538b8e810f021c458438586960e1203ac55500e911f623e857685bb0b7459d438f892a1b52196c48b071d03762b580dc84330d242b4407f89e600da020c04100fd064e58f823306a2081c31a417786921d8a0b6c19302ed05963008607064d04d620b887f10d6107c20e85ef0a2214540b288990d0a18cc27287470fb61dbc410813505c613d457b87a713be05b209ac3990a0e222c10c87a7026a22845df88370a622f345e98305021e31e42f9832d09d5086660686630cd62aa432681d482db200c41b827d0431059643585ef083a107c319876f11321d1c41080bd02ca0d1c0b681670f4e21344ef82ff0c2d17be20b887f083e1d1c435865d0cae1dbc27287db09fa20842f787a705c611fc28b86c50c92295c34dc2b3100517be272833b061217ba342c34706921ee232ec6570ede107c435865d0e8d19be1a3871a8cbb139405e816502da03fc42687a705fe1f7c3278877106e200c337888a8caf107444c45ef869213f43b185f9028a22d423f453d89ce0cec2fc42fb8732141c4508bbf026a2f342988bd3165e31e429e42e389f206cc34282fb178217bc1714135977e16ac2d884f913be22842838135022a111a248cbe718ea029c0a284908c9b029c0a2864b82ce1242321c41d10cd16262c485ea8923141c1cc89b1171a167424843a1852e22ba17dc5c116622bcc2ef845485c706cc27c8685081e0b8c1d082fa864f22ac45b425d84ba0c9a30bc815100518563a888028c0b0ce45834509850222ba159c34704fa308a0b5c6090c55057607780f3017201b2040c50902ba0204049808d04e605ac0ed40818a12057430282b302d609cc040460582620712040cab30656020456745b380362fea2bbcb330aed0a9611982a488a30dd41bb832b0b6a114412a448d803e00741628be285bf2a3c53e820914d50b7632d82df05ba12322bac5750b6511462da85e108a2094a16bc6150c2e0b5a1cac83718c61e9a152c1fb054a037c19a41fd83fa1812152c2a503fa0e5231ac8c904a10b5e16b88e28c270cbc0828b208c0b185c17845e58f6e051c404416787322e3a018c167006106de0db8ad88b972b445d68ab103fe2e045bc45b38b42172a2c7c2550aaa09422c3c635113115ee27a86428adb17145d24569868a1f0a2b1c2e706b5156e3cb849d0f350a1e14386048a9f139c27187908a8320dc2a0888a8a972f343564547883e1cb22a0cc4f0f4d0ffe20f846c87770ffc23d43ad877615041d6854e8a83289c1e389388777286c50f83bb126d14fe0db8c248a7b17cc24845218a0e148229dc3eb07ca15341c542fb95e60bea291c3150952284a290cb8d092114762988454895312a40ebc1d7107112a60eb84a882df05bc0b38010895312a43ae44d3883e1d1a262c2ff09530c14411408189a2020212bc23704ad128e1d18b4c893f19542484487852a1472242c3370e1105560af815488630244218447f8ede127c445446f8a2e1b14324876f0cee20da0aac155002111a61cf83e488af1dac124882e85770b1452f82cc84bf0ddc28181a304bd0aa615d82a908aa11262998c6a801f003c07d86e28877142c34d8b02887310e45a9843a888f180c5e888ab186630141cd8b450082102c0e283f3121d10f61ac87308877223c210873a887310e444640e58676039221cc41f0e7510c604c8010882716dc2d7853a87bf0cfc0df43d9896a1302110c4f318ee2ad41b5800b04410f4e1a2884681eb0d243e840e3868e2062060c23306b206d42d988e9172a16fc48d80c081af) (ReplayFast.packedGroup 6 0x188c45641f587322ca445941f185fa1d720f0c56f0c3e164a0e5c62d0c5e182430185bf17a617ac2b98274837f022c60b873c831f0a741654169817a03ba0a1c5d31471043615c8c4a81771a543af40ad86a605a201ac639062d003e01a80ad0b0e00d4319810d177e16ac2d884f913be22840df80ad06ba04d428688930936105c20f887f0e8e142c05d800f022a12f42238522821b06fc01a80ad0c66139409a850d0f4e224c27d849b082e21fc0e5880301161cf433386650cc21a340c7883715ee222c25e810d0286232c45e819380460ad20c7c305031e064c0a281e11041072e4ef85e1071a13d42fd8837114e222a0dfc0350c6606fc45085fb09f202b4272813511261f6c1bf84170ce221fc35780bb1116125c3038836837f04d401a80ad082e0d7431984e50f4e224c3ed887f06920dfc1c08671106e199457b838d09b9064e19c834706c1063e182818e8287198c0a1866682c71cf440040ad815a195a0a1c6b1035e09e2056c0ad028621aa05dcbbf0b5616c405d88a0828700d431983770b460c5a056c5a9026a02b444981430fb632d4331866b114a137c0538343069a107c40682450e8d052e3088cb4828704d401a80ad01861e9c31984e50fb60bec0a1834f15a5051e27a862f0c5a16c42d580bb8c0217bc57940ad826a00d405d81470c66277c27a87670bc217ec2da8bbf015a1e5442d8429088a209c20b838d10a902b601a86330159051e31980ad10b902ee01a863313be13d42da8bbf026a14343b384bd0176051c3ed8149138a1b04052879309ae21620a3c0350c66277c27a81350a1a12f43b387db006a18cc09a814918fe05d44e240bb8c6616d44ef84f50bc218cc5df850d097a1d9c2fd879f110604342f485bd0b822f4405d813d0cce26e435883f703e103fe3da82930f5103d6159877c8193145c35d866b117220e205dc4570f3d00d620f803480d308e42c440358326051c2728135006a01a444984fb0936145c35d86c50cd619241bf80bb03be1ec430287c2817713ec24d85170d8a192407f80c105fe02ea060c7ef0566202205dc4fb0936145c35f86610bf20ce43f7814b183d01a652b8746806b064c0a384e5026a00d405d80c1112613ec24d85170d761b14335864906fe01a438883090d4d01a603487da818300d4272889309f6126c28b86bb0d8a19ac324837f0182032438882b30e35032613280c789f22b2404680c8817704d40a38193006a139444984fb0936145c35d86c50cd619241bf8747018e1f6c05d873704d6058c63240c7990203063d880b785661ee201ac4e5016e13ec24d85170d761b14335864906fe00d452b87030a120e8438d80c10e8900d605b84e509f6126c28b86bb0cd60dfc3628649018e295c381803507421d1201ac5b50069031e05b84e509f6126c28b86c50c92295c390866f0ced02de39d8097037e03d40638831118a221439786c50c9214241d08819016e224207ac0e301ea02ec28941bf9902030a063c6770d221a2419b830509ca17e439784a1110a031c43c4193883e1e9c0a381350326224c27284fb0936145c35e86650e7a200a0c9c4e50396064c44984fb0936145c35d86c50cd61a0c324837f054a06fc37b87770f061e3c119835901760bfc1a2814b04e231340fa831e837f145c35e8665067606fc59b808304920d0c1a280ff04321c9c4218233017606d461a88e909d5092619d85170d8a192412442a589f6126c152833b0f4d0a9628b86c50c920d1c124c36505fe21320c9c4c5032613ec24d85170d7a1994124834505621e3a124c5170d8a192433b85f906761e1a0c9c3d30325072e27281cb053a224c27d849b0a2e1aec35e866b0cca0dfc12482a50eee21443c142a5853a0d74286833b037e2cdc04182a510a21a1c40b42a58f72081c55e42498a2e1b1432485088397072c27282a509f6126c28b86bd0cca0ab412486bb0cd60dfc18e8679083a0b8a18ec777101e1ef2124c72104921bda171c5c5106a09243d242ad900a09243c142a589ca1cec0c9881901ea02ec46941cb89ca0d1c0c984fb093611ba0c9c8310fbe1e82090c32f0591031e27b80970241024659785f1027d00d6119835703662b041298091054a0cd413880c70069051e0a384d282d32f5c21d8bbc828f14740a38643091604d4272841d018622443ec849b02d2052458f851705ea308435f4069817601a20b4c7d90b36207a0a3c5a50a3a139409a80c30266126c28b81690d761af43e485c30cd619944528147196a029c469883a82d3030c0b487db09ca126c28b86bd0cca1d342cd8569055a0b8c18e85e5032606fa0b4c0c309ca126c28b86bd0cca10743d2880f10e620d2099c41d1121003e5648bd7001e02340b4873680d30d5c55981d9099a0994034401d803a03ca090c133039604842ce8ad716422c4a2cec0b900ba03b228ec51d0bfa21aa28ec59d10d5003e564808d177a13e40d9835704ca1bc456b80c9001e16ac28e459d826a122c2ce458f8172163a2e1c7c9101a166c42f45a984d221aa2cec4e50b3a1f6a2d2c48b10d5167641088930b370d343a64597851e31ba190c5a905260ce464183210485163e02e80f08b130d5458c4135826a134a2b6c5c30b1102de1aa81b30466025c560858f15ce2d2c2df8596816302c405b80108a270d540d98233012e19ca275c58f04ed))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3c39281bd013a0d2c08481110005019622884c908a22e5c03240f783b61e7a064c0f70ff9019622880c9022e04ac131800702be019464b415f88a2001c06481170256098c06b80650ab504ae3f8843901ae076a08bc1df0fb5032622884c908a22e5c08b84fd08a2001c00a812b178a13943c6879306960bf4064412b822e046e3be80d70fe5045e2288007002a077c5cb84510e52322c08b81a51401045e39489fc802b0a74186801481ef12543fc40c584c601960628064800731d40018be6802b01a4618400788a2001c1888547002a13f422884c9000e0c3417a834901ee124c20f870f06720d940bb868d028a19940d4810715561bd207bc34909fa14f407b86ef051611ba07bc4fd06921394064c53d0a2e17e436283390c92121c3bd401588a200542bd84c9000e0c4417a81df097a06b200ac451000e0c3418882f503be10e426480150926032407b812f186a182c27a81a908ca118c2878553085e0b2c0bd832913c609da07bc49503b61fc41c2884081931dd427381ac802b11442648311087213ec18682f50192005407b8789069605341bf8c7481ef13ec1a4853d0f1a13ec0a6840502ed0056305812f086e0c44186817d05561ca45048a01134224cc0ce8015137a03dc08b86450db214a2064c4fb02be046c2a780c8823713ec1a4812b02360da429e8691088e1e2a0afc729097a145c362864906d2057a0d6c7750e021f1c14887ae82bf1eac3b886fc82570d2427d88b9029a19ac63a81770d16138c19c86a30e19046e14a828b0e0d034e0a68176800f077c2288007035606b408d812b00d2034c0af8327040a14bc2b989011681031605080c481cb183c102857307d501a614e894b00d209e2069c17b078e013c072400788a214340038b970c7e250c50c82291419001e24981df08a22c7c0dc84c9044605140038943143202842728c8b130231d40e8834b01a61c9a111c451034e04ac0038943143208bc1118a3d0b3e27b220ac6970de906e62868451053a252c15e806904f2069c56e81850ab20584301850f09760d5406f8c33015501a60dc8068878f2d045f4804f02f608140048650871b126424a887086b30d64500437f89ce1e4a1acc9f51982323410487cb13c10c9e0728be8855b0ed4551422d845208b450a42a5878e287212ac01f195106f61a084e70379074e27c8b7d08a9059e1198bec82c7074c0b3835702c610520e9c13302c7059c0b183570269058e0b38163064e04d20b1c821071a059c09a831102c6134c1b88ac306ee0ca4195835906fe0a9412a4163826a15ec264834d06220ffc20e87a302c613f427286630cca19ac35e81d30a2e051420b84930356019c156886e871b02d423f43278c661892169c887055b127443e4289869a2f9c27384e30f39090e03082ac83b3150c0d5416782ce224a0b5c28105a5059e32b8821093621ac0b382890c661e9c0ee833b0c660d3427e8803046209f439e82430cc6169c335816b0c56075430180a7064d059e24d886b104204d432b828904c6059c0ec84d282cf15ec20f8747071a059c2ad875108ad059e27e8067000e059c335868b0d350e362728281080a267211ac007071907662da81d906fe08d412a44bd89ce138c3b944a580c20042250c0b30819126e05a87da88d31ebc3a88774882b003c3b54289899204d213fc27f051209f43d6427f8f8a09fc3d542fb89ce0d2427e86bb0d7a19ac3328aa903aa2aac17d8a7a86a7029c11c41e996de105431840b5816a20da072c59f042d02d605a85a501ca02d42a383531585076e24a879a81cb11a405a800f09161d7a05ac8371042134c32b81e90b6a0dfc072863313be114405a808f03b503960f485b514ae0d1c3d38451016a020c14080e4869f10743d141e988a213243d38451069e0d1c401884d04fa0bf40f4449785120b4a237c4e505a62bc419c86ee88d3107c00786ea88af1fe424e87f688a3003c3b744478d120e3a169c4e71199073e0a682d3039d111614d81f71172053416940eb819603aa1e7c3d3079d10ee004800502f50f4e1de83c9079625821d0ca37077e28821c0c06300ba00420bcc1790dd10dfe04a88d084eb02fc2e3827486c315c420742e380b60abe2588468846b0b8c59041dd8b6a0aba0ecc5b504c62c6c05c83a317822e3c2de85c1131502d612c825503ce0cac11a892103ba076426a80b504f2184a152c263054a016c58d42a5811e098c0aa85cb054a2c6a1acc623122e0b1c164824f0236091400882e380b60b8a139c63908a103a605f80e883b7248426784cd03ba076c19480b504e6241c08243578c7218921a7c29d17960564132830d015e09e41a741cb9726072a1a7cc31034d072e05f81ca863f171432c411d854604745344157853607940ab431d979a228218bc473094908f61a08baa838f08f41af81c685ff28243118a0485f703dc0888002848308c4159868f04810b8e05c80ec856b12c41f2415182a2018415a42af8aee1782150c067123109de19782a104ed055e0e08113055d03a61198ac104a23144074415189b21ba4195815102ae248458d8b128573188c48142498c7e092215ac6e9017a05440ab8b1b01d1039627680e485630a2c64142ad80b60042152c0b918d109e608d812b002109ae27c8ab9025209265df876d1141091611a8b12847312c46164219859a) (ReplayFast.packedGroup 6 0x20bc436804b019d015605a8051001602bc001886d0bfa015206bc0cf105902160018871105a124c04281e5077a0f2c2c889dd113a24ba067c1e5125e275c10989d88163019c0ec8538815f002c02880b50926001c00185fd0c720dc44b7808d00aa31c44164055893a0152046c0670bfe03cc03c80a30046009c0d48a5d0875015640884c31055014605a84930016000c05780cf00ce06cc5de8bd7159204541358119011a1bc4028830f032a0db41548335038e02c41ce83e900aa15cc1be4051977a046456486f1022a019c0d5805107c9033e05a841d05a502be44580b5093a02bc06b80cf067a002c28880e101ca0bd4187841d02ae212a072c2a101bf05140b0877901bd038606780b5093a14443d1859700062cfc32040df89fa0f4462740d7816a035c20e888681af125409940cf8006031620e88328187019c25885ff01e601e404981550352061c171839f0716162c1f5404b8096039205bc00708fd02d600580070cae18e41bb80b5177a068c51a40b58fb600543d3406983ee294a005c41f00d21cb40058bbd1592061c03484170b1e214a042c1f308ba213c1e9406980d202140324069801602d41a484fd010a04a45de8ac9030e139405b83370186027422b80688187016c0648c89014e03c205bc08501c102d607a808589a6002c042833900062ef45eb8ac9011a061c0aa80b5013a02dc1a484fd09ca0c0c47985f90d16124c33581d5014e128a05bc417105502d60058085000e027420b87cc813b2ef4564818700b604a408a82ae810f0d140674085883e1d1c005812909ca001c00587db01862ef4564818700b60ce466a83490a1a322463a85f9014e051417a85ff097606aa03dc0871301002e435800b014e01ec04284fd0692075433886650e7a01ec04280d7013a1c3a042c007013a021420f86f8810b001c03d809d09ce000c04286650d1a02d2042c0850dd902d635a841f0df5027603d833b0016029c04e84fd06920754335868b06ce02fc1408820813b03d4003807b001602fc05b8caf0d1901ee00580a700f6027427e834903aa19ac34584150ef901ee005809d09fa029c1a481d50cd61a2c05f80b48017002c2a3841f00161c3c06f80c500f5037e003800b0e0101ee20f86f5001721ac00587a70c2a2082005c0df0bfe0c7c2e2823f081e002c1f9857f00f5037e06f864281ef00e423e8b8c81bf037c20e834f1002000c419834900b103d600387ae81c7070445f823c81c3000c3f340d385ee034a06fc09d000e04243d740c184fe03fa05ac0f50f0102be00387da813b001c3ba4069860617e2032c41f0e21001e20f8747190a001c0328c811089001e032800700d221345e5826502b20c3c057811d094a03e2034c06500d2320441d406980d213ec0328007109a2f2c349826502b202bc08e812d0022018407c81a905ea124c29e8545068e1af465787e480cb16941a2800300d220dc032880280d3001c09487a6800f001c034872b02b62b2427c85f500fa2ef408c8bd7036a000c286850b065a301c5be81d30282092445085df007101a615b800780d2027427380c11102077c00380b510b5030604e8069000e22143fd84fb19aa2f1205ac7fb0c8e205a003c069000e1ce204ec79b00d3001c3d3809d000601a433286bd071e10e4440886a813b1e9c00381df016a313c332868d02260cec04e8287104102761ae866f01c2112a034cc4f0e4216643f44007990202740ef8007091602d4034885a813b001c3ce40698ff6210c1a2806585ee193a003c1df016a1e9c627833f0cca1a3435e85a5071e02d400380e306060d92003cbcf016a12140604003800e1144094800700ca0aac00180b5104211a43e3841d0aba1f5a032c2ab000620841a6800702c611443058c35057a169c0328129100601a4159827d04821a2c0f1866b155e22e417a864f0f1901a622882bd1072052c45c406588a2001c18885ad06520dba003c2ab000602d4032800708a213243ba406589ca0aac001816308d6001c22884c901ee019441084fb0a2e1b14324806905661e4a034c00708a213243be40658006001c22884c906ae1394155816310420d34032846b01ee0a240538c75028a0c2c175845b1831019623580f709ca31d40a6878c800f0aac00180b50fb60aac001816308d6335403282ab0006058c003854480cb0aac0018821069a058c27d846b08a20324032835702d61fca032c2ab08a2000c0b1846b01920194410834d09ce31d40a28be7014e13ec03487f3092e2002034c30d053a20f418582eb08b615f432d82b903d10196155800302c620841a684e718ea05343f6400388a2019415e8003064a1144032850d172e304a032c4510992077c04e87af013a01943be84510192115c5cb806902361fcc3f6870f06920cec03382fd10e902ae20e880080cb02743be84fd09ce145c032809d04b6035c17d87f880cb027403287f2813b027408b406988a20c3403487610c060a742ac818512960d540b081fd01be02aa084c3210fad02763d3809d018b0d24158409d88a22e5c4354065972e114200ac4e709fa145c003ccaf0d79000e2288007002a000c0978c350c16330c1668b0505960694194829f08ca2e74010891c8007001c228850d00ca132400187cf018a09ba001c06508a2001c00a81df04b6139438084fd0a2e1af433287390dea)) (q (ReplayFast.packedGroup 6 0x2ef4564872b0bea046461b807d0a061384651840c80a3021c02c871f00a202245bb805881132ad40068c77123a13cc1b581a1024501fe03f8058810f021c02c80510112266408c812506a218ec1f683730d6e1492044c05916a6022402c886b00a210f43ed833709fe034c425807f083220fa044c059139a022438089cd0fae01fc21187cc81132264435805901160224401408b89fe01441aa8ab503f608cc19b87470532029c138408990da165a028c059176a014441b40878c662d8c02c406591f22ea2028c05900a22ef408c8065159204a4279850508d606cc110872b0bea2ea403e84e103a60216224843480cb18dc107405180ca000c40d805100cb2d4c032405180ca014403080030fa613e419b84ff051a230c3198671177e277c33d85a7000602243ff406580ca021440f807f0832204a042c003103501960288065010e021421087d6810f1c04042c33709fe1d1c27c8bb7051901be2f9843480cb0184001889480c3000c39f405180a2018431c883d0c7a000c3a087d5103a24a442480a9010901860018b5310c901463a38051177a016431d825e80b3000c44b40538006218a028c05100fe215420c886880a3000c2108860807b0fcc47f403591120a4c3fd40038006134a007c0fd027d000e0078002802b15cc178400f883e1d1c319800f002a00f401a8836807b267c0284035806a00543198376806b1144319803d006a005418780591102267c155837506560d0c3ed87a7109a20840fb806500de194c0298061012a086c320859480df213414d833f09ce13f40d8882104a2020c1ef86630cd607542e589ef11c20972032c2ab0c6625bc261880280b3003c449403d807a04d401e8015055618cc41e85fd04e6019416e820100b212ac18e4065802a18cc155827312de00f403781a5019e0192039c9d7042624ba037c51506b1019625884170fed016646b8bad0aaa07fa01ec015001e0aac31985fd04e625bc41084c30ff90056435800f112614340328633026a01643d38073007a321427a87db13be0d24401873d0cc619ac554801503a900f60078893026a01cc319850d00ca01bc01e883680e713f464287da80df21ac0078893026a01643d3888b189e198c335841710fe01bc3ed834901be0d4c0ea406f801e224c642813480b304d404e8530807b014405f85c5039500560538145095610ac27a823902ca2364314400f8c6614340078015133e019200ac451007a18cc41e8633007a00543128836802b208401e884d091600543ed403d801e124200ac2f900b1003e01e85fd007a09cc319803d00de003c00a406f8c4a114200ac03d002a18cc039883d0eb21d243a9806f0ead01ce01e82690c660ddc17a896f104220dc03984c300b21fb2039c39513b209ec3d7406f83ca09ec118806e80b30d34222403d801e1dbc319805915ee0054272846b00e61e9c4458cd50852022c3198af71116105c43f8067010e18b431584cd09a2169c5aa803d104101ce319805915ee0054272846b10b21fc43c9842900e6022e0ee880280e718cc57b88590682105c045873d10a619a4033867f00e6021e39e86670d6217ec3018609088222ac1bc8c3317a617a2039c62d0c56133426885a716aa2eec410405980b221ac00a87a70c6613d44ef8803082e21fc316860118e6169c5e9803d0ada208202cc86b002a1e9c273883709f611ac319888b19aa150421488a70226198c33385fb0d621784221880309ce06bc1fa84cb0646016200ac451002a18cc01aca5704d5005631984f9002a0e44567836b06ee00d40c3819f16390056007876f010e07343198bbf09f2277c4508551002a06cc235850d025213245648bbd10da18345e6835f030e01cc02d835b02a6163c25d859303560b641c68946810f003c3b782b70fb50056319899f0a1a0194007846b0ede0c7c05f85c5081e17fc36f400388a2107444c800304e621ac00a80030a62019c11a8836802b14c4043808f00ce0d241818014811f000c0a887da810f000c04387a6810b0a6c17c8084811b012c0654087812e071408c8c770aca012c07540858696073a03dc32f021901be1a081be80d30cdc04340658922225a02ac09502cd014615581628097023c122400f82fa003a00ac33b10e9002e283849e800f0b6c16b40038016000c00386390bfa0dc45068051161208244fd40078156001c005804b002a0ffc31c8146800f012c00a84b7001604a400380670bfe03cc058830f0119005600a800b0c7217f4506827b1041014631c8b68802b0144025800309ea2d6402a80c50b2a079428885910926005202ac59502521e1409481e50f461e5c147858514b1014600580b70096001c001863909ea17f41bb862d03da1eec40387b68097012c032800b00a2012c0038639107a0154249845701920274046405580a2012c00580030c7225bc1bb883d0bfa1f8c3f681f7161229d416f8a53034a01ba028c0ab0097012c00580070006014431c80551592267c41e872b186e07fc03d8069132602a44104069800621b43dd83950f6e01a43e0407b8e3e2b2431c8bbd107a2efc2d38083020e267c38c82470e49015600580510c72012c050807a80a3107c236804b8016000c05a8493015e0dc4028805500ce17fc436804b01ad015605a808500a3002c02880af06e202d42498003092a015403385ff0186) (q (ReplayFast.packedGroup 6 0x136c128841308160cac2bc82ec800f000404d803a8003026c02c812b00020624317800b01ce001c022813516da0164532889900ba174c2ec8a3e80bb048c50240458256016457f8a6507aa101c44c8039815201c4502400780b204ac0058aff0172235407380010312026c003800d0caa01ac22684be801b029443f40078016039c04680070002020c04d80b9025601644f4850307b22bfc46a80bf017a18bc319818916e223745328595026a196c32a8407074a10cc58b8bcd034e0bd415f800d0f46219c3428196801b02a4359400b800e01640008189009604ac57f80f1001600dc4f4815b0486066c03d80390209002e078805902562bfc00380010312026c28188dd14ca002c6258233046e00341eb8b3d18fa103a006c76f10fe1654022800d074101162c183a10baa01141df89a4808b20cc08587a2801703c402c812b15fe00040c4809b0a06299430586030c12002c45988b70b8e2d24072400b8256016457f80f10312182c25f83d7171a140c02e88d5081e1684301860916020f843b78059031204ac31785fb16e2299458582bf001628dc006c3f7143d002e00581150456175417f400b9422263400189fc800f016409580010312001c005800d11ba2bfc0788459034204f425f82c105860f84105400d80b204ac00081890136012c53280b9011a039c46a80fd15fe195422c8135001a00dc13c854a801b016409580010312039c05c8aff08b202fc46e813d05820b0c057400b80b200040c4809b0a062374532812b001602e404680e711aa03f457f84e10caa11641f881350ae605445e8813c8017001c02c812b0002062446e8aff01e2053422c81a1008a16ec09e813905820b0c129832b046605c2003c007025601644f480010136140c46e80b9011a150c07388d501fa14fc363865500160fc409e81350ade262a003c05900962374095805913d203c445986c701f5000604d80590096237409585a70b5e16dc127824d0026055c0b0800101d6188c003808b001a052c45980fb827a10b4655400d80b204ac57f804b11ba299407d800d0286082c36f8045081e0044605826d036d050e02c812b15fe237402580fb08e22c2a0a0c143140503ee281838107ae0f8459e80fb081e04f4163813b970e2c2a003c0eb0c460164000824f02ae05842d38013049a026c5b8804b11ba04ac003813b02820e7400880fd0caa03c20a0c0d9020e1dbc009850307ca163c59e80f10926004409e80bf01f606dc163834306b60bd42638141052e08320a0c7c718f6217a09dc87f01e2023407e8655014b19b40a0400780b2036431185a7002616dc04d8b7100962374095814b027a029409d8409085a0a7c01482c701e202fc005800706b5000602c812b0a5a093c0ab816102b204ac02c8a650a06026c2db862301ee093c0ab816116e200040468b1b0b1e0034078804501b70c6c105400d8abe0d842c6400180b2188c126824f0a0604ac006815301b6104c0aa805916e223740958aff02c60e4c000831b015d0006045800107c20c6c24441638ede0c54254816301160f846028c150415058e06c81750dc9054e459815e81ef169c009846702a6136c04680f682c30164095803702bf106443f415b80b62c720acc62300b22dc40c783190575055e02c8a651131036e11d80db07c60b9c30e4155897e147a0a9c42f08cd03de61c80f682a300dc57f81a101e216540468cad02690536640817901b1052e22f86231329026e02c850301a6026c2db8b3d0715051e2e88a8881370164069850303122cf404d40d39736034c1c34145800a00243708172828324dc1da8a1a81c303840f8875e821b0fac086887e827f037c1fb8982826b0f9c1d6887e82670dec43f411388ce07bc3854111876e0c4c49a405f91ba017a029c0ad00a500a646a8028821b0444086811312c504be2998618825b12244ed412b89e20162094c1eb167e007e00f80f2818720cc08580c2824b0e0c571871482471734503411d965214b208dc5b3183904662578058822f2bdc3058219031e0c6208ac30910cd044e08883b312cd044608683c907622592086c3cd07960ab2084c4cf0ac103e64e380f9127d03fe2e780aa81f305fc4d440f593820fe44b640eb974e0162072c4bf00da0e8c5e08183171a15d429040e397e62d9a070c309060220e206fca9707f2261206bc4f113d1034e2ab8188819f16bc12b40cb89a220a2064c4d108c1031600c867c818720cc0878798816f13c428f40b58e6a13cc0c38ace8163141459e40af842e2f945a040ab918e227c0bf88ce80530cd43ee8029012a2fe201ccb8d173e00e2054c5d90ba6176c55240a791ce08ac108821d0452287c4f989dd0bee24da050c17d0376315a001c0030665027600186aa811f000c3f0408b80f2039c30d408986120c04391406b880211ea034c003112e022404589cd132e01ac3d388371042213444c827d011e01a431982a701c6222a047c82111321a3433d823c81171f6c0448b531132140c5d383d90c66150455f83628113021c40188370006225c27889e5113205443ed83490a821994346877e810f000c5a9889680a3014421c88f902b501fe1e783d3054a0f04550405f80be13cc02889e90871017e0308bbd02322b242188129022a014421c800310f60e8c02f82b480a3132403f805100b213cc23581b30252) (ReplayFast.packedGroup 6 0x20c02b804705e6012c05a847b07761dbc1f783f3047e06045de8107008a00cc0c8865f0d52037450f8a03017a04cc01a40dd813a0ff4274888681330004027401d809a0072021c0430b2a0264005406582560192021c04301332b8c04c80f701b904260108b9a820b178c2ca4073838606640784053841a014c039821f04120fdc4a6405380a6087c104895080c30f940304055813e015205ec13310ad016605e80588207085402c40b981720162016c02d00b1001e003805881fb2c5402c40fb823a0162065c0cb00b103de08480588193032402c40b18162016205bc0b700b103d60fa8058806f00dc02c40ed91660162074c6e700b10386260805881bf2e2402c40d78a4e0162068c6d700b1033e59e8058818b140402c40bb8a32016205ac4a700b102be25a8058815b12cc02c40a9895a016204fc50300b102662778058812f12e402c40938c6e0162046c63b00b1022e28d805880cf13cc02c405580b2022c0338055144a0f64060807b14390156045806700b20f64060808d00aa286a045c08b0096070a045c05900ce0f64060800a811300042394081804204d2007c4e10786003a03fc0710175019657f805880c301fc49d8a250116287202fc20b18a22fa2029c94904262942028c5ed0bd603c407984070056043446f84b70905009e1c480218042009a027c15f01521d0a025c0d700b1010e2f1800a802b164c1748014804f009c07940418082016402f84f300a202d41b5404180b201044cc804b00822664098811f076e07243b7805300c210c46038043015a013c03280cf011227c4109893480cb02b407089fc80c3014c0218041133204c41db81c909e61dbc05681b30126019404f88c113fa24cc03e818d08f1014e1db80ae809702040a640418ede02b402080d100950106020876f015a012e18d80e913f9010656480410096014c03040938e0a18843a74053810602b410f822900a6026406f40538452087c0a78313045a314c4ed404b8082015c06c4041959203b404b81df0082012c0294041812e2cfc04981df015a13cc0a7804106260312076c76f015a018402183b702220c240eb404180822ea40b6836a81d302b4038406589e60192021c0e9008612044b58ac481d3046c5d440af815a0c6204dc0e7007501fe03f80af0136286a072c937012a286a071cbbd1592056c0c340df863631b2052c0a5126e027449e40a580ea029450f40dd8c46236206dc0df07f604fa060c73305de03ca005c00b0181023e0478a1f00f6289a047c09d011e286a014c04d005101fe49c807f126d034e49e808f127103365a380cc81a30a540ef82831015033e14a886a819b1b7c17840c5842e26245a0400b813a002c50e40c1945a015450f40bd819a2bfa05cc503094102be1e2887e8153106c43f40a5878221fa04ec3bf10fd026e1dc887e812b0ed443f408f876621fa046c3b110fd022e1d7887e80ff0eac43f407b875221fa03ac3cd10fd002e1e4887e800b002c002403f8ad600fa016c3db005901c60be818a80df298c02c4069825618c201fc03f072e07e202ac3bd10fd012e1458281011d00c654385d5150900be13f80c10f6500b63b784b515d500ae09a84070bd500a62b8801d80d60e92003c02101a5001654f85d315090006002801d05ea0164000809516561dbc5b88029005a00ac12882c50315001600e805900020254595876f16e2062c0008005000e2f9400e82f500b202545958b7114ca079c1288bf901c2038c5cc40298002025401480ed003a0bd402c8b2b0ede00142138b71025604d40c581e700622fe4067839b187500a600e82f50002016404a8b2b0ede2dc4246818a803f1954035844d00dd00760008095003a000404a801f004203ca00fc059000202545328b711656007c12c8bf9025600bc031802906360954311852c803f025400f402990fe16540144031806200ac08b8124806321fc0028009005e04d403f81370caa01ac6514029941e0efc50a4007812a015407440018002001c077400b8bb6051a003c08d00b20004103809b0a062dc446e8a6502562bfc079849300ae001c08380fd034213843b7840300160bd40c8865f0cca00a40188045828217442ed8a0680530f842ca400b81e600a457f81a100161dba019c833060a219a018c7a31152219a005c30910d5001e02c8ba7000e188c2db85af000203cc0958aff011a02fc05c8169040e026c2818b710096299407b800b0ede01a401884bf07c20f5c0198c0b0816136c52782d5018a0b94022824b031604b2019c05902562bfc00080f3174e0234003800b14ca140c04d85b70c4603dc0258b7102d202e405f8069006212fc1eb83e10546081c03880330816136c52782e10ac6011403a80da80e301640958aff000203cc5d3808d000e002c5328503013616dc31180f700962dc40b480b9017e01a401884bf07ae0f841d385af040e034411d84130b02100c2708b17059e102c22d8b01002e03d403d807112e20fe44f9407b8c4e25e2038c567013a037434f82850d3228244d0843f13fd01a6103835b06320114254802992ea0fe4507400b80b22e9c31180f302562bfc05f80b902d2081c5b8804b11ba299401b819b034a1654034800b06b62c24585824b00523142034c1a50caa040c43582c900d1011609087dc801701642818a650ec20a8c5278c5118be)))) (q (q (ReplayFast.packedGroup 5 0x10c04d80970232010402d80ef011e2e7c04f841100fa0004071823e80870224179808e802b010c01c8051012e019c0cd80150256024c4724067812e046402ec073015e009c00780e480a3025c2ca8043815e025c06080390232025c020819b019a023a020c097006500e601c8097034a16540194039815e025c06081a5001e046401c807301c900e6078813500a2101c015c0130bcd003e04b8119015e003c015807b07ee28a2015c09d00e61b7c0ad8b9f074a179c01c85370a5e09d402183f7026629fc1308aa4801f025c04e807b015e0464009815f07f204cc015805b110e00c400780cb130e039c07e403183862e7c2f5402b812e004c1bc811901e200c4039804d074a00ac044403186f2025c09a8595012e0de400981350bba03ea007c89b01f5000e04b8003001e0f8402080df063601fc2ec80308083003c1f0806f015a124c04b80a90106037c017c31b00fe00bc443804101421e8a017c88710ce20cc08787d70fd6224a007c097005e000c056800f027a22642ec80df08aa0c6c03f8bcd0baa2ba4542400f801e025c017876f000602b402e8bbd018601ac1fb806680d71dbc0618229043e037c000831b025226ba033c9b507b614ac4db822713b1017604b800301be0c6c03f85d913f9003e04b802f0ede000c056800f01322ef407885d900ba01ac03c400f81e203cc04b802f000602b409e80230366019c44c85d90bae17344ad800f12b102665de80c3125501e649689570baa030a007c0bb001d00be01783db00df024c2f6402f8006025c1fb802f16be01fc507402f81be0c6a007c403001d000e00180a9012e020c01780f9028a000c078802f177a03cc03c8001014500be04b80ad0006020c50280f10002037c09580a90c5e024c44c806f01b202fc0174083812e1dba001c09707ae0f841ee80df063601fc54c8a87153a000c4cd80e701b501be07880f311de022c05d8023165e224c0a489d1001e174c20189d480d702fc58640578ede02bc08c822480970f741774045817603a2005c09f00160384060400b801601bc2ca4033800204ac07980f100f200cc02286cd089e116409a804d0225011601980b5015e03cc0788079000204ac5de80a301aa002404083a5003a14bc29a8087003e16e4034403381e603c403c80010256030409a804d008a2ef40518009004a00cc08c86df1946228c32a4033897e00740194045809a01e40008023014606cc0c38033097d010e1fb809d152100d6023808e806704ac035401d81fe1dba009c0930026042402740138026041404740138026022402740138086022c24985a70b2a0264046804f0212004c00e80ef01e2) (q (ReplayFast.packedGroup 4 0x114a005c00118ce01a2003c02b0b2a002c00680eb000e039c09340078056165407585e3000e00ea006c00b000e0032005c00b005616540078027003615c40098675009a101c2a480b3080217a4045853f00520044213807700460072015c00b005603ac045800f000e006c047801308ee01dc32a4007800e002a015c0330015001e00380c0804f002c00d80c5008a009a00ac31b00bd003e00780148037003c018800a801f05f405780970036025c00780870055003e0328097005a003c02a4031825600da016c087009d00ae2ca80a4803700b402580570035009e25f800a8037034c04a8075144d005e04f840a802b12fc003c0e9012602b4003804e802703c40778047060d001e0568013002a00845d0800701ce00ca003c0ad002a001c0784015802602b407480af002e0054073806d008e006c0938594803700d40364015815a02d400a4017802602b405a801b002b0054039800c802b02b40194013815a02bc0ae802101d2004c01d400f812e0464057800f00720054015802700e600c45af804103361bcc0f0801710d6010c54089d3152a29dc14082d108ea00fa021c2fd108a029c5458475139d010604b811900ba00aa018c0970b2a00ae05780970182010402d8119012e010c0288b9f005600c2028c097011d010e04b81190082) (ReplayFast.packedGroup 3 0x163c00286230006031c30487bf17c200441f980a300750046003858f018e018c00d809f019e13841988017081204ec2e4400580d2001c04f808d016e0f841eb80630926000409580cf0b1e11cc6618b4f0b7204bc0028011007a0cc2008c0070b1e031c239801b013e033c16581931722080c58540059176001c031801b0ede027c067858f00e20c6c0178015000a2c44102826d04ce10945c88091003203f45c6807d161d003e04284e0801b003408680610a9a003c01080d6801f03c400780ed000d003e024810d00c21534003800f00361b040b98b3501ae14ec0808a5508c5003e03080070162008429d400d81ee))) (q (ReplayFast.packedGroup 2 0x4a418b8b40801303c405980f3000204ac00d876f000e027c067858f018e002c0c980a30e3a01a40048145004a1824055801f01022fdc029400b8036001c04f80cf01e600042c780c703261dbc07880b30146051405580090256188c0078401001615240404005800e027c05b83dd07c20f5c03180010256) (q (ReplayFast.packedGroup 1 0x63a3809f01a2000400380a9073203d402c810301ee03240068453017202fc031816f091d0006075809f000e006c04680b70002001400480030636) (ReplayFast.packedGroup 0 0x421080871131))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19464 : (runProg 6 (evenMask 217) (s19464,get4 s19464 0) p19464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h40 h60 h63 h80 h88 h94 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u17 := (R (R (R (R Z4725 u60 60) u63 63) u124 124) u127 127)
  have u81 := (R (R (R (R Z4726 u60 60) u63 63) u124 124) u127 127)
  have u33 := (R (R (R (R Z4727 u60 60) u63 63) u124 124) u127 127)
  have u97 := (R (R (R (R Z4728 u60 60) u63 63) u124 124) u127 127)
  have u38 := (R (R (R (R (R Z5815 u60 60) u63 63) u102 102) u124 124) u127 127)
  have good : Claims4 f s19464 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5503 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R (R Z7427 u16 16) u80 80) u88 88),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,(R u103 Z2016 103),(R u126 Z2978 126)⟩,⟨⟨Z244,Z5838,Z244,Z244⟩,⟨(R u20 Z1206 20),(R Z7633 u88 88),(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2224,Z3566⟩,⟨⟨(R u65 Z447 65),(R Z6402 u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u20 Z1421 20),(R u109 Z2409 109),(R (R Z4781 u60 60) u124 124)⟩,⟨⟨Z568,(R (R Z6945 u16 16) u80 80),Z568,Z568⟩,Z1753,Z2626,(R (R Z5112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5585 u60 60) u63 63) u124 124) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1002 20),(R (R Z7448 u16 16) u80 80),(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R u40 (R u38 Z2046 38) 40),(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R Z297 u102 102),Z5974,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u93 Z1287 93),Z7748,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2260,Z3645⟩,⟨⟨Z492,Z6578,Z492,Z492⟩,(R u29 Z1474 29),(R Z2484 u80 80),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨Z606,(R (R (R Z7190 u16 16) u80 80) u88 88),Z606,Z606⟩,(R u103 Z1808 103),(R u113 Z2719 113),(R (R Z5182 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5690 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1117,(R (R Z7481 u16 16) u80 80),Z1117,Z1117⟩,Z2157,Z3317⟩,⟨⟨Z340,Z6094,Z340,Z340⟩,Z1349,(R Z2293 u124 124),Z3762⟩,⟨⟨Z510,(R (R Z6791 u16 16) u80 80),Z510,Z510⟩,(R u29 Z1508 29),(R u49 Z2525 49),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨Z696,(R (R Z7297 u16 16) u80 80),Z696,Z696⟩,(R u40 Z1831 40),(R u103 Z2819 103),(R (R Z5255 u60 60) u124 124)⟩⟩,⟨⟨⟨Z178,Z5743,Z178,Z178⟩,⟨Z1155,Z7524,Z1155,Z1155⟩,Z2184,Z3434⟩,⟨⟨(R u40 Z366 40),(R (R Z6299 u16 16) u80 80),(R u40 Z366 40),(R u40 Z366 40)⟩,Z1396,(R (R u109 Z2328 109) u125 125),Z3861⟩,⟨⟨Z548,Z6842,Z548,Z548⟩,(R Z1627 u16 16),(R u49 Z2577 49),Z5015⟩,⟨⟨Z776,(R (R Z7404 u16 16) u80 80),Z776,Z776⟩,Z1864,Z2871,Z5426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5531 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z990 20),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u20 Z990 20),(R u20 Z990 20)⟩,(R u103 Z2023 103),(R u126 Z2990 126)⟩,⟨⟨(R u38 Z263 38),(R (R Z5849 u63 63) u127 127),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1210,(R Z7639 u88 88),Z1210,Z1210⟩,Z2237,Z3613⟩,⟨⟨Z466,(R Z6454 u88 88),Z466,Z466⟩,(R u20 Z1430 20),(R u109 Z2421 109),Z4802⟩,⟨⟨Z580,(R (R Z7068 u16 16) u80 80),Z580,Z580⟩,(R Z1762 u97 97),Z2660,Z5127⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5610,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1006 20),(R (R Z7456 u16 16) u80 80),(R u20 Z1006 20),(R u20 Z1006 20)⟩,(R u45 Z2084 45),(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z308,Z5990,Z308,Z308⟩,(R Z1304 u81 81),Z2270,Z3672⟩,⟨⟨Z498,(R Z6736 u88 88),Z498,Z498⟩,(R u93 Z1489 93),(R u49 Z2492 49),Z4849⟩,⟨⟨(R Z613 u80 80),(R (R Z7197 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u40 Z1819 40),(R u38 Z2750 38),Z5208⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5701 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1127,Z7491,Z1127,Z1127⟩,Z2162,Z3339⟩,⟨⟨(R u103 Z344 103),(R Z6186 u88 88),(R u103 Z344 103),(R u103 Z344 103)⟩,(R Z1356 u94 94),(R u45 Z2306 45),Z3793⟩,⟨⟨Z519,Z6801,Z519,Z519⟩,(R u29 Z1556 29),(R u113 Z2549 113),(R (R Z4918 u60 60) u124 124)⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R (R Z7305 u16 16) u80 80),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R u40 Z1835 40),(R u103 Z2832 103),(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5749 u63 63) u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1190,Z7550,Z1190,Z1190⟩,Z2188,Z3455⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z6314 u16 16) u80 80),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,Z1406,(R u45 (R u38 Z2334 38) 45),Z3881⟩,⟨⟨Z555,(R (R Z6886 u16 16) u80 80),Z555,Z555⟩,(R Z1631 u16 16),(R u49 Z2589 49),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z927,(R (R Z7408 u16 16) u80 80),Z927,Z927⟩,Z1868,(R (R Z2890 u88 88) u104 104),(R (R Z5442 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5548 u60 60) u124 124),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z994 20),(R (R Z7435 u16 16) u80 80),(R u20 Z994 20),(R u20 Z994 20)⟩,(R (R u103 Z2027 103) u104 104),(R (R Z3022 u60 60) u63 63)⟩,⟨⟨Z281,(R (R Z5859 u63 63) u127 127),Z281,Z281⟩,⟨Z1215,(R Z7673 u88 88),Z1215,Z1215⟩,Z2241,Z3618⟩,⟨⟨Z477,(R Z6478 u88 88),Z477,Z477⟩,Z1451,(R u40 Z2443 40),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R Z591 u16 16),(R (R Z7080 u16 16) u80 80),(R Z591 u16 16),(R Z591 u16 16)⟩,(R (R Z1787 u33 33) u39 39),(R Z2677 u84 84),Z5141⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5642 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R (R Z7470 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2122 109),(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨Z329,Z6038,Z329,Z329⟩,Z1333,Z2277,Z3710⟩,⟨⟨Z502,(R (R Z6780 u16 16) u80 80),Z502,Z502⟩,(R u93 Z1494 93),(R u113 Z2507 113),Z4861⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z7208,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u40 Z1823 40),(R u126 Z2771 126),(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5712,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z7496,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,Z2171,Z3382⟩,⟨⟨Z353,Z6238,Z353,Z353⟩,Z1380,(R u109 Z2315 109),Z3821⟩,⟨⟨Z539,Z6813,Z539,Z539⟩,(R u93 Z1581 93),(R u113 Z2553 113),Z4952⟩,⟨⟨(R Z746 u16 16),(R Z7338 u88 88),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1847,(R u40 Z2846 40),(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R Z5771 u60 60) u124 124),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1195 u88 88),(R Z7571 u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2198,Z3462⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z6342 u16 16) u80 80),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,Z1410,(R u126 (R u109 Z2358 109) 126),Z4758⟩,⟨⟨Z559,(R (R Z6933 u16 16) u80 80),Z559,Z559⟩,(R (R Z1654 u88 88) u94 94),(R u113 Z2604 113),Z5062⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z7412 u16 16) u80 80),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,(R u109 (R u103 Z1911 103) 109),(R u113 Z2921 113),Z5458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5576 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z998 20),(R (R Z7443 u16 16) u80 80),(R u20 Z998 20),(R u20 Z998 20)⟩,(R u40 (R u38 Z2042 38) 40),(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z290,(R (R (R (R Z5870 u60 60) u63 63) u124 124) u127 127),Z290,Z290⟩,⟨Z1221,Z7700,Z1221,Z1221⟩,Z2247,Z3633⟩,⟨⟨Z486,Z6510,Z486,Z486⟩,(R (R Z1464 u84 84) u124 124),Z2467,(R (R Z4823 u60 60) u124 124)⟩,⟨⟨Z599,Z7089,Z599,Z599⟩,(R u103 Z1796 103),Z2681,Z5174⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5660 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),(R (R Z7475 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2150,(R u126 Z3305 126)⟩,⟨⟨(R u103 Z333 103),(R Z6054 u88 88),(R u103 Z333 103),(R u103 Z333 103)⟩,Z1342,Z2286,Z3756⟩,⟨⟨Z506,(R (R Z6784 u16 16) u80 80),Z506,Z506⟩,(R u29 Z1502 29),(R u113 Z2515 113),(R (R Z4886 u60 60) u124 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z7273,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1827,(R Z2783 u102 102),(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨Z163,(R (R Z5735 u60 60) u124 124),Z163,Z163⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z7506 u88 88),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,Z2178,Z3418⟩,⟨⟨Z359,(R (R Z6293 u16 16) u80 80),Z359,Z359⟩,Z1391,(R u109 Z2321 109),Z3848⟩,⟨⟨Z544,(R Z6825 u88 88),Z544,Z544⟩,(R u93 Z1593 93),(R u113 Z2557 113),(R (R Z4988 u60 60) u124 124)⟩,⟨⟨(R Z771 u80 80),(R (R (R Z7399 u16 16) u80 80) u88 88),(R Z771 u80 80),(R Z771 u80 80)⟩,Z1854,(R u40 Z2856 40),(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5778 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1199 u88 88),Z7582,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2219,Z3506⟩,⟨⟨(R u65 Z434 65),Z6362,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u20 Z1415 20),(R u126 (R u109 Z2365 109) 126),Z4769⟩,⟨⟨Z563,(R (R Z6937 u16 16) u80 80),Z563,Z563⟩,Z1712,(R u113 Z2614 113),Z5088⟩,⟨⟨(R Z962 u17 17),(R (R Z7421 u16 16) u80 80),(R Z962 u17 17),(R Z962 u17 17)⟩,(R u40 (R u38 Z1937 38) 40),(R Z2942 u125 125),(R (R Z5491 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z5507 u60 60) u63 63) u124 124) u127 127),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R (R Z7428 u16 16) u80 80) u88 88),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R u103 Z2019 103),(R u126 Z2979 126)⟩,⟨⟨Z247,(R (R Z5840 u60 60) u124 124),Z247,Z247⟩,⟨(R u20 Z1207 20),(R Z7636 u88 88),(R u20 Z1207 20),(R u20 Z1207 20)⟩,Z2225,Z3572⟩,⟨⟨(R u65 Z452 65),Z6410,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u20 Z1424 20),(R u109 (R u103 Z2410 103) 109),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨Z569,Z6982,Z569,Z569⟩,(R (R Z1759 u97 97) u102 102),Z2628,(R (R Z5114 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5597 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1003 20),(R (R Z7451 u16 16) u80 80),(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R u40 Z2049 40),(R u126 Z3195 126)⟩,⟨⟨(R Z298 u102 102),Z5978,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1292 93),Z7776,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2266 u60 60),Z3647⟩,⟨⟨Z495,(R (R Z6716 u16 16) u80 80),Z495,Z495⟩,(R u29 Z1476 29),(R (R Z2485 u80 80) u104 104),Z4838⟩,⟨⟨Z607,(R (R Z7191 u16 16) u80 80),Z607,Z607⟩,(R u103 Z1809 103),(R u113 Z2720 113),(R (R Z5187 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5692 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1119,(R (R Z7484 u16 16) u80 80),Z1119,Z1119⟩,Z2158,Z3321⟩,⟨⟨(R u103 Z341 103),(R (R Z6110 u16 16) u80 80),(R u103 Z341 103),(R u103 Z341 103)⟩,Z1353,(R Z2294 u124 124),Z3763⟩,⟨⟨Z511,(R (R Z6792 u16 16) u80 80),Z511,Z511⟩,Z1553,(R u49 Z2530 49),(R (R Z4898 u60 60) u124 124)⟩,⟨⟨Z715,(R (R Z7298 u16 16) u80 80),Z715,Z715⟩,Z1832,Z2820,(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨Z180,(R (R Z5744 u60 60) u124 124),Z180,Z180⟩,⟨Z1158,Z7532,Z1158,Z1158⟩,Z2185,Z3451⟩,⟨⟨(R u40 Z369 40),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u40 Z369 40),(R u40 Z369 40)⟩,Z1400,(R u45 Z2330 45),Z3866⟩,⟨⟨Z550,Z6849,Z550,Z550⟩,Z1628,(R u49 Z2578 49),(R (R Z5018 u60 60) u124 124)⟩,⟨⟨Z883,(R (R Z7405 u16 16) u80 80),Z883,Z883⟩,(R Z1865 u104 104),Z2877,(R (R Z5428 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5539 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z991 20),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u20 Z991 20),(R u20 Z991 20)⟩,(R (R u103 Z2024 103) u104 104),(R u126 Z2991 126)⟩,⟨⟨(R u38 Z267 38),(R (R (R (R Z5851 u60 60) u63 63) u124 124) u127 127),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u20 Z1212 20),(R Z7643 u88 88),(R u20 Z1212 20),(R u20 Z1212 20)⟩,Z2238,Z3614⟩,⟨⟨Z471,(R Z6458 u88 88),Z471,Z471⟩,Z1440,(R u109 (R u103 Z2423 103) 109),Z4803⟩,⟨⟨Z581,(R (R (R Z7070 u16 16) u80 80) u88 88),Z581,Z581⟩,(R (R Z1763 u97 97) u102 102),Z2666,Z5131⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5614 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1007 20),(R (R Z7459 u16 16) u80 80),(R u20 Z1007 20),(R u20 Z1007 20)⟩,(R u109 Z2110 109),(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨⟨(R Z323 u39 39),Z6002,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1307,Z2272,Z3689⟩,⟨⟨Z499,(R (R Z6749 u16 16) u80 80),Z499,Z499⟩,(R u93 Z1490 93),(R u49 Z2496 49),Z4853⟩,⟨⟨(R Z616 u80 80),(R (R Z7200 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1820,(R u126 Z2762 126),Z5211⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5702 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,Z7492,Z1128,Z1128⟩,Z2164,Z3351⟩,⟨⟨(R u103 Z345 103),Z6207,(R u103 Z345 103),(R u103 Z345 103)⟩,(R Z1358 u94 94),(R u45 Z2312 45),Z3794⟩,⟨⟨Z522,(R Z6806 u88 88),Z522,Z522⟩,(R u29 Z1565 29),(R u113 Z2550 113),(R (R Z4920 u63 63) u127 127)⟩,⟨⟨(R Z722 u94 94),Z7310,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u40 Z1836 40),(R Z2835 u127 127),Z5271⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R (R Z5751 u60 60) u63 63) u124 124) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1191,Z7551,Z1191,Z1191⟩,Z2189,Z3456⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z6322 u16 16) u80 80),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,Z1407,(R u45 Z2336 45),(R (R Z4748 u60 60) u124 124)⟩,⟨⟨Z556,(R Z6889 u88 88),Z556,Z556⟩,(R Z1632 u16 16),(R u49 Z2591 49),(R (R Z5044 u60 60) u124 124)⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z7409 u16 16) u80 80),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,(R Z1869 u104 104),(R (R Z2891 u88 88) u104 104),Z5443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5550 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z995 20),(R (R Z7437 u16 16) u80 80),(R u20 Z995 20),(R u20 Z995 20)⟩,(R (R u103 Z2028 103) u104 104),(R (R Z3024 u60 60) u63 63)⟩,⟨⟨Z284,(R (R (R (R Z5861 u60 60) u63 63) u124 124) u127 127),Z284,Z284⟩,⟨Z1216,(R Z7674 u88 88),Z1216,Z1216⟩,Z2242,Z3619⟩,⟨⟨Z478,(R Z6482 u88 88),Z478,Z478⟩,(R Z1460 u84 84),(R u40 Z2449 40),Z4815⟩,⟨⟨Z593,(R (R Z7081 u16 16) u80 80),Z593,Z593⟩,(R (R Z1788 u33 33) u39 39),(R (R Z2678 u84 84) u124 124),(R (R Z5145 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5647 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),(R (R Z7472 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2128 109),Z3264⟩,⟨⟨(R u103 Z330 103),(R (R Z6042 u16 16) u80 80),(R u103 Z330 103),(R u103 Z330 103)⟩,Z1335,Z2279,Z3715⟩,⟨⟨Z503,(R (R (R Z6781 u16 16) u80 80) u88 88),Z503,Z503⟩,(R u93 Z1496 93),(R u113 Z2508 113),Z4862⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z7210,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u40 Z1824 40),Z2773,Z5224⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5714 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z7500,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,Z2175,Z3385⟩,⟨⟨Z354,(R Z6246 u88 88),Z354,Z354⟩,Z1381,(R u109 Z2317 109),Z3823⟩,⟨⟨Z541,Z6817,Z541,Z541⟩,(R u93 Z1582 93),(R u113 Z2554 113),(R (R Z4963 u60 60) u124 124)⟩,⟨⟨(R Z747 u16 16),Z7343,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1848,(R u40 Z2850 40),(R (R Z5304 u60 60) u124 124)⟩⟩,⟨⟨⟨Z194,Z5774,Z194,Z194⟩,⟨(R Z1196 u88 88),(R Z7572 u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2199,Z3463⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z6350,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,Z1411,(R u109 Z2359 109),Z4761⟩,⟨⟨Z560,(R (R (R Z6934 u16 16) u80 80) u88 88),Z560,Z560⟩,(R (R Z1655 u80 80) u94 94),(R u113 Z2605 113),Z5066⟩,⟨⟨(R Z934 u81 81),(R (R Z7413 u16 16) u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,(R u109 (R u103 Z1912 103) 109),(R u113 Z2927 113),(R (R Z5461 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z5578 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z999 20),(R (R Z7444 u16 16) u80 80),(R u20 Z999 20),(R u20 Z999 20)⟩,(R u40 (R u38 Z2043 38) 40),(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z294,Z5954,Z294,Z294⟩,⟨(R u29 Z1255 29),Z7712,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2249,Z3637⟩,⟨⟨Z488,Z6542,Z488,Z488⟩,(R (R Z1465 u84 84) u124 124),Z2473,(R (R Z4825 u63 63) u127 127)⟩,⟨⟨Z600,Z7123,Z600,Z600⟩,(R u103 Z1797 103),(R u49 Z2682 49),(R (R Z5175 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5662 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),(R (R Z7477 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2151,(R u126 Z3306 126)⟩,⟨⟨Z334,Z6074,Z334,Z334⟩,Z1343,(R Z2289 u124 124),Z3758⟩,⟨⟨Z507,(R (R Z6786 u16 16) u80 80),Z507,Z507⟩,(R u29 Z1503 29),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4891 u60 60) u124 124)⟩,⟨⟨Z671,(R (R Z7293 u16 16) u80 80),Z671,Z671⟩,Z1828,(R Z2810 u39 39),(R (R Z5244 u60 60) u124 124)⟩⟩,⟨⟨⟨Z172,(R (R Z5737 u63 63) u127 127),Z172,Z172⟩,⟨Z1148,(R Z7511 u88 88),Z1148,Z1148⟩,Z2180,Z3422⟩,⟨⟨(R u40 Z360 40),(R (R Z6294 u16 16) u80 80),(R u40 Z360 40),(R u40 Z360 40)⟩,Z1393,(R u109 Z2322 109),Z3852⟩,⟨⟨Z545,(R Z6828 u88 88),Z545,Z545⟩,(R Z1604 u127 127),(R u113 Z2558 113),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R Z772 u80 80),(R (R Z7400 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1858,(R u40 Z2859 40),(R (R (R (R Z5311 u60 60) u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5780 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1202 20),Z7612,(R u20 Z1202 20),(R u20 Z1202 20)⟩,Z2220,Z3528⟩,⟨⟨(R u65 Z440 65),Z6374,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1416,(R u45 Z2383 45),Z4771⟩,⟨⟨Z564,(R (R Z6939 u16 16) u80 80),Z564,Z564⟩,(R u38 Z1723 38),(R u113 Z2615 113),Z5090⟩,⟨⟨Z979,(R (R Z7422 u16 16) u80 80),Z979,Z979⟩,(R u40 (R u38 Z1940 38) 40),Z2946,(R (R Z5493 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5520 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R (R Z7429 u16 16) u80 80) u88 88),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,(R u103 Z2021 103),Z2982⟩,⟨⟨Z261,(R (R Z5842 u63 63) u127 127),Z261,Z261⟩,⟨(R u20 Z1208 20),(R Z7637 u88 88),(R u20 Z1208 20),(R u20 Z1208 20)⟩,Z2235,Z3575⟩,⟨⟨Z455,Z6426,Z455,Z455⟩,Z1425,(R u109 Z2412 109),Z4799⟩,⟨⟨Z575,Z6987,Z575,Z575⟩,(R (R Z1760 u97 97) u102 102),(R u20 Z2647 20),(R (R Z5124 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5605 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1004 20),(R (R Z7454 u16 16) u80 80),(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R u40 Z2050 40),(R u126 Z3196 126)⟩,⟨⟨(R Z299 u102 102),(R Z5982 u88 88),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u93 Z1293 93),Z7833,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2268 u60 60),Z3649⟩,⟨⟨Z496,(R Z6719 u88 88),Z496,Z496⟩,(R u29 Z1477 29),(R (R Z2486 u80 80) u104 104),(R (R Z4846 u60 60) u124 124)⟩,⟨⟨Z611,(R (R Z7192 u16 16) u80 80),Z611,Z611⟩,(R Z1815 u97 97),(R Z2731 u125 125),(R (R Z5189 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5695 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1120,(R (R Z7486 u16 16) u80 80),Z1120,Z1120⟩,Z2159,Z3326⟩,⟨⟨(R u103 Z342 103),Z6146,(R u103 Z342 103),(R u103 Z342 103)⟩,(R Z1354 u94 94),(R u45 Z2298 45),Z3764⟩,⟨⟨Z512,(R Z6794 u88 88),Z512,Z512⟩,(R u29 Z1554 29),(R u49 Z2531 49),(R (R Z4900 u63 63) u127 127)⟩,⟨⟨(R (R Z718 u80 80) u94 94),(R (R Z7300 u16 16) u80 80),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,Z1833,(R u103 Z2823 103),Z5264⟩⟩,⟨⟨⟨Z182,(R (R Z5746 u63 63) u127 127),Z182,Z182⟩,⟨Z1186,Z7533,Z1186,Z1186⟩,Z2186,Z3452⟩,⟨⟨(R u40 Z372 40),(R (R Z6306 u16 16) u80 80),(R u40 Z372 40),(R u40 Z372 40)⟩,Z1403,(R u45 (R u38 Z2331 38) 45),Z3868⟩,⟨⟨Z551,Z6850,Z551,Z551⟩,(R Z1629 u16 16),(R u49 Z2586 49),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u20 Z894 20),(R (R Z7406 u16 16) u80 80),(R u20 Z894 20),(R u20 Z894 20)⟩,(R Z1866 u104 104),(R Z2887 u104 104),(R (R Z5430 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5541 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z992 20),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u20 Z992 20),(R u20 Z992 20)⟩,(R (R u103 Z2025 103) u104 104),(R Z2996 u124 124)⟩,⟨⟨Z275,(R (R Z5854 u60 60) u124 124),Z275,Z275⟩,⟨(R u20 Z1213 20),(R Z7667 u88 88),(R u20 Z1213 20),(R u20 Z1213 20)⟩,Z2239,Z3615⟩,⟨⟨Z472,(R Z6466 u88 88),Z472,Z472⟩,Z1442,Z2435,Z4806⟩,⟨⟨Z585,(R (R Z7071 u16 16) u80 80),Z585,Z585⟩,Z1765,(R Z2675 u124 124),(R (R Z5135 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5635 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1008 20),(R (R Z7468 u16 16) u80 80),(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R u109 Z2115 109),(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩,⟨⟨(R Z325 u39 39),Z6006,(R Z325 u39 39),(R Z325 u39 39)⟩,Z1323,Z2273,Z3691⟩,⟨⟨Z500,(R Z6752 u88 88),Z500,Z500⟩,(R u93 Z1491 93),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4856 u60 60) u124 124)⟩,⟨⟨(R Z617 u80 80),(R Z7203 u88 88),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1821,Z2764,Z5218⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z5706 u60 60) u63 63) u124 124) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1131,Z7494,Z1131,Z1131⟩,Z2165,Z3352⟩,⟨⟨(R u103 Z346 103),Z6210,(R u103 Z346 103),(R u103 Z346 103)⟩,(R Z1359 u94 94),(R u109 Z2313 109),Z3795⟩,⟨⟨Z531,Z6808,Z531,Z531⟩,(R u29 Z1567 29),(R u113 Z2551 113),Z4927⟩,⟨⟨Z724,Z7311,Z724,Z724⟩,(R u40 Z1837 40),(R u40 Z2843 40),(R (R Z5274 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5768,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1192,Z7558,Z1192,Z1192⟩,Z2193,Z3458⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z6326 u16 16) u80 80),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,Z1408,(R u45 (R u38 Z2338 38) 45),Z4751⟩,⟨⟨Z557,(R (R Z6917 u16 16) u80 80),Z557,Z557⟩,Z1639,(R u113 Z2602 113),(R (R Z5051 u60 60) u124 124)⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z7410 u16 16) u80 80),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,(R Z1870 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z5451 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5568,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z996 20),(R (R Z7438 u16 16) u80 80),(R u20 Z996 20),(R u20 Z996 20)⟩,(R u103 Z2029 103),Z3041⟩,⟨⟨Z285,(R (R Z5863 u60 60) u124 124),Z285,Z285⟩,⟨(R u20 Z1218 20),Z7688,(R u20 Z1218 20),(R u20 Z1218 20)⟩,Z2243,Z3620⟩,⟨⟨Z481,(R Z6486 u88 88),Z481,Z481⟩,(R Z1462 u124 124),(R u40 Z2452 40),Z4816⟩,⟨⟨Z594,Z7085,Z594,Z594⟩,(R Z1789 u33 33),(R (R Z2679 u84 84) u124 124),(R (R Z5147 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5649 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),(R (R Z7473 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z2133 u97 97),Z3284⟩,⟨⟨Z331,Z6046,Z331,Z331⟩,Z1337,Z2281,Z3729⟩,⟨⟨Z504,(R (R Z6782 u16 16) u80 80),Z504,Z504⟩,(R (R (R u93 Z1499 93) u94 94) u125 125),(R u113 Z2511 113),Z4863⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z7228 u88 88),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u40 Z1825 40),(R u126 Z2775 126),Z5231⟩⟩,⟨⟨⟨Z139,(R (R Z5716 u63 63) u127 127),Z139,Z139⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z7503 u88 88),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,Z2176,Z3390⟩,⟨⟨Z356,Z6254,Z356,Z356⟩,Z1388,(R u109 Z2318 109),Z3825⟩,⟨⟨Z542,(R Z6822 u88 88),Z542,Z542⟩,(R u93 Z1590 93),(R u113 Z2555 113),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R Z748 u16 16),Z7388,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1852,(R u40 Z2852 40),(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5775,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),(R Z7577 u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2209,Z3501⟩,⟨⟨Z406,(R Z6354 u88 88),Z406,Z406⟩,Z1413,(R u126 (R u109 Z2361 109) 126),(R (R Z4765 u60 60) u124 124)⟩,⟨⟨Z561,(R (R Z6935 u16 16) u80 80),Z561,Z561⟩,(R (R (R Z1656 u80 80) u88 88) u94 94),(R u113 Z2612 113),(R (R Z5070 u60 60) u124 124)⟩,⟨⟨Z936,(R (R Z7416 u16 16) u80 80),Z936,Z936⟩,(R u40 (R u38 Z1925 38) 40),(R u113 Z2928 113),(R (R Z5463 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z5580 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1000 20),(R (R Z7446 u16 16) u80 80),(R u20 Z1000 20),(R u20 Z1000 20)⟩,(R u40 (R u38 Z2044 38) 40),(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R Z295 u102 102),Z5966,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u93 Z1281 93),Z7718,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2253,Z3642⟩,⟨⟨Z489,Z6546,Z489,Z489⟩,(R u29 Z1468 29),(R Z2482 u104 104),Z4828⟩,⟨⟨Z601,(R (R Z7173 u16 16) u80 80),Z601,Z601⟩,(R u103 Z1798 103),(R u113 Z2708 113),(R (R Z5177 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5666,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1091 u81 81),(R (R Z7478 u16 16) u80 80),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2152,Z3310⟩,⟨⟨(R u103 Z335 103),Z6075,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1347,(R Z2291 u124 124),Z3759⟩,⟨⟨Z508,(R (R Z6787 u16 16) u80 80),Z508,Z508⟩,(R u29 Z1505 29),(R u49 Z2523 49),(R (R Z4893 u63 63) u127 127)⟩,⟨⟨(R Z694 u16 16),(R (R (R Z7295 u16 16) u80 80) u88 88),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u40 Z1829 40),(R u103 Z2816 103),(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨Z174,(R (R Z5740 u60 60) u124 124),Z174,Z174⟩,⟨Z1151,Z7513,Z1151,Z1151⟩,Z2182,Z3427⟩,⟨⟨(R u40 Z363 40),(R (R Z6295 u16 16) u80 80),(R u40 Z363 40),(R u40 Z363 40)⟩,Z1394,(R u109 Z2324 109),Z3854⟩,⟨⟨Z546,Z6832,Z546,Z546⟩,Z1606,Z2574,(R (R Z4999 u60 60) u124 124)⟩,⟨⟨(R Z773 u80 80),(R (R Z7401 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1859,Z2867,Z5420⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5783 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1203,Z7617,Z1203,Z1203⟩,Z2222,Z3530⟩,⟨⟨(R u65 Z441 65),Z6378,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u20 Z1418 20),(R u45 Z2386 45),Z4773⟩,⟨⟨Z565,(R (R Z6941 u16 16) u80 80),Z565,Z565⟩,(R Z1736 u33 33),(R u113 Z2616 113),(R (R Z5099 u60 60) u124 124)⟩,⟨⟨Z980,(R (R (R Z7423 u16 16) u80 80) u88 88),Z980,Z980⟩,(R u38 Z1949 38),(R (R Z2969 u60 60) u62 62),(R (R Z5496 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5521,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z988 u81 81),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z988 u81 81),(R Z988 u81 81)⟩,(R u103 Z2022 103),(R u126 Z2989 126)⟩,⟨⟨(R u38 Z262 38),(R (R Z5847 u60 60) u124 124),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1209,(R Z7638 u88 88),Z1209,Z1209⟩,Z2236,Z3589⟩,⟨⟨Z459,(R Z6450 u88 88),Z459,Z459⟩,(R u20 Z1427 20),(R u109 (R u103 Z2419 103) 109),Z4801⟩,⟨⟨Z579,Z7003,Z579,Z579⟩,(R (R Z1761 u97 97) u102 102),(R Z2649 u60 60),(R (R Z5126 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5607 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1005 20),(R (R Z7455 u16 16) u80 80),(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R u40 (R Z2055 u39 39) 40),(R u126 Z3198 126)⟩,⟨⟨Z300,Z5986,Z300,Z300⟩,(R u93 Z1299 93),Z2269,Z3651⟩,⟨⟨Z497,(R (R Z6733 u16 16) u80 80),Z497,Z497⟩,(R u29 Z1483 29),(R (R Z2487 u80 80) u104 104),(R (R Z4848 u63 63) u127 127)⟩,⟨⟨(R Z612 u80 80),(R (R Z7195 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1818,Z2734,(R (R (R (R Z5191 u60 60) u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5697 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1121,(R Z7489 u88 88),Z1121,Z1121⟩,Z2160,Z3337⟩,⟨⟨Z343,(R (R Z6174 u16 16) u80 80),Z343,Z343⟩,(R Z1355 u94 94),(R u45 Z2299 45),Z3767⟩,⟨⟨Z518,Z6799,Z518,Z518⟩,(R u29 Z1555 29),(R u49 Z2532 49),(R (R (R (R Z4902 u60 60) u63 63) u124 124) u127 127)⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R (R Z7302 u16 16) u80 80),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,Z1834,(R u103 Z2829 103),(R (R Z5265 u60 60) u124 124)⟩⟩,⟨⟨⟨Z185,(R (R Z5747 u60 60) u124 124),Z185,Z185⟩,⟨Z1187,Z7546,Z1187,Z1187⟩,Z2187,Z3454⟩,⟨⟨Z380,(R (R Z6310 u16 16) u80 80),Z380,Z380⟩,Z1405,(R u45 Z2333 45),Z3875⟩,⟨⟨Z554,Z6863,Z554,Z554⟩,(R Z1630 u16 16),(R u49 Z2587 49),(R (R Z5039 u60 60) u124 124)⟩,⟨⟨Z926,(R (R Z7407 u16 16) u80 80),Z926,Z926⟩,(R Z1867 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z5440 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5545,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z993 20),(R (R Z7434 u16 16) u80 80),(R u20 Z993 20),(R u20 Z993 20)⟩,(R (R u103 Z2026 103) u104 104),(R (R Z3020 u60 60) u63 63)⟩,⟨⟨Z276,(R (R Z5857 u60 60) u124 124),Z276,Z276⟩,⟨(R u20 Z1214 20),(R Z7672 u88 88),(R u20 Z1214 20),(R u20 Z1214 20)⟩,Z2240,Z3617⟩,⟨⟨Z475,(R Z6470 u88 88),Z475,Z475⟩,Z1445,(R u40 Z2440 40),(R (R Z4810 u60 60) u124 124)⟩,⟨⟨(R Z588 u16 16),(R (R Z7075 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,(R (R Z1786 u33 33) u39 39),(R (R Z2676 u84 84) u124 124),(R (R Z5137 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,(R (R Z5640 u60 60) u124 124),Z87,Z87⟩,⟨(R u20 Z1009 20),(R (R Z7469 u16 16) u80 80),(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u109 Z2116 109),(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩,⟨⟨Z328,Z6022,Z328,Z328⟩,Z1328,Z2275,Z3708⟩,⟨⟨Z501,(R (R Z6779 u16 16) u80 80),Z501,Z501⟩,(R u93 Z1493 93),(R u113 Z2506 113),(R (R Z4858 u63 63) u127 127)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z7204,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1822,(R u126 Z2769 126),(R (R Z5219 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5711,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,Z7495,Z1140,Z1140⟩,Z2166,Z3359⟩,⟨⟨Z347,(R (R Z6234 u16 16) u80 80),Z347,Z347⟩,Z1360,(R u109 Z2314 109),Z3799⟩,⟨⟨Z536,Z6811,Z536,Z536⟩,(R u93 Z1580 93),(R u113 Z2552 113),(R (R Z4934 u60 60) u124 124)⟩,⟨⟨(R Z745 u16 16),(R Z7333 u88 88),(R Z745 u16 16),(R Z745 u16 16)⟩,Z1846,Z2844,(R (R Z5295 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z5770,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1193,(R Z7567 u88 88),Z1193,Z1193⟩,Z2197,Z3460⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z6330 u16 16) u80 80),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,Z1409,(R u109 Z2356 109),Z4753⟩,⟨⟨Z558,(R (R Z6932 u16 16) u80 80),Z558,Z558⟩,(R (R (R Z1653 u80 80) u88 88) u94 94),(R u113 Z2603 113),(R (R (R (R Z5055 u60 60) u63 63) u124 124) u127 127)⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1871,(R u49 Z2895 49),(R (R Z5453 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5571 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z997 20),(R (R Z7442 u16 16) u80 80),(R u20 Z997 20),(R u20 Z997 20)⟩,(R u40 (R u38 Z2041 38) 40),Z3045⟩,⟨⟨Z287,(R (R (R (R Z5867 u60 60) u63 63) u124 124) u127 127),Z287,Z287⟩,⟨(R u20 Z1219 20),Z7692,(R u20 Z1219 20),(R u20 Z1219 20)⟩,Z2246,Z3632⟩,⟨⟨Z483,(R Z6490 u88 88),Z483,Z483⟩,(R (R Z1463 u84 84) u124 124),(R Z2458 u16 16),Z4819⟩,⟨⟨Z595,Z7086,Z595,Z595⟩,(R (R Z1791 u33 33) u39 39),(R (R Z2680 u84 84) u124 124),(R (R Z5154 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z5651 u60 60) u63 63) u124 124) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),(R (R Z7474 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2136,(R u126 Z3304 126)⟩,⟨⟨Z332,Z6050,Z332,Z332⟩,Z1341,Z2283,Z3733⟩,⟨⟨Z505,(R (R Z6783 u16 16) u80 80),Z505,Z505⟩,(R u29 Z1501 29),(R u113 Z2512 113),(R (R Z4865 u60 60) u124 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z7232 u88 88),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1826,(R u126 Z2778 126),(R (R Z5232 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,Z5734,Z141,Z141⟩,⟨(R Z1146 u94 94),(R Z7505 u88 88),(R Z1146 u94 94),(R Z1146 u94 94)⟩,Z2177,Z3417⟩,⟨⟨(R u40 Z357 40),Z6270,(R u40 Z357 40),(R u40 Z357 40)⟩,Z1390,(R u109 Z2319 109),Z3830⟩,⟨⟨Z543,(R Z6823 u88 88),Z543,Z543⟩,(R u93 Z1591 93),(R u113 Z2556 113),(R (R Z4976 u60 60) u124 124)⟩,⟨⟨Z767,(R (R Z7398 u16 16) u80 80),Z767,Z767⟩,Z1853,(R u40 Z2854 40),(R (R Z5307 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5776 u60 60) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1198 u88 88),Z7578,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2217,Z3505⟩,⟨⟨(R u1 Z408 1),Z6358,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1414,(R u109 Z2362 109),(R (R Z4767 u63 63) u127 127)⟩,⟨⟨Z562,(R (R Z6936 u16 16) u80 80),Z562,Z562⟩,(R (R (R Z1658 u80 80) u88 88) u94 94),(R u113 Z2613 113),(R (R Z5072 u63 63) u127 127)⟩,⟨⟨(R u20 Z941 20),(R (R Z7417 u16 16) u80 80),(R u20 Z941 20),(R u20 Z941 20)⟩,(R u40 (R u38 Z1936 38) 40),(R u113 Z2934 113),(R (R Z5470 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z5583 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1001 20),(R (R Z7447 u16 16) u80 80),(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R u40 (R u38 Z2045 38) 40),(R Z3049 u124 124)⟩,⟨⟨(R Z296 u102 102),(R (R Z5970 u16 16) u80 80),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1286 93),Z7719,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2255,Z3644⟩,⟨⟨Z491,Z6562,Z491,Z491⟩,(R u29 Z1469 29),(R (R Z2483 u80 80) u104 104),(R (R Z4835 u60 60) u124 124)⟩,⟨⟨Z605,(R (R Z7188 u16 16) u80 80),Z605,Z605⟩,Z1800,(R u113 Z2714 113),(R (R Z5180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5669 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1116,(R (R Z7479 u16 16) u80 80),Z1116,Z1116⟩,Z2156,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u103 Z336 103),Z6078,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1348,(R Z2292 u124 124),Z3760⟩,⟨⟨Z509,(R (R Z6788 u16 16) u80 80),Z509,Z509⟩,(R u29 Z1506 29),(R u49 Z2524 49),(R (R Z4895 u60 60) u124 124)⟩,⟨⟨(R Z695 u16 16),(R (R Z7296 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u40 Z1830 40),Z2817,Z5248⟩⟩,⟨⟨⟨Z176,(R (R Z5742 u63 63) u127 127),Z176,Z176⟩,⟨Z1154,Z7522,Z1154,Z1154⟩,Z2183,Z3433⟩,⟨⟨Z365,(R (R Z6298 u16 16) u80 80),Z365,Z365⟩,Z1395,(R u109 Z2326 109),Z3855⟩,⟨⟨Z547,Z6841,Z547,Z547⟩,Z1624,(R u49 Z2576 49),(R (R Z5009 u60 60) u124 124)⟩,⟨⟨(R Z774 u80 80),(R (R Z7402 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1860,Z2868,Z5421⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R (R Z5787 u60 60) u63 63) u124 124) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1205,Z7618,Z1205,Z1205⟩,Z2223,Z3531⟩,⟨⟨(R u65 Z446 65),Z6394,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1419,(R u45 Z2395 45),Z4774⟩,⟨⟨Z567,(R (R Z6944 u16 16) u80 80),Z567,Z567⟩,Z1752,(R u113 Z2617 113),(R (R Z5101 u63 63) u127 127)⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,(R u103 Z2015 103),(R (R Z2972 u60 60) u62 62),(R (R Z5500 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19464 ok19464)
