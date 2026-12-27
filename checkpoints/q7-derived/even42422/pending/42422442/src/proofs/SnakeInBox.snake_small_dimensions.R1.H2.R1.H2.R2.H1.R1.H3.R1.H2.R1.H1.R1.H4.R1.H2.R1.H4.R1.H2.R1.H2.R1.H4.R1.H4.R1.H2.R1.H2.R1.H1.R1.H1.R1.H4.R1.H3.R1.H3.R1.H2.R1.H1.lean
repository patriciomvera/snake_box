import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s35810 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884496544365527102) (lf 1153049057083326472) (lf 57349)) (node (lf 999886538786652302) (lf 112163272884264) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292335) (lf 1134992876326354972) (lf 12819292335) (lf 12819292335)) (node (lf 2056395) (lf 9371864833728054919240) (lf 2056395) (lf 2056395))) (node (node (lf 1122313) (lf 3211559) (lf 135249997512726) (lf 1122313)) (node (lf 11745452171) (lf 109955995164736) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 9298122870339612098590) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990885) (lf 1130511268139532302) (lf 1990885) (lf 1990885))) (node (node (lf 1171597) (lf 3277145) (lf 17181769832) (lf 1171597)) (node (lf 64325255864357) (lf 702645109048705048) (lf 64325255864357) (lf 64325255864357)) (node (lf 121509793800333) (lf 918828887084367916) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108541542600) (lf 1130512369261789222) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118209782145171) (lf 900803493190197272) (lf 1153040265150922822) (lf 118209782145171)) (node (lf 35737953443865) (lf 9298077831044803428376) (lf 35737953443865) (lf 35737953443865)) (node (lf 65426915254343) (lf 963869282075672628) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 140754334580840) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1335435) (lf 17249059040) (lf 1153029266142167052) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 1008900885470511148) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 123155772080156) (lf 680003) (lf 680003)) (node (lf 1810589) (lf 139651667968076) (lf 1810589) (lf 1810589))) (node (node (lf 1138699) (lf 3359031) (lf 108862791794726) (lf 1138699)) (node (lf 11611185293) (lf 918844288233209928) (lf 11611185293) (lf 11611185293)) (node (lf 119310502125705) (lf 900818886352863272) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852597349) (lf 1130522263658627092) (lf 7852597349) (lf 7852597349))) (node (node (lf 14161191059) (lf 3195235) (lf 8560118002699601379364) (lf 14161191059)) (node (lf 134702591025301) (lf 9297870665461944008728) (lf 134702591025301) (lf 134702591025301)) (node (lf 12322920488879407054862) (lf 9298122878036193493036) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 8389501029) (lf 1130537659237564472) (lf 8389501029) (lf 8389501029))) (node (node (lf 48929945346057) (lf 878300893853155356) (lf 1153056760107286632) (lf 48929945346057)) (node (lf 1007679) (lf 7526983236581629083676) (lf 1007679) (lf 1007679)) (node (lf 135804116066455) (lf 9298167918430513791028) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549813) (lf 90169080578056) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 9463472261) (lf 3211529) (lf 7674593210272011567118) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 1008901984982138926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758931077) (lf 7895981169550786134046) (lf 13758931077) (lf 13758931077)) (node (lf 17114603743) (lf 747682759421771784) (lf 17114603743) (lf 17114603743))) (node (node (lf 10537246859) (lf 3547567) (lf 135252279214136) (lf 10537246859)) (node (lf 11745452199) (lf 1135019264605519939) (lf 11745452199) (lf 11745452199)) (node (lf 8560262142083443769480) (lf 1144024264971190312) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 11141341222) (lf 16443547845) (lf 16443547845))) (node (node (lf 12147925139) (lf 3277173) (lf 1153049059096592422) (lf 12147925139)) (node (lf 93694038668630720082395158) (lf 9371720692151699734552) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101206729) (lf 100067235512366) (lf 15101206729) (lf 15101206729)) (node (lf 1067481769849749676) (lf 140754334285892) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 119307280490633) (lf 89620801191966) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056363) (lf 6715389547731715719196) (lf 2056363) (lf 2056363)) (node (lf 14564384969) (lf 112162400469046) (lf 14564384969) (lf 14564384969)) (node (lf 140204310323415) (lf 8707601867903835865096) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1543626759) (lf 3391773) (lf 6789140490831622602772) (lf 1543626759)) (node (lf 57728185999399) (lf 13087703092) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 900806791725056030) (lf 1646665) (lf 1646665)) (node (lf 141302345474265) (lf 1130485979237498892) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1171471) (lf 3457357) (lf 135253218738246) (lf 1171471)) (node (lf 7717953587) (lf 1135030262339436640) (lf 7717953587) (lf 7717953587)) (node (lf 100344827939109294114947140) (lf 7379481350381815316524) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577798375) (lf 15838961772) (lf 16577798375) (lf 16577798375))) (node (node (lf 30238650327059) (lf 3359103) (lf 8560262135479863541828) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 100065759117336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832836757) (lf 112161863598126) (lf 14832836757) (lf 14832836757)) (node (lf 131407344877742) (lf 1130531063778312272) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10478164980977407000588) (lf 10940039198) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091061) (lf 9371729701549977747484) (lf 16980091061) (lf 16980091061)) (node (lf 680011) (lf 1008918473160097856) (lf 680011) (lf 680011)) (node (lf 14020088513050675347516) (lf 1153029265873731592) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 286739) (lf 141304358887647) (lf 90169349013516) (lf 286739)) (node (lf 1335331) (lf 139648916504616) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 8265042150715703230492) (lf 17114325167) (lf 17114325167)) (node (lf 6510321741) (lf 123158724870216) (lf 6510321741) (lf 6510321741))) (node (node (lf 9740205143286557491204) (lf 3162411) (lf 101166076067876) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 112163272884288) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745161) (lf 138549069316126) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990887) (lf 1130522263255973902) (lf 1990887) (lf 1990887))) (node (node (lf 1712271) (lf 3473755) (lf 134156391448686) (lf 1712271)) (node (lf 93091568025198314593337364) (lf 85772107743256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707800064226900869260) (lf 1135001672419377196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976939) (lf 1130531060959739942) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782145159) (lf 1008895936929988632) (lf 1153049061244076102) (lf 118209782145159)) (node (lf 12416630964) (lf 9298122867041077215256) (lf 12416630964) (lf 12416630964)) (node (lf 65426781003799) (lf 7527172400960118521908) (lf 65426781003799) (lf 65426781003799)) (node (lf 9224480056519836713138) (lf 1130537662861443182) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 7158066364012550996100) (lf 3195139) (lf 101164599672846) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 11544059948) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 139648446742556) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 139652339056726) (lf 1826911) (lf 1826911))) (node (node (lf 11476770955) (lf 3211577) (lf 129753513033766) (lf 11476770955)) (node (lf 15906218125) (lf 13422362691) (lf 15906218125) (lf 15906218125)) (node (lf 114912455598217) (lf 900819985864507432) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693637) (lf 140754333892628) (lf 7315693637) (lf 7315693637))) (node (node (lf 1220629) (lf 3178857) (lf 8707908128071660404772) (lf 1220629)) (node (lf 9002857885867424759972) (lf 83567179005976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223437) (lf 9371954890327439704108) (lf 6510223437) (lf 6510223437)) (node (lf 7315497005) (lf 891820486613844036) (lf 7315497005) (lf 7315497005))) (node (node (lf 48932092846101) (lf 900827138327379996) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564861) (lf 774704900767809564) (lf 1564861) (lf 1564861)) (node (lf 9076770979996205891734) (lf 9372080995515052818484) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975260759) (lf 108860778528776) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 10000375941) (lf 3178765) (lf 82473304375316) (lf 10000375941)) (node (lf 127005875364007) (lf 13087653934) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839069255) (lf 7527055295275178770462) (lf 5839069255) (lf 5839069255)) (node (lf 17114587295) (lf 1130512367248523272) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479093899) (lf 3260741) (lf 118760409858116) (lf 112710479093899)) (node (lf 11745419407) (lf 1008923975214694486) (lf 11745419407) (lf 11745419407)) (node (lf 876619) (lf 1144026463994478632) (lf 876619) (lf 876619)) (node (lf 1892455) (lf 13153894427) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190661) (lf 3252619) (lf 8781587028970692018232) (lf 99516071190661)) (node (lf 135802102669491) (lf 7895990173451506008088) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761491) (lf 918829986595995694) (lf 1761491) (lf 1761491)) (node (lf 1957999) (lf 1130522267014070342) (lf 1957999) (lf 1957999))) (node (node (lf 972861642219094152) (lf 878296495940796446) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575925) (lf 8264916049926136627228) (lf 4362575925) (lf 4362575925)) (node (lf 119311441666201) (lf 9371909859828724056118) (lf 119311441666201) (lf 119311441666201)) (node (lf 1144050111280365782) (lf 8560036922513145774088) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 4765048839) (lf 3522845) (lf 8781478922788425629716) (lf 4765048839)) (node (lf 57727112224777) (lf 900819985864613942) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 10603724830) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153045214564942040) (lf 1130504670935449612) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 2080497671) (lf 3408207) (lf 129756331606096) (lf 2080497671)) (node (lf 12148170899) (lf 16913031292) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939107644646129676) (lf 810742495222071340) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911047) (lf 16375832692) (lf 16040911047) (lf 16040911047))) (node (node (lf 84023517546404981246148614) (lf 3473791) (lf 8781695121958818873412) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 918817891968090136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443482309) (lf 9371909855430677545006) (lf 16443482309) (lf 16443482309)) (node (lf 7449976937) (lf 1130538760359821392) (lf 7449976937) (lf 7449976937))) (node (node (lf 846763051944411276) (lf 1134993975838007326) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1135011022027194524) (lf 98966515908636) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1827037) (lf 1008923970718318656) (lf 1827037) (lf 1827037)) (node (lf 141304224719085) (lf 8781541966586139164680) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1204357) (lf 9445881521099733975230) (lf 108861046964236) (lf 1204357)) (node (lf 417827) (lf 810742495423397932) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 7896125283639350624284) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241755165) (lf 9372081006510169096264) (lf 6241755165) (lf 6241755165))) (node (node (lf 9740205152083657170948) (lf 3506477) (lf 118758262374436) (lf 9740205152083657170948)) (node (lf 11068532857727317475340) (lf 524323) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455614661) (lf 918828887084204072) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925315) (lf 1130537656418992142) (lf 1925315) (lf 1925315))) (node (node (lf 1712265) (lf 3375457) (lf 17181868148) (lf 1712265)) (node (lf 134702591025331) (lf 6346391613663047041048) (lf 134702591025331) (lf 134702591025331)) (node (lf 7449747527) (lf 109962706092076) (lf 7449747527) (lf 7449747527)) (node (lf 16040943819) (lf 140754334040102) (lf 16040943819) (lf 16040943819))) (node (node (lf 7896026202252887867526) (lf 1135014318682636312) (lf 1153049061915164752) (lf 7896026202252887867526)) (node (lf 12416614552) (lf 138548666662936) (lf 12416614552) (lf 12416614552)) (node (lf 103367511432038939215052822) (lf 8265060178308352278580) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1675407238955417652) (lf 140754334695542) (lf 1675407238955417652) (lf 1675407238955417652)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 118756785979406) (lf 2483101701)) (node (lf 1026919682161262724) (lf 1135014320024813612) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11953940559313576148996) (lf 900806791724859422) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6510338079) (lf 139654889193596) (lf 6510338079) (lf 6510338079))) (node (node (lf 7453250302387237781643) (lf 3522875) (lf 107764488110136) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 1144024264971190339) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668971721) (lf 112155286831144) (lf 128107668971721) (lf 128107668971721)) (node (lf 6778560549) (lf 1130504671606538262) (lf 6778560549) (lf 6778560549))) (node (node (lf 29139004497941) (lf 3285391) (lf 8560118003799113007142) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 6641602569237720039448) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 794705) (lf 6715425586424339398702) (lf 794705) (lf 794705)) (node (lf 139104127639725) (lf 972885277557686299) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10330573028832560988168) (lf 1008895937198424092) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2056381) (lf 918820090991149084) (lf 2056381) (lf 2056381)) (node (lf 53332287348809) (lf 12214337590) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975031351) (lf 129751499767816) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221666949) (lf 3178773) (lf 108861583835156) (lf 13221666949)) (node (lf 1035927981531652258) (lf 1144009971319988270) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127008023060679) (lf 9371729702649489375262) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585320401457348696) (lf 1130531058946473992) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11611119757) (lf 3211591) (lf 135253084520516) (lf 11611119757)) (node (lf 131403384971431) (lf 14362894422) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772246155) (lf 15033172008) (lf 15772246155) (lf 15772246155)) (node (lf 7047274535) (lf 16845946950) (lf 7047274535) (lf 7047274535))) (node (node (lf 10537312389) (lf 3187075) (lf 7969885260326791331908) (lf 10537312389)) (node (lf 101717107859607) (lf 9371729699350954491928) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134419) (lf 1135002771931004974) (lf 14430134419) (lf 14430134419)) (node (lf 909359) (lf 1071965573368102982) (lf 909359) (lf 909359))) (node (node (lf 237595) (lf 86865915412510) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 6715398554930970476572) (lf 4094074925) (lf 4094074925)) (node (lf 123709622395033) (lf 138550679928886) (lf 123709622395033) (lf 123709622395033)) (node (lf 1144050110474928310) (lf 8560117987306438590472) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 13355786375) (lf 3473695) (lf 8781713109969049321492) (lf 13355786375)) (node (lf 3154485291) (lf 12215148598) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 8265042151815214858270) (lf 57730333745223) (lf 57730333745223)) (node (lf 843877) (lf 1130531059214909452) (lf 843877) (lf 843877))) (node (node (lf 10671480971) (lf 3162451) (lf 127557845188696) (lf 10671480971)) (node (lf 8929043885775664726162) (lf 17047249022) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886871749) (lf 9297969755648862617644) (lf 130305886871749) (lf 130305886871749)) (node (lf 15503777959) (lf 16509788278) (lf 15503777959) (lf 15503777959))) (node (node (lf 87421443301511) (lf 734172511369134104) (lf 9076870048736472842308) (lf 87421443301511)) (node (lf 31339772813353) (lf 1134990677303099416) (lf 31339772813353) (lf 31339772813353)) (node (lf 990910679371776148) (lf 138550143057966) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 202317522370664) (lf 1130533263338471512) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 8117414155484147122316) (lf 1144021518340046878) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 7896026204447548293148) (lf 4362592287) (lf 4362592287)) (node (lf 1810587) (lf 15033172032) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345131228) (lf 8560226073697495678984) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1204359) (lf 141304291885280) (lf 129751768203276) (lf 1204359)) (node (lf 1466531) (lf 107213926957100) (lf 1466531) (lf 1466531)) (node (lf 175926223011896) (lf 8265105201110486532124) (lf 175926223011896) (lf 175926223011896)) (node (lf 16980386013) (lf 9371909871923351961676) (lf 16980386013) (lf 16980386013))) (node (node (lf 13490004101) (lf 3506479) (lf 135250937036836) (lf 13490004101)) (node (lf 11611234469) (lf 138549404860480) (lf 11611234469) (lf 11611234469)) (node (lf 119311039013063) (lf 95661806960680) (lf 119311039013063) (lf 119311039013063)) (node (lf 1597603) (lf 1130504671472320532) (lf 1597603) (lf 1597603))) (node (node (lf 5570207763) (lf 3490145) (lf 8560036937906308562980) (lf 5570207763)) (node (lf 103916265447573) (lf 7526983234382605828120) (lf 103916265447573) (lf 103916265447573)) (node (lf 7449665551) (lf 8265060173910305767468) (lf 7449665551) (lf 7449665551)) (node (lf 1941613) (lf 1130522266074546232) (lf 1941613) (lf 1941613))) (node (node (lf 13745439023113) (lf 89620666974236) (lf 8781695132953935151192) (lf 13745439023113)) (node (lf 1007677) (lf 6346391615862070296604) (lf 1007677) (lf 1007677)) (node (lf 135804250415303) (lf 117659824472116) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576181) (lf 6789068426640514777096) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 135249460641806) (lf 4630618117)) (node (lf 25841275035655) (lf 95668450885678) (lf 25841275035655) (lf 25841275035655)) (node (lf 112713432342661) (lf 1144001175226744862) (lf 112713432342661) (lf 112713432342661)) (node (lf 1040479) (lf 1130485978969063432) (lf 1040479) (lf 1040479))) (node (node (lf 24740957888517) (lf 3440961) (lf 127555697705016) (lf 24740957888517)) (node (lf 11142328850567594852390) (lf 13691543628) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8560262142083443769540) (lf 918844280247222312) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 1130534358420930582) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516071190675) (lf 3482023) (lf 8781587019075087368230) (lf 99516071190675)) (node (lf 65424767508519) (lf 7527046284777389129752) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510223433) (lf 819750793988456494) (lf 6510223433) (lf 6510223433)) (node (lf 130307497500845) (lf 1130531062973005892) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 101715094462601) (lf 13087506460) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466539) (lf 1134992876326158364) (lf 1466539) (lf 1466539)) (node (lf 1549287205854838808) (lf 109963377180726) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 113039213249465437307715638) (lf 6125057697579801018376) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 1006706695) (lf 3277079) (lf 129752305074196) (lf 1006706695)) (node (lf 31338833174565) (lf 1008905283517022260) (lf 31338833174565) (lf 31338833174565)) (node (lf 963880284776317062) (lf 7379517371482252951582) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 123710025179345) (lf 1130538755527983112) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112710479093893) (lf 3457353) (lf 127556637229126) (lf 112710479093893)) (node (lf 1433773) (lf 1144031961552699459) (lf 1433773) (lf 1433773)) (node (lf 59928820162629) (lf 17046683688) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798663) (lf 14496784472) (lf 7986798663) (lf 7986798663))) (node (node (lf 1237015) (lf 3416479) (lf 1153030369411907652) (lf 1237015)) (node (lf 135801968418983) (lf 98966247473176) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443400389) (lf 109962840309806) (lf 16443400389) (lf 16443400389)) (node (lf 140203773485231) (lf 1130538759688732742) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269907) (lf 918841536971112478) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 7895990175650529263644) (lf 8389107757) (lf 8389107757)) (node (lf 1007709) (lf 13422362688) (lf 1007709) (lf 1007709)) (node (lf 2089211) (lf 7969876220142187741192) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 114359276273686) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 1135007169977540662) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 112160789856286) (lf 57729796874309) (lf 57729796874309)) (node (lf 843843) (lf 140754333827084) (lf 843843) (lf 843843))) (node (node (lf 11745353871) (lf 3424599) (lf 17181638744) (lf 11745353871)) (node (lf 29140480991253) (lf 6346382606463792283672) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306155323589) (lf 7896026213243641315372) (lf 130306155323589) (lf 130306155323589)) (node (lf 7047028777) (lf 747687708499165220) (lf 7047028777) (lf 7047028777))) (node (node (lf 118207768879239) (lf 783709901133471768) (lf 8781587036667273412678) (lf 118207768879239)) (node (lf 31339772715033) (lf 9371846792941266337816) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098999269854576788) (lf 7379517383576880857140) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986913395) (lf 1130533264412213352) (lf 7986913395) (lf 7986913395))) (node (node (lf 86441664369572064459407374) (lf 13086752808) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341879) (lf 918820090991345692) (lf 8523341879) (lf 8523341879)) (node (lf 1826971) (lf 17046683712) (lf 1826971) (lf 1826971)) (node (lf 2089087) (lf 8781623031379431981064) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 90119) (lf 115457101795695841518534718) (lf 9076870015751124008968) (lf 90119)) (node (lf 999903581552459926) (lf 123151745089571) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292319) (lf 1144000075715313692) (lf 12819292319) (lf 12819292319)) (node (lf 1663131) (lf 8265105225299742343240) (lf 1663131) (lf 1663131))) (node (node (lf 40134925950983) (lf 3309863) (lf 17181098006) (lf 40134925950983)) (node (lf 15772016811) (lf 109964249595968) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 123155906297886) (lf 57730333810761) (lf 57730333810761)) (node (lf 1876163) (lf 891797947900542990) (lf 1876163) (lf 1876163))) (node (node (lf 14026924173) (lf 3342681) (lf 130857722298476) (lf 14026924173)) (node (lf 64325255864341) (lf 7379400274593406222360) (lf 64325255864341) (lf 64325255864341)) (node (lf 130305886822541) (lf 963864884029161516) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108541542600) (lf 1130517866820010022) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 100615985488007) (lf 900827138058944536) (lf 8707908146763358076998) (lf 100615985488007)) (node (lf 11511025036863824265240) (lf 9371864807339775852568) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48934106488855) (lf 1008905279020466228) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662547) (lf 1130534364192292972) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1597579) (lf 17249042656) (lf 1153051256375050252) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 1008900880973979692) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 9298167905236374257692) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 123159664394326) (lf 16980353229) (lf 16980353229))) (node (node (lf 1006739467) (lf 3408183) (lf 114360350015526) (lf 1006739467)) (node (lf 15906218149) (lf 1008916274136809507) (lf 15906218149) (lf 15906218149)) (node (lf 128106595147913) (lf 963869282075574312) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258181) (lf 1130531059751780372) (lf 7047258181) (lf 7047258181))) (node (node (lf 12013723795) (lf 3260771) (lf 8707691955289546227748) (lf 12013723795)) (node (lf 134702859460773) (lf 9371657641756916432920) (lf 134702859460773) (lf 134702859460773)) (node (lf 12322920488879407022094) (lf 9371909854331165917228) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7315693613) (lf 1130538758749208632) (lf 7315693613) (lf 7315693613))) (node (node (lf 48932092846103) (lf 878301993364799516) (lf 1153056760509939822) (lf 48932092846103)) (node (lf 417835) (lf 8264852999531353325596) (lf 417835) (lf 417835)) (node (lf 9076798002144061571270) (lf 9371954894725486215220) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443547829) (lf 91268592222216) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10000343173) (lf 3227913) (lf 8781397854696597929998) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 11677319203) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369543813) (lf 8264916051025648255006) (lf 15369543813) (lf 15369543813)) (node (lf 15101321375) (lf 1130494775062216712) (lf 15101321375) (lf 15101321375))) (node (node (lf 11610988683) (lf 3178821) (lf 17181376568) (lf 11610988683)) (node (lf 11745452175) (lf 1135019269370642508) (lf 11745452175) (lf 11745452175)) (node (lf 8560262142083443753096) (lf 1008918473160097832) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 16845684774) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321931657349) (lf 3309941) (lf 1153052357631524902) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 6715398552731947221016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329734856) (lf 9297978763947629002798) (lf 123159329734856) (lf 123159329734856)) (node (lf 1135037413930401964) (lf 936857584546742342) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 119309428007061) (lf 86865915215902) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056347) (lf 774704902110019612) (lf 2056347) (lf 2056347)) (node (lf 14564384921) (lf 9298077847537477845046) (lf 14564384921) (lf 14564384921)) (node (lf 140204310323383) (lf 1153011673687425032) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2617368583) (lf 3440925) (lf 8781388850795878055956) (lf 2617368583)) (node (lf 57727112241161) (lf 100059853537315) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 918821190502973470) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345474257) (lf 10403020812) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 25840603750411) (lf 3490125) (lf 17181491270) (lf 25840603750411)) (node (lf 3691405331) (lf 1135030259721961539) (lf 3691405331) (lf 3691405331)) (node (lf 100344237589254090412032012) (lf 95669054717996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257863) (lf 16846258284) (lf 15638257863) (lf 15638257863))) (node (node (lf 47830836371475) (lf 3383707) (lf 8707836088069808390212) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 9297978751853001097240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443449541) (lf 9298077843139431333934) (lf 16443449541) (lf 16443449541)) (node (lf 139654017663150) (lf 1130533262801600592) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10478164998020038606868) (lf 10603749406) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 7527082315773431414812) (lf 12684992669) (lf 12684992669)) (node (lf 1007691) (lf 13690830912) (lf 1007691) (lf 1007691)) (node (lf 14020088513050675216444) (lf 7674737322161552801800) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358887615) (lf 91268860657676) (lf 77978150488493595035746308)) (node (lf 303139) (lf 783720897659125804) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 109961632350236) (lf 17114325151) (lf 17114325151)) (node (lf 8389402717) (lf 9298167929425630068808) (lf 8389402717) (lf 8389402717))) (node (node (lf 9740205152082650513412) (lf 3375405) (lf 107763145932836) (lf 9740205152082650513412)) (node (lf 59926403915789) (lf 117653516058659) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877828) (lf 139648580960286) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892547) (lf 1130531059349127182) (lf 1892547) (lf 1892547))) (node (node (lf 1155209) (lf 3490139) (lf 135255903092846) (lf 1155209)) (node (lf 93091568025198314593222676) (lf 9297861658262689251352) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707854109071898132620) (lf 1144008871808335916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 1130533259983028262) (lf 16040960235) (lf 16040960235))) (node (node (lf 6715326495144419672198) (lf 10939990040) (lf 9076870049835984470086) (lf 6715326495144419672198)) (node (lf 101717040857240) (lf 123155503644696) (lf 101717040857240) (lf 101717040857240)) (node (lf 65426780905495) (lf 7896107282434980642868) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 1130538762373087342) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1089541) (lf 3219847) (lf 107761669537806) (lf 1089541)) (node (lf 810742502000967812) (lf 11543273516) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 9372080982320913285148) (lf 1613893) (lf 1613893)) (node (lf 6510338135) (lf 138553498501216) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624254603) (lf 3359035) (lf 130853024677926) (lf 13624254603)) (node (lf 130303739076749) (lf 13423370312) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 1008906378532012072) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693605) (lf 10403102742) (lf 7315693605) (lf 7315693605))) (node (node (lf 15944596496403) (lf 3211625) (lf 1153049058962374692) (lf 15944596496403)) (node (lf 9002857885867424759956) (lf 900803493189976088) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 663629) (lf 138550008840236) (lf 663629) (lf 663629)) (node (lf 68726792429645) (lf 1130512371275055172) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 48932092846089) (lf 918820090991370268) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548467) (lf 783712100156768284) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061472918) (lf 918834384642506806) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975260727) (lf 114358336749576) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 11074117765) (lf 3195149) (lf 1153003977911222292) (lf 11074117765)) (node (lf 127005338427527) (lf 1135002774548742190) (lf 127005338427527) (lf 127005338427527)) (node (lf 6912925767) (lf 8264925058224903012382) (lf 6912925767) (lf 6912925767)) (node (lf 1144037465621446814) (lf 1130517864806744072) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 10537246853) (lf 3293509) (lf 127556503011396) (lf 10537246853)) (node (lf 16040452263) (lf 14362001443) (lf 16040452263) (lf 16040452263)) (node (lf 614411) (lf 1008923970718318632) (lf 614411) (lf 614411)) (node (lf 7449944167) (lf 13154607172) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268876933) (lf 3309943) (lf 1153049060304551992) (lf 10268876933)) (node (lf 105015777091751) (lf 8264925054926368129048) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990867) (lf 963865983540789294) (lf 1990867) (lf 1990867)) (node (lf 7449927727) (lf 1044943975603830854) (lf 7449927727) (lf 7449927727))) (node (node (lf 972878684850667668) (lf 783715955963707422) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575917) (lf 94568469331996) (lf 4362575917) (lf 4362575917)) (node (lf 15101272265) (lf 123157516910646) (lf 15101272265) (lf 15101272265)) (node (lf 1144050111280365750) (lf 8707610875103090622472) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 9597689991) (lf 3359007) (lf 9002839851673342902292) (lf 9597689991)) (node (lf 57728185999369) (lf 918834384642531382) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852103) (lf 1134993975837982750) (lf 48933703852103) (lf 48933703852103)) (node (lf 1153045214564942032) (lf 1130512367516958732) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 3154239495) (lf 3457359) (lf 130855843250256) (lf 3154239495)) (node (lf 16308936883) (lf 17046683683) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114897932) (lf 7527082324569524437036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911015) (lf 16846323828) (lf 16040911015) (lf 16040911015))) (node (node (lf 87421443301523) (lf 3506559) (lf 9076843027138708570180) (lf 87421443301523)) (node (lf 9076653868811560468630) (lf 963853888912883736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832672917) (lf 123156980039726) (lf 14832672917) (lf 14832672917)) (node (lf 7449976913) (lf 140754334384208) (lf 7449976913) (lf 7449976913))) (node (node (lf 990878240020267148) (lf 1135014319085289502) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 9297969746852769595420) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 14362001472) (lf 1810643) (lf 1810643)) (node (lf 141304224719037) (lf 9076689871766028861448) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1335429) (lf 9445881521099197104318) (lf 114358605185036) (lf 1335429)) (node (lf 1351843) (lf 878300894926897196) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 8265060165114212745244) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369885) (lf 8265105227498765598796) (lf 8389369885) (lf 8389369885))) (node (node (lf 10268778631) (lf 3359023) (lf 127554355527716) (lf 10268778631)) (node (lf 11068532865973856059404) (lf 1335360) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119310502125765) (lf 1008900880973791272) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925283) (lf 9932333076) (lf 1925283) (lf 1925283))) (node (node (lf 114358739894408) (lf 3408225) (lf 17181884534) (lf 114358739894408)) (node (lf 99517816152213) (lf 6420178589958019465240) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436399631) (lf 9298059827641410191404) (lf 5436399631) (lf 5436399631)) (node (lf 16040943787) (lf 1130511270958104632) (lf 16040943787) (lf 16040943787))) (node (node (lf 7896026205551489900678) (lf 734173611149213724) (lf 1153051260938453072) (lf 7896026205551489900678)) (node (lf 516157) (lf 139648178307096) (lf 516157) (lf 516157)) (node (lf 119311441748167) (lf 112162266251316) (lf 119311441748167) (lf 119311441748167)) (node (lf 1675403390463279156) (lf 76974940848136) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 4630585349) (lf 3326211) (lf 127552879132686) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 1144008871808360492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940561512599404548) (lf 1008893184392364062) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 778327) (lf 1130480481410842632) (lf 778327) (lf 778327))) (node (node (lf 1155085) (lf 3350935) (lf 108863999754296) (lf 1155085)) (node (lf 61027123585063) (lf 1144024269602144328) (lf 61027123585063) (lf 61027123585063)) (node (lf 119311039013001) (lf 123151745286184) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906709733) (lf 1130517865746268182) (lf 15906709733) (lf 15906709733))) (node (node (lf 29139004465157) (lf 3375473) (lf 1153022670817132582) (lf 29139004465157)) (node (lf 1499191) (lf 6715389545532692463640) (lf 1499191) (lf 1499191)) (node (lf 53331750395977) (lf 8264952088618760306734) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307900154029) (lf 972885282054144068) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 84122774184073) (lf 10469269532) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 963856087935942684) (lf 1564851) (lf 1564851)) (node (lf 53332287348761) (lf 1144014369366474806) (lf 53332287348761) (lf 53332287348761)) (node (lf 13798732086116386258998) (lf 130851011411976) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 13221798021) (lf 3195157) (lf 114359142055956) (lf 13221798021)) (node (lf 1035923583015338118) (lf 900818886352986164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118210990497927) (lf 8264952079822667284510) (lf 118210990497927) (lf 118210990497927)) (node (lf 1585320401457348688) (lf 1130533257969762312) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13758603405) (lf 3260743) (lf 17181474884) (lf 13758603405)) (node (lf 131403384971407) (lf 1135024764781297750) (lf 131403384971407) (lf 131403384971407)) (node (lf 1053954476615417994) (lf 1135030259721961512) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986864231) (lf 13959913552) (lf 7986864231) (lf 7986864231))) (node (node (lf 12147990677) (lf 3219847) (lf 8560181070686570725444) (lf 12147990677)) (node (lf 135802102669479) (lf 7527082313574408159256) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564352197) (lf 1144009971319963694) (lf 14564352197) (lf 14564352197)) (node (lf 8523735147) (lf 1071965571220619334) (lf 8523735147) (lf 8523735147))) (node (node (lf 253979) (lf 900806791725080606) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 783712101364776988) (lf 4094074909) (lf 4094074909)) (node (lf 1008925627905540248) (lf 139650191573046) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1024123) (lf 1153022668803866632) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 91269531746326) (lf 10134610055)) (node (lf 3020251147) (lf 12214362166) (lf 3020251147) (lf 3020251147)) (node (lf 48933166964745) (lf 109961766567966) (lf 48933166964745) (lf 48933166964745)) (node (lf 942181) (lf 1130533258238197772) (lf 942181) (lf 942181))) (node (node (lf 11745222795) (lf 3293523) (lf 129756868477016) (lf 11745222795)) (node (lf 1482805) (lf 1144052854756982908) (lf 1482805) (lf 1482805)) (node (lf 112713566560397) (lf 9371756731943835041836) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266164902) (lf 16846340214) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 100615985504407) (lf 878287699444989976) (lf 1153052359644790852) (lf 100615985504407)) (node (lf 31339772813337) (lf 1143997876692058136) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269854691476) (lf 139649654702126) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 202317522370640) (lf 1130534362850115672) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1302559) (lf 94560953106467) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 8264961085922410414108) (lf 8523358271) (lf 8523358271)) (node (lf 1827027) (lf 1135030259721961536) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345000124) (lf 1153035862943596552) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1335431) (lf 17249059068) (lf 130851279847436) (lf 1335431)) (node (lf 1351717) (lf 900814488306475052) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 117658213859356) (lf 565315) (lf 565315)) (node (lf 15101304989) (lf 123158993305676) (lf 15101304989) (lf 15101304989))) (node (node (lf 110511187370117) (lf 3522863) (lf 17181212708) (lf 110511187370117)) (node (lf 11611234445) (lf 138551552344128) (lf 11611234445) (lf 11611234445)) (node (lf 128107132035271) (lf 900815587817930792) (lf 128107132035271) (lf 128107132035271)) (node (lf 8929278100447367282850) (lf 1130511268542185492) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5570224147) (lf 3514795) (lf 8707610890496253411364) (lf 5570224147)) (node (lf 134702859493557) (lf 7895918115857467949080) (lf 134702859493557) (lf 134702859493557)) (node (lf 12322920488879407054918) (lf 112161729380396) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8389501035) (lf 1130531062167699512) (lf 8389501035) (lf 8389501035))) (node (node (lf 31337759301653) (lf 774708756574732316) (lf 9076843038133824847960) (lf 31337759301653)) (node (lf 516147) (lf 6420178592157042720796) (lf 516147) (lf 516147)) (node (lf 119311441649815) (lf 9298122882434240004148) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662517) (lf 1153002877594271752) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 17181032462) (lf 2483200005)) (node (lf 56628003282983) (lf 918829992434565166) (lf 56628003282983) (lf 56628003282983)) (node (lf 15369576645) (lf 6641602572536254922782) (lf 15369576645) (lf 15369576645)) (node (lf 778271) (lf 10402988040) (lf 778271) (lf 778271))) (node (node (lf 42334217805837) (lf 3473729) (lf 129754720993336) (lf 42334217805837)) (node (lf 11142328842320922066958) (lf 13690830915) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7969930299079227113608) (lf 963880277192015912) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 140754333909014) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268876947) (lf 3178869) (lf 8560262118987189125158) (lf 10268876947)) (node (lf 65424767508503) (lf 7895981166252251250712) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085556937) (lf 7527091332868290822190) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127393965) (lf 1130533261996294212) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 119307280507017) (lf 1134992876326379548) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466523) (lf 1144000075715117084) (lf 1466523) (lf 1466523)) (node (lf 12691792317210438467608) (lf 9298059833138968330294) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140204310421719) (lf 6789140484234552836104) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1543577607) (lf 3326231) (lf 130851816718356) (lf 1543577607)) (node (lf 22542605918217) (lf 12080021539) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 7527091324072197799966) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 141302345490649) (lf 140754333794312) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 112711552835717) (lf 3539273) (lf 129755660517446) (lf 112711552835717)) (node (lf 1425580) (lf 15033172003) (lf 1425580) (lf 1425580)) (node (lf 44535388872717) (lf 1144052852273938472) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798631) (lf 16846094424) (lf 7986798631) (lf 7986798631))) (node (node (lf 30238650343447) (lf 3473789) (lf 7969930296323065118788) (lf 30238650343447)) (node (lf 105015642742935) (lf 9371756720948718764056) (lf 105015642742935) (lf 105015642742935)) (node (lf 14161584277) (lf 9371846805035894243374) (lf 14161584277) (lf 14161584277)) (node (lf 140203773452463) (lf 140754334302278) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269899) (lf 963857187447791646) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 8264925057125391384604) (lf 8389107741) (lf 8389107741)) (node (lf 761883) (lf 1135017065582231616) (lf 761883) (lf 761883)) (node (lf 2056435) (lf 8560172030501967134728) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355901063) (lf 3309861) (lf 118757322850326) (lf 13355901063)) (node (lf 11745468587) (lf 1144014371850010678) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 9298077834343338311710) (lf 44535120437257) (lf 44535120437257)) (node (lf 106994141370981130044981282) (lf 10403037198) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96217938911371) (lf 3473751) (lf 129757942218856) (lf 96217938911371)) (node (lf 64324987412517) (lf 6420169582758764707864) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724033677) (lf 8264961094718503436332) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282128667113555558440) (lf 1044925283906158628) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 118209782161559) (lf 783715955561054232) (lf 1153035867104346182) (lf 118209782161559)) (node (lf 35737953542185) (lf 7896125281440327368728) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761367) (lf 8264961099116549947444) (lf 1761367) (lf 1761367)) (node (lf 7852679251) (lf 1130534363923857512) (lf 7852679251) (lf 7852679251))) (node (node (lf 105014031999119) (lf 109964249595944) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 963856087936139292) (lf 4228243487) (lf 4228243487)) (node (lf 1728715) (lf 1144052852273938496) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902529118) (lf 1153040260990173192) (lf 14093884496544902529118) (lf 14093884496544902529118)))))) (node (node (node (node (node (lf 155655) (lf 141304358953199) (lf 1153052355618258952) (lf 155655)) (node (lf 999903581552459918) (lf 123156241842216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325175) (lf 7527172387765978988572) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956932425629850) (lf 117661166649416) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 40134926082057) (lf 3326247) (lf 1153022669743390742) (lf 40134926082057)) (node (lf 8633859947400709554314) (lf 112161125400640) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852041) (lf 9298167906335885885470) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876131) (lf 936833944174329870) (lf 1876131) (lf 1876131))) (node (node (lf 1171593) (lf 3359067) (lf 135255768875116) (lf 1171593)) (node (lf 64324987297813) (lf 7526974227183351070744) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132676) (lf 1008900880973955116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638249672) (lf 1130522264866586662) (lf 15638249672) (lf 15638249672))) (node (node (lf 118208171532423) (lf 918817891968114712) (lf 8781695123058330501190) (lf 118208171532423)) (node (lf 101717107974297) (lf 8265105198911463276568) (lf 101717107974297) (lf 101717107974297)) (node (lf 65426915254295) (lf 12080119860) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880275) (lf 1130537662727225452) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1335443) (lf 3162371) (lf 90169483231246) (lf 1335443)) (node (lf 99517413499013) (lf 1008913530458210348) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 9371954881531346681884) (lf 1630403) (lf 1630403)) (node (lf 14832738461) (lf 9298167937122211463254) (lf 14832738461) (lf 14832738461))) (node (node (lf 2885787659) (lf 3424567) (lf 118758396592166) (lf 2885787659)) (node (lf 12684992653) (lf 1008916278633300040) (lf 12684992653) (lf 12684992653)) (node (lf 119311039013061) (lf 1008905279020367912) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258149) (lf 1130533258775068692) (lf 7047258149) (lf 7047258149))) (node (node (lf 14161207443) (lf 3309923) (lf 1153022670682914852) (lf 14161207443)) (node (lf 134702322458773) (lf 783709901133512728) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712209) (lf 123156845821996) (lf 1712209) (lf 1712209)) (node (lf 8389501005) (lf 140754334187576) (lf 8389501005) (lf 8389501005))) (node (node (lf 31337759285257) (lf 85766202220572) (lf 31337759285257) (lf 31337759285257)) (node (lf 1007667) (lf 86871887822876) (lf 1007667) (lf 1007667)) (node (lf 8191327264458147414166) (lf 138550545711156) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980596) (lf 101164197019656) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11074084997) (lf 3293449) (lf 8781587005880947834894) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 11678277678) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 94568603549726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587351) (lf 1130504670667014152) (lf 17114587351) (lf 17114587351))) (node (node (lf 13758472331) (lf 3195205) (lf 108864805060676) (lf 13758472331)) (node (lf 16040452267) (lf 1144026463994478659) (lf 16040452267) (lf 16040452267)) (node (lf 1663051) (lf 13690830888) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 12349300792) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516339658901) (lf 3162487) (lf 8560226100085774745656) (lf 99516339658901)) (node (lf 101717107957927) (lf 783709902341521432) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728595) (lf 9371765740242601426990) (lf 1728595) (lf 1728595)) (node (lf 9298226494919463764140) (lf 1130517868967493702) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 119309428007049) (lf 774708756708950046) (lf 119309428007049) (lf 119309428007049)) (node (lf 9224227824150015983770) (lf 7527046286976412385308) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709622509769) (lf 8265105215404137693238) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310192311) (lf 6789149491433807593480) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2617434119) (lf 3473693) (lf 7674674278363839266836) (lf 2617434119)) (node (lf 31338833158153) (lf 100066497396790) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964805) (lf 963857187447767070) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345441489) (lf 16845471756) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 2080497675) (lf 3539277) (lf 118761215164496) (lf 2080497675)) (node (lf 7717969971) (lf 16912769148) (lf 7717969971) (lf 7717969971)) (node (lf 100344827885064449117683724) (lf 9371729710346070769708) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257831) (lf 15973179502) (lf 15638257831) (lf 15638257831))) (node (node (lf 47830836371463) (lf 3408255) (lf 9076770969544670511172) (lf 47830836371463)) (node (lf 9076653869361651925142) (lf 9371765728147973521432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564237461) (lf 9371864819434403758126) (lf 14564237461) (lf 14564237461)) (node (lf 139654017630382) (lf 1130534362313244752) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10478164998020038606860) (lf 13087522846) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091053) (lf 7896017197248293535772) (lf 16980091053) (lf 16980091053)) (node (lf 614427) (lf 1135019264605519936) (lf 614427) (lf 614427)) (node (lf 14020088513050138345532) (lf 7969885227341442498568) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1106053) (lf 9445881521099734106334) (lf 101164465455116) (lf 1106053)) (node (lf 319523) (lf 810742494416699427) (lf 319523) (lf 319523)) (node (lf 1144019320927797406) (lf 9298059818845317169180) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510321693) (lf 138551887888456) (lf 6510321693) (lf 6510321693))) (node (node (lf 79791760605869319544422404) (lf 3391789) (lf 108862657576996) (lf 79791760605869319544422404)) (node (lf 11068316684945203691532) (lf 123151745286179) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 99135164195684672269221896) (lf 94562295316520) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892515) (lf 1071941932995690510) (lf 1892515) (lf 1892515))) (node (node (lf 14026907785) (lf 3539291) (lf 17181818990) (lf 14026907785)) (node (lf 101716973740197) (lf 9371648634557661675544) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854107422429315212) (lf 7527172396562072010796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 1130534359494672422) (lf 15906726091) (lf 15906726091))) (node (node (lf 7895918115861830975622) (lf 10201096216) (lf 8560262142076933308496) (lf 7895918115861830975622)) (node (lf 101717040857240) (lf 9298167903037351002136) (lf 101717040857240) (lf 101717040857240)) (node (lf 103367511432038939215151174) (lf 109963242962996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329415221) (lf 140754334629998) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 872488965) (lf 3260675) (lf 108861181181966) (lf 872488965)) (node (lf 1026919682631049378) (lf 13087637548) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11953832472922519257092) (lf 774706000279437342) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 794719) (lf 139653010145376) (lf 794719) (lf 794719))) (node (node (lf 11476787339) (lf 3391803) (lf 135251071254566) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 1135017065582231619) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502109321) (lf 12214255656) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564549) (lf 16845553686) (lf 7852564549) (lf 7852564549))) (node (node (lf 29139004465171) (lf 3309929) (lf 1153052357497307172) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 1008889885857480728) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223433) (lf 139649520484396) (lf 6510223433) (lf 6510223433)) (node (lf 68726792233005) (lf 936856485035114564) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10330573011789929414664) (lf 918841536836894748) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548459) (lf 85766202261532) (lf 1548459) (lf 1548459)) (node (lf 9076798001593970114710) (lf 963870381587300406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 65428660084791) (lf 118756383326216) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 13221601413) (lf 3244301) (lf 91269397528596) (lf 13221601413)) (node (lf 127005875298439) (lf 1135002771931029550) (lf 127005875298439) (lf 127005875298439)) (node (lf 5839052807) (lf 95668115193886) (lf 5839052807) (lf 5839052807)) (node (lf 1843297) (lf 1130522262853320712) (lf 1843297) (lf 1843297))) (node (node (lf 11610988677) (lf 3342661) (lf 129755526299716) (lf 11610988677)) (node (lf 16040583343) (lf 14362632278) (lf 16040583343) (lf 16040583343)) (node (lf 15772262603) (lf 14362001448) (lf 15772262603) (lf 15772262603)) (node (lf 7986815079) (lf 16845930564) (lf 7986815079) (lf 7986815079))) (node (node (lf 12147957909) (lf 3342711) (lf 1153052358839484472) (lf 12147957909)) (node (lf 105015777091735) (lf 95667712540696) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728659) (lf 1008901980485582894) (lf 1728659) (lf 1728659)) (node (lf 1040495) (lf 1130531063107223622) (lf 1040495) (lf 1040495))) (node (node (lf 972878684850667656) (lf 819744752982736926) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575901) (lf 9297933718055750565916) (lf 4362575901) (lf 4362575901)) (node (lf 15101272217) (lf 9298167919530025418806) (lf 15101272217) (lf 15101272217)) (node (lf 1144050111280234678) (lf 8781397851398063046664) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 10134560903) (lf 3408159) (lf 9076626827968315326484) (lf 10134560903)) (node (lf 10920940896786378440740) (lf 963877534855512118) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729796874311) (lf 7527172388865490616350) (lf 57729796874311) (lf 57729796874311)) (node (lf 1153045214564909264) (lf 1130517865075179532) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 3154370575) (lf 3490127) (lf 135253889826896) (lf 3154370575)) (node (lf 12282388627) (lf 17046986878) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082885) (lf 8264952087519248678956) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781959) (lf 16509747227) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615582834835) (lf 3539327) (lf 1153049061109858372) (lf 100615582834835)) (node (lf 1515577) (lf 1008889885857677336) (lf 1515577) (lf 1515577)) (node (lf 16443285653) (lf 9298167915131978907694) (lf 16443285653) (lf 16443285653)) (node (lf 7449944145) (lf 1044953871208480856) (lf 7449944145) (lf 7449944145))) (node (node (lf 990895282651873428) (lf 1144003926154002462) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592311) (lf 819740898383806492) (lf 4362592311) (lf 4362592311)) (node (lf 1810635) (lf 1135024762163740736) (lf 1810635) (lf 1810635)) (node (lf 141304224653533) (lf 1153030365385375752) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1597573) (lf 9408965512754617893054) (lf 118756651761676) (lf 1597573)) (node (lf 1368227) (lf 819749701120606252) (lf 1368227) (lf 1368227)) (node (lf 175926223028284) (lf 112160655638556) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843421) (lf 117661435084876) (lf 1843421) (lf 1843421))) (node (node (lf 13490004103) (lf 3408175) (lf 129753378816036) (lf 13490004103)) (node (lf 90673421238057828838834188) (lf 548928) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595147973) (lf 11543085096) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990851) (lf 10403086356) (lf 1990851) (lf 1990851))) (node (node (lf 1204243) (lf 3440993) (lf 6789149506826970382372) (lf 1204243)) (node (lf 134702322573477) (lf 6641539518842936737816) (lf 134702322573477) (lf 134702322573477)) (node (lf 7449747471) (lf 9371846803936382615596) (lf 7449747471) (lf 7449747471)) (node (lf 15772246187) (lf 1130512370469748792) (lf 15772246187) (lf 15772246187))) (node (node (lf 7896026205551422750854) (lf 711654507528044572) (lf 1153052360450097232) (lf 7896026205551422750854)) (node (lf 499763) (lf 9372080980121890029592) (lf 499763) (lf 499763)) (node (lf 135804250415315) (lf 9298077846437966217268) (lf 135804250415315) (lf 135804250415315)) (node (lf 1675407238955302964) (lf 78074452492296) (lf 1675407238955302964) (lf 1675407238955302964)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 129751902421006) (lf 1409392645)) (node (lf 1368103) (lf 810743601377476654) (lf 1368103) (lf 1368103)) (node (lf 13758963909) (lf 10603528222) (lf 13758963909) (lf 13758963909)) (node (lf 8523604055) (lf 1130481580922486792) (lf 8523604055) (lf 8523604055))) (node (node (lf 24740957888523) (lf 3375425) (lf 114361557975096) (lf 24740957888523)) (node (lf 61026049777679) (lf 963882476215304259) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 524328) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 1130522263792844822) (lf 16443580645) (lf 16443580645))) (node (node (lf 10182836929063844724740) (lf 3408241) (lf 8781541983078813581350) (lf 10182836929063844724740)) (node (lf 31339772796967) (lf 774702703086764056) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436448841) (lf 98967723868206) (lf 5436448841) (lf 5436448841)) (node (lf 139104127590605) (lf 1130522266879852612) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 101715094462613) (lf 10940022812) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564843) (lf 1008892084880736284) (lf 1564843) (lf 1564843)) (node (lf 48934106505241) (lf 7527172402059630149686) (lf 48934106505241) (lf 48934106505241)) (node (lf 13798700558169410289718) (lf 135249057988616) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 7231862348606289805445) (lf 3277077) (lf 118757188632596) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 918833285130903604) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023044231) (lf 98966650126366) (lf 127008023044231) (lf 127008023044231)) (node (lf 1585320401457315920) (lf 1130534357481406472) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13758734477) (lf 3293511) (lf 114362497499206) (lf 13758734477)) (node (lf 131403384938639) (lf 1135024762163740739) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 1144037459110920232) (lf 1679437) (lf 1679437)) (node (lf 7449927751) (lf 16846028880) (lf 7449927751) (lf 7449927751))) (node (node (lf 12147925125) (lf 3375485) (lf 8781541999571487998020) (lf 12147925125)) (node (lf 135802102669463) (lf 7896017195049270280216) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443449555) (lf 7527172397661583638574) (lf 16443449555) (lf 16443449555)) (node (lf 8523735143) (lf 1130534361642156102) (lf 8523735143) (lf 8523735143))) (node (node (lf 1286299) (lf 900827138461597726) (lf 1286299) (lf 1286299)) (node (lf 8389107765) (lf 7379481341585722294300) (lf 8389107765) (lf 8389107765)) (node (lf 778333) (lf 918844280247222336) (lf 778333) (lf 778333)) (node (lf 1040507) (lf 7305793433487435923464) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208351879) (lf 3522847) (lf 101165136543766) (lf 11208351879)) (node (lf 3154468875) (lf 13087719478) (lf 3154468875) (lf 3154468875)) (node (lf 57729259986953) (lf 7896125284738862252062) (lf 57729259986953) (lf 57729259986953)) (node (lf 827427) (lf 1130534357749841932) (lf 827427) (lf 827427))) (node (node (lf 10671480967) (lf 3342675) (lf 130856380121176) (lf 10671480967)) (node (lf 31339638579237) (lf 5829873772398985314328) (lf 31339638579237) (lf 31339638579237)) (node (lf 130305886871693) (lf 819749694476828716) (lf 130305886871693) (lf 130305886871693)) (node (lf 1908841) (lf 2097307) (lf 1908841) (lf 1908841))) (node (node (lf 118208171548823) (lf 734173610880778264) (lf 7969930297422576746566) (lf 118208171548823)) (node (lf 35737953558569) (lf 109961363914776) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098997070428668052) (lf 9372080992216517935150) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 202317522337872) (lf 1130537661385048152) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 10551960982613777399830) (lf 95668450738216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 100066027552796) (lf 4228309039) (lf 4228309039)) (node (lf 1827019) (lf 1144037459110920256) (lf 1827019) (lf 1827019)) (node (lf 9445872513899808129212) (lf 8560262102494514708488) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1597575) (lf 141304291885280) (lf 135249326424076) (lf 1597575)) (node (lf 29140078370853) (lf 918828887084392492) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 9298122869240100470812) (lf 581699) (lf 581699)) (node (lf 1810637) (lf 9298167931624653324364) (lf 1810637) (lf 1810637))) (node (node (lf 13490135177) (lf 3391797) (lf 101166210285606) (lf 13490135177)) (node (lf 15906218155) (lf 139648916504640) (lf 15906218155) (lf 15906218155)) (node (lf 114912455614601) (lf 1008901980485435432) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876069) (lf 1130512368053829652) (lf 1876069) (lf 1876069))) (node (node (lf 10134659219) (lf 3539297) (lf 8781397866791225835556) (lf 10134659219)) (node (lf 101716973625493) (lf 8264852997332330070040) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322848423588385046542) (lf 8265105209906579554348) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 68726792478797) (lf 1130533261190987832) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 48929945346069) (lf 878296495806578716) (lf 1153052360986968152) (lf 48929945346069)) (node (lf 516139) (lf 6641539521041959993372) (lf 516139) (lf 516139)) (node (lf 135804250415255) (lf 9371909858729212428340) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549861) (lf 82472499068936) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 8560027918612425900046) (lf 4630683653)) (node (lf 56628003266567) (lf 918829986596020270) (lf 56628003266567) (lf 56628003266567)) (node (lf 13490495621) (lf 774706001621647390) (lf 13490495621) (lf 13490495621)) (node (lf 8523603999) (lf 16845438984) (lf 8523603999) (lf 8523603999))) (node (node (lf 9887797112474035109892) (lf 3506497) (lf 130854232637496) (lf 9887797112474035109892)) (node (lf 11142328850567594852366) (lf 13691805772) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560226109437932765320) (lf 13422362664) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 11006148635) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516339626131) (lf 3195253) (lf 8707908129171172032550) (lf 99516339626131)) (node (lf 65424633258023) (lf 94568200896536) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027432137) (lf 7896026214343152943150) (lf 14027432137) (lf 14027432137)) (node (lf 1135037413930598604) (lf 1130534361507938372) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 119309428007063) (lf 1135014318951071772) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056371) (lf 6420241642551826022428) (lf 2056371) (lf 2056371)) (node (lf 1549291054346862616) (lf 7896125297933001785398) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 140204310421687) (lf 7969732104954111623176) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 135249863294996) (lf 2617319431)) (node (lf 57727112241189) (lf 12080930868) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 8264961087021922041886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345490641) (lf 1130481581190922252) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112711552966797) (lf 3375437) (lf 130855172161606) (lf 112711552966797)) (node (lf 1466419) (lf 15033172035) (lf 1466419) (lf 1466419)) (node (lf 59928820162573) (lf 6715398563727063498796) (lf 59928820162573) (lf 59928820162573)) (node (lf 6912794663) (lf 15570526312) (lf 6912794663) (lf 6912794663))) (node (node (lf 47830836387863) (lf 3506557) (lf 8560226106682844512324) (lf 47830836387863)) (node (lf 135802505322663) (lf 819738699360550936) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832836805) (lf 7896125293534955274286) (lf 14832836805) (lf 14832836805)) (node (lf 139654017663206) (lf 1130522267685158992) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1286173) (lf 1008895937332641822) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 95667980976156) (lf 12685058221) (lf 12685058221)) (node (lf 778315) (lf 1144024264971190336) (lf 778315) (lf 778315)) (node (lf 2056427) (lf 8707745983091911983112) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13356032135) (lf 3326245) (lf 127553416003606) (lf 13356032135)) (node (lf 11611234443) (lf 109955995140131) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 8265105202209998159902) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892581) (lf 16845488142) (lf 1892581) (lf 1892581))) (node (node (lf 96217938911367) (lf 3178841) (lf 130857453863016) (lf 96217938911367)) (node (lf 64324987412501) (lf 6641530511643681980440) (lf 64324987412501) (lf 64324987412501)) (node (lf 130306155323533) (lf 100067101294636) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108541542600) (lf 1130504672680280102) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 100615985488019) (lf 878301993096364056) (lf 8560262136579375169606) (lf 100615985488019)) (node (lf 35737953542169) (lf 8265060162915189489688) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106587207) (lf 100067638165556) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852679219) (lf 1130537662458789992) (lf 7852679219) (lf 7852679219))) (node (node (lf 122606218043535) (lf 112155286634531) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341871) (lf 1008892084880932892) (lf 8523341871) (lf 8523341871)) (node (lf 2056403) (lf 112163608428616) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902529086) (lf 8707908112678497615880) (lf 14093884496544902529086) (lf 14093884496544902529086)))))) (node (node (node (node (node (lf 548875) (lf 141304358953183) (lf 6789068428839538032652) (lf 548875)) (node (lf 8191210140077751713934) (lf 1335336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 7896107269240841109532) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 9298122893429356281928) (lf 1810525) (lf 1810525))) (node (node (lf 9740061028098481635332) (lf 3457321) (lf 91270471270436) (lf 9740061028098481635332)) (node (lf 1417261) (lf 112155286855744) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 9371954882630858309662) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925351) (lf 1130517865209397262) (lf 1925351) (lf 1925351))) (node (node (lf 14026924169) (lf 3391835) (lf 17181802604) (lf 14026924169)) (node (lf 93089501971846011145191444) (lf 7895909108658213191704) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117504253868195217548) (lf 11543248940) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638233288) (lf 1044926383417786406) (lf 15638233288) (lf 15638233288))) (node (node (lf 118209782210711) (lf 963877532842246168) (lf 9076843028238220197958) (lf 118209782210711)) (node (lf 101717040857240) (lf 117657945423896) (lf 101717040857240) (lf 101717040857240)) (node (lf 65426781003847) (lf 1135006070465888308) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880243) (lf 140754334613612) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597587) (lf 3187075) (lf 91268994875406) (lf 1597587)) (node (lf 125906229502117) (lf 11543085091) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 138548935098396) (lf 1663171) (lf 1663171)) (node (lf 16980353181) (lf 138552827412566) (lf 16980353181) (lf 16980353181))) (node (node (lf 9597722763) (lf 3178809) (lf 127554489745446) (lf 9597722763)) (node (lf 15906349229) (lf 13423108168) (lf 15906349229) (lf 15906349229)) (node (lf 128107132035269) (lf 12080021544) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852630117) (lf 1130534358286712852) (lf 7852630117) (lf 7852630117))) (node (node (lf 7748434236364146507923) (lf 3342691) (lf 8560262117887677497380) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 819738698689347608) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436448841) (lf 9298167914032467279916) (lf 5436448841) (lf 5436448841)) (node (lf 8389500973) (lf 891820488761327684) (lf 8389500973) (lf 8389500973))) (node (node (lf 48929945329673) (lf 107212853215260) (lf 48929945329673) (lf 48929945329673)) (node (lf 94905178124558540946620442) (lf 9297870667660967264284) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798002144061571222) (lf 139650057355316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 107761266884616) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 3326217) (lf 1153052356020912142) (lf 13221568645)) (node (lf 100617059360903) (lf 11677491246) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 9297933719155262193694) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 1130511267736879112) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049483) (lf 3227973) (lf 114362363281476) (lf 95118293049483)) (node (lf 12819226791) (lf 1144026468625399884) (lf 12819226791) (lf 12819226791)) (node (lf 630859) (lf 1135019264605519912) (lf 630859) (lf 630859)) (node (lf 9003074085041038983332) (lf 16845832248) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10537345173) (lf 3211639) (lf 8707800052675719594040) (lf 10537345173)) (node (lf 101717107957911) (lf 7527055291976643887128) (lf 101717107957911) (lf 101717107957911)) (node (lf 12470512451469747699730) (lf 900815587818078254) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1135037413527748780) (lf 972886381565771846) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 828746454143238280) (lf 774706001822973982) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 7895981168451274506268) (lf 1548349) (lf 1548349)) (node (lf 123709622509721) (lf 117659958689846) (lf 123709622509721) (lf 123709622509721)) (node (lf 135805189939383) (lf 7969741112153366380552) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4764917767) (lf 3490077) (lf 8560117993903508357140) (lf 4764917767)) (node (lf 57728185999397) (lf 107214598045750) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 1008893184392560670) (lf 57729259987013) (lf 57729259987013)) (node (lf 1013431976714764496) (lf 1130494775330652172) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 25840603750407) (lf 3359055) (lf 127557308317776) (lf 25840603750407)) (node (lf 12282405043) (lf 16912449603) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947084) (lf 6715425585324827770924) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577847527) (lf 16846274670) (lf 16577847527) (lf 16577847527))) (node (node (lf 47832447049751) (lf 3441023) (lf 8707908145663846449220) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 900803493190172696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443449493) (lf 117659421818926) (lf 16443449493) (lf 16443449493)) (node (lf 1144045712696983726) (lf 1130537660848177232) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 85837127663780156267462668) (lf 1134996726899245086) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 8264952078723155656732) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608356753915930) (lf 1144026463994478656) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852565098911132447113276) (lf 8560181037701221892104) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1138821) (lf 9445881521099734106302) (lf 107761535320076) (lf 1138821)) (node (lf 352291) (lf 810742501865848876) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 9371846795140289593372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369933) (lf 139651399532616) (lf 8389369933) (lf 8389369933))) (node (node (lf 9740205152083657170950) (lf 3457325) (lf 114360215797796) (lf 9740205152083657170950)) (node (lf 11068532865973856059428) (lf 123156241842240) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 99135754527527676485877768) (lf 900814488306286632) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990891) (lf 1130534357884059662) (lf 1990891) (lf 1990891))) (node (node (lf 1712269) (lf 3318163) (lf 135256305746036) (lf 1712269)) (node (lf 101716973740181) (lf 711652306692849688) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898083468) (lf 7896107278036934131756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 1130538757541249062) (lf 15906726059) (lf 15906726059))) (node (node (lf 7896026205551489900690) (lf 13087473688) (lf 1153040265822011472) (lf 7896026205551489900690)) (node (lf 12416630936) (lf 9371954879332323426328) (lf 12416630936) (lf 12416630936)) (node (lf 103366625961301253300994070) (lf 7896125296833490157620) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1675407238955417700) (lf 140754334679156) (lf 1675407238955417700) (lf 1675407238955417700)))) (node (node (node (lf 1409359877) (lf 3293443) (lf 114358739402766) (lf 1409359877)) (node (lf 1026915284114751620) (lf 1135001675037114412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 783713199668396062) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523620447) (lf 9372081019704308629600) (lf 8523620447) (lf 8523620447))) (node (node (lf 13624270987) (lf 3473723) (lf 17181229094) (lf 13624270987)) (node (lf 1433647) (lf 1135017070347386952) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 109955995140136) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564517) (lf 1130494776001740822) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944596496389) (lf 3342697) (lf 7674674288259443916838) (lf 15944596496389)) (node (lf 9002857884217955877012) (lf 10200875032) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 663625) (lf 9372080991117006307372) (lf 663625) (lf 663625)) (node (lf 139104127639757) (lf 1130517868833275972) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10330573028832560988180) (lf 963877533110681628) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548443) (lf 900805692213231644) (lf 1548443) (lf 1548443)) (node (lf 1777753) (lf 1008906378532094006) (lf 1777753) (lf 1777753)) (node (lf 69826975162455) (lf 127552476479496) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 11074183301) (lf 3162383) (lf 101165002326036) (lf 11074183301)) (node (lf 819750800901554310) (lf 1144009973803499566) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 9297942726354516951070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944728738600517712) (lf 1044920334828765192) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13758472325) (lf 3162439) (lf 130855037943876) (lf 13758472325)) (node (lf 16040452239) (lf 14362001475) (lf 16040452239) (lf 16040452239)) (node (lf 13758980235) (lf 1135024762163740712) (lf 13758980235) (lf 13758980235)) (node (lf 7047274567) (lf 13288824902) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516339626117) (lf 3449251) (lf 7674737355146901635140) (lf 99516339626117)) (node (lf 135802505339063) (lf 9297942723055982067736) (lf 135802505339063) (lf 135802505339063)) (node (lf 16309215443) (lf 11677466670) (lf 16309215443) (lf 16309215443)) (node (lf 8523735087) (lf 1130533262130511942) (lf 8523735087) (lf 8523735087))) (node (node (lf 972878684850651272) (lf 89620801388574) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8389140541) (lf 6641611578635998052380) (lf 8389140541) (lf 8389140541)) (node (lf 14564270233) (lf 9371954895824997842998) (lf 14564270233) (lf 14564270233)) (node (lf 1112522164304265398) (lf 1153012773199069192) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 1153022669609173012) (lf 11208302727)) (node (lf 1400875) (lf 1008906383028650038) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 7896107270340352737310) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153045214430691536) (lf 1130522263121756172) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 9961448981879698046982) (lf 3539279) (lf 17181573200) (lf 9961448981879698046982)) (node (lf 16308953267) (lf 17046683715) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323595) (lf 98967589650476) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781927) (lf 16510050422) (lf 16577781927) (lf 16577781927))) (node (node (lf 118207768879251) (lf 1335363) (lf 1153051260133146692) (lf 118207768879251)) (node (lf 35737953558581) (lf 10201071640) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269854691524) (lf 9371954891426951331886) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7315726417) (lf 1130531064315183192) (lf 7315726417) (lf 7315726417))) (node (node (lf 990895282651873420) (lf 1144001175226966046) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592303) (lf 7527091322972686172188) (lf 4362592303) (lf 4362592303)) (node (lf 2056413) (lf 1144031961552699456) (lf 2056413) (lf 2056413)) (node (lf 141304224653501) (lf 7969930263337716285448) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1138823) (lf 141304359002337) (lf 127552744914956) (lf 1138823)) (node (lf 1400995) (lf 819749694678155308) (lf 1400995) (lf 1400995)) (node (lf 175926223028280) (lf 9298077833243826683932) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305037) (lf 9298122895628379537484) (lf 15101305037) (lf 15101305037))) (node (node (lf 10268778629) (lf 3457327) (lf 130852890460196) (lf 10268778629)) (node (lf 11068532865973856010252) (lf 1597504) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 110514274869385) (lf 1135001672419213352) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990819) (lf 1130494775867523092) (lf 1990819) (lf 1990819))) (node (node (lf 1543675923) (lf 3473761) (lf 7969741127546529169444) (lf 1543675923)) (node (lf 103916265447589) (lf 711652308303462424) (lf 103916265447589) (lf 103916265447589)) (node (lf 7449698319) (lf 7896125292435443646508) (lf 7449698319) (lf 7449698319)) (node (lf 9224444023324234301610) (lf 1130517868027969592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1253401) (lf 878288799225069596) (lf 8707908156658962727000) (lf 1253401)) (node (lf 499755) (lf 711654505716105244) (lf 499755) (lf 499755)) (node (lf 122610110881991) (lf 8265105214304626065460) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549875) (lf 81372987424776) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 130851414065166) (lf 2483134469)) (node (lf 30239724216359) (lf 819750800632234030) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840344261) (lf 1134993975837786142) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054815) (lf 1130484879457419272) (lf 6376054815) (lf 6376054815))) (node (node (lf 42333143932939) (lf 3408193) (lf 118759604551736) (lf 42333143932939)) (node (lf 11142112669538808283150) (lf 1008918473160097859) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107668906121) (lf 138546787123240) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 1130531059885998102) (lf 15638241477) (lf 15638241477))) (node (node (lf 86321931657363) (lf 3457393) (lf 8560226090190170095654) (lf 86321931657363)) (node (lf 31339772698647) (lf 7379472332187444281368) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223437) (lf 9371756733043346669614) (lf 6510223437) (lf 6510223437)) (node (lf 139104127590573) (lf 1044942876092203076) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 119307280507029) (lf 10469531676) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056383) (lf 10469310492) (lf 2056383) (lf 2056383)) (node (lf 53332287234073) (lf 7896107283534492270646) (lf 53332287234073) (lf 53332287234073)) (node (lf 13798732086115580952630) (lf 17180983304) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 1105927) (lf 3162391) (lf 127553281785876) (lf 1105927)) (node (lf 8486322024707295297670) (lf 918841538447507508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 819741997895434270) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1585320401323098192) (lf 1130537656016338952) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 95118293049477) (lf 3342663) (lf 118760544075846) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 1135024766928781398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 42336231399437) (lf 16912449576) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927719) (lf 14496235547) (lf 7449927719) (lf 7449927719))) (node (node (lf 6641530511650192507012) (lf 3391869) (lf 9076689904751377694788) (lf 6641530511650192507012)) (node (lf 100617327796375) (lf 8264952076524132401176) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564352149) (lf 8265042160611307880494) (lf 14564352149) (lf 14564352149)) (node (lf 8523735087) (lf 1130537660177088582) (lf 8523735087) (lf 8523735087))) (node (node (lf 1302683) (lf 918821190502998046) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 7527055294175667142684) (lf 4094009373) (lf 4094009373)) (node (lf 761931) (lf 1008916274136809536) (lf 761931) (lf 761931)) (node (lf 2072827) (lf 7674728314962298044424) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355835527) (lf 3178789) (lf 108861718052886) (lf 13355835527)) (node (lf 7181033515) (lf 1135007172595253302) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852101) (lf 8265060166213724373022) (lf 48933703852101) (lf 48933703852101)) (node (lf 942183) (lf 1130537656284774412) (lf 942183) (lf 942183))) (node (node (lf 11745222791) (lf 3408215) (lf 135254426697816) (lf 11745222791)) (node (lf 64325255864371) (lf 702645107438092312) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510062301381) (lf 7527091331768779194412) (lf 121510062301381) (lf 121510062301381)) (node (lf 57731139051561) (lf 2097403) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 100615582834823) (lf 878288798956634136) (lf 8560226107782356140102) (lf 100615582834823)) (node (lf 35737953558553) (lf 9298059816646293913624) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098999269451923604) (lf 819754092523339828) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 202317388120144) (lf 1130538760896692312) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 10551960982613777399822) (lf 10939269160) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 9297978754052024352796) (lf 4228309023) (lf 4228309023)) (node (lf 2056415) (lf 16912449600) (lf 2056415) (lf 2056415)) (node (lf 9335178535360133824700) (lf 8707836055084459556872) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204363) (lf 141304291885280) (lf 17181016076) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 918841537910636588) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 9371909845535072895004) (lf 614467) (lf 614467)) (node (lf 2072797) (lf 138552156323916) (lf 2072797) (lf 2072797))) (node (node (lf 900803497552822404) (lf 3424565) (lf 107763280150566) (lf 900803497552822404)) (node (lf 12684992677) (lf 918844280247222339) (lf 12684992677) (lf 12684992677)) (node (lf 128107668906183) (lf 11677319208) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315726437) (lf 1130517865612050452) (lf 7315726437) (lf 7315726437))) (node (node (lf 12013707411) (lf 3162467) (lf 1153012775078117412) (lf 12013707411)) (node (lf 134702591025317) (lf 86871619387416) (lf 134702591025317) (lf 134702591025317)) (node (lf 12322920481182422974478) (lf 117659287601196) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 68726792478765) (lf 1130534360702631992) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 31337759301641) (lf 783715955829489692) (lf 1153052362060709992) (lf 31337759301641)) (node (lf 516123) (lf 711654507326717980) (lf 516123) (lf 516123)) (node (lf 122609976533143) (lf 123157382692916) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664461493) (lf 1153003977105915912) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630814725) (lf 3178761) (lf 8781388847497343172622) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 963865988708352046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369609413) (lf 7527046288075924013086) (lf 15369609413) (lf 15369609413)) (node (lf 15101321431) (lf 738675560167014408) (lf 15101321431) (lf 15101321431))) (node (node (lf 9887797121270128132100) (lf 3522881) (lf 134152767569976) (lf 9887797121270128132100)) (node (lf 11142328850567594819598) (lf 1135019267223158860) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560262138234951729288) (lf 1135017065582231592) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 11007123492) (lf 15906676901) (lf 15906676901))) (node (node (lf 10537312403) (lf 3228021) (lf 8781695105466144456742) (lf 10537312403)) (node (lf 65424633159703) (lf 9297933715856727310360) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206733) (lf 8264961095818015064110) (lf 15101206733) (lf 15101206733)) (node (lf 1135037413930598572) (lf 1130538759554515012) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 101715094446217) (lf 1144000075715338268) (lf 101715094446217) (lf 101715094446217)) (node (lf 1400987) (lf 6641602571436743295004) (lf 1400987) (lf 1400987)) (node (lf 15101272279) (lf 8265060179407863906358) (lf 15101272279) (lf 15101272279)) (node (lf 135805995245751) (lf 8560027915313891016712) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4764803079) (lf 3375389) (lf 17181081620) (lf 4764803079)) (node (lf 31338833174537) (lf 12080144436) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 100066161770526) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123709890961617) (lf 1130484879725854732) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7527046286980775231620) (lf 3391821) (lf 134153707094086) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 15033983072) (lf 3691421747) (lf 3691421747)) (node (lf 59928551661581) (lf 783720897457799212) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927463) (lf 16846225512) (lf 16040927463) (lf 16040927463))) (node (node (lf 47832447000599) (lf 3539325) (lf 1153035866970128452) (lf 47832447000599)) (node (lf 135801968320663) (lf 8264961083723387158552) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443482329) (lf 8265060175009817395246) (lf 16443482329) (lf 16443482329)) (node (lf 1144045712696983726) (lf 1044949473161969744) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10478020865789331144716) (lf 1008893184392585246) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685058205) (lf 9297942725255005323292) (lf 12685058205) (lf 12685058205)) (node (lf 778267) (lf 963882476215304256) (lf 778267) (lf 778267)) (node (lf 2072701) (lf 8781532959386884407304) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7305658333200028598407) (lf 3162407) (lf 130851950936086) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 109962102112320) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 117658348077086) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925349) (lf 1130504671069667342) (lf 1925349) (lf 1925349))) (node (node (lf 783713206178758790) (lf 3211609) (lf 135255500439656) (lf 783713206178758790)) (node (lf 31339638464533) (lf 6715317487938654404632) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960629957) (lf 9371765739143089799212) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638249700) (lf 1130511269750145062) (lf 15638249700) (lf 15638249700))) (node (node (lf 118208171532435) (lf 83567380529176) (lf 8781623065464292442182) (lf 118208171532435)) (node (lf 31339638497305) (lf 112160387203096) (lf 31339638497305) (lf 31339638497305)) (node (lf 48934106587159) (lf 918833285130879028) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986896979) (lf 1130538761970434152) (lf 7986896979) (lf 7986896979))) (node (node (lf 855771350710796430) (lf 112161125400616) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 10469507100) (lf 8523341855) (lf 8523341855)) (node (lf 1728667) (lf 9298077857433082495048) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902398014) (lf 8781695088973470040072) (lf 14093884496544902398014) (lf 14093884496544902398014)))))))
set_option maxRecDepth 524288 in
private def p35810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ebc7d282671f414c5e888909b060a417a98ac213009608aa989c3f10c624a7a988cb5907023612987d30f20aa42dc0cd907aa61f4c3c82781a320914c3e0d4819d20e94c3608e8156a61718543a3c5cb0ccd1d0e3a3867f0e854c261d883a9102e204a983c95b111f24e444753058cce190440d866ca6071b3c37d530184e20af297fc6c504654bf62ad860492af0af44ab8959112908161d783a90c86081297dc34f06920f1212bc403080e095a97cc40106c1452608e818ca28f45148a48769228d474615e87d523a124be459892ea5ef1af490b421f841600dc145821ea5eb1f643eb881c8fa348041e2878705e11f363e686890fa147ee0eb91fb0c094bbe09f92ee8cdf1bbc12b466d8cde17a433652f392da22c61d388c111614bc61a18967114b253c45252ef8c421062976c7cb0f920d7c2d252eb86aa16920f7c1d503dd4ba63218666a5cf152c3c452e591a224f64a9893ca5c70c3c0ab52e1900a1d7296fc21704fa00a296ec33904854b6e1578760a5b3006c34d480b859a202c3af52d7883a01a422749419262250296ac2e707894b4e1978390a5a30854375869aa59f476c41f52cd811621e643c92cb92a62102964d1db12514b1e4678951107d47163e991c4a58b1a6c3ed87850c094b0e36f86fea5830fbc20852bf9226194295ec3cd08254aee1e787e0885f106c21752b992a2233a95bc5f10c06141a95ac33919514ace105821e8fc31f4c3f052b18fa60f543f04b27867e2c9a957c41b0d4611e421752ad853a0f12955c2ff0d4a00ec11052a98d4611f437d52a7870621fc4a888a6a54b1e843f952a3898e182427152a18c92102c40951e18806478294fd28f0ca14a7630e84350a0d4a6e3ec86450f8a204294cc1d307ee056c0fa529783a60fec07681f6a4eb0fbc93a52958f3a1e5c34d529387b21cb43f252918ca64a3e20a84eb9232246c45e420383ae080a272c4e50bae13aa946c60f0e4a4712945c83710dd1fd631187f4a51314c43a69194a50f1f5c3f987f50f021aec34d482b84260114361831f046120a6005882b1051117e03d845ea50b194c4009283a372244242ec94f10b9117e21285a10dda117a940c409102949fe10a835104a921f6352821e901f109443e4569880a203a2acc5590ad2181293ec2150dca094a92cc35f24b149ee35a86fea4f31874285527785ce0d8a93ac3cf082949ce92d88a8a4e3007c0c6526f92a224a2936c11d032149ae1e591b4902b1f6440a4459884a1162934c491249d499e211821300a600a2932c5490c09250e24a925490a7498437d4005800a000442948319062250a931ce8f1d1a1812930d25b1255497e36280530889497648788ca90a704d442985b8a4b7254c43c52598f021f3a22cc59b0932116292bc49b24ab1b8c927487d8b36126422e4835906a21f2058c1db0161494e16382c1078924064988900a4a3109422c524f884a116a924c425249148f600f819490d748f4435524d8a3a474e41c887091d7474c475524b8fb2095c37586ef10294926378845aa48f1bbc12a5245823a062a921c53b0ccd49061f181eca47f18b4306851d0ca6239e473923d92c6244291dc151027e00a291cc13b029600a20f6c62103d948de30e8570a46b109422f523391f2194a918c4250de2117a917c2150de2095a916c6170a76141a4a4c5490aed21364a4884ca457222c47fc96311cd2156498885490a723fc42952298fae1fd2913c953118948963788254a44721844894839907223aa446c959111923e68e08912906f20dc47c521983aa4862910c8cb121e21ea90fc6230a1923fe4a988fe90cf189443351b78cf646dc46152198c4e4862407c7d9101d487637d921b918a254c495521987ce07ba90bc70b0e7d25864b08772a42b1b8437e47078d6a1e9434486fc8e0b1c1433e8706a4271a24347875ca42319f433f875ca41f20ec4ae496192c2258c499520d82aa11042bc520ba3ea1c9c4ad8773126f20e449b51f587ae47d2904d1b912a9481e3ea86390e9a1fea902c36b24070ee416b5201842e08641e251b58faa1d348da51ff8fae0f9439d87f6a3cb1f4c8f251e787da479a444c8b710c325644304827a3d6104213cc827111209e28fec3cf0796344a8fdc125040522764ac889ca3f3109c2148604a387470c3bb51f782521e2c2b951f58c261c9c3f251f385ce47ba8f8c3cf079a30328f7c27b07ba0f128f6c1d10c26078a8f5d1c1116d47a61ef81450831479e16f8342a3cb184c3f151e3829a073a8f0c1d702e6080a8efc6b50df9477643b91db92a221fa8ecc0ed23b11d968d884168ec71d8c3438764a3b31d4481b51d7916a10428eac96d117f104441ec83d117d226e41e889a923f209c48f867aa3a3474440051d3927225a28e8c969112f24e444b51cf9b720dbc6c651cd8812206a449c9631125472e08e8028a393075c10251c78a9215ca8e2c7730fca470e49a91c192b2255a8dfc8b5237b258c43551bb92d621ce48d8872a373258c4b051b792a2247a8dac3f30c7220048d9c415236325844b188b490cf075406e83e303dd20ee41d8866a35f14c48d6c62d0ca507b60ea814703d946ae347868703ae080c0ba81730f9d10660ea81ec882f10641c98416a353074430683cd03c5469e0e9863107e207d232bc7510ee9195632b85d50ca946961bb83ed082d) (ReplayFast.packedGroup 6 0x106c2164433883610ca485c36f23cd07e60e981f883eb074c0fa4245841a091211fc20d047d113e20e844e8483083412047fd8faa1ff2401c7d510051ffe3ea87fe8ff71f543fd48c18fa647d23f1c7d30fc51f963e987e490031f544004875918221d2434c8c110d123ce48d88f291db246c48c48e3923623b2459c91b11c520ce4598832908f22cc42348ad921e22b2417c90f105d235648788d491c324e447048d992722362443c939110d227e4a7889e91e32564478482d92b220b246fc95911bd23d64b188f49143258c450484b92a6212a457c951115d20964a888248cf7249c33d4909924a19ea483c9230cf5179e48685e6920b24242f348f5920a179a479c90b0bcd23c648385e68a8f23d42a348af91e2151a456c8f30a8d0e9e45783a6905b22b41d3400b905a002a412c825001520be417800a906720cc00553d18d1e1cfa9bfc1d526fd4f3e3748456a79b186c97453278b7e4c9a9aac06926a90d76239835c866310941984257842a095a97fc21325fd4b9e3ed92e6843f1aac10f53098c824c223fac7d70fe94a5e31d9296a557099c955445980f61162407c07b101d049e0ec81268f131f6c3c44285842e0a12406c7d9101920463ec881090271f644094253842a094a128c21504a1134e21384d283d307540f441eb83aa07aa0f8c1d503e108ce10982328463084c118422d842608b2117c213045d093e10a824e8e2f1f7438b47f38fae1fca3f8c7d70fe11176212845c85e30864178422b842608aa100c1d70401081e0eb820683ff075c0ff47f78fae1fda8f2c3db23c91116211844486bf01e41af485b8dda216a93fc07924fd4dc603a9370a537101494d52a18fb24a82917c07d245d497e211925ea3ff188c8ff44fb89f611129e5c0290d16094a9e4c5490b454f1e0b58028a78b193441053c381e200a2121c6d1041a491c12153c180de08541648252a77f01c49bcc6e9249d0da625084250b320da2937c70b0e7921fe367887f24de4c0a281c6bd0a0547ce20091f2910b22cc44248cf84c24de243fc20d083a21fc4678243089e0ccc2bd8190a77b01bc04f53bb899e142a9dcc403071d4ede1a283c4a76b1be459752dd808e12b40dd52858c5e4a12498c26112614b2613092dd248f4b2437d435f842a0d7c92353b3842a0d4c377825084ab085412a8253068a494a9d8c8cf12a220fc0445361842a4d8298fc6ed263d24be02e86fb125e4e9a9d2c889081d4bf620e93a4a46301f4918456b8ad64bf2218c41b08614ebe35086faa75b08341215379841a1b449bc53ab87c20f129d4c351071d4b6e10692db048119be03c821506be19ba912c21524494e9e01781a701194e962c1844ea44b0d4491253a3815618129d0c07724694e7e3509302a6c31bbc9b052e18e164b829cec70d0c0924be4978846a7371edc0465391837e4e42997c8850cf622cc493494780f64cba490c5570c09216e212807b0b4211723dac61d0ae51b4e371845b884a01c422d40098da61c243da8947129a254c459892110b619ec0048168a733069418192a6a72f1ab43c952a784be0ce495392dc909f25444275395814603ba9c9c01f01fd07060e093918086027a9c7c87f12a220fc04348ab92c622ac1d3538da686044a9c5c353071d4d969b287cea703160c9c053898d1e1d829c0c41d04be1b749c0833726a923f6467895111fa16e29c3c4250dc6128c22d5385842a48922bcc1b3013d15d62ba85eb0af14e0e35a92c2a7034cfc227537f8c4207aa9bec6ff26f719fc3b048578bf617d42d1467592a2215a338c6750ce24de619b82428a07108c0268502a6ef0c6418783c4a5bb083496e51b78e1246da9bac57b0f994dce08b8168a65f1b8c212849f265d4dc6164927ca6df1a2c3468028a67f4cfc46a45038a061112280c50109e61812956c59d03210d7602f934e86b30d641ae83c492970a9c95647b992a6248433d46d98db2107499a858b11aa1ee4487894a9197085412a48319062232a4a2c95112894db637184950d6e1c0a9b5c7b701114da62558704a6cf06f41c753658d021bfa9b1c20d00ba4b7636d92dc81231c2c3a0408f811e0004048536186a609529afc41b006610c29aec70b0ec149b60da926ca6b71b94965c6b30dfd231614183c48f6f4b2c46247b38f6e19dc3d95359806616aa9abc6e50dfd4d5610686dd048549fe372927ea6a71b7c3b053518dc21bfa9a7c41d0db21604227534d88164d2e3248202a6931de43da5347925a1bea498c33706064a9c49853458da20cdc49892c926794d0e152829b07894d0691388d0a67f243c441533d8d3e1bea2d5c41b0d5a10c22d4c5a90be616aa924c07d24914cee2e193398a92169a99bc33f12614cd636c858b089d4cce981805f125a0234422c90f108906ee0dd933180da027a1b4c6ed00e211721b3c36707660da2955c20b255524c61068930a65f166c22e532d802200340c5532b801a0632994c20d04be0904967808c92631b44032824288af109422b485992622162198c07708b50cb619883ab06594c9e30a93258c7e199a912c07d24494c8e0ba86470b4d4c860a386210ae54c7e2cc84569b0f4c746c383d919d14c761e783c9079633c20c9c193209e069c85b4193834a06ac82a418f832600640c7531b86f64c4298cd3192636424c13290b8a63709a41359088a633)) (q (ReplayFast.packedGroup 6 0xa3aaa8d5510579555603c824eaaa71afc116555190e6226217cc2f903cd533e30a94ce8ee309743b8554f84e20a4aaa6c3e72451552e307891aaa930f9c0f6554787e61d3431c8960aa8b091c97c554387e61ffaa8ac6392a29550629f94beaa7f0414058551b8c320f943208817080a48a440888130e62546aa9ec53f0c2e199aa9bc0cd2a6d54ee31d83ff2a2954e61bd8410aa6f030c014553585ce0caaa99c53f01aa1ceca8155318bea142aa97c8f312b954b641387e2aa571044a94d1eb0fc9549e3a68960aa4b530c2705523898e1382a90c641102e19a2a8fc6c1088954763758250aa270f8ca89551b8dce4a1aa8cd1b91001545e2a68126aa2b1d3440055138c3652eaa88c63b01da07e2a87c9370ee954362a485a4aa17034490c550981a207a2a83c63f0b8e19a2a82c4c70a41540e9ef850aaa0304a419654ff829a0caaa7ec74f12c153ee4ae88ed0c9d25864b08800a9f3474c29054f78c864782a7ac8970571534e20394d2a9e746ec0fb54f18dda115aa77c8eb0a3553b631c84c729c953ae3ab8800a997532c29054e98262078aa73d32d0375539640088eb0a41538e26384e6a9c304a42b854df82a61062a6ec8b312d5536e479896aa9b3155430254d78f621ffaa6ac2df1155533e31f94cea9a703e497654d18b9a185433454cf8b7e19a2a66d211124d532e8e981f8a993226c47754c791c22192a62c6ed08b5530e459895ca9831b0c11654bf89a61812a5ec8e109cd52ee06881eea97315cc2b794b780a24ccaa5ac6bb0f4a1a3c39e54b3809e08aaa58c1590f4e0d92a57c5410e0952b630d81eea95701ec92854a980ba11cc36e808d258e113aa53c1b322915296022822ea51b128c9465469a8d20c04939487990f2023a8e5c0732395528e36e8240a7570b9c9d5411f823e0bc2a50c845125a4eba9c9c07327260652a4fc05d0115225641688950579527603b9378a93700cc0d59499a73616aa16ac07505a9525e36886faa92b22ac4458292a7131a249c45493805e11fc2185491809608baa47c6b9258551c60279470a8431b140299420a91b094c8f988caa917013c36183250461522647b858ca90f00bc0d2920a8b3f167c91a47138e260a12a42c02d0115520e0168059011552062cd8493252551fe18f8230a8fb24b4422808aa8f7165c2c98604a68f21149a35479856a4a92a3bc49109f551d635b84a709f551ce029942289f7013427d490589ce2384482544b8d6e512aa38c6b928df0c74118546d80fa250aa34c30128d1495603d9254a8d71ac421754558dc65152a2cc6d7005a5162a34c6af04414e663589398a8cf129c3805465899a1c5aa31c6e30e0151861738364a8bf2334423808aa4e749cc1c1545d8dae0902a2dc6d700ba516615a808b259e0902a2bc4b10e09515624d83308e071b8c24f8702a8a71184382545180f2508aa27d44d04aa19f4118822f061a0a6492983c50696093aa26c29f062e08aaa25c495088951263788252a88f0a641e25445904a510e42480bea883019419b93aca87f1b0c118543da82224aaa1dc2e708020d92a1cc5e90b4d50de33e924ea86b03542845433829a471aa18c16f024d50be03681b9013d50b6022806f284550ae35c822ea85317cc3335427919a20d411054258d624acc9108430a8471b9435c94219196094c11891f3045d507e3628230a83b1b14117541b854208baa0cc19d282f4bf42c188fca82b01141155413a5561a944295411a4b608829c3c071270d4f0e35286faa54b1b4413182408a1f017413193a68a1314242f6850e885b00f42164921823a4f0c8a442d585aa4a922b0c56112414bf603392fca4b31bbc92c540f8ca223c4489540d85ce0c9aa05c6ef04a5502617792e6a80f1a1c39e52138dce484a9edc6df25954abe26c92aea07b409481e8513211d40f69ed903d09464232a01c405078940f681e90248b774d3c2c085baa66b21848d4503f875a07ba81ed33500e2423ca01903d0eda500481f5405868e0642467c065119d500e038908f0a2a48d43749096a8031ba491a53ff88164ff632491c8a7f7185c28253458282049a637c0392689316662c8c6f02b636da62cc15f02ba31629fcc15f089d4fde1d4836aa7eb011c9f9c6b70889234e2fa866a8b77234c48085baa7e3100c0ff53ef85d2049a9f6c2ed024d4fae31281eaa7d34d0422753e78c3a4f962b893e38bf6141a9f0c6170a0e4f7e2fa8666a7bb01bc95353dba04a4f5c99a53d98c86080299ad335211d4f5e0389250a51b01c494653d58c92081a9e9c4cf016148162009204a733136c2175381a37a07d299fd33f26a94d1626d92aea66b144c84653338d7a1112994c0c10051484e90987c8a5db190c8e452e38c360f7c0f752c98c3607aa953c2cb254b1bac12952a390aa002a949c6f108b94a36371845ca4971bbc976520d80ba4ca2905c475266547d63e9928ca3cf1f4c90549638da24b224acc05d254d1b6603386d892a701a49c0495184c24d124a7c215249513ee21184fa927311c49cf49278dbe1c02492c05d273119c603286709247107499a487d823e4b8a105c20b10f9246e3e9929292331f5c952490f8a524a8a486c61d2419078e0e881e283ef074c0fb47e78fa61f9a111c20b04450886105822083cb07440f241e783a2079a0efc1d103bd07860e881e0885b) (q (ReplayFast.packedGroup 6 0x549ab1ac41903de029c91d563387fe1ffaa6bc63529ad58c631e91bd237207d419d87feac5f18bc328562d81a25582b15c0d32b2158a62f781f0ac4f056c8d3562590464a823fec62b0c1a19422efc5312c3d0cf68dc88010ffa177c19e88aaac470f7c0f64f6d814600d47b656218c6e05740fa561f8b661952b0ec64908162042b0dc17308060d82b0cc61303c94f5631281ee8feb1cec3fa42ab88164f52119c04b055608ca27fc4f109fe1812b0bc6a3260600cc49592270861095e12b8202ac2b00c4352920aa54b017495246d3895e1b4ab09c03f0d6210c2b08c06d023a06cc0c8560f8dd21d72afbc305044157ce3328822abe30cdc12155ef80e603fa910cecb1db211947674f438d624882796d5f31e86119c7965221807e488296dc6dd00d2476c96d52d9803a4b62910c42f24424acaaf0c4a72bc152d643b867502d1518e351842ea72f1f142d6536f892257829b0c49124b94d6e3748760a46748cc3f2525d89f2497a111c04b04453d7e3f4881a9e97013cb044f2780a65822727c0750225390607f81129c7f390471f8e4e9e0f1f141b54ebf9d7e38ea418c831272d3bee37582cb26b93be6762826b1db93afe75f82691db939067208f0704b63bea720c26304d23be271fce4104ba38fa1ddc3bb1ebd3ba60bd81ca90f71b9479942238d7e0aac117409b8446026c9ad8ec08137026c762825910f5088e04d8ec51dba099c43d409b8bf217fc1118197038a06e47a5809b042a4d84af885a726b602749498f271d563b3c76c8eef00ce23f204dcf4b04463ba4359870501364dbc37f4f4b8126088a774d60d10f71c0475f43bbabde3d2a111c701044607640eb8eab00da06340c5835506a23afc1dd960c8e030114b0443bb8e0a17e42ff84a3096e168a111d5f70056011c022804100860eec33f868728c60a1c39987311cc63afc76586b102223b4c26d8ee9044621ec92e946b18de11843808edc9dd33a541798305296a3ba2a31d5f70082010c02381110c0617c428387430bfe3bd43f48576a5a71acca3143bbabee01040218045008e180c2f881110a0e583c33e873d07761fa448c839087770ebc1dd92d2ac1f57dc0218045075e0eecb0786bb25a5583e1d783bb0e7a4b4c00980152b660e42afbc1590c0617c40889609020a584404f810b26de584cb0a85072bee1d0416c86ff26de094cb0755f783b2076cafb56158bf217fc25784ad2be2125c2d282152c1a40f2b09c1d903b61a443498028ac2301bcb0480950e0a583e75f960d9d82097476e560b8dce1d82b04c2a32ab94e9e3db93a6a8ff1b0ca3f56078dc61ae43804843909a210a8eed1dd25655816358803f259b4b34959560384b6022ab00c07906a2093a33cd47f04620c742b941618a4a044a077c20d109e476c120823f01de19e40b08824abff18f40fb55fd80ea03faafdc61307b61f927a8d1bf08253a0e74185150a263d42a24c07d289157e645b840ea4c70a3c742c88f11753a0e30185f90be217fc74292630a223a0a951cc95017633127b6d2a302693d1e374935c9e6f486c9d74f338d661c024a9c47312a53c9e7938f6d08ce11f47a34f279e4e3cdc2388f329edb3db47a555f78d061a1401455db8d7a011c25495daabab575476555f58d221a0c29e87409edb11947b655f388da11e479353538e164d4aaf8c1d903b6108c0238028abdf118c79b5595809e5652af6c57b2bc957ae36f875cabd3210404340918d7a0242970c6e725c1579e028930c812313e404855e580be113aaf1c423084a12faaf0c6bd2bb54ec69d88922abbf1b3437d54a1a942022aaeec6bd094a576e27c8444abb3097c0d5808ca6df07640ed936e90f321e410f449989324de2aebc05b0332021aaeacecf08ce3b72ae9d45f085d4dce2bd833300b606649b955d18b320d92ae7c3f10825246630f83e1123123f62c088fd269d5086378807d2841573618f822cab9702ec0f255c98d7a1aec2b755c78fba1c4430255c58c4202bc0538605076207baae1c60d29d1570690c8049225156fe0bf8185005156f631787d503a2183447855bb8a9216b2adcc5490b8215c2acac3252b2956de21184270a0956d630494e2ab671e643cf869aab63100c3238187040556be315862f1bdd56b626184bb0dc648d2ad5c40302e607faad4c64702ea0802ad3c64702ea080aad2c3fd0eae4742ad1c403030607faad0c86b0ca9567e0fb829790d61942148c297072e0a42acec5c32b19566e2058820ab3345747f8846922ed54be3e9952eab2f1c34269557987ce1fcaaa6c6272a9944a63139578a2370f2caa74fc19f8244a4131911aab2b1b0c11941458c4e0512ac9c645102156460a3937eaac30f7cab0491b8c1253ec48d552faa5e1f92ac7c10f243156360a38570ab171ca4ac4c52b2a8d561e30d91e8ab0b259c3ff4145828a55e2ac1c0d3243156061e5957caaff186432088170cd555f6208957b916a46e4a8a557987ce1062abbd1b10ffd55d629f9304aae7034c0f555718c7e171c333556f8dde0942ab6c551024d55ae03a824eaad309c439480bb0525559e3a7956587fe18f440055638c8219a2ab0c14503d1557e29b8960aabb1afc11754cb87f61d4431d84c701da532aa64c2bd29921482aadc7e512aa55668dc953aaaaf183c3f2549584e25252922c35100f24912445c8ab1116) (ReplayFast.packedGroup 6 0xfcca8a576787960a3ab32c7592cc95d960c182aaaec71bac3ae429387960a4ab4cc3e12d321fdab18c3f92c62217abb0c63d07fe07d2bafc3e10f42187c3fb575d87fe58c2affc3ff2bfd5d5ebab93feaeb711040aa9236aeb3187428685fb0aed5d5e16792a0aeab5d0c0228326ad575aac6f857538e86441aba8c68b0dce5a2c0144fcf84c23f3aba7c3ed081d54063c5950098fb057c0ad8c7c8d1f1a3c34387ceae9b17042a4974b886a48daba4c6bb0e7d5d1e37787ceae8b47544005307a60e1f82a79d56507fe18f4a795743864e5cdc1174295a60e0a52ba0c6bf0e7d200e3d88802918b1f74462573f8a921704b9ec61d086a15bab40c18302fa00a2932c7db2d013e8e37588ca9f43187493247139f5e3e8c12e8fa0815b02b4389511ba2365cee1e58414ae7321bc42e81aea9235cdca488326a96318f41ff91bd237252c2b9bc3270d860caab9ac40306c5595e1739656ae6709c4aa847e78c1e1c943f3569986521afcb4c5731ad760a4ab97c3f308290a36138828cae5b47ac8f2572b89b251aab94c7cf2cd15c9e3238187040d55463a895509f9320ec4b54fc5ae060d927dccfc51f72099c7e45725ae22502c1b257238bfa17bc2b856ffadfe3e9484e826321715c8632491f8ae0f1b7cb8354e58c725392b8fc25d21395c7612582d6aa8b05dcaa2571b8fae587495086490dce5b4ab70d6e11be15c6634586910eb95c5e1ed91ecad9b0ffc31e96cd2ac95c563a6910cae27119c7f1571185ce0d828d1c75723455bde05996f6ae1f080c03991c8ae1b46e4a6b570b8be6080ab84d2c30dfe5c1e3708814add35ba47e7562987ba59e4150831d2c51594631096509e4b3c947c0970584d6396a77ccef91c755c0e377807504a55c06b80826504be421ab80cfa304b23e82b7fd6ff04c2097c7d756ffa14e09ac7d156fd9cb6097c78853658dc24d92b7dd1331f9e099488f56f984ce421ab7bc83b2c315bd60368190ade701e495356f180de232ab77d65912bd5bb631a95deaccf1884b3356eb8c1e13743f256e99f86097480056e787da0ddc209568f82525a3ab6dc1292db50ade15b83a30681253e324840b129d5b961e787e2adc71f1440a56e197160e0466856dfa5ea3bdab6ec3cd07962f22b6dc0b303bd5b6641090c2adaf180c38b564d87ba59341934ee9870a3ba2b6ac75b2501446e742911aada747e4943566d8f4259b2b68c3b5055953ae31c94eaad9f06f410156cda37607d2a58d633296207d2b65c5eb0bf61432b64c2192d255b161f996c4ad8f483cb0c55318bd254c2459c7dd04fe0f12272c8b309c95b164aa895f2c6222fa9e3c171278d4ff620580e127f95b0e0b59516ad8346fc0fa53218b86152499056bfa3821f92b5ec1d905d247ba07ec61307b65af40f140fb81fa03eab5ed20f23c95aee4478864ad7333441ba8dcaad6f1de441856b591c622f2b59c07904a55ac632491e0ad5f04f40a78028ad5b18ec94c56ab9b960ddc5c556a991121052b38c61d2ce15a9e8df8414ad4b0cb4a0e8574ad470fbc1f88c4a929f253c03a93fcad4319f49bd4b85970a059c58e40fb81f600a2b4fc1390051371610191fb032131765af8dc502ba3172b4ec2e705960d8ab4dc2eb0f1120c64189642ad330ca4195804f045d5a5e49b88ba944b2884512869a9a331c9c68c56958c1e184c609569385d200a2a87d50f1175594e30e84352ca615baaa8d29707f65542b48c223065d5a3e3c5832eacc71f0cb31568d899a133c142568b85020b5ab44d0e7211e09748515025a04e409412e9032ad0f0fc41f68c5cad0b012ca154d3f87de34fab41c889082d09be13782ac9a7f0fb469f568185d60f12363c7a30d8d59feb26832eacfb0f14900827f0d3559ee7a89298acf30f741869446acef007c0c847858f0a1a6ab3ad60b2c3959ce037824eace310d4282566f815a0a12b36c4350b9e15d2b35c30d078959a6324840b1029241e3c98941120d599e0a981f0accb1d6c34d56638f7a1a6ab1ac6212c69598613f9464ab1b173cac6565f8c6e07dab2ec7490ee5596e3ac9464acb320f420a565788060f12a0dc04b2835537e1ef94deacab059c31b81f4aca717ec282565187ba054c06e81f0aaaf1c94aab564f8702105ab26c3b90559592e44988b4ac930f7c20c561787fa53f2942c7d5250957de2339616ab8b0754ae255d980ba5762a99c6192a6551660319458abbf0ff4a754f2d8d42577a357c6af2bed3a0e2928e8287773cb41dd559d8a925672adac5292b69575e01795d6a9d30f4ca74450f8912143aa33c6b728cd51e602e9478a73300dc9cc5425807e5092a02c03d0861048e0919404915b108445648af884222ba2a3c4210a8d09e610782789263066c498564787ae572ab19c63d2c65535e1fc94d6ac330f6cb0c55cd8d865732a35c03f28d5528e03494a2ac8b11fc9ac5643807a16aa2cfc6e90b3d49160da9244a94f01b4a5354bb87c652eaa6fc62129bd548630c9520a4b3167492c548180f6520298fc425263d248e0338922a563209c95842338d7e08caa0ec053283955e63139578a7eb12bc9fa529380fa4a4a97fc05325fd58fe1ff91bd237258fab20d53b250646bab1fc63d2c6607d43d381590b4d58f6304963b8a6e194aae5c6112b9558e632185cd0cd158de30884131112572aa93c62f0a62)))) (q (q (ReplayFast.packedGroup 6 0x19dc8ed86708cef22a4453893d23b619da7f9cff330ce4604237918eb0cf11cc242917a9fe73fec7f9846b1fd95beeb7d825f04b23f0ac32c0d30a11618e19991db26a9580e0189602b0c30a84a0e568585425a1296bc6dd25ad617e19996f08cef1e4c33b9440b0bb422484e825b1f49616ea698760b0b35aa48d4557787e618d4abb972eafab5f54aa158578c2a15bac2ac5fb0bda15bac29c63f2a19614630e856e992f1ca464b52b187921c9c958584f82b60fdc14b51c78c2a16fc8e355c98c26193c47c91e4a73b572439e87dd2739613616f9786a9ff0b9c1c294feb0970f3c39395292e7561263b98937122d611ebe2821d211d61169418654a8cb1cbca3258438e6a1e743fb54f981da53e2979c7d504e24bccaef555181da5542c20c3d303c560fe03a927cb07b0ffc0fc566d829a59b2ac6c6212b1958561349614b00b0f34c0256c382765b0ab2dc2832cb55a563059694a9d70ff4a7556398c2a58e2357c03b0d5d1ad635a9356ab870f4cae1459f80f6167a43fc06910fd0cf61fc833c81df0184077552f879e54ba490c073124148ce3059232b0770fe469c53a5879a4e92a8cc62f2a321942c0fc59b303d60e61f983ef07da3512c1bcfd908f23fd2c1acb3d0b66347ac19c3d90fc560c61eb81e49f933f248d4582faa962f0ac02c3d7300960b61129118ad7f0f3cb5f582b802e003406f53cb842a4f2a9d2d3a503c950c609c9430b053158c1955827a41e552ac12c3f12c414af61f892bcb04710341e258219226194ac0fc07b08b921ae4358652b03b1bc434d581b8b6e383ac0cc35f0b455ff6bfd97fcb02f18bc9485815879a4a42bfecfd92ffa3fd2bf6d7ed0aed604e2fd85ed0ae560461f087f6afab5f544b55519aa322442c07c4eb082d603617592e6b017137c80958098c4e1fda21bc4bd084610dc34d580787e64a12c02c3db1a11599e1ef966685d3153417457cd85d65f328adc48122b5595e0eb9656b00706ac5955801879a0792bfdd7fb22c211a48be57ffaff63f64bfec4671fc95fee23a848122a15cbe1e7972eaff31afc3a254318aa250c2bfbc17b2e215fd63d88deaafe70f341e58bcaac6f0f5cb1b57f187c256cc3fb57ef867232b2337d1172b9d095e377866f04ad5fb692f832ca68b30f4b238b9e819f033c01442e985d24d12a52c6bf294950c61749430a7670fc420a5131a76644c41c757db863a5f6abf5c60b0c1a182460b57cd8f364b9ab8fd7cd0b6616dc702569fae3e4222a6cd41d0ae20c942b7455f8abe536242dd6690816216c101567d87ba59f2b35cde31a0e591c5ff540380925a7a8bac8612c8d44ee8ba918d08ea3fba898c4051029449e021969f013d44861b68412a233052402a5117879a0f2c1e78bcc90d721ac0fa42978c620a5c0fa5115acc620527e3c3172cd53efe3ec82e728053eee0e4831d03993ee67df8fc71f7609741348fb89f8f3efc13582611f713eee7dd826322293efe7df8fc704b209947dc4fc7a262096c7e84fbfa242446412f8fbe9f7b449c7de825d04d23f1a7decfbd04c6445a893d1271fea096c89d57e9965e16dc65e57e7a1e243943b690f4afcb0ee41d6832eafc70ba409c8126afc3489c9af57df8c16182463d57dd87960f3c51757dba4be0c7c2ba57d98c1618246f257d787be0754b49d2012d260f12beac8ed0ca55f4e8f58416addf0f3cb7796e4a7ab034c9ea57d18c620fc4be7c65310d607daacfc63107e2567abe6cb870b622dd22c6c62b0b195f2e2d98deaacef005cb3b57c98c4252eabe3d64711125ceaae5c0bb0e52572abe2d41d2aa64c5428457c38e5202ec14852cfabbe4824aab4c5d85be5eaa5c2cb8518b94a9695292cf0a1d567636187a498fb1884ace4b8598fa2e12be0c6210ae15efe06b814303d11e168fc87850c094dee36f937aaf7b026c15657bb83a2074c5d157b981c256aabdbc44904855ebe31281432f5d47568ea94d6af6b0dec6f8480387f2200a3f0c64726710c061e8828906020bd43f057b381664862bd8d00d262a4222bd7c0d903d55eb61e787e4a58b1bb496257ab84e20f4441642fb911a20b417d828eaf535e248864d199a3238743948d269a331c9468c47f587ca1fd2bd3c37d2d0653a2bbdd77b1b3d5e961b78f50af470f941e257a1a3da21b2bcfc6bf0e795e7639887372cc55c6e20587d903ae4804b8d9228af37110402a579986e60d0ab8dc7312e3553561fa94d4af2f1f1499d57839be25e0c6e5579582520c1aba2c3f32e895e4e1e691b4af231a34349875c900718d4401578d87b65e32bc7c37d274a53a2bc6c96512da5e2e8f688beaef30e8c16e9778af131d343a88d6eaf0f057c97857858e321dcabc1c36f1b3d5e061f683f31b9d5dfe0ae81aeaefb0e2cb6c577b9be20df45c54b2dab562cb23c0c7810f955b8e20296e2ae4f1b8c34d56bb88065c9aae5d54f2d76572a8f6c3db23d90b4e1e280ad85a602b2bbcc363046a0ae2bbbd2a12c3a46acb0552f187f21ec497894d6ac3704b409988328fc322c44af87e09f8b56ac0b98fc52c350afe35c823085770afc1ce82baaeeb5d2c2fd929ca3db21848e091ed06064792b2ac3f72ca95dce33e87a4aee355bca8e8814aedf0fe4a8a576d84d2452aa0fc053283d5dae35a87a4ae3f5c7c85c47959b9638b43d88e228f231e543398790aed3) (ReplayFast.packedGroup 6 0x45422a86b90d8a61dc7a64455822a1c04088804508c218042f7822f0542142c92f98770e0a3d321e0c045022a118404f83c108461a0c3458231022211841d883bd08aa61dca1b91df1e9a13ee79c84631ec10f062308045013e0f0430083b1077a13ec99b953f0cf63ae4a0f553f8c020f04230804509f64cdc00f809f022a0ec41de821308aa07040e2953f2a6e5244115553f8c020f04a9f84faa66f043408380b089f7011423083bd0bfa084c014933709f519ee23081150c0217bc22a941d24be035428587050e3219ecaf98f4508e23d82af9c48308d63d3233dcf491ede11b4c3644fb822a118430085ef0e020444085850b24be115622a84fb1e92118c7ae44fb88ee11947a244559e563cbc2358f34822b11841e086010bde0ef42fe8213084a045427d8455008a01c433d87010222042c082850b0162497c014987b266f06ec0e081269d73158ca1b467baba23ce492f8111127d13ee08a95d1084a11843ee8601078617dc2f782130cf63ce4362941f24be60749628f091efe3c9c49f8f7909f61a9c7be8563266e3dba49fc6010bde3c9cc30850a89f719ecae881151e7261c43748f7b0bee109410985ef0fba18041e186c5258a3dfcc0e8f090d925074143846124be507c9b084fb1ef239c43848eb91ede4cdc49f8f7ca66f0bcca45831f1d463c6c997c1a712b124fe016820d09aa0bcc49f4eb98cf6574408a8f390d8a118427d8e71005a61c43748f7b26c23de4384941d04266074784820d0bee10942f787dd0c020f0c9628f7f24be1354364941f05e60a1c2b18f7d127f1de4003c793127624fc48f884d000e02fa33dc115090e122433d86f90def109422387dd0c020f0c2fb85ef04261bdc362941f30e2607496282f30dd24cbcaf98f651ee63e2c2b18f890ef21e4c49d91db266e116475c55f38fae1da47938f631ee257cc7c353639e4e3d8a997d8850ed23c3237bd8811e7a1da4c4d467b822a109422387dd0c020f0c2fb85ef04261a7437b869f303a4b14c42989b076e0ef4a0f98a7063e158c1b18f192fde3dda22ac1151c8e61c43748e552ba261f47284115884a1f741e086010fb60f0c2fb83b70bde1f641de82130836045435184810cf66074962869b0d921ba49b1805700f601dc03884551c720dac16b8e351c86396472a833f056a083469e8d45048a1d4c3d4932ea6c7045424082130cf6118423e84792e4e1f6c3ee842526c61a6ac5dd7411ca55c9e1098425078218041de85fd008a08bcb9381111eb950de0e081c5065519ee08a847d0902118436186bf0cfa1a8c20d8331286e015c03d807d00e238e47218e4d1ca6395c71a86d13102395438482b50cf662ac72c467b841a1de419f867b317322141224eb7ac3619ea08ad5d108c23adc7288071286e574475b8e5108c201c40228425078218041de85fd0426607411782311e1204547b084771ede5c9e0dd81c1024e00a4a9b953e822b0834179809f032e106c1e08601020e04347458e710162018c0149127022a3db475155d184261ae4b934eb788fe11ec20d84611ec23dbcae898a331563df47bf86ad0ef2116475b805b31724e14784833f0db662040848e8b1e1208341e083b70fb23dec16b82b5048a351444087530f7162e6c5583b7077a62de924836aaba3118422c8f1b076e0ef475b95d11e120d8419b825f195957469c295d1252562d6261924eb16700cc957581d8fba1f6c212981cb0531594c1458b1a4366262119c325046562be3ed87d90dde1f22c55c7db0fb262aac56c4672c8562ae37698a98b321f22c53c69f0d423e147b393611ead1d9e3ee87d90ecd628e3ed87d73145629690d9496a6eb20fc95c937525ad628e18f959cb1431464745851102123d8299fc7db0fb21f243e5857b06664cfac4fc7d70fb2206c7c0589da39e376299fd33f25ad5c9e3ee87db084a5c9ac4dd7411e756266351848126bd625e08e81b703214e6e9cd935e90ff00b423a9497241624b40cb81ab108a21fca4180731d1162560d58edab12706ac0d28ea0b1231a7c905587f859e1d8aa3bc07310fd4d8e374987d1ca93a9ec3886c508461f7430083c30bee17bc10992c50dd23a9c7c5876922093a9ec3886e908564d8c7c18f0d0d3e01744b1848930fe15942b18ea7124a3e229b1c6c508561da43b698851ec64d8ca3b88831ce6211401698911ee215942b18ea5124a3e12c48c4892bb139fe02e87d91252476c12082af0ec63c7c28c81091cfd623e3a68d5ab11b1f64b8c588b9272144478c8f170ed2577478e58898ed23c7ac43c4df085d62167818eff1e024d8478557418fba1f5cba05883854239cac40c7dd0fb2583ac3fcf491e6a3dcc3749870b0fb1f743eb87691ca65d061519740b0f761ec79a84791eb961ee23e84831e5d61e62cd94aab0ef61dc23684791e5561de7a284671e5d61d678a80691df961ce78180691e891d9e3748766b0e31f743ed821308461b1434d586f8d9e1b44780586d9ee2576c7ae586b8cbe51ea919c5370e4a48cac34c6a308ce4c0ac33c313023d20c635c82a304590c0e1818830ae6718749f1d3e30aed421e389826904c6421a8c7c3ef082a0e5c15e51818e9e4a1288ac3f10c624a4249ec0ed2e6522a61ec87272465229e20091148cef00cc35484308ce30f748f788b30ec115e603680430af10e0e19b8383114e)) (q (ReplayFast.packedGroup 6 0x3cf23d6c0691e5e091428885131e7a3a0416a8eff04c6041472344318e7a3cea122c069048a0f043ee87d708625e7c79d4431886201a41228f390ede3cba227d2b923b61074106935525ae1eb43d8891f19b61c7466444318d7201a41228f2f0fba1f6c109876b1e7a1b7cc46869a848b01a41e087fb0ffe113c35c87fb0d52091401e812900d204544c197230862628c46188cd1e2e4ae442389fb1c96011425b81bb242a3acc4918f6893f7017c4fd498382521eae2f785fd0aed113e12281290bde17f422786c30aed113e3fd86a9048a00f403483c1083a04543ee87db0fae1f64109844f1ec213646638a0113fa3324217871b0d36230c3b586c923b63dec48f92d10dce3c247bf87ab26a9113e3fd876f0ff61aa40348115283639b4227869c8ff701a41e087dd0fae1fecbcf8f628ff7091409487fb2e45233e3ee87d72f3d1fee03483c1198a045429487cb997a16762e58cd0889f489c4959868848b01a41e087cb048a136c66242458f960914a4585fd0bde15bc03483c10ffe113ca37831d0d7e620ca59444fa916260c2ce88cf0ff6113c2e58cc50a5233423fdc7fb1ca657dc7bc47fb822a088c71987fb1ce1260e7c282231ced233e35186ad1ef91676027859d0fff136466247cb848a522c2fe85ef0ade013c03483c1022a1f2c7b086b92c123d8c3ff84df283639b23ffc7d70fb232e42e588191ed51f2e122948b00d23d9c08a86cf1e963d8c3ff8e6d02161f2a3ffc6ad1e6e1a723fdd8b1273d1f2e03483c1088e04543eb941b05421ae425e8cbf19721cb4647469d8072621a2cec6b928365824739444f822a15e422782231dc5113e7348e711cc2019caf88511089e399c16a8e74889f144c72e424580d23a7c12283c11989091626c84db1d4a088c72f406980d216bc73e85af266d00160d48581000a23f2086c1a3282d01a608a8e79048a0434227859d1e6a3c647bb806904d609847268f050dde4f749e08f730a323a22034cf191eee1a8436784470fb617dc3ec85fd275e24ac494922723b64ae4c56935f1d423934c3d8069119e090c96b8eb5066615ecb08459d889e043408a859d096613ec34e8e5b0d421b3c9d7892b244e4d7c7a0469d89f6167425982451c7a3c922cec44f1cf2149408a87d70fb23bdc3328e091c1e3834305862f0c9e244448991b923821ffc3fd83930ed21f92227ce3d1dbd0d4e0888e50821b091473c8e3d022a0edc3ec83bd021a3ce47b78f1b1efa3dfca458ea3007a5d047bc86a90862230c95c8353089e3c2412f92d71ca215ec3e5444f8d861f6c08a87dd04261bbcc57859d0d36170c2e081a513050d4e0868e3d1efa1b0cba08f791e7218042f7941b1ce2143426f8cc4821b50dc1a9892b125224b491388452de63bac1228e79022a084c361948b089e043479f8f131d361a742598e4700be00bc4fdc1a501191a768ed87dd0fb61f644fd8cc10d361bbc3738eff1e7a1d5ca51410da91604542189899007a00e471b810d1cbd0d4eb7986cf048a04541a986fb089f522c36782451cf2045434e8f231e263a6401e843111864ae474b9259315e3ac42bd8067089d3a5e3678447022a0edc3ec83bd30ea3bf422782630af639143e5c7cd1d760d8234ec26b04c23b0c2ced48b0d8604543ee87db0426044472c8e3724b21bbcc578e390d3617042e1819b13050d4e08a8f210df609ac1a94245a426628c12284fb1f1d0d4e0888e56848b484c73c824509f63e42122d2131c7a04543ee87db0fb213ec34e924b0d9e3aa43e487cb0af6167419983531d2e01a412292d70ebe235c15798b89d2f3bfc74b8eaf2c86019c9f44ea9a42613ec3778f110dce484cc5181151c7a13ec34e924b0fb2091419987cd0af63aa496b4245a426628c27d92eb04893aa675488d0a5d72204754d2271d51091603486cf26aa0914131875102223952925c7d91e723a8cb2188c323b64ae492586c90dde1b9c7848f7b00d24b5c2bd987d0f99492e3ed87d90f921f2c2bd835325ae3c2234ece3d022a1f6c3ec946f063a070ca59869d0cfa1afc1c687c906a615ec088924b1e7239447bc8f0900664b5c4689227054210bc26f8e70a497396c7888263267d484e73c8e3d088e04543ed85f70fb217f47b78f351eee1b3cc518f7524263a84a37867d0f924bac3e55213888e1f6c2fe87d90bee492c78280692c86230c8ed92b925ae15ec90987cd1ee661f61998751048961ee9258f04b0ef098c65e56f39cfa3dd276dc033011539e673c84fb1db54ad61b1825f256957ce3ee87d92ec550de351869f31353aee02284b3037539e6a1b8e3d1f023e347a097411f0e1f6490886a3022a57cca0d8e7909be518c4619227257224ac49193031d7661dcb798f10b0ef098cc36c1111cb557ce0158039045e0a8473c5437abe650dc3b497411f0d3aa67c78f41315a3aa2a37c04f28dd5c9e29f8818a86f5d0427d94372be738f47b7953f89f63e02a1bc7691ee14cde2fe85ef0add38f671e84b11d7317f42f7856f1cfb522cb914e3d82121ae44938ee70a3239f208ad453022913ee33292f488ab18042f797412d0a14321e0c6010bde141c1118504822b3b7c1e0811508ea38f208ac1151da10f061e0806b022a118408884550cf613ec35c89271d72118c74385191ec93ae674085191e7919ee49f925e89f761dc27d44558222) (q (ReplayFast.packedGroup 6 0x17bc2fe882b06a51b36164804b0d87125c9eb46798446012c7938f4f0b0244122cec779269e4b943c940698592088c0258069095e3c9c7bc42c980960b24111859d1e4e3d3a2cec59d0a4a012c33d849306d11676164822300961b141098f271e9e394c78e95d1303a3de41358ea68593088c02598711e4e394c164859d0b5714447c1459d9e3a394c1db83bd0dbe1bac3738f791e160d8c882826b2fdd0b26111804b1e4e149433d987106d212ac7bc85111f061bac78582630a621672122c83f30c64dd2111c2230a4a012cc38867b048a12bcae886df1c92144472a42458096149433d87d70fb209142fb85ef0e8d088e16480810a4a012ca0f82f330e219ec1b4876b0b56130437482228b571b7c37086e51f163dcc78f8f0d035625621e0d46f0f690da602586c500a617bc2fe867886a751bc2b942c980961f5c3ec80690956172c122c8190ede3e02111c76f0ed63dea034c5250cf6012e109804b0a4a088c04080692ba20da412294490de24e1403e981d06661b0c95382c9249248d4261857b0b3216ac1e083531e790f06c5988c3128a0f047c485151d210f061e085151f161b349a443c18ed23a3a122c36900d2574411180810096045410982451e723c2401986a909b2083402e842f11862334423808b04be3c6cc518f7d0ece3dec2d586d707811d9e21287dd0fb61f6437492110d3516ae74585151ef50f0679c86a90836149403b83c11ef61c2448f87791efe1bb4c5598b487830b3c3b34245848a0da603495d1084a088c08a87dd0fb6084c3ff8f3b1ef200cc1b48f830dd21a6c3618f8507823c2c368826300ba52821e0c7ff00d20da422a8f8286d31ffc02580692ba21db47bc4069809614941e0806906d2233c7a7436980d23cac1b48f4d009614941118081097a0f0408a87dd0fb2136465c82631e025d8c3b48f5486d301a41b44223844601a4ae88369809614941e087dd0fb2233c7a7876b0b55088e025806904463d343ff876f1e9d088e025852507821eac4a08223119e394a111c3690f22088c75c47ff809614943ff4791884a1f743ed82131e763cf435f86e90d350da63b6804a844701140258525078204541db83bd09420da43c8822303764e1426d8ead1b6a3b0c19f8ef284473b8c1118e6492831eac02585250782233c7bc47ab848a3b7a3c8c07109420da404f81bb038a0d9222ac07d254d0d4e28a8e80848b1dbc025c06900961e4412283532ba21eaa122c791048a01a408a89411e563d3420d86a90d721154a3898a31d3a3d5cb2188c30dfe1b2436f86e10dca3d547ac8f010e121de4106891e88ab01a41db83bd1e2a115437086e51eb23c041b1825f2fdd11560348f150d7209143ee87db04261a6c4c186b900d23cac22a941b1402137c735498384261f6c3ee86b90d360054a15802700464b64034825f1e020b649e549639e2a0edc1de86e10dca3d6495a8f00928357443c8989e8ff71f5c3ec881a8f2301a438f87911e56620479e47918e3e012c3c887fb1282620472a4941893a4efc77347fb80d21eae0888e488f231c7c02580690f223d5401982450d3e01a408a87dd0fb23d6caf98f0130de098c02e87ab1e2a258c7ac86e70ebe0abc90681ab09f63d223d5c069022a628c27d8f5708623d223c8c71f31023b9a38fc769048916aeaf58f54886316ac90d92a8848b5d04771404b8782012c4678f62809701a47a295d11ec22b1c1228f1700d23d14ae88f6100963cbc35181150fba1f64374871f0ebe0a841658e6d1e06629434e424580d23d14ae88f61048a3c0c03e8769254e3d92122c0691e8a57447b082451ece012c79784310cfa2b1c3ee87d905b21d7a218d5d11ec21b4410686a30836109408a87dd0c021f6c1e185f70bde084c962946f0d363da474f86e90ef2590c8db8f64848b01a47a295d11ec210943ee87db04261b0c34d86e9158d012e1e0804b1cda10c41228f628e3f09ac1308e4b27ba3c0a218c7dd0fae5fe2122cf2f0fae137c70f8f2f09be10c2025cf2f07820454111804b262a3d8c11782f30d863d9c122831d1d3e590c46489410f221c94218c7271a3509160348f452ba23d84025822f0d863d9c33e82231ec63cbc351841b078204543eb8245266e335c3ed87d9086262a47b444319e5a1de43668929086232444f9871d8e3a247a218c71f0e5a27f448f42459e2e09ac0858e4a80d301a41e082450ff6260c7b089fb119e10c47b187dd0fb21eaca59831d1e2e098478187692ec63d92218c0690ff6260c7b08f6308622b1e3b48f6488631fec0348431054239b2218c7fb00d23d8c143843113063d843518245022a1f743ec803909be1a744639763109a3c0c1318e4b020a1eb474349fb8fba1f644678f630ed23d94bb18f0304c60984725882b1e2d260e03483c1119e1ae43fd843100d20f0408a87dd0fb6084c7b189831eca1b5438489fb0d361b843728f691e062b1cb428e6c958f0834354841d0fb2137c34e88c32572247c96b87a91c4127ee3fd80691ec6260c7b284310d720f043ec941b1cda137c3a68ac693071f7436f87d90eb91fee3ee87d90ff657ac3fd89fb0fb261fc4c149fb80d20f0446787d70fb21dbc40d8f869307144c74547ff8782233a3fdc5111dcd1eb605180be886301a41e087dd0fae1eb479c86b908621eb479c80691e5e1f743ec876b2bd6) (ReplayFast.packedGroup 6 0x1d1cb0c467b922619ec3dc85af0c262b7c3edc62d0ca119ee292867b15791f2e1f984128f7314943d5c423084a12e43c8c68b0d061bfa33dc6170cf51d9e26e90cc8e8f02cc38c850915791c7e2948abc8e3b483cafd46e1884610a430a86e10ae21bde3c5812901f91b86211842930ad1b363ec864123f11a763328ef50cca196432f8ef723f119ee21384232b6e141c38c867981665b1cafd46018846434a2fec4b50e0916ae1a593b68b3b19f434387408b0701bc9c8458180b2121c045444fa3b64ae49fc93ac8787017c01892cc877b016c9d843b18f4253fa1b4c3d90e4e182c3f2435d8d521a72122c24521e2439423690d686730ce483b858521c10ce62c1858121010b262b8951f0ae5091612290e708e24352122c48308d64362111c6150ccd04564ee80ed148101a666886f91c11012e122806906723c5c1118f5d009661c4364941f05e604542fb83b7077a17f41648f612ba21b843728f451ed2168c1b19873021a23f40028eb303563a7cb088e4a8593091403483391e2e088c7ae804b30e20454164948b1d3e06a438f8f650dd21bac3738f4530e623f47b442c9848a01a41118f5d009661c4a0f82f3022a3d9c35082c90b550ce6111836885931ba437586e71e8a61cc2ce8f68848b012c1e1849102220ec4122835d0672012ca0f82c9063e522c1119871022a113a2dec913235d113e17985bd0c02624c2274601a5ea396a2dec26b04c238dc7248e43000a1bbc72c43c382220ec4122835d022a32f497a97048763044412283390096507c164831f29160bccc3886c5084604543ee8601078617dc2f78213076216f4ae8981d258a3a8c7288f09265e3dfa2dece491e9a129c4b143b1848a0ce4025941f0592522cc3882f3022a0ec42538ea3000a3dfc37398a11ef50ec6122835d009661c408a8cbd25ea3e0437296fc848b0ce4025941f05920c7ca459871022a3a640888e45048a069c78d95d10dc21b9425389631e4661d447e42458096507c164831f0d8a04541098e45048a3c54c0e849130ee3bf2122c2c92916012ca0f831f1d32391419c81a7022a017c12288fd1e450916164948b0096507c18f8e99067261c408a87d904890d7619c804b283e0b2418f948b044661c408a853f24be12a42538491119e0ec474c8f1d1e36391478a81a700be23f41ae8f228763193417983b10b7a38dc7248e53000a396437387691ca916f6c49826b089f478c59743b19d4639447a681a9005e017c47e85bd1efe240c37788472bb23c22122c6ef1dfa143c131824486730ce429f82c92916088c750804b283e0c7c1d88f1886730b24025941f2916088c750831f1e321e2c034941d022a0ce41d8d25f0952129c2488e4d1ede3d244679893005e09acc488f70867359443eb87d9086a302c7048e0f1c1a18bcae442c98096088c16486c528de17bc2fe85728593088c02598710d92507c1798053022a0b2425484a709220ce47228f1b1e323c8478a86a100be167479186e70dde3c7c77e82631cfe622a1aec6e731110ce602582c90922129c25483b1283e0ef41958141029a088cc3886c9022a0ce437386ef30c20d742278e571c9a392472a8e430d42043413085191c7251dc71a444f84d61bbc59781ab033e3dd47a48f051cde3ad4350887e86bb012cc3886ef04463dbc7288f090356097c597433980960b2424884a70952507c1d883bd0656053411183390bee17f42d18f6f1ca23d347bf81ab0b022e1a19cc2230096507c1648435092212a41d883bd0656053419c826b312a2cba19cc5f7044617f42d1804b30e21b24a0f82f30fae62ec72b8e591c9a392434f8779083a16043c98e151596389c38e893a8593012c08a87d70fb2497c08882c9197a5c9c79242c98096507c1d883bd0656053492e8111044661c436481152ba21b7c37086e50592391478a8f1d1e323c7c7918efd083a1c241ae820d11a23c8435387790f710b261de83b70dc21b941b18339059232a45958377195d0ce62fb85fd0b46390c72c8e491c9a0ce42c08db685931b94370896304be017c7828f0f035623f2111c04b283e0ec41de982900d2012c36284230fba1f6c11192d1089e0b242d5cf650ed24d8a164c44f0096088c3ee84230fb61b1496880532bba0b22227c04b30e2088c3728ede8447088c025941f063e16ac76f844f09f661b4025941f063e088c2d58edf089e13ec2d7806930e210ac33c86f3088e629c37b82631e2119e6025941f063e088c2d58edf089e13ec7938f870096507c18f82230b563b7c22784fb1e2201742d58edf0d3e1d2402584a5283e0f0c1db941d2c5216bc08a87d70fb2098c65f8cc1175e184c3e5824307f25462227c04b1e4e01a4c3886c9283e0bcc08a87d70fb23d9c781867b127e3d8c7b486a10ef212b42498e4b1e8a098c3c9844f127516ae02584ab28ae19ea111c04b00d261c437082232a7e3d82111c04b1e4e61c43738223059313ec7c687691f0d088e0258f2700d23d943b48f6280d3012c29282c900d212b433d4069809661c403486e70dda088c79385aa80d3012cc3881150bee17f433c8069199a32f422885a280d3012c16482230a4a01a433d8f27092e16ae2d58f4e86a70f6c41395fa80d30d4c0348223009661c43758f271e16098478e46798e8e15ec36686788e8f012c1118f271ee10d4e164804b0d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x591c544499d8fb216bc17891f903aa3b845418a1f102e2b7c32a891d107a267450c8729151126764d6899d0e5227224cec3f11d425cec4ce49ad935a3a844ec4a8383aa0bc421384231da614143328adf1d722a0a27eced12e323ab42d787490d221a0c38c873f09fa205c4de8ade89fb5c6476886910d061cfc75782f10e823b8c8778adf0d221a0c39f87412bea13f490c8e9d150726a45414ee3ae323b7e29f957e93ab119c80049a993523a844ea4eaf8d221a0c75787409dab1ca44d64ac38d221a0c39f87d90c822b0c30b865f143e43a2561c6910d061cfc213842323f214347708a1f943e28c43948ac29da7109c211853d0a093b46348868b05b21d82767c0b3243d3b3630c86cc9d87431cc0590e8937b612432a47b98f7226f275dd15f22f6119c8c84a138d221a0c3a0975f14253976348868307ce542c89487410ace1fda4f5c42508463b7c76684671da1265e4f589968abf109c21184290ac2157c72e4eb98d161a0c21284230dfa575275ac3d72b9527c6317863113e1037621384230c4a03742834eaf8c461cfa756c94115563abc29e8eac9d6724fc758c53115bd3abe756893f0a8604443c895e29d5b25043d58aaa9d530f3420a4ea781f24ffa752c3cf253d3a3ec1291bf2b9d2b5e2d9929e9537057456b4a6d9d1e2a6a4a2c945084a108c86390d508ce439a533d29914da0fc45334ea3884e108c29285050e3d29b694c962114d925f60b3897c9d4318341e691149d3f182c1e791149d3b108c48190d293d717744f54e9b88ea3f5a74cc4490a353a5e27584129d2345d44894a578c8a1094214817b272d0bc60eb82f09427295c509964713413a3e2ee89a69d17096c8474e8983aa18948fc4e878c3a15da740c131035d39fe05998309cfb263c2d98ad085e31f64b9042d385e20b4a73cc52b29c539de06996669ceb0c842b84e7387ce1e92738c42308525f02737c3e703e139b631085769cd719142d64e69804e00741aa92ac9ccf102cad34e658c4a55ca730c3e10655397e21184290f42397630f85769cb742cc7d28475217139662348fae9caf0f3ca964e55884610a430f85709ca71f5c0ea862723f1222644481e2937b26b44de86910d060054211802301be1d144ce954b0e5a25748b7902311da136c32a4e51879e5b9a3dcc5dd15861a4434180150846008c06f8745146202ecb2390212046218426c87b892071094871890308ce4402726d6471c97488c32a49af92e626bc0ae89969c930fcc94f4e479f6e096c8574e45ae026172721c6910d06109c21185050a0e0aa439f4e3d8c5e550a71cd2830c9d2ace1f89636955f03b4823493f8f2224fa4fdc9fb0a32144482049fba272144c82149f393e62ba24b1c1d50c361b3249fc425084624fc2a084b8927f2504348868b155e1f5c30c952115661d743a68963221a3b9449f496392822acc3a686910d161d7497486670bf227ec4b190ea955f25043ff8aae943f1c943938a1e9c6f18fc2d24acb9556250656589409c6b101cad34acb82222b2a719c19f067625f2565c423084a2b2c4818db7aff611cc244847f22a5336e3228604999311942388fda9597108c21284610d161a0c56597ff0dfa3fd2565c6830d1611842128cc908ca2b2a664c6830d1611842118fd9084a3f5423886fd1fb5323e23e8fe6959711f437e8fe6958f432486b84691f5921ae31883f710d528061b4899c93e717744dc48cf880e47223ffc5dd0fbe1a4434188cf0ffe185c30d873d135a1c9429590e88fff17743ef87ff119e27cc366881a93fb1d3487549fb8d9a2acc348868b084a1d743a690dc93e743bc21290e30ffe1a4434589b90c361b343ae89838a2244324b1cab313aa144c28894f292b3185cadb48cf8a8218042ee87ff1352186c3668ab30d221a2c467893f0eba5c52467c5410c0217743ff89a90c361b3455986910d161d743a68ee68fff07544dc4601884a108c30045dd884a108c2ee87ff0c0318044ac88cf24423b3c231867a92b31094768846712063b7a467c8cf084e10a449f89410cb619843024941884a240c122493f884e10a432e86630c09233e300842521c624fc232867b21f11806300842508463b3486990c51d9611ac3a390c88fff1ffc2118425218a17744a08903219611d47d38111218d1ffe2ee894112061ffc23384691f5e044487347ff8bba10944a0890321b211f486b8ed10846575421387ff0f16157c31495c915bd1ffe2ee84251282240c86c847d15be195448988610ffe586455e80b3119d25062ee8941128b10942118945218a11b4865494588c611e486c49419206177249fc4250846434c23190e29207118434586830df923f62409712919f109c21184290c3a15dc28681290e321c7638e971690ff18dc1f881f4904f609cb2347b992261952370c20f042220b234ec6132a4a57ea33dc69d1da63b543a390ee8bbb2aac2ee85cb0dc1177656f867b0c2646b42ee8abd1556108c489886123825864afd80b30e3214f428445dd8bba1ee448987ff90c24704b0c84df2bf51ee633d86132359177633d8423218e19ec3008adf155614f455e83db0c2648ccaab87250bba5492300c7b90c02108c32e86631d9a3b2c8fc47dd82525c5a3dcc423218d19ee33d8aaa8e8f198432d91f88cf71ee433d85cb15bd19ee294867b0a4a4704afd842310c2) (ReplayFast.packedGroup 6 0x180456f8015152e108c36a85710c0e27941f882968dab007400a814d0daa27922eec01513ca16bc00e85dd1372051c73845dd8c022b7c3188a970b5e18342ee86d9025246a443089131d66194a36cc5af1caa2ba236ac60115be2a5c214842501ba19142d28159234e21bc45285a30f4e007452b84230db231f436a46d98c022b7c54b8429084a037432285a502b2469c8de8911116a007452b863107e2250430683cd0ca6104c29287ab239d1b5654b89a11216268a366c8ed0abf14c432a40dd8abe037400e85c315951a66a7591bb252d192e1e491148b930e14a1d455f802a279456880dd0c022b7c54b801d155616c42af959f0c1a18244dc962b1579157e578860115be037455585b1152e0fcc29680ed0caa292448e82d9107a5cec51640dd8c022b7c00e842308520374306958d137103763008adf152e2bc400a89f101ba1494329891123725da206eca970c022b7c00a801d0f5616bc2e480dd0abe567c4f2455f8c02208456f871f0abd0376578860115be58bc48e883d002a1a6406e87450c963a244dc40dd81ba26e234cca9715e20fcc7544683879254e2300c6990c022aaa00ac01d002a2b7c2e6893e802b193400a8af10d061f5c0eb861f23f218a454b86d5079a18343668e488d071a0c4f946d58d0626e2366c683137216bc0ee89f3152e193400a8af107e60f3472a812930b11a5607c95aa8d07537c00e86830d2a07b473989028d230fcc317868b8c163a9233dc821123119ce306962f09d6009a178d3351225005600a92a114320bc2330c3c906fa104a2afc015084a45ec28c919489f714e471c95de884f191c27e43bd8c82203200ec01d15560ef456f893f0d16007434186fd084a108c4f589452baa197c32c91f8877b1a2c00e86830dfa19341de89410ba6250421284231d3a27acaea8821104619142af43bd803a2aaa013c3cd0f95007600e8027127e00542e28425084e19ec1de881b0fae1d1c0828e82877b24fc33088170779109e013893f130619ea1dec6910d99009e00e8adf022214c400a842521d643540828a1e803b1a64213801d004e3a8c3ec880710460ef4762861f23f10ef654b8adf1046201c729898f06ee26e453a860d0f8a39f43ed8ad1122246f4c1289e50c3e0bc2013c01d0d32109c230868b0d2a1f24b6c857b104200542128423221a434c8718fb70daa00cc02f95e511ae211c044808b07022a5a00ec4270d3211841de801d084a108c27d87910ffe12fa00ec333002a1094013801d08461fe4b348405102a19140c6946112c625cc85890b31f4a41d449186d911a219ccbf04973931e2a5c1be8a6092c7009c00e818d1c8642021dec699084e0054013801d077a444c7da90c1104259a40c5908112c6067c4c3897d12ed0ef634c8015084a009c00e8429077a062c0c886472cd2168c3ff84fb904213ea3ffc699084e118421284230962208488090d321c63edc861826b00663ab21dec69915be109c1de87ff1042149400a96690c5a263c4b18e7d0caa24448de8a6713c9258e21284291cd51ffe8418fb71c66430a1dec699084e11847588425084643548638fab20f242d4019819f07791e1628890ec8d33172c49f45ef8bde17dc3354691804e00740eb81d5031a25cc3ff899715363aaa27dc98321dd109e21284230d161a0c37f84bd097e14f42a08ea315be16bc29284fb1046195448988610c3e0e3c410840512c6208c34586830dfe0e4417382f3002a009c00e8427102a17e4322818d1cba0daca468a12884f2b7c1c783910d321a443458683084e4e2c40383550f8a1e147298ec11dba3aac71d8e5f135e098c09491a913f1258e00a88212b3659a432489629d5b017c211808b1082489c869989922013a8e00a8425221a438c28890ef0a32042481d4e6d87fe58842d995a09cd318bcaef4e4b87fa4602723d0ad22160ad481c499182b621aa4b9c9730bba2642721c98f13ca05745684ac3add2096c13491409543391c84d4a8984d6099c7e14a6da036425c145910294630ff49794a1f8a3240ba500c513206d260e00a84251306438a3a2c5ef0fae1a44341873f2b6e1d124eac05f2c091d1634887d70d061d142f78ea3143e3d8a4e4c511221526b628c90389353145486e49a781aa141a4ced2092a95258e734820292b303e4b5d4903884610a40a38e6c919f0fe494248099c96570a3dccfe113aa3fb227ec0f9119d008e26d84d9203100560118adf0a620052011c0150a4a5c6427e89592afe008a27ecead0b965c6400a852509fa00542958aa089fb1a2c34184250846185437e83bb0d99008e34886830e7a185c7214015901213f476897191d5a0054213842300461ee44b189031586037c29f93fa9207186476683af24511ee63dc880909fa3b4475685af0e922b7c4ce8a2d0caa247441e89132382280451888610846269c4d686231da6434c48189a8934f109c21189a713920f5c3068ecf03c928c6536899714622a0e1f8973a933b202427e8ed1084e108c4ce862501a614324ced54d15051ee640484fd1da25c643ec8ead0b5e19244ce8adf0f723a247298a83943e441a3dcc2f10f72188c4f94a018bba28023dcc2f10c3e1ee24cec6910d16616a404c4fd1da25c647568809133a198450cc61f104527661b69460935b1954489886113b2591c4d649d99daa26f24e4c9a71432)) (q (ReplayFast.packedGroup 6 0x53ac8d892c09207240c5634f0b8c2e540a389d0870e26429c12d90929e133a9c3b092a09e0b1a3400d926893db0fc41f989ec9e071a4c01086592a8124160e9863b098e2412416c82d2bf114ee1e9978e848714ec33640018d4a525c121892b00025042780c1d50fae0f9c90043618d1a085434b821906c20d9c20287c89dff0bfc95581a924e53bf645a85d527013a2e74590a29dd70b7cbcc456992e615a2771c52b2a093b863e2864525ce25dc9404ed58f4250ca769c6e327413b466648fd49d9f3d440fa4ecd8c2a10d491685cb0bf615c2741c017001a3a0a75cc14d238d3ace173838506553ac632189f29d5f0fbcbe34ead8892148a754c28328c93a960ae85b3052d3a8e20380f903fd3a763968e5c9d1346fc94b4e838c8625f407a82009cfb16cc3284e7381e20052738c55102fe169a735c7c10f76091272fc5b30ff939761e79529082922261e68889004d395609488612e2d394e2b995e70add393e8de91a69c9319144064e4387e638ce1e486132f1d33c61f8973903e933ae43091c12e2e47dc3f14bc9a37a4a5a578c6410c322044158881295d353e494b4adf8c36558a568c5410cd92b2e23d87b6957b00c412d805d23ba4eb2555c6410ec52a6e019847b00ba574a024c0a70092005254bd1c914eb0ea40f74a67a83a52942844a61865a5074bac44198c32190c1f38419295a57049768203014e0052158c6e724521c2c1584a5782620df4b4181de949301dc9284a2d8a124bfc8474a1f879e4eca50cd7171eda5862509c7d9081647ea4fcc63f279127ce30b853f0cd527c60b68177019d27ae37582cb0b5609424f2c7cf1f7e1f224e1c70d0156134a00ac0152395229e00a88a693730054b3e49af802a5fc24d4c0152d91268e00a969293430054beb4997802a500a4c7c0152d5d261e00a979c93070054b40497d802a4f1a4bbc0152cc903ee00a80fa92e70054b314963802a58d24a8c0152b7d250600a923892430054ad9482b802a48ea3dac0152a6d1b2600a951a8d37005449044f3802a4b7a1e0c01525290ac600a9286848b005434d4029802a00a2077c47b2e55015e368805d0d4a09940188057275a03bc0468373287a525a077c6a5268d015e36886a504ca491a003d257001a512a002d25f099e13cc2fa84d5283a0a1ca0f82450aca001400392dd05d2499c02b806f00e201ac850901120a241dc100902d041a00d408b80a3017e21240778825056255444e14007848a497c27684f1000e258c92f84cf09da13cc4b9941e848b17ec92f941f105609148f1814d063e1ed2122c6c5048a4db486b882b1f521b2492f84f309da43542428b2b0782044c9b890a08d93069c0d5905128de42ca122c82b24be133c27684f30c06014ca0f86c512a251bc0a6814124ce250486b8fa9048a1b24c0190b29283497c27684f31281254600a882b0bea497c2768223099a13cc30185fb00a6507c362804b04261ed418f879b23c61a6c4a894210dd25bfcbf397e919a125467d482450d92064c595482b802a497c26784ed09e217eca0f80530d8a084c382882b013e00a417494312956258a415c06f00da20ac03890a120ee436c122895121b1001692f84cf09da13c42fd941f12ee4b74174926700e2435486d876b21ba1c140024977a4be133c27684f30c06507c02980070d9225cec3c82e924ce250603b81128d93012c7d490d904d6098c85990a11c9e513a003c0150ac6497c26684f109e617ec26a941d050e507c17986c504264db490a901121b63ea486f90e12d3600b435387790d361b2436f86e521ba4284384820d000d0f0611a925f099e13b42fd8053283e1b144a0897307824db47d4825f216651c4a3f87b492e7084c4b9807100d6435486c902d124e26a24b9c015013e00a4174943129561c1486c4941802a08d426785fb04261bd413083c11056027c01482e9286206e4a5590b287835bfca3f83c0905701c4859882b07810016002925f099e13c4279941d283e4b742b282e924ce015c038806b1282258e86a90d90ede436a4a0c20d09aa0a1c20e894120fa40cc82b8963202d250620e820d09aa0a1c4a0902f2026414c83c89638146251601a811728892506289876f2069001692f84cf283e001496e82e924ce01c4037806b2142428c2899026800b005492f84cd099e507c3628213000a15e4893946f00e201bc8508245214a429c84e90730d9e0432002c01505e6084c3da882b0f361a6c96886e70dd24294826909d215a42841228004927f013ca11490ba74e524a481c9031f5211947d3490388fe11cc8624365a8160d9412748d78062016c04648d186de5d3a452d4c50b4921be43787270e4a33aa437cd950e5233c2403c6b30e7d1ffe03781c08f6f4e643db94848b77017c23985ba8f970174b0147ab8aca0cba3c8c7fb1ded1d1e3a8874d1ad11d163a8988e8e3f330464d86991861048609091fb0752106237ed6a903c91b661be8e8e8dab15242df856e8523087414840cf802a03140674601802a032c99445dda0ea3e940cc904e88532cbc653837d19691096008932a8847073c1a381c881bb1ca45e4401d86f6105a00ac0dd0bba180456f801d15a2005445e88ed0ffa19544dc962b0e3d005654b8015003a27941f88a83145a10541e683c9137258b453040dd803a170c214842501ba19142d281590bba) (q (ReplayFast.packedGroup 6 0x18449d24a7f8d261a347844a7b87e25e94b2a47658eca559a38fc21704261c7a532c3e50559293e410910c94734a5c4ee49cf9d8239ec15a8ee4939b0db420b495787e6605a43fc9cb02b628da405c40106d51c7e39d82ac86c31a4c346880b07521a1410a821704260b6443f8361055a0344085810f01aa1c7cacd89070dfe1c4a483c9f713822664502895713fd1c7e3468685042a084c38f840308164f644838a3913ee299454e82370e9e44747e682690dfe44fa483c68d0d0a0854109818d0c324ba437f93671f72281a38fc68d0d0a1c7c0c688170dfe241c88190eb0ede43f2483c68d0d0a1bfc10a82130e2627d43a78a088e3f28e44e78a8501da1d44295904486c3241c43f82d90d261a3440583eb0f520d8438f8a45139a28e48ec89ce948b267c8ec8992939b1c641e68415116a22dc45e91bd238223b4afd89cd252e27744fdc60d235d2736525873b1399240e4e08999140a1f762988ea08e3f1f744fb871f2afe06323eec68d0d0a085410986ff2d12409428a8215042642ac84b825d21f90d863d4890705b21a4c34280130a4a04444fd86650a7e150439e8445102e0d8238fc7dd13ed0d86346801b249e0d84481871e93f70d844fb89c113323a8450249ed879a18440f149cd948225864cf89cb1476255e29b8ea0920f102c154871910fe0b64349868d10160fac48385250222255c51c8a9d0c7253f24abc7a908160fac1b087dc920f102c201871907d608543d48113136a241c51c89f714ca2a743a794eb0c72549c11b896512c22a3c4fd91c10a5e14ac89a95fb14fe2a1425095331531241e205840307d608543ee8907149e29ec3a882372155241e20183cd07d65da44b6883d08220dd453847dd8e321f7243fc2d907d60ea410b801b042600840828101055a1c643d480ff08160d844fb87dd9412549cac48a0513fe1cec0c647a98d261a14a8588670e790d86346821504264b2c3894327831a2b8218cc5b10ff906360c685bf10fe06344da831915ca255c3ee82150432084c1b087a9064e241c1d483630f8a2bb2483c213120e1ebc50a4907879a0fb4ba789071e690d861b0898b06ee29c21b0c2150432084c19383a92e220d8c3e289ed06c11f7643f87dd0319255e572831910fe06344da89570fbb1a1400980250d2e1f7218cc87f031a1a1400980250d2e1f740c683190f4e18fc30a854913f2088c7828e750da90c6643f818d0d0a004c01286970fba26d40c689cd148a0fac18c863f0a92169c4f687d9154e3bbc90049ed87da0fcc4f6818714f529161b683cd08263cd445b878b1489273618c887f031a26d44e683f107e60fb44f38af31e5629da4e6c36d0c7e0f3420988b710c215242d38159139a061c4f38ecf0baa2b340f1878b1e45273631f85490b4e006c012818b1c863d0218ccae510fe06344da86850026009434b83190fbb1e940ab91c686330db41e6821904260c643e28aa71e3627342098f35116e1e2c43087dd065d2a9e1b683dd14521ebebe988c086330db457687af06320c6c8e3487f831a26d443f836d154e0e1455c8eb90f162b361e68f3515c92ae61f595a713992a9e34286970f4a171c31f86150daa471c0da950d1e0a088a43fc18d136a21fc5728aa707d60fc4ad389e0954f1a1434b87a5079a105445b8a4590c23c9243fc215031a3cec1d497f72b4e27344da821315ca0d8630983cd082a241cb77418d831a2b944da836110fe29141f883ed154e5f4cafd4aa78e4e3c44a7b89c4948b184cc258a2890ff0d8443f83f107da2784a7b8a7090ff2b3430983cd0d1a085c00d82131e6a4e941a9841301661c6439288b7055a2ae443083dd2e2e297491a8129060a3b34553844921190d861b68acd148a28a44ab8a5d23da0dbc4368a7129ee0d844f0815910fd2916309984b07e20fbc52289e092af0f74193418d831a262a104c2710ea2255c460418d936a0824572818d1e36184c72a8a2907ba5e9c52e4e558c26612c1f78a45a9a629120c6c01b004a06344c58e5506da0ddc1b08a709cab262c1e68acd1d1e2782721c6930d1a616cb34496f8ea25322483c78b116e395419647c98a7e3c2a193c21904260ca437b83268f530fcc1e686130f511ebe1f983cd0432084c3098f352d1e22223d4cf352a022222104c9b5079a1a3410486970f923d1457683f312de2b9456686351e1a3adc4c58e43004e0d4c79a88b50d4e46e440095430e121ebc3d489069d6f18d4572861312de0fcc1e6820929ee2784ae78ecf06a63cd444493a5116a05640b286a7237a46e479e81f72c66559452e80a30f5e1ea43848eb69e1b2b9410a821906da0d9c1b181591e1a0ea42018f3b13c22974bd081f49e7708641098f3a9e8b2bb45728acd14e21ec4abb4f419036533a79fc3dd05593cf610a821904260e14b8883a91e7705341934f119e22285279cc63125313cde30596e49e6b5cb42094f1b83ae3c6a797c1590b1d3cae20182150432061c78349cd87e20fb44e64f25ae2e3c8e09491c6941f0f241e58a0e9e4318bc4004f1f902e55e278ec60b2ddd3c6e3ec840b24013c6610a815902b60d9c50a4e6f8c4e39ba552c52f0a622a9278bc54126153c56400876b0ca53c4e34686850dfd3c463938a769e1f2b843938a209e1b085400d802504320634b9a81908527256c4af888f107a0a4c1ce8410958f) (ReplayFast.packedGroup 6 0x14856850f0cea3ed403590ff04d2165a33ac047095a07149de45978b2e3bfc8874597800a42b4287806b21fe417435788770cea214c2cb846108ea4384912938525264dcc8404853a0ba1abc92d892b00d64f0c87f4005800a426403590ff04ba24bc352905d1dfe443c42986ae9dff158c287492f800a4264287806b21fe12642cbcfb5008e24ba24cc46100d643fc12e82350a1e017423a848721c243b42cb800d09323bfc43b91db048204247234eff8a1e417435788d58ac6443a2cbd36f220a165c1458843821e407222ed47b08b9165e9b7910500d643fc12e905d0076143c7778ef3041621dc8ed8241055e3dd4374876108ae19fc2cb84ec800b143c03590ff20ba3bbc77980530d8a506c117901d050e00d446a846124be157426a892f1f6a098c23a90e1000a51ec524903930f2028c84095d7108602fa497c461038a027c088807121da11b487048d580a6143c03590ff11aa098c7da84ad020a071404f8111207201c47a648d580a61b14b04910528364074a3f910f00d643fc82e88d51ede3ed246ac6a100ba00d4a3e86fa8a1f01ac87f905d1dde43dc46a8fb509123c9c870850f2182115477f909900a651fc7ab910f215a1a84131892e9dff01ac87f8f2721c2115487b88d51f6a122482e86a504d23bfc49790ac9dff01ac87f88d51f6a09a479390e10a1e430482e90f7034e1224912807d03924a9c595910b09221db487644558da21b2c85684552215143e79390e100d643fc87b88d51f6a122482e826b0a1e426402b94131dfe42b4365833322160b2c917450f80d643fc87b88d51f6a09ac79390e1091241747778f57215a1b442878845125a4ebc99e910f220a0a8c9b090ed0eda444c88587e925ed3c9e82e90f711aa3ed40d3806b21fe122401786cf1f0e430413594132416426434f8f2722093e1e03590ff0d9e417487b88d51f6a069c244802f1dde3e1c84c805328fe443c350920b2832098c84090ad00f23c227c3c1a72c29235687b8f8721323f0c870806b21fe1b3c7c786a520ba3f1c860901111aa24b437d825d215a4f74885876d0ed243b4aed9104a02301ac87f86cf008e4bf4840942f09523f8608290ed1f9b144c81c4fc784ce504a7e1d0f71f0e426403590ff1f1e125c65e825d1f2349248564f8f80d643fc2418f8d822243b27c3c701220a01ac7c0d0ff1edf04443b790ec89574924870406b80d63dbc25590390d6e3e327b7c06b1ede3ed4257d0390da6438435b84af1f0d3dbe0358f6f20721adc7c084a71f1b249c9b6910b1f1714648704f81a07243b42898f809edf01ac81c8f6f210201ec8708f898a221adc2538f87924e3e1628c910a9edf417487b81a700d602040ac81c9010243dc05090991ede42b403f825b0dc612545959467090a43b27b7d0390dca01f4a338f4da1c2144628990ec814300340409685014201fc372946702250286b429609088e1b8c24a944b28ce001493c406ba0ba0284039806b00ee01d48408fb521c242b40cc802f26d243dc7b784731f0e4b1c96b40a181424da487b40a19de63bbc7c29099128643847a690ad00a641740828fb5005e069c23996092d0a50ac15f9105203a0a1c14f82991f0e210441f884b25724b5c19c8f8921da144426e910b017e0b3c05080ff03f6268a7c4c4a70e093e1e02e80889f0b3e149b890ac9f0b3e148708495293a515488590ed0ed64b4c8824f859f0604248764f83820a3ed412d846f02021f2c288901d1082442c92d82cf26a6087c8824f81928643827bfc26b1f693dee7bd90c09efb1284259878521c13dee13390990e0244147bcd3dd1eeb1da488544b98dea3dd408884b89eeb12748768f75215a097484c87011eef1dbc8824f75a7ba3dce3b6910a9ee3042c80e4f6f80e601dc19c4c7da2523c7c2b395208a03075432285490a0231f253ac3e7301113de10081ff0bd229d2276c44509ee13b42a986049edb00cc9cd4f6b806611fca4c4f6988fe526a19dc011001a06420b4c1170676066c0b44045808a4ef27b3c3d92fa61f9277ec3f12e763bf4c254f65ab86488c72f4f63879a4a7a7a7c6451e9d15fe2bf88f09ec31e2c4aa96e49ebb0f3cb534f5b879a22d445b91bd10c2469c0ce81e289d713acb9d4f2384d6521a032c0651e45284e3248a129dab170c76a4f5987921b627abc04b284124fe025893e999311cc66448fd88f223f27aac37330993d3e0bd97969e9b012ca394f498096514238fc3e50e3d27e62df89f89ce3191c73844199e02106236ac6150da912de25b87fe87630f841d84f458c46610a7a0c63d3079270e025942c89eb13d44e14f3d8e66598279dc49d277d0bee1e882fa86030a2c1804dc5ae1e3712795c7d72da53c961cd97788ddf1bbcba84f2384c257c2788c3ef22350cf63ea833c9e1b012cb3c4f098096513a42dc64910b53c160258fc69d9b0f94b8d4eb98b6e195275bc64525023aa47354e978c8a39ac4084e758c1a2edc73a95831ce539ee17787889ceb18246624e738c16335a72ad34b1ce64ffa290c3ef0baa175c29094c911de0e5cb2c4e439d2e19425e4cbc912212bc640b8af095e71f5cbd14ae58a7e17349824acdad7e22da507d7dd133605145074ab98eae4432553c46108ea4de4871499b87960f344cd4a9d8a8217449744a99adb60722547c6b1153521fe43f897a950b)))) (q (q (ReplayFast.packedGroup 6 0x43b201dc015215a017400290d10066097c01d803d1102220c91388452bb2023487b81a520ba159c9ac910e807700ec84c800521a21184234960721c100f600a90ad04be017400290d10066517c01d9099000a4344019803d21c20194840894700f643dc92b964521da443c03586a9220a20c4192905d085a5a1426d901c80d70014868842f280a136426d905d220a08cc80e40658076426400a90ad04be017400290d1066e510411f86d7055e442c9a9910506ba5a1480e403d802a42b412f94a3055e00f488293530ea2442a01ec0050cee434201dc00521a200ec01e8841244e584a02dd0ad2216391ca2e40578202442ca2d9038807b0054856805d000a434401d825f1db500ee00a90ad04be0014868803308c211a423f90e121ee1b8c4a3908123be067c19b9469221d005601d806500b63ed400290d1002a417401e9371207201640358841244e015a035d4530111019602d8fb5002a41740d28199218249fc840405b800a434400a905d007a3bbc4e19099021640749b89039014617f487684db27ba442c02d80bf0516441443d84a31f15016e42688c70ed64e64882846110f5005601d80150dca0014868808f1f6a016c258849b21ee438419c805f24fe5acc86080651ed249ec887405b80b6515c87b405b811e3ed400290d1002a15ec94990e108d21b947999105042a3bbc19c927f00f25acc860893f00b601940d59099207221e4035408f802a15ec25b84b5251a43dc2bc8338802b005401d808f1f6a12d42c1408f800a434493f908100ae2324480945721ee11fc0d085b880af001486894570d6a43dcb22910e807743b401d983f2892015a01dc03b21da0b2c28a910a802b0054382405b80b612aa00ac0151f6a43047778461011e438424f807d289243dc49f806521324dc400290d10d623ed40d5903900b23db2047c0151f6a43043728447011e60fc93e96b304a240e484095a3033e144425881cd0b522d240768b1a811f4dc402d903880cb3bbc77982652132013ca1582bf058e0c4c8f7405b8a320b2c8854015842a01bc021927d002a15e408e84b5094600a407990ed00af3f34870401580de49f437296f12876005425a84a321da016c870403ba6e240e200ac06f24fa3bbc4e19099096e43dc00290d105b212ac22384650b5232ec6c5821d1a1d001600a90ff000a3ed408284ae802b00147da803b095243b400a8045a1c2144c0829038802b00147da86d3092e00ec87f4005808a43fc0329081000a438403d8942800b001402290ff00ae4264a3890c11dde014403290811e9242b412f811d0aca43dc0d582131de611cc050903900e6012400a901d015e00b404794a9107e15ec8ed9355066606540fe856a814301147c490fe80cb001402290ff0aca43dc02b909928e24304777815900ca43844a990ad127e01d40504065800a011487f856500ae4264a38808102b2073487b90c1035601444a1946d289615b400c90ad221e097c1c182f325fe219c0ab4057808a43fc02b936d21c1015e02290ff00ae096c0324057808a43fc02b8065a15a4dc47c4903880b74dc47e64057800a011487f856521ee11cc028805721da51d4af0901d220a1aac14583c280af011487f85131f0640e2022c0050076118402290ad00b64384367856d221e015c25290f700ca42641349615127206ac0d089292182420495c807906a257b49364065800a00ec02b84a521ee0114856805b21c21b3c23086c501f651bc03c90c1021a420202bd0ed008a42b402d90e10a2640e403a80fa808b0114422892d04c600ec23080050ada443c3509496808b00ec23080450f964262022c057008a001202bc2630076118400290c100ae42641098491046240741509595221e1a8403290810092043c81c846121da144c04790e10356124c87b44918da200ec2308005108a24b49d7856d221d08c602e8461290903ee00280511dde03ec135826921823c2484c40fb81f64a9c88540fb80b64384367803b08c200140288eef092243dc11890c11e12426407d908103424bf496388d681f708540028051023a49141a8824f01f626b2248c03b094a1e12118c0050356585484c86c528363d2c80e9105005a624202dc03b092243b402d8f7280d7012480e405b807612448768efb1eed00ee002856521ee00ec244847109063ed487090ed2bb63cec7ba9104807732f4002803b2182011484c826904ba3ed42c190ac808b1b14a37403b800a0144135826704c23ed484c90ad008a1b140a68230800b00ec870805b2102126400290c100d643fc82e8eff221e3c8c4988fb5215a4f74885850f82221e1202dc05b0933143c03590ff0d42235202dc03b21c20014860850f00d643fc82e8f2325ba3ed201dc0052182143c03590ff20ba3bbc249803b21323d5c8568563221e24c4c3c90808077143c2498005218201ac87f905d0076099c02d8fb50ac6443c24c90811262066c85694690de2617a24cd81f02221ba47b990ec80b7016c00290c100d643fc2cb90ad0932015a2cbc50f0926492202dc0052182143c03590ff20ba3bbc36786d10d964384856910b09263d5ca40929327ba0b2c84c90810af63ed491792ab00b6066408b83332969001603590ff000a1b3c22a90e0800b3bbc7798005215a165c84c80530d8a51347ab8f09045e438403a82992072214e4f58f848b2f) (ReplayFast.packedGroup 6 0x283c20a88b7117a470447684af0c6258f4258962b157d12c62988e9e895f279c1b489c489570fc412a89e705b218b429888a9138912a630683cd0947105424ec8bd11da46ba24dc49b133d125e1108499092e55243468685042a084c48186ff093a0444389449d8d1a1a1410a82130dfe1c4cb44809d1549126e4fd8a408933190424c881729a112660c6861b2b2217340879304892f1a4c3468697269a3a9c73381730ec25ca2249c5310c164712248c82314fd11563b096248707042408093cd259215942b0986509a50ce630d81d50c821f643358adf021e3c0c2ab92c8811f1ea4047422195da1d34110433786c22bca110c22115260cdc1e58a28866f46d4549422195265e4434686850dfe11543eb834b07ca0e0c1b0822124020cdc085833887070d2c10a8213228644b48cf825d13fe56242958719232a043c1c144558d1a1a1437f82150426206c8a1912d233e09745034431879229ea216c023201d0f0e1bd96368707085c1098a64811f085c10980d1011d0d2e06a871e84431f5c1a586930d1a085410b821904260d8416c8af304420f944fa81d7055a241c08088170ebe273a1a5c6930d0a085c10c873d0e821f5c1b082d915e608844fa89f71332075c1f783cd120e270440b8415141222d48dc9566868b3b0c01187668673085c10983af2f790cde10a82131e2638fa18bd6fb2266449412d8fd286270854109909b061b440412e90ae857f09648a042b3a29644cc12e912484ab0fbc1f889ca847f2b0cb74911f04c644aa119c727238908c654989e1042a08641f88efd1506612c0ac88b50baa4be48de898b13c24a64538422b8fb21014900422183aa0f8c900420da4c24aca0fec3dd1f7d043640d910c81f71c9430780ef87e63972050c823220d023e1f182ac811b182c72e40898a9216fc2d3407d8be20f12027c04f0ae901d69c2981880df5474ab7880c80b70fccabe40578b8a4c92022c225135100f61ad8357078900ee26d846328d64d044914015822e01844124005802a43fc00290d1007612047da84791f1900ee00290d10076005487f86a3008a4384367921d007a3ed400290d1002a626487f4045802a43fc22a801521fe0014868803d1f6a626401d801521fe001486886a3243900f600a90ff00b63e34380909900ae442c9ee90ad002a43fc368800521a200fc01d803d00de443c21890f709420112037c70b000a434401d86bb22261fa490b873d050e13547a14057802a43fc01e876d21da127428790e0807700ec882806f00ae3ed2037c06f215a005487f8eef1de609ac13490c10112426202bc03b220a00f402b910b002a43fc0028f7d097101be00a806f21fd015e00a90ff00ae42b4037c26304ba3ed4380909880af005487f8eef1de601bc04493dd213209a47da403b807a001400a90ff00ae42b41318fb509721284259803a80af005487f8057213209a47bc8fb480af005487f8057254e3dd2037c01521fe43047bd8f7e80af005487f8eef1de6005c006807500de01f481c8fb521c209ac860944d00ae0a644294057a89a08ac117830d0cfa19fc9298251050a16aa01ec03d1f6a015c7798eef002a43fc13590c104c642b41349099011244143b4910b254e0b2ca8e800d05b60d141a5944d288d022635f82a32c1208b4007800d062e0c3412a92530d0e0a142d5824e80af015c00290d1007a3ed4019801521fe24b4422808d203a023c87685810111023e421808d800a434401e8fb5006624b4422808d21c2520c81c83310de2527c856408d800a434401e8fb5002a57dc87f4057800a434400a90ff0d464c0c37d90e1002a43fc3688f90807b015c01e90e080af015c7c8406585da55b202dcf6f2209015e02b909900b61c04882405b802a3e0202bc01521fe097402d892b00ad016e01e90e1000a434401f801521fe0974913925b28c6082c26a828700ca24a48ed808d220a167402d90ed18de3dc202dc2351e760cc481c806300b5023600a90ff000a434401f9227255e3e32032c01521fe015e00290d10d46525a01ec1111fc1005600a8fb50e0a12d4251803b808a43b200ac00521a2005423f847b007a43da00ac015215a0014868805700ca00ec82e808d291e4262046c05d0d62096c485403b80ca015c01d90c1002a42b4a38909927060014868910f2c8a233442387ca80cb442c03291050e12001486886a9002a42b436b80570076430402e8033041a106c7768ef1011a51c484c825b011e443cb228f6b284a230c46681a123b6247c41a8241275a1df411082b32f56228c775408f802a42b401d90c1011a51c484c825b00ca441400290d10d5201741908f6d032e0e42046c015215a015c00290d100ca4414354905d2926017401981a726d5019602b803b21820054856805d000a4344019806504b64264a38883120ba0c7c0d3910f26d6590a032c0570076430400a90ad00ba00148688065213251c482e890b0d5a443c035c31f1061019600a90ad22160194876810f203a5164084903880cb0054856805d000a434401987b728b6022480e4057802a42b402e800521a200cc87b80652132096ca2b90ed0f6e407403580568113040481c406ba1ee005485680652132515c876825b000a434436f93db25864414382867f01de127c46192db21c1019687b86b90e06438435c945721da4b0c4e4403da8ae)) (q (ReplayFast.packedGroup 6 0x29e4392887e8ee3106c20f87710f531c94295869c8ee30fb41e687710c82102ca90851f8dde107420f8aad0a6a534c8e48a4d01c21d4420a96b50a3d1dc6a9089e88ebf03b43d446d78dae2aec3af89bb0ee254844df475f95ce548431d875e8f0b22dc38c87848ebf1d7c3ea8aee8ebf18441e683f103a6108420f875e90a7102425546d78dde214c36b87d3079e0fc40e98421083e18ec3afc8f30ebd21fe20d841f10f314d434e48538836107c4e989d7132a14d436746ef8dde278c422c5410c864c2a41ac3cf0a5620d202bc5c500ae19b4421c61910351bc62a086f0906b1d448fa4679879e183c3928678905b091421e95b890571f343d880048cf35494aab40fd886a03f43c5965330aa1c6433c929c901b04a405997748fdf14aca7247cbaa961cb44ad88e109d11ede3c587e50e32594a3dac6430c3619aa3d4c41d083e18ec92681f68ddf1bbc2e5952115de2a5437786190a82015c3a696cd02b254ec4b6883d15061dc42e587a9013a27340e647a992d621cc1ff87a92a6628aa3d4c9852c422ad23c2c8df09c11df63b397688ee318f420e841f0a5654ec3b3c74d29dd179e0e98421083e179c43a81f48ebf22f420a471f879e573a384c61b0ccd1c0630786fb8e4a3972378c64126151bbe2e58ad10b96206c320854104451b9630b92428dbf02740e446d78c26183c4d546d38e4a57ea367c7250d391b2e3e98421083e179c41e972e8d93101425546c5884210740ae858e8d7f191ca86433f867e2af235ac40907560eb41b5880505ad1ac63c598328d575d7c3d096908d470fcc3ea8271079620b2350d14b2002097c8a0469b8d3645b423491888d37120423a91588d2f4c6c214469385ce3982346c41f084223c207ec61d01fa4794094895d2dee4f92342c72f031919de85890b908ce42ca1b9c67706e60ddc6c2467796b20dbc5b746018c321fda216c4a9207e02c21a2c345085917f609b84a88be3190c22a8202822b0f2c208403f807e04522dcc1732b56071c07880f5046104860ea81210c09165e1f792908b070f2c4ab45819d461d122bcc10b0ad30a0405845618766480a046c8bd11da22d48dc83f30c5e182c78a808c8a231aec386818c8027004c74b450f80263ada25cc0131ca901260098048896f004c74144b580263b82259c0130ad112c600989f0895f004c73542b180260ac2255c01315e112a60098600819f004c067449b8026229a24cc013135d10de0098436892f004c4cb44938026263a248c013130d115600989828783004c4be438380261bba1b0c01312ed0ce60098972866f004c79543138026258a122c01312a108c600989408457004c4904221802620aa10cc0130f69085e00986c8842b004c34d421380260f020c6c013048900a60098028822b584c3589426811f0ff48e840259f82009489e825b1ff90096134825d1f950086744927480371c9c2494013952612444c5808f004a12441108115031a544cbee89e107e2105445a91bd304a004c31d821280270ce4a8987d9042a004c10b801b004218ec94b929903ea07dc0ac821901c2102416b89a1100a0e441188f188433085410c8a37147e10147834115822a0fc41158ae106260f3c5208415237e28e2115c11507e212a44da81d50c620fc42988e9f042646f445a8415234a0f1c1158a7684270fc410a8219252e4a64c1281f5149629dc569815908123c1a08ac9e713ba0f3c30584ab0945023e012849104421a4c346808f022a084c3b082d908123c04481899b066e0e0420b88bd11da0d844fd899286c314c475089b4866f25d44b8853104ab183488a421384421244012808f022a084c12a897b12ea0c9e298875101da1484be84213842a085c109840905ae3c0408289031e261c4a12ac02513c208842488025011e0454318832704aa07541f3822b066e0d2e94c91bf23490cde50a893d146d095600d802101fe09544cd8415148a18347ad9312864f009400d802101fe0884248808f022a1f6410a834b07ca0c9c7809201139e2582193c01b004203fc20283610a620c9c51b887f1476182443543278ea22aba08ac6930d1a085c00d8219004226244ee83130ec203fc52081150ea224f47469047066e2882189c63b07e21a4c3468685042a1a5c10c82d908122814512838107963a3c7678ac902b2056c7838a6e811f1a3434288170dfe0c4c503402589220884349868d1e36023c193802530b64c22193cf1b07c20f9c1e3862d0a623a9c19389b50c1a4a44bd383ef14690c9e4bd897107de1834948402584423c6c04783e10922004c01283e702ae102c10b821903ae2bcc1e386930d1a1a1434b89b11312289452c837d14ae04c420b88bd11da3a9c78d83e70d261a34109876109364a843a887ef20e20a2c831408f8442102c78d81d709221f6422a808f07063a9c19343838d1a1a1434b821907c626e40c689b514ba262430997a6864f0884349868d0ec24a84342873f104619240eb87d90d2600840c6838327fd023e349868d0d0a084c570832730b6534c04793ff14961cfc51781010ea229b222ac2210d261a343268ea708a912461108499092e124424b822109321a4c3428215042e084c25789dd15c218ec1f883cf082a22d445d91bd126e28e40fb8a4101c20b6420482d7140a1cfc787874921521dc484a44af892e12ac25489b5011e) (q (ReplayFast.packedGroup 6 0x32421a830513b62b6432483c104050c162d88aa8830b1f4c20d8421083e3b242ba88f51ec10366047841b030a2b3c06c86910ebe537c9208147150e163452a83f31d923a4c97f8f1d060a3af23afc60b159e1a44920959101661f2c515455583da56441d583a9019603042aa46918b66263206ccacf0b6216cc348877d0ebe03644c6477d959e16cc2d894df0c16106c1f9858d1d9210d44c0886708363b2497f8ebd028e10d47498a5305fe0c1472b46918fa6182c3178acf0d2216c420d89d3086a2744764858c8d23108420f81d329b61a423afd3eb028e25fa06cc0c901b216bc1e081ed028e2a041d4970b2e951b2e73280d30c4a5ebc09b88828d230ffc3be458d8c5e182c3654185830a18bc30587d30842107c0f692412b224c841d483c701661e2cad387e312aa23d40e980d311c106164c687f90fbe1064a6f818513c656c4539881d152a0e2c1bb90c2830b18bc30587d30842107c0e983ff11ea23c4488896510da061432943b78c8e152409f8151035e5714122802908a61afa0d7c6470a9218840ea820123922a5c12283b7274506164078800811f061443f81af011d14561f1950889d3191c46b820111e62a5a0d7c6911529023e04781af159d1386c22953a835f2b9c274818510fe26dc2c68a952b060fcc31787d50836108420f81af0a2a18243278911122623d446f84e10e3229d42b685671e6114564c28655123a140c41e866114a906be1f981290c5e14a44c2850314aa0df41e486612e8a22d445c91bd2372217471e81af0f4e056428a852d2bfe2a7c4eb85c10fc1163689489b689d306143fc89b7011e16340a391290832170c274458daa922b52281c5490c4224043d0975f02a6599c281857689d3207487c418590fe023c4db81850b1a2b9c57789b709d201244f144e98c8a2a54318875f264226344878a730f8a5b8c3a4892102b24ce42e08aa90a7213a446449218c62469c43888391191243e318834a8ebf2a541f886310c8a1e843cb879d14be0f243af96e314e60dbc767815b121755244c6475f86c2291c298875e920f19142a4840b048a59a410387e1120716b42e0949c9203189c2a487a102a617042b948f3818209122c6c08f159d06165678aef10fe16344f1934d030a05fc9ff84a901e2224233cc5370cf1237620e841f0c5a146a46dc55102fe04f49f748c9883a107c298851a8b1b18c4305858c89d3239c32a408f936e236c46484192a9249040f6959107560ea406580c10aaa023c2748ac10c122b8a274c4190c16183c55b408f8166106420d8421083e023c5718ab713be288c3e981d30c6e1cb447a88dd09d1023e315808f0b1a2b9a472c16d02ee12a2047c08f13d11556b6188d7078207fa27bc8d709ed023e3e9862b0166032c06080d111c20f04751934d11ca2b1450e8a3d0aaa09c43ab87b1011e5ee453548e588361f2c5058a33121e5374a7547cb8836107c3e548e18836107c4e387cb13ad16363e9858c91b758ac464488383de0ea446b81ff152e05c444183c091af03d40788028919323244c6442d91aa100c31081ff239205f42fa84a9085a224246ac0f52b451636210841f03a6503a2aac62b084210742c68555106e0e7cac248c9936e23240ae887f0c562a5446b89e302be05645738a7311aa4fc246bc41b0842107c3e9860b079e503c46b8ec91dae066c2b28e9291ab0f9c894831300ee235246bc421083e390c1cf83a1281d235620d841d218a159486b48c990fe18ac20e84210b1e20dc48a855e914f1b5c9ff48a38c161942448c22126fd220e2fa842c8daf03d436b487f88322b72024d34d243244a402493fe8aab108420e855490b714fc974475f87f61d7a415d565101f1454aff47a9899a063220cc419152914063ec85008f0b4ffca4e885a8ddf14fc99345018a02564236bc0f104423992044c63f0111147e1188029088215c220cc4191576185c29f86d715de190433385cd0dae2bbc20c8abb0a7e1bbc554841d0b7e147c4f1934d295614bc86a47718f4247fa36bc6ef0ee22aa228fcacf131a1b5c28f47718a5e1dc23bec5e70b0a58ca3b8c639083a107c3be476788ae494433e800d08891b5e56785b513191b162d286ed06611556346948889cb1fe4199882a8833106427283f10aa91396295867915ce2bbc63e84e48cf3106c20f867889cb10640f984d50dae16bc272851f0b7e2b3a28fc6370d8a4a2cc1244e5883207cc26a86d70b9a2632246c60f1cb9106628f89e3091a106427189bf07e61552271c81725425874373985b0e16138a20cc51f243202cc4f18419080e102c1f586ef2a26106c2aa8ab114a228cc29a87290796553c27288908aab107420f852b0c721d9ca8a451f95ce106c20f87250c1e0f3caab895b11c214ac27044e3a542190c0eb86192a42571c2aa87f0891b12341e691b515dd123629583cd0c22106c20f880f091a0ea41f5840b13d2186440b92290f0a1052246c80f0ee216bc32086110dde106c20e841f0a3e205c25587a910260f941f0887f11b6239427180bb138e286c246848b2e1e2a9a43fc3cd107a21a4b238a1711a22842407c41b083e1b3a3d4c77113c61904202881710262044373841d2afe080c40790e28a3f0f3428f47718ee221fc20287a90c820f34a90851f93d2147ca6983ef14991ea620d841f0f5121fe3778a692a42) (ReplayFast.packedGroup 6 0xfbc6a04a09884230a2503c623093128168d8927493ff3cf4257450186c2143a19bc501066d1bdeb9f86f72e9927de305860d180127d62d385a302f24de206dc44101b614224ebc62f2fa91b160ba86470d8a4c8a2ccc59913ad27c630686091829261e489891d107a261a4f7c5b7101127ae86a90e708ce11d486380471f5527a6318865093cb27944f3c9e708ce39624f3d0d909023ea24f2d0c5219611d47d349e3808e01440e449e187160dccb6c49df8c1a27761e68596856b0ad485249db8c625f3a4ebd669293a0aaa057c711015e134a1b9c9d706e636c24ebc37316c20df46be49d39a8235c47288b4c93a335041bb8b4c939b0b544e349cb8a4a194a4e4c5eb2871271e173836a8e671ce4399818c938b0fcc330497592ea1a822b5c56b0a0d270e112832e8e7b22cc39e49c18eae353a47ed59911fa3a6c8a749bf871e0cb24ddc3f307fa60ea3dcd41f287e15ba34dc69b0f7126deae38f3c936b10fcc28445188a206324d8c5ed016126be13f82ac8f13153c3c449ab803e1544a5f48d18792234206bc1791355031e06380d68d4f111c2d64009a37258cc8de91a71e6e5eb438f87790d4e5d740044341846e0d024d6c397057126ae0b7802888a7114c25d499f9cd214dc71c499b833241ba405c249101526661c894b0932f258c5c34995a37a0f241be91d68dfb0f3437e40d781ae00a24c9c3cd07922f922dec8610b79239e4738ee290b3216400545838c1a160a09fc54d027d159e2b390f885070b5c1418740931f1d44980498d8c1a1824608498b8e6e1cc40c649898ea23b8a4c3c3cf23da573a3c3c3590f0e5d1a4c2c7290ee5260e347960a93030f4c0f2497f8d024f424bec047039d1b962e886e492f71734111492d87e624b221cc4390a1125de1f197be905f20bc48448f98c16194c47c954a92eb09ac7e749719c8a25c4b7f497385320a7c1e249718d725c224b1c37d1b312586093802892af18ec485408fa9d6307a00ac08f0029254e0478a1892a3023cb0d400b811e002a419c08f1065209604788248013023c0044909811e242248fc08f123d20be047882e9053023c4144947a36253aa4a2cc7f252e359a1a2c3451d85250e0d0908292831994864493f8e32597249cc61329d1176e8e087d32f5a176c95d4931879e0fbc20788b70fa6612c39382712562176e2ed82fa925f18b42cb492d87de35a20c8d6bd23e6064200dc3d9003524ae21a85d3302524a693289e49247149407e492181fa5c7a487c3d52465242e1bb967a8f6f1edc3f1490585ce3f12481c8c123d60452053c4030be2029c9764901a98656d2470c7570a5253b243fc63b10fd23261f284aa90ff1d44076929723a63b8a416c3f32366577a407c52f0df2195a3f8c39106cd1f2e1f983cb236653aa20ec60b08391a362948757300d16861ed8956884314c43a69806883f14c445440e380c2038c20dc8612382106a20ed54b11f258ea20dc08f07b6184cb8b81e52aae251209fc13f2e950236046972e874b3a44b1e43a18c220ffc542963130010d0e1e791f4856f228444983ed046e0ada158c61d019e11049f2408f901e1fc4047887f0c1a0d0cb34874905610d0e43f83a10b422634316841b152a16bc40787f1011e18340e88421083e1e9c3e28a7307da10741bb88c90d7e22d40ac88a111ea0e941a145a191c2106a20ec80f08361fc42d0934c88370e8440787f1011e21fc306841b083a2b3c2d88aa9105a2aec21a82b10d1a1d2479496690dda1f2a416c87f101e1fc4047841d083e20b21d0ca9510fe18b41d048f3895e241a470c7f11cce203a46ec0e12b510e8604783cd10fe18340e88421083e503c1d0929e9193023c441c3cd2dcd20b629493ff01c248fa3f8c7f113c51a36047887f0c1a0744316868d0b791fc654a882d10fe023c30687f12229203e4078aee905b023c1e68a94901f21fc047860d0842107cade85bc8fe314c443f47e18c3e084c3f847cba46a117c03b82aa8f7b1ad47a2477da40a0bbe1b582ef06c11d7e30f87f30fe20eac39a872f067212cc97383608d23173c04e84350a7a130a33cc3cd02ce18dc76745e7880a1ef440a458d8a9e5a6a280c70d24511066b3485490c920aac48185a6811f10640478adc89730f8c06881f0876f14f4bba42078c8e09141034305959a1982047c08f136d0ac62988304802712bc0098e4908124d6a06cc4a92431032640282b0815710d429e98550a0d023e0648ae7011e032406c80ab2a9226342db8aa907ce1f542d7841b083a44a490c92ef076e02cc4f184b9218a114c25444b9884215b421a8a7515761c643048529120903665738acf0b66242a055c0ab2a922b9a055c62103aa16bca6f898d0b6e16cc5738aef1552297c56787d7225248642a48645076e181454a89e301560f241be863107e20884767845302b25432064c08f01b203244c686210b5e16dc2d98aef15522a5456784b90a9219144f1934d27fe0edcae2882c8973182c3e98421083e074c31883f111ea179c45a81a30e3d0f1e3938f66860b46bc47388dc830b102c25c40c9952a023c06c8679019258ac54340c983da0f1c0a3860b0fa616bc210841f0192074c31883f10bce23d40ac88b52242072a064d591016607b41d492410c160324ad389ef0a022382064c62d028e182c2d7818503da0ea4ac88abb2f5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28963068c14942f14c49424a098c5a488cb1e49df98e616dc58f49dd87b6277238ac71509a50ad681882b521e927761ea8b9c93b31c943948c4693af29345a649d58c620e9238ac7150789274e316963c92f31d34628459b922223fc9fe859a85e3066c17849098a5624224bac05112e9031e27980c691c30ff447042b786ea0ada346c6090d1919e61fb86788157187405546ab87c21aaa473c25b151d09763068f5a80cf019c12e459b8a5229122ccc59b0b31107e316841e8be3100c2f844e58af61392180c7d306010a4e1e58292915f0f3479a444f87e23b3a12ec6dd089d000612e8000915b0fbc1f88c4890b30ddc6e0485587de0fc462647f387de0fcc1f88c508eab182c1e78e42888f0f3c1e68c16801314c4004439987de0fcc6b2430f8c1a0f3472141198a5214b46ea40b787c208ac3f940098732111c18780b70af6046450d80090eaa18c4329891d107a35c438f8381193d1e4e39297ac8eab286c6288c4f07e618bc1e78653123a20f42098381185d00265a78b5116260fcc31798072fa2194c4888913123a46f48e0883d03ea0184004450386fa0f24ba240b7888e02dc3048d60816f1e4c187875507e218c42238653123a20f43308d350a0602da3c9c447169902de22380b702d318343048bd6816f15ec223830f0eaa0fc41cc8d73016e18c43298911122624748de8861107a07d42d48bdc816f0fc43188b4712f22bec30489d70ca65f444888913123a46f4430883d03ea46a4c008027022e01840b48035016e21622d4c3cd2352066cae7439987323584223c30f064e1d521ccc793061e1d5431886090ca6215448891bd2c4e19146a096e30f8a1d241f886310c12194c48891bd03ea056447f81d3098e146c22385a90b5a16bc2a288f507324c4a42acb4d0f270c3c3aa860901da5f423aac11918f20c3c08c862d0c12194c48e883d163e1d4eb278c348e5709f413f84d288a32da494c8daa80172154005430f9a9e378c08c86090c5a194c48891bd252e31a20d6c3fb142d013e92f804e8243591ca748ce8823304646b08119024229b43168e1f0c160f3c2cb4119824229b453581ad0af60c3c08c86090c5a58ec48e883d0e562f7c5f08451079e0fcc4eb86610826100c0c387a713b22f3a395c6090c5a58ec48991c110c22444263857b03a246a4a74812b1ae21f4cbd696e511ea1cac3bd88af12761e4a08cc60915f625e45a88b4f03a218b426387d5300e275cb1d87530eaa244448988f510c247043bf91a92f5a046439588ac835b1824316963b122223fc473891d107a06b44e9445197be39445e841ad8c1218b4b1d891111fe239c48e883d14f218243168a72824304840d6441987de5cea0d6ca6d035a358460a83cd0c1a24ba0d6c1ad14da1824316963b1226218448891b90c9a2084187841908a253a448c8d3488a35da45f04419aed22d42187c6090c5a277450441ad835a18b40248a6d1ac2277c60a41ad8c1218b4b1d891310c201240d6830f17ba591c67141ad8c1218b4b1d891111fe239c48e883d122621840248a6d14ee0c3c0d6837308320f34a74974f1a6110665e888d1179d06b6304862d2c76244447f88e7122a217448988df0c9a06b2187ca6d009218b4304963b123a20f448888ff11ce29e453b41ad8a92075c30f8a3b1d9a0a1c4a784c708161f5c323975f0f42114438c870d0e6e1fb42d785c12a4612bc13e8543085659a420c858d15e615dc3a4935302b20c3cc3381290a3606b48478a2508d2275253cc9dd234a2fd253bcb4d14e7277458449098ea22612456c8ad121129c648988612cd529bea758df891cf191cb7196bb0e92239a536cde31a9e29b43048e4b1bf129b6304862d2c761d4448888ff27fa3b8a535c647035e03d4078831311220ea40658245040529a61b783c9158d26c61e592c08207191c2a481af2b8a03d40818890824319340248a69024106be3108647035e032c54b48db8c8e236c4d880cb0182235c12282009363191c46d814f09ee091446b89b091cf038452244f58ea2239a0a7c3df029e07a2090c6470fae553431392192b8213d409084e894d3207431383e72b824bbc2744a659c42023470f4a5f8e4a34ba52ed73b1a5526c68e483b513622a5a52cc4931cdd295e2e0933894ab061c3e2841894a714e4725433f8db60cfa528c61d087e15c24cdc99b210929362db8d5894973a2c7d54a4795124002522c62d2a0929063b1960b2b2528fe2ff83c4947b191440285ac8fdb1fb439894be94771f6466d4a398c8a5b8a51bc4c109761adc9614a35965e2edc4048ca6945728ac2b84a338dda1e02517c5710ae628ae3ce8444945309f40584975a66615b43fb4717808e010c2b8454f8c16183461342bf8c3e262c3fb8717042509862a7826080cb060403242618f7e39ea12cd69f04b20984b7c4259a126096485342b385660afc1308267223d1a8635089751fa6098c8994a25a11e28941338259226d28968a2825d225d0afe15f912a9447439c85a82612145064e0c98f971f4a06a47d64a218cfa501a50ec60b0c122e02063c029018e02c250dc60b0c12358a50cc48908fa3f5a50bc0ed13b528565e491ae9423187c76a44518a92208c41087a12ebe187c32287310e6e15bc2b984af296e168c2c6845093ff20144ff47a38f4626d2507c5490b4601ec99c4a0b87da) (ReplayFast.packedGroup 6 0xcba556c2a32ebd2aa630485b30c56194448991c105ce0f74202864d1552075c4599625104659d2554c60915521b4c5564ab182aa050422a88d705552abe3ec83dd2cae09f420282e703ae22cc113822506721154b3489cd05552ab65e98447173d2aa66a8844718d52a56be48809952a00244044aa7825226446344a958c1218ac2d986511226218454a8d8490132fec6c097cb0a522022552c28111892a7e3f9866094f333fc20c8d4494cb0344b33439f94ca0e7c0048a791c5129fe326867a94f3182431585b30ca2247441e964f19b129be8dc8e6894cb0e7c304842093c322f4476963c87470f2410e976707460c1a2c3ca710ca10d061bc83408acf55e42b39128873f00242c3839f2b5e37bc2d986090a6e193c48988df2f92342c394891b2b6a5ecc6fd49918b665dfa49fd70d1221216663289911b590e7e004862f0c1214dc1cf8dea8e3f0f441bf821d05220a3c05983a30e3d0e7e2d9839e8b0f2164315858718060e9468582d91aa6242e32687630ea2293a2c3c8590b6618ac3048537073f193c4888913237223fc3ea84c70e9a481ca8a851b0b0e0e7c4784859801238a430480090c5e2fec29b83a51c96340c16c8d4a90035fd46d846a7a9ae53ac5e845a987fe3a9225aca6f1a9d1146a6b8c5e888f0fec7524121947224fc090400980122aa213dc60b309501963a696cc804f208c94d40098012109c13d80650012009c16c82f19a360f2c63c8dc10c620b461f8890a804f09ec013806500120bc4a8584471a3638843228a390f8a0b443a483cb18f214c46c9862d07e22a0c1be9291116a113c2eb88ff02b2146c2a486a6888f009c178950b04f601949358d1a85e3019413d864d10464a6c532427b80ca378a0d1c3cd0c1a18c41f881a30ca2390c1788296845353a46bf40278012019401380f92d76378c42c8417117a23b411485d50a622aba114c00900ca009c07c96bb1bc6216453b41f19226218453c40278012019401381f114fe08a454f8c7900ca18c413d8aad0c1a2fe45f78bc507e20f2c485427b922224748de883d08a22a0c553422985b231e45128aad1222244c48e91bd10c220f411491a70b522a0c5e242299a022fe41eb94e903c635fc09487a12ebe0b9c1f0832f096a08a4aae41f180ca1934bf588231c424a6c55840278c9a01943fc882118f2009c0f8891913c107c6013864d0ff2208400480652dbe09ec0f888b512222ab43068bf912322a920f8c0090c9a5b7c3fc8821004e10041ff862f237a46e40fb81f52c66200407081590f4e1d2490282c103e109ee200827b03e1009e1ff864d0ff22084317800900ca5fac5568911123a111c8de91b9107a07d4b1981590f4e2a3ca1d836d1bc6009c60a4ab1956231e4556c631155a1942558c06518f2111e48e883d122246f4032863108a2111c42c95ce955f28943294aad982a068c6f14aa980ca2dfa553cc3f253233da53fc0651c4129ee10e828e94f33054a748d928c4f1ca43134a77b01e46ba52cc3cd14b129aebb78cf480cb019432384fd001123e630486531226470447c86d31785296648e83ed06ee22fa4c2c3cf2465189e1e597c7073a29aa032c065130a2c7a168c62707ce075420486450fb21f1451c8fbf0eb20a0416889ab138e06242548a5894eb187c10985c11ca64ce24c2ca9f00ca29dc48e883d1309297659e9647161126662988652930b2cf45418b6e921f0fccb9d48c588024b520f8cef527562a3a032c9d303e2247441e964f00ca30d238fd7951cdd07c60328c688243553453a88210f2e1e741b08a38816f03cc07b802880cb18c4b1e80650c6224448de9299123a20f405b8a83153e33f205bc0650c6224448de92991b61019653b80090242019448891bd05b2469c0ac840103aa19340f887d707ce1c7c17388c5078a02dc41087c514720b444e3471f801201941f882d9123a20f4330973b19dd07c616c891d107a244c8e0864d10464a6c53f83f12e5e2972032c12103e218c4032963c816f189caa6859d016d01960048917126e193448880652a1614c46fc8a390e9226146834065a37246f41f387d7080207543fc82d92ec257fcab296331042056407087490f4e5534abc92050d76091c16092530e820bb438684a901620884032425d91f2243c67441f18c9a208c94d8df90c125902032c62100ca12a40f89667075626620d1c3cd0e3e0974ae7885f0346393a38fd1a9079a09740d495ce82432a7c090871f0c6229ecb1e4121953e048438fc62d14f22e92090c00908022a7c318871f0f8a28e4b1e8911122604848de88612cd6469c0ac82cb138d0486489891d10c220f4090966b154b0fc43308a5f95062efa090c91d107a244c4308911237a182409085a9234d1c7e0048401153e19344108a77151e0b9c48c89110e86441c38f836d29621ca452f471f923a20f45528729179a1c7c5e14aa5923a20f448991c110c26014b2395cf0da6342254fc2d900112a56ae18bfe94f718c44888a7b237a2ffcb138bf495270f2c5cc4a8f8722430c543c429150b0dfc9884a81986a08746224a7f9c62552c6964a7b9222244c8de88612532591c67e4a79874a311253bc6312c79006e3a8801a92df14dc31684c712dd2406396890094e7552c39680bb120129b648988612c8e2cf2535d64701765cc2526c3fd0faa3172522c60b1c3d)) (q (ReplayFast.packedGroup 6 0x1cdc5b68b6916021b4c4138955166a46e44ca8b1729a656c45a296ed16d526568dc82d92ace2d1239bc3f3079e03ec5be8b050c26612c59c87371632534cad88b4716f624be31a882c8e6f0f3c31e882d05b22d1a077c0ef17022da45c183a1879e46d2077c0ef16e62c345b28b9507da184437d40ef874203bc5b88b0b171a0f34a698b4f0c7220b2077c3a10c1e1c9439b80ef16011cde369895f107a1cdc5ae8b5f24ea534c5a147378da625542d4d1b92edd0e865bf83a1162e2c8c57a8b210e4a0fcc2d443a187422d9457f8b5d16c61c941ff85a98c2239721d0c5a9172a2dc4585863d079a0e8441680bb169e0b6459f45a98c1e0fdc2d486fb16e516a62d48b012a76482436945a98c1e0f3cb628792889b2e345b682f18c1e1e4a0afc22903e226f439b8081001238542d9862b0092057c6e08de3089a0344178444d86ee39bc0948cf118f1093615189be83e307c439b82290fb2020400489bd1c2a11342058649049a4d349ff8ea72e1e59dc19d89a1155a0a12226ca45132907c622682290b5201240f845a981021cdc00483730b52364c6f18f5918f116a66de8c751b1e377c0ad86310792113a226c7370452002422685a9269a59dc11493ff0c92102c39b87d9001218846e280af14ca134a0afc15f02ba316a39bc737062626f20a7d34d11aa4ffc0be84a9029e235a42cc8ed04b91cde00480811c2a16cc2af800901021cdc70a444d810200244ea89d3001202044ea825d1222244c48e91bd238220f44978369089a318c61f927505b23122226c25d1226470448891bd0102609442c82d90899275670b8ddf18ea363c30583f1093a19824e9c60b2fbe5f647ac8d94937b02040048c151c2a397c48e883d1bc6593c66241f18102002460a860d03e111361b48d008897112c226882e932b097439bc911237a1cda497cc7b304a379242cd825088e352239bcde3304a31e22d4d7eb001202040f8c1f11c2908a611488588acf183421042298e6e16cc2d482290c9a20842b34229932a16a404080090c9a208448c8a2504ba24bc9118228932b02040048ddf131a10824c2c61f0f425a622d4c009010226143058e172fd616a4a6f8d951eaa0c4c6e149858102002470a808104ba247441e89851bca593c6634985811a26122d4c081001216a430597df1c2e01960ae80648b5302042d48736930b02046f1492f9c2a097448e883d138a364a47cc83d138921660408e20845308a45fc41f183e209722d4c5a918f11cde00480811c291aae4ca98248ce30df4740442d80b258121cfc929077219c20d8c2df03610c4e46a842d01e20c4c44882210756032c25484552a2d09763158e7c81d7040490c4081873e03ac12e804901d60974040860900121aac31585b30ca2244448e91bd107a60943a946abaa16182468f8c7f08530f2c2949114849b0f8c068824c81d703ac0408009183618241a0c62b0b66194448e883d2c9e2eda0c8c62d13c103ae04080eb0012064472f891310c2247441e964f2c8e32520c8c3411a3d03ae004839f0102097421487d901d61aac0eb840b0c921cdc42c8bdd269a5c3c0c848598b6618ac16c86090ca2244c43089ed0252247441e83cd2dce35041f282e7155e1e8419747378012020421485b30c561824328891d107a593c29b8a348d5718240048081085216cc3158651123a20f4b2780eb122246f4c1282d9185d03ae30485b30c561944488891d107a245c49b88ff11260fbcb278531098e165c3a889890cae26f48d283970a3603ac34f97b7057110a629486090b3610a460d459b85b2359a12ec009073e020412e86090c5616cc3288911237a60943558c890c9a208c95087490b351aae12e862b1309161e1f7866088530f34497425d93a6247441e964f1999054e47f8988810302041cf800904ba054c21494df10b110a6681842917f60d06504964682a709742c38a950102054c30480092f9618ac3288911237a0d04394891311be2ac21a0cc3d2caa33d20a9c25d0682161c17381530d56599a2c3c0810c1200242c38bfb18ca2754681434184ba0204004834100121cdc2d986090c56194448988df156a30f447c83931d492ad63948ab1ab6a02ccb3348f9a466342239bcc651a0637b420ec63108390d0630483410c5616cc328891310c247049a28ea507261cdc8e088610c12591c0f28d092dd623e2556c0ad14c920269198d2a84bb0e7c404825d15534ffc078864908165c3c08088908853340c0248ded0c5a107212ec08110122a5412e8c691b0a182431585b30ca2245442e891311be22744468d070e521c7cada80b31cde04a4214899084bb2a5404087430c561934298825d1a122a9e39480a0952b00246f548598c12161e31585b30b0d1cdec178c0086832fec68188271bd909369a693ff067608540f441b187ea0d02040c24d073e1cdc324840b0c120024be582d9129e0e3c6f5862b0ca224546d8885d02be32d41bc81b1010225c239bc00905b2182442c85b30e6e613c63448598c1214dc42c4a658d1e59a20d6c52903591cde69c844718ad093616c8a9514ca2a540048deb07ba0e7c3ec8aa9049a1246b2b8aaf04fa0b9c3d08ab1065d09361cf8aa90c1216cc3158651122a21741ee840500121e84baf87370e621244a04818d154e54d493b9461049a4522553c7a105ce0f741b68aad154e) (q (ReplayFast.packedGroup 6 0x332c5018bb502c6161407281df01a23eb22c5c00502b24224532821d0b16332a557c6230f8603244848ea904261fda532d0b324620d9a4dfca651b3d24263978735067123c62ea863703c6306205ec84901790f9e1f393d511e1241649e8d6a91e3037470d48ef8e6a281a475c93d169523a613884191d0a5d9a462c6110a7522feb4b890881bb349406e87292b1238b244dd26b190d037606e8c83009226fc6104875af0a5d7a387d29924d6373a06ec4d50142065c06e96ab07e234946e583cb0c7659ea37ec3f112ae2fca35dc3f112ae35ea06ecd2509aa21d44f088210dfa189c35d80dd18491aee3eb81d507ce5534abc86bb0e821c3c4628d9e90eb0fc426a80a110ea349451c87490e525cec45d89370a561dca43acd250e3f0fc4b9d88b5237a588471146fd89aa028437e837d07e21c7c30894e910be46f4b1b88748e3f1bf41e484d501420df41f88413116a46f438f88758c764a6467d471f87e20f241be8413116a46f445b889d111a1ca4414871f184120a6b568caa8dfb26fc26a80a105e61bf43bdc821032e2a3a355c3f10d56388a37ec9e109aa02841be81970dfa28e43e283c905e61dea401c15905961fc23bdc2cb07220d9c0ac863b089d1bf626a80a107e20f241be8413116e22744468f5918323474394871f19951b16bb48d6e89ef200c226c8eb0a4d0f8e36295a883f35ac464140fb879e0dbc2ed95f88143028470d40d1817220a2050c0ef014207e40688df301f6555c4aa91b907c6319c31c92cf1a9a38d434a8de929ae36ba1f1c0a103f203446f980ef01f61c94307955a81f70f541ed83d91b062ff4b168d0481a302840fc877b0dfa02840fc80ef10ea034407d83f3190a308c6b683cd0e9e016c22697b9155d03461f994bb07c658b44bb80d10bda181c0f48137018e32146298c33079e1c941bd952a818f034446b84f702e2031a43ac0a10ff207e443a46fd814207e437e877b85b23464ac446fd814207e4077863d11361dec31e83f3297658b430388bf079e1c94967952b0dfa34ca45fc3f31ada334c6d0956723621a0a44dc7f910eb207c3a18d19220d20be47281c68ef70fcc3bd8611079a20b437d8d6c8ef7308c5ed83cf259d08ee061821901ae024c0e641f99be20284077823b05b208eca85882f06da2994b5c81f919061dec6cf482f8476542c61083cd00b51f9e1f991d48ef7100c482423baa9208ec06e46fd86f63272314d1e12b5618a407095a484ef184437e423b8c4e34920fcc63d18420f344168d6a81bb0374ac4411b8ea214ac26387250c1e1f4c0e9863b07f63b8ca6488e911de0e5c13a827711be47044788875113639e4a9187e703f20aec01c86ad0ef6046c11c823b105d02860508df0891b3c9445540a181de22fc0508ab509192aee15b8375156f22d49604ab58e4a38aa246c48d05b238bc41a8d6e9563208c504448d85b2208c5048c8307e212347154aaf9b9a0dd46694aad812600a2532d7b519a1028645f8d190e860282504c64908165dda45fca091c5a0b640778a4514ca35ac69f83cd13c2320c73393ff1c46038431989892d7222fc4774a6581de5ac44f08c82948b542c6104a3581da2622504c0ef137e2822512cea719052826aa48c20905320a4af441398272052401449e190fe35aa4dfc5351a4926562e193c884230cb43f4964c841f083c10888aa90270f6c1ec8af88fdf131c3a687ee90230ff43a784c70a5626523e7c52b2c2d1656409881127121b9cb0587cf0b2a571a255c3e10955149e31984c70a4e3a624cac0ed29c924be1c7825890cb0f6c67543df86ea2d820f7c129074504f61ef9649027a12a40f7470b8c1e2652351c36f05be1a8a29ac6110e5202ecb2394c71cf103be0778b8a877b0ce440a421785ce0cba077c0ef042e2dbc5bf8b3d0a6a0ef44978b4c877b14d430c87d703aa0f9c43286410d92205c78f954d0d761d04385870d077a181434785952a412196394921901663c444df453596de14d45c9926b167914d65bf885307ce2cf452e8b090e52219430880bb098e14aca5e4217aa262dbc16c80ef042e2dfc40b8535169a2e4c2a08b09079a015c4168635170d085e10b8b7e8a6b0b644f085350e0a4ed48738665022243c47d7876308e611fc87e90d921961d44a24925f0e262c924f0cb6716065e4c5bc49d5a2ba463423f8ff0937b2e4c5c384e516c1085e10b80ef07ca186491487191379274ebfe8db71da126f64de8b6e937f2d14ac48b50937b56245c946e389861b8c25d421781de0f9430c8817245255fca908217054626f41c5811128ae4c6459749bd902e24624d0c633131124be75a8b08889b131c3f740ef972203bc5b7892f16fa11344af883d24ea2d2c39b8ea7163924be4978b7e92a7045c4a9492f96de1cdc497499587de3a72497c92f079e555c4af883d24ea2d32497d4d3163d1cde1f8870081df03bc5c78b7317062e541e7955712be20f493a8b510e020fc4a698b2281df03bc39b8b8d16e2544c9358b3e8e6f03bc39b8b6d16d2544c59a954b12aa256c8dc89372a262cd4a9d8b1729a624245a2473781de03ec5be951324d62ce2077c0ef171e2dcc5c18b0d172a1b4c4af883d24ea2d44a698a1f164503be077873717022dc45858b8d07e60f34be38b3f132a2c84a6995b1169e24bc5c449958c7a20b416c8b4e8e6f) (ReplayFast.packedGroup 6 0x5864b8b97a70e361c843c68035025a0bf445580a5017e2124412891f04f208f43a582bb01ce30cc17b8b1c81332f6c94b8ba2802b028426a8099137e02f40ee8c830792105445a91bd116e1f4c0e9863b0b0a1b840fa8d25113a223439385db19a209cc00a40bd9a4a240c610409987920e741f88c431866026400e872724c500561d18291006a005405e475b81ca018420d42f798962e8cafd91e50e321e2c0b1880f18e106be36b81ae851f1f4c44582f7260e0a3a3acc50924f210fc3d4472b819238aa38fcfe91ffe119c7ef426d88ee09b2387c3ab27ed1a4e008800d03291a4608493fe8b9304149ff447788ee28644ea447788ee120c2428fda893301cc93895ee814302840cb80c910462a3a248d055209206847cb437f9fe244ec2388fe284db60dc7f740998932310a04ac099012a00a2126cda11a66360c0108c5283f30dfc1c08d82830b55acb398112819303240c2873b2ebe07e40cb977b072203240c2873b049a14f42e4424d80d209b20c2c69112321a4c41081f9032e032434884910f425d7c126815503091bf608093fe8923208434980c90d220f943eb84908d27032416c86928d7f0f3441646938d26320a348c0c905b21a4235ac72b0c091aae1e491b48d2337c40fc869101911a4e4f08e1a8d23386c6cf8d6b07de542c4628c208bcf1f343c085c30dda1afa2eac17702da08622c5c079039907e66f885d503f2028406482d91a7e1fd4410858b079a4d349ff815901c25ae46e58d6b19a20adc8eb45d9ab5250c446b4497878217ac2f4820304020ecc07a88d7092e049a0fcc5d5014203243fa81f9104117562c583cd0192320c16c83f10b1a35aa2e4c43528691636b5392968b17291406442ed85da04eca8b450f819e0bea280c09d0b9e073a259ca4d12c9126e1eb956887cf0f5c39480bb131248acaa742e1a5c260341b041dfa12e249c84941c38b86152414486450a1e14043dd879703bd058e29e85cf2ca503260648df081bb0fb41e5840f01ba22da064c0c91a4903760e8816281a3188c3d0815508824f8a064c3e72dba032416d8ea705c1032606883e701ba12cc064968703865cec45a91bd0936226a0b1c13105be058a24dc63b0e1d070e0cb96dd0386126c1458b85031e5aac1c7907489375a1c63b89571b7d070eb4381972dba5aac1c5840f116a46f424d858b18a6070c619458b832e0e2cb5588291b3e070e098821d0386413a24dd6dd0dfa2e8a064c4b301a20f9c06e80c90cf61dea24cc21d186503260648e1b19060a2c38f40c999065b742c5849b032e0fc42078499116a191451c87c5237a1d643ad863b0a9207dc0fa8a7501c20564add92490191162e20097bb182631dc6c8813107e20df4330853b116a22dc2ea91bd02c607d4b1082dd02b2384c322929b14721f142a48a3d14ae62da259c9051905126e1be8d9e8933320c3558d9e86cb314c7478d9686c74bfcaa9850c85df14bc75640c9881203241d586b506d624241b140c988123d1406482ef250107e6b588b8a81a30f9cb6e82e101a228940fc4363acb61d7c3f0879d0eb612ca183c6490e5e1cd4484849b2c3a0d843f4940883f303445c581f91a7e320c9ff80e12e7622d44498306850b1cbc142430ba712179a183cd3f131e35aa17dc5090a161104267802881a303441f396dd05c346d471641dfae7e27d2068c0d101420f9c48281df05170a2c39787350a0212bc3cc858c8517188cc08965b140e1e7c3ad850e83bf5b740ef83f12f06103c45a88b7237a21846108b8b0c8a170c2a482e10252078c2ea81f502b20a2a170c5490c4615cc52887970a010a2e99d87bb0a020a263ce89b483bf188c51c87c50eb21d6c0ef82e7045612643c487350a01077e1f8973b116a46f42c283f12e7622d48de80e11e9e28e43ad87590f8a4a6c322863b03ea1524109815914ea16b4a0492490f7a14020b1c89d10c2078c0ef830706121764145828905f503461f396dd01a25ae41f8816284db1c1485c40d181a202841f396dd080a09b41f082e705c20db434997370f3224141b080c91d520d8c124818c85c30f841f8840f116a46f4170863b03ea05645c58eb30b921e7c06442e1916a46f41f888eb070a0b840ac863b03e90b8617383e1080a5d0cb88800d06c909b64df863b07e20f9cb6e840f2d820fc448283e72dba103c45a91bd0b0a22ec443830b1b3e03840ac80a1075a0eac2028b8b19a20874170826d046a1ad41b582d70ebe1f0c3ac821286170fc41f396dd081e22d48de858501c20c2c6cf45858c7607da185c15907e20f9cb6e840f1176221c050890517161014668821d1e8a0b8413682350efa032631180c91d520ce2170c6f50d2201a2068c3f107ce5b7406882e12e7607cc09483f1116a22dc8de886111e207d40a68b8485c30344bc180d107ce0fc4b6e8163881e058c45a41c3a96642220b1d1bd1b96595471140d187e20f9cb6e80d107c2058c4df840e82c703441f089bf07ce5b7409480d107c222dc430888d113a22d48de83f111e207dc0fa8d9f0fbe018456d8e23184233440b180e503be08741d180b9060e0c2c391882505c224ec3c740d187e25cec068814d171503464df83e72dba028445b88b5237a0fc4094886111e207dc0fa8905171652cc6cf886102522abc002858b038606fc068821d2122161471140d180c2)))) (q (q (ReplayFast.packedGroup 6 0x16c46ec44a38a5a16c4327444b87fa081a1d3c4c72b7a15f428d439fa38221841ed96192e2e1f9405981290e3229820d4c5af1241006e0d4801b1a690e5e220843f11e506a600d890b096206a40248be8835306a448581378c9a2ac2063c515297625dc09b85ed018d06a600d81a902be2d620d4c01b03520e5c02484b117d10e5e1cb81a900360e7c30583cf05f90e7e4538bea872f006c1cb8b5907de18b428f8d98872f006c5ac81a907de006c52a8da50dee0dcc6c6862d0b6e0c3a0d4c01b035208a45ac42078c5e1d3c394955e835306a400d82072b062fa2103c3ef040e0e5c5ad8d9d1b5218ac2d9868a872f18bc3e594eb12d625b4476883d072e0e7c43383131b0e5b9c673439f97d62f942d988a2872f2bf44338b30840f06bc5f441a980360f341f78b590352369a0a7c0f52ec905263ec864703ae053cbaf84ef1f41006e00d8207029202041d082e502d2359c6b08bdd1a8218ac1f68529302902065a680811ac1052646d81490011081e00d8e77040e2f74172860d1a8218b41f683438a6260520f8cd731ace13946a041498bb2399c0ba8365012e05242d78d7317ba07c40e342079cee006c5ee801b040e2d346b38e5f123a20f4b278c9e860318342108d74840f006c10381870c1a2d346a08a59235d081ead883cd30720d0c103830086870d0c8d481292e9a275a1a1c60d0b79081e48e883d040d0c0630687da840f2744209414f87c2192420587d903ae1e84baf8f451f42053cb9f86c50e5e133c0aa8599095e081a0a7c623029d0b9620182e7070a3f120f8c36d0ce5006e1f785850816192400d804903e25ac49ff934d2e1e0384078815902d604e41e08097141218b416d8219044a4464108836d088227c42989815182a2fd45db896f056e0e5c55b42e3afe618b41f78bcb1366306c5fa82710ea214c44c794c91132225c44985e30bca132426588e312660e9c29186570ee60b8c172869f089507c600d804907de07c400489f102be2dfc5848b870a6e1aea0f8c01b0ee2006c02497f306022f2c20c87510a6222ec49b8874829f1e84baf854909fe252200dc64d1562193400d8823254207c43a48b9116fe14dc1a1401b80360f7420587d903ae193441192a12c3a1b9c1cf80fda542192420587d903ae1c6a00dc64d10464a84b0e80fd0012006c0a7898281fb39dc25183ef0c16445c07e862d0a4a4a4238dcfa1099a2902251d11707de128c613401b83e21c6c00d8b0a8e3728741f783cd082a22dc8e0871b0f26612c59c471b97023abc59f401b80362be221cc53d01ea235c06784388dc31c4c65e40fd81fa1b843168e7707de445c6138b091836182c56b46e181fa0fbc46d9117184e182c316929f0b5e1b1207ec71b0c5a1b8430685af306a5c7c20c80fd117a389c42c8b90830f102cb5d8a390f8a061c4e6471b8d8a16bc31686e187de0a52362c6490fb2075c7d084cf099a15243d184af120e283c73881550561161653f85848d7718acc0a428d87960a322d6c15f1729023e353808e8b0b193426ec81f0ec61d448864277879a183413b8e5d09ba4a4228fc5b3052912c61e68300894718342514207840e09142d6855111ad125e047899d18210e868f495610196030424b43658bb205242ec8175012e0722180c60d05f906a63ab860d0c5e5464ba28f2103523f2217ec62d05f314c42cb42f78c9a5c7c2e990f885eb0dd43f342958c1a3d8a04cc3d107f60262126c6130fa60f4405d824d2a9625544ae88ab10760be2148c3fb2a210a3eac88147105d09e630e851e84e712c417680ce849b1cb405d82952a9508f604b81bf12c108d698a836283f3423caa98a2c81574d7433e9216802b00546f840a5a6f6249a050c435014a4a7200ac0150142368c06483a11b41028600a81f905b234cc05586910ea24ffc070934d02b217240648da10142219c5f3861307de329493a8e5d116a1c6444982b7286a0aec6bd941f046a5ac41c88e4483f302ac06480151b420f3c0508ced05b6329411e88c117ce1b2c5ab8ea703f2016c6d1423d92aa46e475397691b45038e1f89275116a22dc8de81f701c607d2055c9bf015506c61f880e78c26612a055c015019202ac67682d9049902ae00a8c5307e203246d083cf082222d444991b90142240c5f3962b16ae54ec05583650d76368c6998efd0f8a200c51c40bd8e1e4f52055c0ed131d005600a872a814b133428497490155005605080a510ce26fc0508015014a0b6420b88b5116e228443080e7047a0fcc1f780bc81cf0f2449c80e7269a056434885c90c92102c3ec82d903ae2f6c5da861d03622fcc0c1817d0616143c39982a7053a0a8cb8383c5007a0d1c7dc423d802a029416c80c9047a207c3b197a8847b105c45a80a105b24d34348815917165ac40b593ff11ae038411e83530e32036a11ecbdb176a0adc5f941dd881619249a686912e1e05ac17d40e780b6309205ecd3f16965ac46b740a5802a02941bd837d05b603e45969782814b005405080c9014a02f43658ea7103e430c1898386817b34943d78c20814b105c45a91b9014a02f449888a72ed234a205ec8a70d89029669289310f5e2f6a04cc2710e4e1f4c14782f50602525200ac01505b25a8c00a80a105b2219c1e48415116e470445d893710c222d444991bd050e1f4c26a97bb0dc2026430995fb23ca) (ReplayFast.packedGroup 6 0x1ccc0438651107e244c42788611cfe1d7a117d03b06460c541e2949102260b1422c910d0a32438a0f0d05f218644441968779124a507485790d3270a0c0c23490e2807f0bcc27f82d9007d052612489c681a3218431692be807f00fc068814902be28740f0862b0346244c48e91c1107a08bc12586cd15062cfc3c98b3884970524068815f143a00fc0f081a3122647044308a5d062d08be58c8b212a962c420f0c15f001217645bd8b3b083a2e220d1c62b13310526a6f80d10292057c2be862b03460db40c18417117a23b438d41a385ce26120c1c15f16dd0526068815f001200fca6f857d02922c7c265983507e22c24be38b7e8293057c35d857d0c562c7c3288911123a46f441e86e72caa1b12068c2f309fe03440f082f70e0a44040a485af2fd218743908549030653647db909b277a0c320a4c0d103c20bcc27f870522020bdc77a8ef71cee00fc87c861d123215240d181831f6e0444085814914ce430c84d838f061a0b9c3ff867524a60c6c2bb41a39ce6068c4ae88ed13d21df20c1cef504d6098c13490c3215e426c163818283471ccc65e874b276a068c646841f196d078639f80d1807e0bcc27f864d1cee034420082e71042208c1f0975f0f423d1414589850c5a1cbc48482e106da5f34940818d0be617d4124851f138e0564212822f065e04a48a494a700f61bcc382853d0f1202cc0f082eb049639d2175c651052e244c48a839307e2218442e81e317f6264458041e183c218345cb824b8a62292a0f0c65112262474430883d03c2105c5cf40d185e613fc062803f0c9a2084411840907c25d7c3d08f4505161cbc170818f05d20e3c4c283b905d6063406885d3121a00a407b971c81a3031429e824b01ee040406880288497031404a853d05ae044c12580ce818b0a0407984cf018a02c23c4c53d25391e0660e965517ed1df62f287da8ee319f433f88ee8e9730dc1b48c2c8d7718343048b048b5b5ff44e98db71992323a2bec15f00121a2c2be8b070a0b189c59d431796722e044608b0484cf11bc8be418385823c120a4c26704d6426c7db810b14cd04de0a48136807f0bcc27f80f929be1d2c48c803f0d7618ac17984ff05b25d5c2d641558d4250ac18b403f85e613fc203803f03fd05061eb860d03c500fe3a586bb0af60bcc27f864d123200fc0c1817d05b2033c395845502aa11040a084378a7a0bda0a0c1410ba64f9a01fc61d0e961aec2bd82f309fe101c19d838f23920bdc86185f508c210d429e929d0a0a434c08596091f6e426c132803e8283050403d84368ebf40ec7db8059272a407a2d6c15f0ebe204c2d6475f82be28742988653122647042d69557083e2ce22d6c15f143a16b42108b708e970bcc27f80f927fe4f12399cbb9083e2ea21cbc54903ae187451d84cd072d1aee3a586bb0e661d2c326882305ee1cfe29e86b38a6243ba21bc435253a142491a84cd0cfa1cfa0a0c4350e564a7428484cd12fe5d2439f97330cfa1acc0aa8141086e1154b7a474b85e6109c27f473385e613fc396cea714fd1cae14093d28e431524bad4493892607a238dd63d16fd06a638d87210a4a18ac2bd8651172206a458447218c56194c38dc60b17211b9e58b965516b91b3659a8b71115214dc73b8b688d8b2a0c59946bb82be2e1a34fc09715591a2e0af8b7a835b18240d64657829a170c77445e58c1618345d342958c5a0a522f1c7cb19150a5694f8295152517660af8b1a823703b408d457d82be2daa27fc4ff0b0a15f22c6c3cd07f616322c2c32705b915f616e84ff29be2ffc28ac60d142913fe00d82dd29be31a42588ba488731b3445e42dd810234d2142c5b10c1614e40a2864f127e33720a2c60b06d214e4a7d4081828a182c0408197003631343188a431a9e0fc41e7984b1eba338c8d381f72c5a2f7413f8861116e287a13fc06112a6078a108c60d2c810516040801b04fe31340a28d711ace16c46ac966d076235841088d40828b006c6268d71010205143188d4f07e20a545ee42118c1214dc108427f9ae22844040c0811a6908460b3886a81572094a2140818036020473b8d4f0a6231340558ea115f502ae0d18bdc803702ac00d8d4e83371a24bb940ab8156006c6c24149933606940cf904a826f3e7c7e9819b1f3502ae00d858501564d349ff80f10782025c20586492e1e04e40b582e5129e569c326813707ba0864112911904fe052410896cf01fa0a147de8cb4850b10f42644137a7fe102c07082e507421f640eb80ad026e0f841e282dd030f341c3168bff1b6209c41eb85310ea207441fa8514815b4ffc324840b2cde02b48d5966882930f74411827e8157161400d80aa81fb1924205936509fe59a2055cb6f015603f41ee864d04fe208c3b8815e81572dbc0a4815f27fe03c49a6864908161f640eb80ab07c2061cbaf82851f7d02ae0af934d27fe193441192a10afa02ac0be843905ed061e31183e12e1e075c19d8dc52d1a268a0a4c187001219340a488230af903f632680fd0011148e291891281fb1dc441180fc8b331be43ba457d8c92102c3ec81d72542587438d89828a47187443091c12e2e58648f295fb025202cc3c587190a1617ec30e892b0aed147e2d7973d2e3d1456a6485e3112913feb83937c89df14e4454427f8816075c950961d2c161b9c13f8928899716cc5b744c99bd6)) (q (ReplayFast.packedGroup 6 0x346c6b0827107250bae34a82eb19f90c5e2aa831717962f7414a8bf4862f1a545fa42079bf208d431581f1011e374cad5869511aa05cc07882ed046200a404b85b903920db42d7830f0ffa0fbc1cc891322ea33920f8c08f058e15540db81f1040e37ac0b0c2c7005e36640b08d1e840f0fe41398bc71822081c5ec41f1836e0b1c0f88dee858f56a407a80f104620b1a139c427183507c60db8333011e00bc0f8827311a222dc45e886111da46a409482c70c5a58f470c42c782ea170c36f83b084e715540eb8c1f1856191cad381750b861524ad483b10fae187c52b83a90c0a03c42f395970fed06de04782c7062e09cc30694d712d220e44b2862b0632346c0db8ce28633006c30681d111be29346b08529098e02ec39484e684e70b1c139802f1d4605646c282df25e20dc465a43178aaa09cc5ff42c79bf209ce2728272850b0f2c171427387da023c01782351c42369c18c8d2c846b155461441618c1a07441fc862f06de0c5c35193a52c6e0d840598d5d0ca603e4043816083e3006c2138d9c836f1d5c4cf85290c560e9a0c8c19111a1023e01786cb036e006c11a8363011e359c7148dc702c7306c68f81d1058d023e017823506c607c40db801b0d96058c3e6808f04e653ac4b291c106d233f2139c7df0c9a1ec440c87632345058e365802f036e006c11a81f1011e18b46e983d50c161f4c16f83f5185234b40e882712f5622c4489895f0fca1f8c38c878b02c6128c707408f87aa35cc0478d4107aa535c315860b12ca47048f287e50f161c640b18727050a3382047c62b0af6182c047896512d6470447687e50fc61c643c5816309462f5211ac61d23c256ac46a81730bea03c413982ed046a00a411880972f3507c60f883371c4e0d8e32381750b8615242d29323076228ccb9f4337805e06dc0f88d7100361b2c7188c271ba207441fe87d505be535c4b297ab1a5507c60f8802f036e242a0f8c02f036e1f5c30e86cb03ae193441081f10772191cad381750b8615242d293231f420ea4376833683e315ec0f841b78c3a13f47518087018a0e7c2fa817102d60f040db80cf08820d8c02a43b997b235a42b38d4a876315241f1439f89fa3a8c06285f302e205ac13c43938c5237021b0c3f309d5023e04786a717b10c5e31795a707d60ecc0ba95a90c1a222418781290b5e55b418b81c88637535c8d888d086330dbcb1b4317812e235a18ac36f17e90c3613883f504990b8e1b787e685a756acad880e11bbe23846a542c7896653aa14ac2710c510a369c482d285170b8c5ee427f94d6342a13dc14d0a01092e349982b247a037a124d22524fe12fa119c3d9046500be179802f09fd059e20c8e85051900be0b3803f005e588c5d2803f2c46059c017860d04fe092413d83850cae322463f88270c5631e412589130ffa0c6432985af124631ca13dc24904fe09ec3068167005e317c64483ed309509fe017803f0762059c62f827b14225d7c48c87a107c2187c3eb860d2c4605343268821061a16bc14a427b82ce0c5a124c1670515078e43083b882cf00fcb1181e30762153c01f81e3070a05340b3962307e20ec4124827b2e7622dc8e082c70b5e309c35896a484f71f740b3424997960b1488b83f10c620bcc01f814d032e09ec32885af2d4a1e2c69587e3049214644aa427b858a445c1f886311222244c8de8861234e07dc13f8d2a83c7059c1f883f7007e588c18a81e32e7622d48de87dd04f61e020f1c16705e600fcb118315222e0fc41fb8631032e0b14695839303c6469c0fb85af04922f2c13fca2704fd0c560b383f107ee00fcb11814d0c9a1f5c30f83e10f422464baf8821061a16bc0f184392e75078e31881e306361942186c4090aea15cca0e86bd0be617fc2a597e5065e0d8440a868f0f0e1d042b080c5121a03dc4d441e3922246f41864167807e588c3188167076227dc4cc803f02ce0ec418a8d0682cf00fcb118bff0c1a00fc1fb8d072c4618c44cc8911237a059c5f6965517f5059e4898861122246f431882f3007e065c1eb81e503c602e405a839f03ee07d40308117026a21444128a6302ce2a2a1fbc03f2c4628441fb841d080d14661dc8e4e849300fc0a6886110d222dc4af866f1e6e0db4124441d87e25cec45e88ed0a9e46ba203c2c51a5646bc48e883d143d0fde01f96231422341c6fb836912ba23b44fb863113310ee68de87d303a607dc107827e873f0fdc6d843939eba34aa191c653063718345e54317805e31a2186c30d19f90c5648991c106d237da186d6551a3d0c0e3138c78852b00bc1f6829485ef14dc72642eb874a3702170c60d2c8237e2163c3cb26250b16305860d1799092e8e0839f0f16092a145c02f18890996194804b03c1092e8f29833173109263c596a4845f059c22741f383e6291c7e941f383e65db489241f384ca2a2489541e185ce551409c81db154900be01f802f010f3a8c27e85f501f2025c2bc83c0805f3a9c326867b007e3a8c04381b5037a1a5475384072b4e1f3400284fd0bee17a42f980f903ae0abc0cb864d103a3edc81d905f00b200bc2b98311063e0c6c92990af15421b6c9c78240810f1cb401f91e3007e3a9c326881d1f6e03e481d805921861a5420395a70f9a001427e85f70c5a3a8c1d081f303ae0abc0cb85af036e417c01781e1045e426c1328e73192a) (q (ReplayFast.packedGroup 6 0x4d468d802f263a18c4404407f84ee00ae005802b00fe002c015816f02f212a4ac8407f828e170c2a481ed26fe072c0e483ab0182024c11e402b80fe00ac3048428805700ac03f81350016051c9bf80b30172322203fc0b51c2a04d41e580b5001600ac017862b00fe22b463c8d93045e3704030814707964dfc05988e50952024c14781c906da16bc7218a1b1ce608740b3407f8016051c9bf80cb03da00bc01580b5026a31e431583cb0c9a1d0c411910710de08bc0a0806111ca12a405b8093048e0724387807f0b9e4c7a0a0c41f1b8504d6aa4800a822f0dec1d140b99202552a05ad62b0015020e1ff83fb1aa501860b682ec803b217c430801d304100d61398d4e803b46f48dc882a801700d400e800b00c22f0c28a8cde80c300d400e800b127a353a01ac035003a18c4005806101063404538963c810718c41d28de280c3002c6838061006a0074318800b05c2020c29888a91bed020e2d7860d0386132421a853d235e244c430814105be60c2030c061006a183400e86310ca2244c430800b2cd501860058d0700c200d4306801d0c62194448991c100160da40178df70a62070c6c28deb0c1a18c4328891310c20504094983101660a5426a860d0c6219444898861028260c405a80b9122e24dc46c8dd9152232d422486f90eee122c2478723010610cc4a888cc80c3002c00e82e1006b002c5ff401d849a002e00e800b0fba00d41938bbc806b24f45ee400b803a002c3ee8631005e00d45e28bbf030e58f201ac631150622f4476963d1829002e00e87dd003a00bc0058035058a2efc0c391ae806b2a0c45b91c106d2309a005c01d001600bc5df81870c6214c4191400b805e002c00e8be9006a01840e18c1a80c32a0c45a91b92a7630a201aca83117a23b401785b1181646bc298853d308e39d200ec01d03f200ac4fd80351889007600e81f904ee00ac181401d801600ac0fc8277003a04d41f68061022e16c40b08f4f18bd058631684ef1901045e3068116826b07e4306802b00c2070c63f85b1022f0b4c8d7406187e607e410d802b02c20dec61c401d8c1a1274b9d400b803a00bc08b800b0c1a18240308be28017002c08bc1f9005608d201ac02b123a20f420c8c4c803b0074005860d006a01860c3855e806b00bc21c8a5e801718c4328891d107a244c43083f1052e567c0cb8a8303e201840178a5f141a46a4c008035022e04d4051800a803b14c4145801c85bf04a405993e6803b195400e82d39226218401581f923526004639812901660a562e783b6803b14b400e428b8c1a07e213bc02b1889007632a891d107a00ac10d801d186909ce1fd80ed0a5a276a126c02b18d108be1b7822e83df0dec0f7423598f20bdc622421b805600bc62a4187923a20f40c341f980562e920f8c3c9262506de10e81f8830f0f249d94173887a15d4a60805482c71f44b344119ad9648da047c2df06de4bc2015c02b011e3a9cb5882c70aaa046469e8bf1096236b208cc08f00563a9c9ff80e1058e155408c8e151a3e18b460d83e71acd04660478ea700360b7c08c41618c1a29da08cc08f08161924b8793ff01e208c49a683c1012e05ac067844100aa086c01580e11d4e5ac416385551a3e18b460d8d6702c2061a015c555011e5ac401581630056023c75396b11a8100ae0478ea70aaa0b1c9ff80f1269a0f04015801b01c25ac408c82df030e0fd4315828b0c1a0d0a08cc555058e023c75393ff01e24d341e081190056006c07096b119c6353c1f6836f051658dc6b04119811e5ac475381190aaa35040b1cbf5096236c20b0c3ef0c1a187447498150e32149428741458b62051208cc555058e023cb588ea708161924b8793ff01c24d340b5801b01e20f04118811905be061c2aa82c7011e5ac4753840b0c925c3c9ff80e1269a05ac00d80f1078208c46a781198c5600ac1f6836f05161834468830f117a16bc47689cb0561023e1638555011e07c40b0811902c605cc00d82d31b7a372467c8bf11ace07441fe824c82e71a546e34163823205840f8808f058e15540b195ab0d2a23540b9862d01e224b417682310052025c2dc81c906da16bc3aa41639b7a33e44138bf0823305840f8808f0c5608d41398163036e56ac46a817301e20bb41188029012e07242d785cf0232246c6834163811e05840b182731bf237046a482951a0109ce11a81630c5605840f8808f04e60fcc13b831884e735cc710870b1a5908d60b083170469058e0b081f1011e1a540b18dc1036f29cc67e41638d2a05842aa8bf482c307c404782c70aaa06dc0b0801b04e60bac0b18d6685d707446918e19061a35a2139cbc7092e2f620b0c1b7058e37ac2aa82c7036e09cc04781611c510936138824c840f3054aa58bca83e3023c16381f1040e0bac19b836105a70b4c6f743619b7a372467c844b1a790cde34a8dac85d7023c2aa82c7040e26340f8802f1326371cad5869511aa05cc31680f1125a0bb41188029012e16e40e4836d0b5e390a103c1f1011e18ac10382eb066e18341b083632b5623540b980f105da08c40148097039216bc2e781190c9e24448dc94eb1a9d0d8e6e08cfd089635021b0c6951b610cde175820703e2023c2aa833706c22f0c14a8bd286c32f445e0844b17dd0cde34a8bec85d7081c31581f1011e0fcc18b82eb06325f1c3468ce28633) (ReplayFast.packedGroup 6 0x2e1a119c60d03ff16f4ae1402f805e107c67741eb8a5a27ba0d4c00b1721028629e80a083074c54a5981ea82db28d48e9829082ab09dc6fc4151a52e35020a7c69313c505160b693ec826b1ceca1a40cb806a032c00d8b5905b200ba065c009011e229c169808f1d4e060c11a408f828a00d42bd814f001204d47328ea302b213f42fa80c50c9a1f7c40f886701a60bcc18988910f120544047961100f2032c1c381551655051609a814f00124f541d488670af600d40a286d70a4a14f40ff815903520c4c04741a98c16032c3a28232829f04d43ef857b001200d43268819086e06a209ac009026a229c01a8135172203e6004857b006a03e42d784cb2e3e2c2429e860d235e244c43091a9023320344c040f9806a2dbc2bd8009006a1934584860d0ffa244c48e8861107a2604c2088d1016604a40c180f9055603145b08307029e11540be84410562046429e85d2830700d42588b4c826b002401a8135006a060c1268b92830700d40c18b70849b19344108009006a1fd459e8b6f161214c42c14235806a2c22117d5830011078e5d28f5917fd06b647c8bfe835315ec00480350c9a2c2429181a88347002401a8b0917222c7c4c381a8830700d45c9800916120fcc5c881dd0351051600493d5075a0ea473280d30af61b5c9e981ff022658440218454826b560c4338313028903f601a8b90801300d40c180fd001200d401f815f026a2d4c3048429034504d601a815f16fe00d40af82350c12192c00440fd801200d401f815f01fa0b740d68b5281fb00240af803501fa0c9c5a340fd87920024318815f006a18241628b4c801300d40f180fd026a00d4004815f1d4e0c4c4de413584aa03f609a80fc83470b645984135806a057c09a8b69152a2c0431583a505b22cd209ac0350012057c16c8135160e1414126413585b204d401a815f16fd04d601a8135045e057c53681a281fb057c01a80fd02be0afc169c03516dd0b1629b8596857f00d4117803502be18b411a8b4d0792165a142c40306750956be482da828b05145ca41e382be2c7a047cb4116762cd40478b32828b2cfc5b1828516e104d60af8b0881fb07e400d8b14810326ec6a983f51b6500d600582d9028a00d43068a15028a00d43ee8d4e806b0514005803505e6020409a84b118d100d600580fd03c600d412a8c69196a5ac44a786910a6236c41c4823706e244ba12ac4b1028907761e989132f16247201ac00b01fa078c01a8c4d27fe5ac407880f503b9078e01a809d028a1934410876304aa078c6fc8c69096a32d43ab89690a624a2480289370eea042413595ab071245320f1c14507a618b40f142558c5a18346b98d4f07e60d0a0f1c1450c1a0be20eec231071214020c8ca151aa505061e095ee806b002c16c803481d3078c45b4035806a05146ac84b11bb100d600582d90069036e40289f4806b036c0a2860d006a051406d85391d41036e07481450c1a193406d8d4f18d22ac49ff8e670282038431684c91bc613d43ed40db81d2051400580db0962313207ec13518a9036e32693ff269a399c3c296b101e20f0406d852d0a8603f44f540dba7fe03c49a683c115621cec34880da82d307b43fb40e980160b64074814502d237742588d5a82d303a40a2862f1ab21afc6ec40e980160b6407441078c3e15cc4ba856e81d3051412a81450c1a041c0748a531a9d03a6317860d079a05a40748a5305b903a629680e8820f041c0a2860d0322294c180853903b9041e0a2810704ab37e42588d72820f002c32688210fea051430681070a62095472582dc84ab18bc30683d32c8205a6634882d1899041e3268821028a18340838a53001604d40a281691ac1041e0058135020e1aca0c8c62f028a18346a784fb058e1322074c3d304a9039628b80e901ca23d441985890efe151a083d5b12b56292408390e31f6e11a423990d321f2497c2b28563262d05a6306853302d237e40c88dd282d318bc3298911123a46e441e84b511a2294c6a0416197ba20446144145828a490400541538bae09ca0a2cbff028a002c16c832717b9051616981530c1605842f297eb17be0b140a2416182c2054c30482d3057e2e840b482c58a624ffc3a880e10a410afe0a08ba482c3054c30481611829054e15f83c905a6054c162864d15620b820a9c2bf05be0b9416983c905c24ffcb5880e102a50b9615f82d307920b840a08c1485c30bf45cd42df857e0b4c1e482c58c5a14c4210859717c10afe16282be85a70b6400542c580160b642c242bf801604d45d241538c5a0c541e48bdd2582054c45a41e1870a0782158c61d05f50a5e30e850e851f18cc177428b87e20f0a13bc57b100109ce31d8ae8838700340e1424d80121a2a123c5af08ed08f60258972846b14c4077408387e2020a117c15f0d7508a634a82e48437065c01f41f985e613fa040c2f3010107c60cb822882bf065c0af41ed8fae1fb20eec60d0b4107661f282be839707644d541c380220ac20c3d34d0b01059e25284ec82c3002c9e287f4828b2f7c3a885310c9a207c6158763251253ac29e8969181a24dc2cc8bb88283002c39d80d50c461fd432681dd104104d616c801a819718ac0a240b98ea225e205ac21d0df2424a03fd4b3282a073a015cc8b08a231fa005c02b1a0e00ac05a800b0c9a55246f18743154d00ae03f802b016a))))) (q (q (q (ReplayFast.packedGroup 6 0x359c5348dc6827f1fe43b183f3027e054e3a69515089225a48c588390f62149c6e0413f863636e208cccef0012032408c853f2afe1aac696412d886a59c43f4856e823300240648119025a34b4099c0090192534c40b8a08825b53dc68f831b19f9046608c800901921734a908d2c8233311400480c90b9a04642a08d1b0c7a074c1f987d51a3e2f2c308874d2a2a14ac26390e52d9a047e2bf896482330fcc68d8d1f1a221d34226951481fb09b412380fd13aa11ec8b040fd890e456a072c0091c1103462e8824281970024668408f80123492046c0091905012641a8c78807f00246b5403580121e52017c7270e4a340200ec0091be1006e08f9822801738ac004c02f0016007408c860d0012006c01a89590a621d3421088cf1aed00d6005803502321834004803f0b6610846c0403f8232002c317801b05b200fc30680090ca2247441e890f1b0900fe08c860d001210846744035803a00d4004801b0196109c5aa401d803a002462a401d8016084408c400b807e002600e800b0ace002200ec00b0c1a07fc169400b801200745ff83f3009255ec4e24009811e0024046860d07a603440ad95c30262218c44f813f06fa14ec1cd83090f16002cc0d973f1c51034601a800b0b662e4a047c035011e0dcc07e408f80360344317811903a218341e986511222244c4309841026604b407295c3006a002c58f808f12b22dac4cb867281cb46e48de87d507fe57fcbb095652c66083c07241218426502208cc0350c9a01240058821151d012601a804881a30234306815b01a2570a07ec00b0c9a5df2046c01d02bd012600e8b08807f002c6d3401d8016007410d864d0ef50076117815b006a2dbc0468b908037012408c801d003600fc07e89c5116e2184ae18bdd001604640f8864d0ec6054c090800b023207c4024801d035e35a2090c00b0ec604640f8864d0242054eac1881f2e29048608c800b03e2012400e801b1aa6177c48e883d10ce23441898a78823300d408c403f809200fa08cc049169903f60248d4e81f322149d6404981f2012400e801b01fa068ca7581ad12d903f6005876301f207c4024864d2b06207c55c40f9803a006c02480f9023200d43178b090c1a03f44cc411987fa00d4580875729d6002430692852a32259452985250b5e21845b38119308103f61e483fd251d03e607e8049006a002443394eb140a03e207ec049006a0024ac1886716e21f2c59f40498016056c00e801b009204fc2c388b710c2570c61440498016056c0f8864d2b06137200ec01d189a03f400e812100920ff400e800b0172285a07ec1f9003a31540a980490c5e00740c8800929d614c44b588ed0caa16cc2db8c6501fa31820d1d5c314de217a0c8c7570a05054e01a801d163d0126024801d8322054c16e8631034606a4306801d2b8506a60d4815317b906a60a9819103460b743188009001606a40ee80fd03c60f2454f837d117a5d14476800b0e8a16dc2af41e3801218c40d481dd01fa351c29885b709c1077616e800b1a960f241be87472e8906a62988e6c8347054c01a8b4c832300d40a9800b16a20b740c8823317c106460a9800b006a2d4416e80091aa63d6454f8d69117a23b407e85311d72356a0adc03502b5057e0058c2882a71a64193815281fb034c29e80fc82a7002c3a881910a62054a0adc00b172504fe0058df8824318345d240498016322a01fcd730017002c017c035007d002e024800b05b204fa005c00b005e3692024c15b009214c401a800b17d218343168653123a20f434b84168093002c0248c55027e0b6401a815b0016193431883f119de2d64541834b0a6222d445d8d7d237a24dcb1081211b31056e0058d84827f002c0fc801b18aa04fc0058584827f002c0fc8d8481f3107c59a400b801603e40d4837d02b6068c298823302be105c45e88ed2c3e195460d85af027d068e07c81a906fa0f240ad81a30c5a105c45b88bd10c223b4ae18ba518360b4422786450a622fd40ac86550f8a16bc99c41a982b603e41198bfe83473d940f140f980160bcc01a8b6f02b62c243068a770fba0dcc58f80f90469056e0049583001504fe32481d70fb215247d08289099a133c25783972cd2215cc2a86e9042503f63c484cf027d002e07e800b0352068a07ec00b01fa0f540d1864d03ba056c0f583f107da009c62f41eb82be034c1be83d50c1618940cb8413060a22dc45e8719238223b43f1862d0f161d5432985af0a4a142c2fd81eb2e7e277a0f5c645089e05642d387c10f761d620adc60b02be193463480271b623ce40ad984f10da21ac2d785b7238214943db8dd883bb002c07e83d503ba0df4316980f0c16057c0cb825d1146194c63f85af2e3e1494ae788b723821eda0eec60b1bd631a42238d4f05b2107c68340fd8016068c07e8c890353229c0af40fd801637dc1e4864d0c623d6416880fd1c4d04feba685c1086a04fc04a84530441068e0ee800b034606a41be819705e61934013838b1046430a0eec00b034606a40ee8233183507763058f65068106a60af8bff1eca37ac37b81eb1bb1068e005864d1bee153c6138f650a76389c1f680fd804e3742005c00b01fa219c00440fd806a03f4305800916de068c5c38b090dee2dd4316852d0ca6261c0ee8b1f07da29545b041a38196068a005c00b0352107c59e423594aa) (ReplayFast.packedGroup 6 0x69c87a9369219e1aa4356910300d64422116c25b21564dc4187903721ea1c1424f81e98a264372091d0eb0d724d5c855825f024642f417994712d0a20c4116941f20b60d14284829f034e04c40f490f5045e172c60241238d72065c12f90bd28e2416c0d3819921ea41fc38190dd0dba4da4867812300e62802091d685203651c482d86b91dca136c21788c3257257942bd81230dfe4d4434480052d6e442418f95cd071a5dac14c834d15e50c3e0d581a1217a49fc83f414988021f1c0a4430d8a7e0a5a004c0092d450c2600497888193002406440ef801203ba183c0090b7501a60048068860b0024bdd430380123462180c0092f010bfe00496e085fb0024b5c42fb80122c7217cc00918950bde0048d6c85df002470e42ed8012308a175c0091b990b960048dce85c7002470142e18012306216fc0091bd10b760048e2485a7002463842d180122e8a162c00918ed0afe0048c66856300245b642af80122a32155c0091be50a460048de0851b00246eb428b80122e3a144c009171909e60048d2684ef0024682426d8012280a12ec009193909560048c92849b00246194247801232ca121c00919a509060048bfc846b0024612423380123022117c009182508860048cd4843f00245da421b8012330a109c0091abd08460048bda841700246a641ff801232120fcc0091c1507c60048df483d7002471741e7801234a20f1c009154507760048d5683a356440a380610b9a0304472869f0391071e0a681ad8f4215ca0d4c7a1020d068e7db894321f1064632086150cd505b6224852f22f1059e83c987921a9058e31d816c82c31f04b6a41198012308207dd04f0d5e42fc2b1819703264c3c02393308063002485b8fa520ea07340d080ee805b396c9248fa52172122485b84812162396cb7f802d01f640a2016d6ff213a3e9485c8489216e12048588487216a396c018802d110100c6368805d1d8a3b1c1209479055e42f437493790ec6115c3b0800d0c8a19fc0b3402d9d8a3b1c425925b005a42240188119041642ec14384f92bba1af42ce87410aba0034386845c805b6184a0e925f201a0a1c26a802d0f59046610f810f201903ee84e83310dda61e42b2800520ea0d9c2ee81c7164d031604c801c817718dc07140b58c2e216a04cc015009303140d680c501320122056cc7f183606c47134099850e0fa40568641013203ec05a8c890c261c9c46080bb02c231e205dc95d1076256c44783cb01765f0c0f382ff052502d614381b1023214fc37297c50e0a335c05a8e0c8233387c1458cd681f736940d88c54815b53dca69934d015a05ac08c409997d2309c04c8bdd29a62e941f887270c820f2c0b08c150c1e058ca9540998e4e0fbc13880fb0bb62fd445b94f713622e940e98098818b012406280d1a4d638a2062c0490796031425b94f729a6034430c8a9d0322068c6d38dd311a235cc1388e0f03a222d4a6a876324a21d442248f5283470744a6994f7034618d418d94d329ee282c6a095df12da20f43418cac834718d450583cb1a6a35f4138874f2bbe28c43f38969066a53d20c8c3cb18522fa41718bf481a3056c062c049034606440628c5519160fcc61a837b2b0103161e581a924d610c46e980c50a6a3882062c3f1018a03443418cd881a314fc31b88b5116e46f4430965f03ea03840ac85cd12f6018406885f3012609e20d4d26b1b4d064642a81a918aa322c62686350322577a0d4c04924d624f46b941a398522fa41f9958102c70dec5db4119a7fe102c3ec81d702c5034654c81128093002408c80d1009238a460d8e271c4619040d18c7f29a6359c41a897b0a7e38520d1c0091c46389c30981d10c82173430a897b0a4a14fc70a863b03450126024801580120052024c1190092057c0ad4163851a058a0afc6430d2225ea0adc81b2c71012608c80d1009234ac7188c890c8206a44bd853f10fe387a024c11901a2056c309815f0c8201240d7853f05b2311468d83f10df506be320897a809325ec292853f035e012462641af8c26074431b85cd0c2a16346b081a38da61c94263895d0d3a54bc41d842b0a8a5384b8b415f991634b4575863701c6068a0adcbcb185219040ad8c2712f614fc0af41618a7e25ea08fc617134d03a61f88613079a4af422780e91169034608c811f01a2306c0b08e2681a3046408f87f9103603440b08d2b0c6a0f2441681a985b235c20b0c3f32f1a5da2068c0091796309c61080d129a63ac45ee815f906a3052068c3c901a2056e16c8bdc81a300245d28c210c6a0abc9678c1501a2056c0af411f801204643fc881b17d236646d28d9f023e3154a698eb11a6a20d46c9411f8c6a296c67780e302c1046608c811f0352369c00480c9035b1734a9041a9823e2fa46cc83cd0c6a20b40b0c2d91a69047e00480c90c32047c2e695332a4238847148161191621fc0d1c2d91ae505861e494f705b22a74c1c8dd31ae6383c1b7875108225ad4293413fa52e35ca08fc009019204fc2e69533023e31fc70a88110b35047e00480c90b9a54cc1e481a305b2074c31a83f30ff21f543b18161105a35843a69515098e1844b66811f21e9068e1f99515032325b441e8683186905860b08c1482bf20b46ac415b97ba559c3a780ed12d220e4147413f80121fe406494f70f9a186454e82d9096e1734a999251027e)) (q (ReplayFast.packedGroup 6 0x5541d08229221a05f416c830882fb05ac064874d05ca07ac11081e703e20fb41ba890282d71d3411a415f88920b820aac05b002904f638f813d08ea11a48b4413da30a12048aa40c59d4e016c06240c78a5e23f201ac05b006a3a9c062c0c9156100d606c805b019200d471a81752b520f8c40f83090ec603d40788551233a1a7c014900513c611fc8b9403581b2016c064881f006a031406386cb021b0c0c3a185430a5e464a01ac05b0192207c11480690f9a00d438291a080b7173406c810302be016c3a8815f29a61d8c08687052331043625b815f021a4944321830d29a61d8c3829185022211cc7ff4133900205546f7410d8b8e0ada040c5cd02be534c081875129ee020406c82371bf103666ec80d901ca043409e81332afe14fc077413d821a039408183ef01b24ffc070864308165c3c9a6817d02fe186ca89813d23fa627496088b51126061c0b5829709524b220c3c98f166d05fe07291f101b205f4081934d02b24ffc0708db9157632f20bec10d01ca040c1f780d927fe0384a7b8b7706262c0c10c8209166d0436086831301b2039408684e3269a05f408183ef27fe0384321840b2e1e1d4460583cd0432105445a88b7112647049808d13106a57ec1478d0c821b36e41bb80d908160394a69864303ae0cd4072810307de03649ff80e11c1a0f3c3a892c1116a224c9808d112a26043460540d99bb20cc4707817f01b22dd46dc83771c0a1f9c1ca978681b306a40728dd91c1e061c0b582c7096e036460583cd02fe381417a8cbc82ff061c0ba8b7501ca0b1c30c818702fe0d046ec8e0f0662040c4a383368683570427443379b72220c60542c781ca206c75882c6866303940818dd907de534c20192ed0e8a038419883371a2a4c0444b88bb08310cde6ec80e529a61d1419895130432303a198c0e508064bb407083310205061e70780e50206190c6ec8201030e0384198d76912d225b444b883d231d0c3633688430ccd0adead483e30bd6042497441a981ca53dc6dc410d81ca534c0d487630e8a04320d4c10901e203d40708219079a039408183ef269a056418686131c6649d472e96ef116a22dc392878b10c25c5c0948331056e32e40d48ca0866303c407a8db51af206a60d480b4861b36ec55d8cbe8433039420192ed02120cdc07294f72b6223543218403040605f4198830d04324bb4078845502b203841e6810307de075c11183430b5e105445a88b911fe21741a086712ebe36321a1c0e107de1854111866b082a22d447f834103da154c2ab8105054601521a0ce07134237fa19bc0e50c86100c101833125da03c422a853f088204d4706430d96ee03bc39d830c8663039446a86430806080c0be92ed01e21154a7b810316ea184c1f78e3324ea3974b7788b70e321c943c588612e2e04a419882e707ba270a198c30d1b110b1e08182c70c720cc46ed8dd50e4a1f3a198cdfd020620d470642c79bba380441a8e10852f12dc321861b0bfa050c46b8a96846f53dc6d880b51bc613dc6f595a901c21fba02dd4f700b61be465a8cad19b214bcbb4954712da1c6441e88d1194e5d7c66c8103103608dc7588cc4846f5da44b488390ea20fbc29388350fde2374667405b9bb2534c3a294f7020632f41f78e0f1b7253ac1ba823712d2016c44b89ac851f1c6418641678a5e479a0a9c44902da14fc33280ef0b6a45fa081c16729a62114081853f0ec635cc6ac852f13f9040e16381670206534c6b9815301de2114a69976912d220e44b388370c721d346b38d590a5e16d4224828f0a3603842f08f2f27b1059ea69829702ce353a14bc15329a62d320b3c10302cd06a61ee80d52e66110422a89a926ce0caa0b3c84529a606a46b38d59102e35c432186330c2a4d340ac93ff0fb2075c23085b5089214bc14b85910b1e1e9c2a296690c0a02bc29f816701690a5e1e794d30c8618549ff80e108165c3c47b88fb238220e4178851d1ac213142eb853f14260a5c3f241a98c861854348866a820706a49a693ff01e209140eb864329a656c420583350c2a4c9c2a485bf02061c5c29285410a7e28ec3c284c509a6168c33f92151ae22f746ac8d610d9e10ac2d641a9a9a6353c0a981a90dde03ba0d4c5bf29a656c4c1c80b5066e351469d93270a92040c31c87ef0a822fd419880e1118a350c10281a91a610cde05a94d32b6260e49938541066e359430a854902062f844418627118a184445b8ce51a6e21941ee81a91ae90cde993833729a6040c5ee4337910616a445a43358c32205c2ca9520858f534c6a74153908a0cd40af84b729ee534c321897b058e14fc3e6876324a235cc6b38d4107f2054a19ac84529a63562198d76912ca4704178896d107a0f3c41695b129a634ec44182c701dd0c9e1f896a72cbd0c8e0648743103e0c0c883426585ce0994a9a431fade2162c465431b83c2503218cd1c32bf50c5e64d854104b90c564ec8c3f0e4e31ea187ce951c76066475541a5a1763ec40d2905885c7096c56542978e320a5a119c31f072108be85582631f6507e6064882283c70bb411796950df507760ff82bf058a5a5439280091cb902ee0fc823305a6078c171828d01760772136c0cd3059048e1e7952a81c7032440f823f043e091c126826d04860974110863d01c501ae875822d212e1ae409193572156097c85e947120b6) (q (ReplayFast.packedGroup 6 0x934123825d0b1a087a008c09705b20a1c00885c30b9e173403487050192005441183dd2c5a006c2e680c90b9e170c01a80bb007e1d4480085cd0b9e170c8cf93cf0d3646242b1815f08de53fc1e6877505fa5a5c960401b84160a3416f87510892467c9e79188802300440a680150c2a006ca999574809f27043a88d52803700440a68147002a006c0da814b0276032c027809918d200440a68147002a006c0da814b0276032c027807b01ae0b6404c80e301d220446fc40e98132378a071c6412a4237dc78b897b02fa149437c8de30e4a0c644d2811b173d035e0088147029a013c04c82d91a9d032e46b93d8818b1d440b6407b85b20202027c011003606d40a680150c2a0b64a67863f0a9254342d386ed07121e447a787bf06920d3c0b88763103607643018af2803700440a680150c2a051c09d814b012e0b640e68159009e02649938549047605d406b817902f6149429f8541021209f4127870514521ee47dc807b003630c465c94cb062d006e2b68705029a16b4927819b2a42006a040ccc5186a21fc64f407b898a6154a5c842b055a0f9466b8cc50d9e2eda027c011029a005402788450101013e008814d002a0b640a38097039a05640278df72a6654846f18df91a9e204463440559baa351c0b18c6080370f943eb86150276052c0a684610e0a25d42d694ab00f6035c0bd86d509e6076c3cb801a809f005430a87df260a14fc02787df260a14946a78de30ea2532c4ee91f48023025c0e780970392031430a861f002a208c1c280cb0c3a18842f685e90022025c16c82872aaa015451480f102124e4c066843b01d2130422f8107054649bc72480e2820f43bc880876f220d03a69a8936d132903362ba86e324f6130a02ac0c50c2a00541c2861d0c42004402a82d9020d032e0628615002a0bcc30e86210022015404b819705b2030c0e781c907820e1407440c58022015404b819705b212e406280d5054a030c14d81cf03920f042ea80cb002a0bcc07440cb9e2e17cc2fb85f90c8215cc20683c506220e22062c01100aa025c16c80c5108a150478b81cf03924c9c08985f902824e4c13e8423069a2bcc98240c5819a004414a84b900aa025c16c801504f607241c280c50196604c2b9854d020e005c51480f10329041e00a82f3032e0f0407440cb8192005441182d904f60e14aaa83dd012e1e6ca3f81070282044c06584a7047d041e00b801f04fa065415688d71442041a062c015002209ec1c2809703920f7406480cd08760a5402a82d906ca152406b857303b609f4a3f8311055a03149ce86450819041e28880b081d303240b581dd0c7603a4148887f041503a600482fd01d2078a066c5710be6004478b80c9002a208c2ba8055012e09ec0e4824928fe2a840654055812e0b64007800d019a10f413680150c2a15040bb4011812e0b640928107001a03340aa81cf0392056c00887d707ca5484382876302fe015422181af0242093c1c48a110f9a5d7c92897cd0de6262a090c35102f60d5492886f3024106be1f28731135d0486090818c82ff5f6ca0f8299071215c41a3834d147d05de9748e4082b714fc0e140c5854e1cf2008c155024a0044027d2e90d22056a008c09702aa049408380cd001a003c25c82d901fe044c29f8011018a507c02785710f065672062c00d001e03fc089853f0392073c02a842b02ee15cc0bf8707018905fe0bd8388818b1a4c04c83511bee05f43898cb1175a1c9406241778a921a4c04c870506a21c4c65a4011801a003c07f81c9039e00441ee8225070a1c140ca824f299e18fc2a4881b0f22036c0b882ad273a3b6476e8ec11d2a38ec4e792a482e30efc35a415581920552092c61f0c2a0552083c107024a05563828154824b04942f986410ae615c436084450a7e03547858f5f0cd90496a9e82c9012e25ec3828109021e54f40e484b90bf617fc0928549145252ac01483c102ee01e40bf83dd02e105fe04b81c9024a25ec08781090bf628a401481770712073a0b8c791039e0db4bed8171055a5f942ac85ad0e2632ec6188caf195219e45d74171a66616b43704107812e0b640648705039e0724a9095330ec628bc2f985fb024a152c2a4897b2956043c0848a29005205dc03c87cd07121bcc4c5975e812f024c04b809d0222042c082816702e218641f285cd12f6062ca9985f31452041c1188a2a82e3059c088817f103605c20d4c5ed11a5062e2f693de830f2724ab8403d807a55520bfc167022206ba0becdd514fa31846a3811b195d05c62e6866c82cf0274382816682d707fc177887f05ed059e064809d02ab208c0349100821b185432087d926f2493c51c86870f82072cb34818b011103162638878810f561c73b80ee80db03240054041802a032401a80d900820c2416c881f021a39dc0b5806d055609e493581ea80db184c3a6828b0442079c0f88381078d01060208763149d01060208a4e80b7207c886404185b23a8c27e859f0bea17a490880c9103e00d406c921700b601b4a66809f008e010428685430a5e3aea02dcea309fa167c064881f006a0364a66869b283a016c7f985250a8639dc165823f0486087c8f3825480b7109c2e9403581b2016c0648035018a055411483a102fa1d243b182d9010e3a8c0b881bd103e53347d186a10486087c0b3825482fb031402d80c9103e) (ReplayFast.packedGroup 6 0x2a1c2ee40538aa6158c2b2801f264e185405780370032544c00882d901aa10fc8ff8113016a19ac0c88053071e04da05ac30f0cb6206c3c88605136e133cafe80b5071e17740a5815b196902d62028339138e1fc2057c01f006e006400882d925ba15942e58705264e063c21280af0ac6497c222804b07222a1c0be40af81aa12640894053815e0a8c02940af80a60a84a98925e80a71c140258391150e07cc0bb404b87ba085a00fc03700320044087853f0a82007c332804b0b7e10940af8a8e8097007c32c85410a7e158c32f8665021e044401b80190022159492f855300960a9c35e8175065a0cbc173838e80971e4409b81711e7e0e4200fc53f0a82497c08781110032544c008804b02760144a5b855b088a185433f81a30cba1e440b882ad075e0f743028157003e134a025c53f0a82497c08880370032004416c804b088a19f435b96b30e260202025c00d00a21094996819306aa471ca6789f9021a0e4440d8f5f2ebd00de00881d70c8600dc08781090a7e1504976820124be066420193330c2a003c19d85bf0a92533c0f6939c806f014c01b804b0c86075c00880c3071e0e442f8840307ba0b9c02888b3065e134c05787d90ab102be01b80c3015d014e01b80c300a61bf4057c0af0189014e0618037016a031402980af8c86075c30a85630aa619ac40d83e502d1014e00895130032041406280f5018600dc025864303ae0b643ec957f0aca172c30a85bf0ac6154c38287852fda19ac3028a8709a602bc343870d04a606947dc815300a604c45d88bb9175a20d45d540c58c86088a05ac64302264ffc05a82008187190c007801f018603c4065811327fe02d696e830c806f10fc06a8643016a076c08980f1002200dc104838e806f0044a8980b503ce1594abf80d50c86076c75893690096006416c80c5271220140de8fb9050e05fc54387a5024e419c8038f9920ca41ac83690610d4a00dc243820d1e5905fe2b1832c818b079c9a6840b0c2e1f6406a8643016a076c08980f51d624da402580192a26004416c96691e7a27fc22f825706723ee4c4b8dc509e20694b268a8700a6172c0a9813117662eac0628bae82a7328c65091470ed6054a093cca702622eda029d0670ed241a2025c64303ae012c1508299053e014ca0f861525d2076c08980f101ea235c4d181fb05d1006600880ef01aa185c29f801900960a8c14c829f27761f24a1a850b2a62014ca0f85fb0c0606a40bf81db022603d446b89a91346102c0fd8127064a066a0bfc01101de185c29f801905464c9c06a850b0352180c14c817f008608cc0cdd1ff103505fe00880ef0a7e185c06a80190546142c0d494350f92072c16c80112a2603bc29f861701aa0064151850b035e05fca1a87c926d2180ca0f829903fa06140cd84ad2dfd066e00882a301de50d406a953105b2507c14c850b0c0607f40c2829f0ac6159419583b312e21b0c0ee8b7480330044077853f01aa07649f080190b961c1200cc01101de035429f81d9256e50d414e81350c2e141c0d4881b0032010e1c781fd0721006600880ef0a7e185c06a81d90a0e06a409a82d92a264f84267943503c6206c0bf82a7053a4adc0ce82190336010c11081570b9600640e0422185b207f4112419b81de14fc30b85070352206c0bf85f50bf608840cd940d044b061412c419b8f4a066c185825104b1088674380ee8433044cafe8fb8837761e40dd80c683e3003492880c7020a4bb4142820083c70044077853f03b2185c06a8507035217d409a93e1033a078c40d840b0b925c242e580d930f2031a0ecc01101de14fc06a81d90c8602d40ed81131d620b640f181fb01e24da459781e703e2082622085f083e35dc449741e7816a072c75841e381aa4d34101881b0e7606620edc10525ba08020ecc01101de07649b481b483b3067400880ef0a7e0354a8982d903b2076c3ec864102fe24bc185840503c6044c7dc8e3f07220b9c0fe89b904fa1f0caf7836a83c700440ec81db01de14fc0da82d92a2605fc49781050ac616fc2b2903d04b258341c897e503f9077622493b50a5e45da0edd51300220b640bf801101de07640ed8011036a0e3c0e582b283b7004407781db2a7a072c4f941db802203bc29f80d52a620044077873b054e0764a8982d9036a206c0bf82b30722158c17387aa83b30044077853f0c2e0354a8982d9030a076433685ef035227cc28585f9053a0a9c2d5817f03e6011c25693bc83b30b6400880ef01aa14fc0c281bd1e7a06740da865b0386072e40d856323fd070e20283bc837b0b549ee8112836b14fc30b9533260906be5b58b1b160e16345a4419d802203bc29f80d50d0219f439c875883330ea4b68417f961e2bdc592858d165105f635e8565034a42e43b790b482ef00b407141758b960e440778565088a2a1c2ee85bf084905b621281ba82c71dbc3b490ea82bf0f742b195dd0aca497cb3f415b87020de46d84155a0ea539cb7f414b87020ddc65641418f9a04cc0024045808a08f209dc491027606640d3907a82773eb40ce8f9c824b1b0430041218e9a1d446b2411b8df20202083c47d08fe3ffa074cd55004237fa071ccbb195e33046188baf193618dc35f40d79f5e439c23d90ca812f37dc04b8c68817705f46fb4097952232d46a7811b1bc501ee0348705220100fe08d82908037)))) (q (q (ReplayFast.packedGroup 6 0x1ae488193570d522a6c85540138002000c292957f0c821f6400c82d9050e004c23c802300a6031478b808a818b3b9429282d91f6608bc057826b212e42f41508299053e16ac0c2402388f21494abf82d90de2008c045c0d900d5008e29286f508f21bc406282d92d4255fc071926f004603640454023804613641508fb104d24252071c0d5037a020a062c2d92d4255fc00f810b0b924f7402f806b0106022e02a80ba8107007c0089435256e0a74151804304b101ae6578c9b197e00846184033803e0b647a3803280bb007c02c82d9022603540404059820a12f426186e90b8a4e82025c01102160a6c15093191d7e010a009c0010006190400f90cf1e2e004a01bc299008500cea1a8cc480271494abf87d9003e544c16c801300663e9c01b8caf175e326c65f83ef0ede184c72e403385b25a84292810b020a172402f902b006650d47a385132189004e243846d1f4e4efc8624003800219043ec801f05b2000c76590cf218e5a8408881090a7e150434889271f4e40ac8658037009612244f290c912824f3c2c9865f2b8e004a025c059006500de765826904d6098c84590b100d6427a001c001003e0b6401b96a1009655fc02e846100064b0c873405d85b25a8402e892721cd0176001848108ce3eac9df90d480070b64b50828700ba404c0de80392146017ca3188c7119a213442380bf0006028c81781051f56098c045405f89aa49bc1a2405d850e042c15081011f56423c8178269085901560748c6c80970b6401b93892d4200043ec8111021e042429f85410d22249c02580551bfa00dc29f854100021a443ec82d92d424e240888927021e0424025805500ba0164134826b04c6017c8048e6320164034035c299053e16aca8e405f8a82135c63982731ab1017616c96a1124e042408781111f263e5401984df1f620a8c77d871300b30c5c43f8c3080ab12044f3847d1c764f3c3748fad30d61c440c6404b924e3ebc80b903300aa11fc4f3804b21e101564938faf00b20a1c01984df21f60a8c77d81df0e265812025c5bf279d00de00082d921d6044408781090a7e15043488fb3203640dc01b84810e0a43f201bc059050e00cc26f91030546425cb02825b04d242ac43d90fc806735540768c6c8003007c00c82d90ec600042fa86430096017402f8fb3010600cc87585410cb2031487a8159006e06ac02a8d551c021d946364033803e0004041804b00ba0b643b180190c7e190c7d980332a260a1c292847b0196425c15082a30226440c0b190fd221a01ac769865b0976038a065c47b1e8602be116826921f9020e02582d90ec6020c875809f89b2136c88182a92035020e00c80010c7e190c02e804b0bf217dc16c87630022043c32c901b018a025426f818f068e440c1a6894a80bf14fc08f405d80960b643b1828700a5012e16c8763003e433a01dc4db11cd00de3828107027a11647fc84812331000616c8763003e006414390cf1dca00dc00090bd009643ac08881090a8202547d9903730f2016486e8469007642acaaa807906ae0d6c93e823d26320172025d0bd1dca0b64143804b1f6611ec01d90ab2892555403c835706b649f486e823d2632017c02ed605212d00ee019828700ba097c04596051082425c91382a10546406c1ae9102800300dc00f82d90ec6433c00c8011050e0004875803b0097042c082804a80770b643b180110032007c01b800121d63b9c77290cf1f660e441c793a9068e0d348558f0d2686017484b82e3203500063b18111021215047d980830076433c87a81a708fe416c92290ab07220e3c38282f3063a0ccc87e8001212d020e9dc92ec806f007c16c8763219e0064143907f010600dc85e4083833e019e7d980538222042c08290eb0097406c81b803909b6028c05f884d118e31bc87e938703d100de16c8763003200dc08880c500771994886403785b21d8c83f830d221a0b643b190eb003e00441c7881b07224c9c86787a107ca3b9c77282872212180435682a9053a0a8c80d92fb0b56425c00290ab00760cfc86e8fb309424f5a00fc04b006e007c111403780a6014400f804b006e0064a89801105b217dc2fc86410c7e2aac033809f06da21f405780c501721d1c0419621237a22d420b804e818b43d47d981a120fd02be008818f042a0d349c6409f80ce0b64555863f0c82014c025801f006e0064a89809f012a02e43a3815d1f3a41ec0d59074813f0144008818f042a4c342b6811307ba0b9c1508328812b43d485e81ab1f65019e02581b500a64fd4085801f0096062c0828a290c7e00dca5382d9155617a400c8011260a0f944ba809505d20e4454390b521721db485e4053803e012c00c801100a604140338391150e088c31f86c3016901c62f5942880cf007c025806680a7007c02580190022014c033c615044617cc0d6930480a70e440c9404b8b9602bc00f803700320044029810b020a011c2b193bd0c2a4c9c2b28067071e0e4402582a30532497c28598110c0606a4021881a80cf1c142b28047013e01c42b1806707ba54d4062815b1446055485c90b308da3162062c0b50187052c65a40b5a16a42cc289902880cf1c14023809f00e2507c543903d016a42d485c90b3213a03ec83a846d00ce21da05ac70504b1014e0578019002218542b285630aa6014c92f80b5071e012c1c840b5afda) (ReplayFast.packedGroup 6 0x582032c4ab019100b6016981080bf0ddc06e405d9bd6034468f40238512008c121405baa1e49d202cc00105b5015638a860480a7073c0c980ee809737ac63480651bf101168da8c8a808703f4261801280834ccc0928444807f00fc0ad83df16dd00fe0618b2e807b021400940038982000c009403b8b5a004a01cc3ef0832592c4c74037a4a64812009c0131c1e00dc6ec401381b200ec6ec80391c1a000468880131bfa183c63983f1309500ee0098dfd18e6039440b8e0d0e6e376201ccc73002637f407280391a222324204887f1ab100e60728c730c820f2c07294d112322dd46c6837d1d1e533c70240139bb2004c06c8c728027039429f932701ca00e401b8e0f0a7e55fc0098e0c8073039429f8e772c5636345ba93271eb2381201bc0d918e61a646ac82d924d63442019c5f50cd1004e06c8001002631cc01b83f10fbe00cc5e5984b0e02181c5728c04806706c40194037980e06c468740338c6e0fc40e983cf0fa60c9c20a88b5116e46f4107886103ea58640b280a30835004e63983cf07e22dd420a88b5237a60947024011a9a6006a004c63d0695000e00180110012004c7f240318a7e14242b287c8805b18640644027804e325c66340278e4e1c94648402385560e0400d81ff0c76105c1a588b505d646f48dc98252a760b7401381ea8043081c613401f8e6a1a1200dc00105b6006c0368ea7003a007c30987af30960c0434a82fe803f0074143801f1d4e49ac11a401f9d4e13f419185f50082034c3c4401b8002023a00ccefb0dd61d84388850a802700442368ff48023000c004848308d63f9a004c487090a099a001c37f22761224239917680030b6400080c900060c240084003802600240eb8001002a0f7406482d90dfa4ffc20580e101e203d4022849300060974121821f24ea0fbc3a88613116a3974449871904de0af2009c00903ae000400a80c905b2082c123875100224ffc20580f101ea011400140118ec6016a004c0010192004416c82870026135406a88670036002415882af0556082c15f82412aa21d44076929707b6184c13a886d10e2218444b81e52e2e0aec097812b047202aa004c01b001200640ff82f705120bb494b8381079a3d4200cc00900360c1400c82fb05f20b441c092750ea20d4c45788b711761c643c58861126e5c5c0949759086a0b4c297859880330f3c3e98a1f116a22dc8de820f0c7600840fb81f50eb60842009c0c901de004c00f80190702093412e887f0435007e064816a803300241e7840f116e470400f801905f1007e17880210425004e0098246803320d41624013855e0aac105803f057d000e2e486fd0d2207e495096a1037a4b0c11f4001803e1c14378801f0e0a004c00182d90032000402780b90fe600b402b80810e8e0e04019401f8026000c16c8019003e0004011804f01721fcc0168081070200c43a280570e8e00ceb1091bd116a105a018c1210236439c86580d709b6042c80b402d8026007c08f8135103606a2011c6f10046004cabf864100060b640088019003e00043a4802d006e00cc0188381012d00ce01680370046041408580132afe000c16c80110032007c05d8381006500de011810b0c82004c16c801f00021d2479e943501061ce40e19672806701541a2829d01362884021845b016900c601887d907220e3c1738a39080a0c2c9eb881507761f0c021823d13720a74363402d802655fc00182d9000201ac01680810046042c32080130022006400f80010e923cf4a1a92b70e720a740e18043029600c685a90b908f242c2016c7511931008e009957f0c82000c16c801f00021d24011802d01aa047c08984cf01fe01dc25e80c700d500b6000874905b2004c320802300060202011c01105b2008c025818502261014b8188148027000c16c80110032007c00087490222043c29f85410e0a004c0408641004600b48989318805b190401187d905320a7c0168ef9007a00c42028359102900c6320815b00de1994018402d87225804021831d061d008e38996ff05460a641c8838f0086089cb6b81c280271c143a289e5289204840408713010a0a8c7d38f9309be3ec2001c2d9002200640008003022204242a0869125da1d14382804f08060e3c0a5802c8007190c16c80110032007c0008003009e008c1008203020204142018013071e06140a582a3201a42c485a8fa5213a00ec84440238006190c18680231e2e61e2011c64300060c3416c8001009e004400c801f108a1d1438281bb03e256c41c7814b0ced004e000801f05b250d41a281208007190c0eb82d90022007c000874927fe102c2e4934d2cd255fc039825708be211438280c701161c4c4b882991e0a0e42000c0010c82007c00c801105b2000c00980530046016401b90fd00721ae484b80af1f6600cc0828a0080733b94b8483b5080a010c0ad90bc806f1494abf801105b20a1cb5092c31dba038c93790fb09b2012c0de901700720d74463884d017e028c81981050e2600dcb7f4059a19e432cb5092c280a7118402990cf014a432a029c46108f6118c01996a100a6249c7d74053924e4efc86c4033a1fa3ecc9c390dc8047004c0018001003e00cc01190ce80670b64292957f0116007cb5092c300b24ffc819805d0216017c019851321b1008e001801300320a1c87e8067013e0a1c06590970546)) (q (ReplayFast.packedGroup 6 0x38da00ec00f001603bc00080470072044402c80230e860074a0e87670f220e243828049004e3afc38982cb0582016c87c80370176438a02dc65d1036473440a937706be0722024c705005b01247d880bf21b5007600080390e8604441c48705003a009c071929329563eec389402381de003c023800b0072044400880012a4200b403387050f9a016c011406787120f840a7804080b7016c0338069013e032c8a8406980d23f92033c0b9017e02ac7ec405b80b6019c7fa80a51fb5019e18380af22c1016e8a9917d00263f9a011c023230e3fac0659156805b52ac22b81c90b3a00b41c440499ffa465c05d9182807300e40054047801e03bc0058541007318540058071071201bc98240338b9a002a00ec01d1fee3f740638ffc803b00748b1809f22cd00760658013232d003e077800f003a002c2e6809d0e0a0164049811102160414019800a806b4944071403380e2062c2b4925101c6007e1188046803b002c07785cd01de003c00e80ef028e014a00ec00b039a0044029811d032a01e403980010496044c2a087052dfe002c8f180491969003e00580ef000218fc2e3805900d601fc04685410222043c0848705039a05e40b7801f001e0a0406c85fb0066134403a80391f720b5c1d48409239a52b402086d500b61fa400e401f82de05e42e3870500fe00a401a801f24923ee466c8cb524d6325200fc5c70e0a007a01ac5c700a605e40b78029028604a4382807f2a42019c18f8fb900690236993800a80d703bc02c800b0b8e50c403581050216044434f818b0ad101ae00585c723c500765d88bcb003a562c5dd405b8e0a4a8c0464039859a036c4fa83830eb900d60138bb70e3a335a012c0011a0d00765fc8bad0e520092008c00b006a00442e480950f0a4ffc070957f003a01ac00080391a561d44062805b21aa02fc7d540a79a36387c0738c14809f0bc46954011809e00443b1803501860256422800a809f1d44035403580d61d44005864302124724201853f0a8200d49ec80110d221d8c088806b012a013a016c321005902567d9809521ba4924c3c9255056a027c87e4095817616fc87a404fa9560cec7d990dd017e02bc87e93f3219d00760058643002200745ff80b50a8214fc08881090d2200d43b1804f27b208148e48403012a52ac19d800b02661f340539003231601040579170812b002c32180b50212472420183eb0a7e150401a80ef0d22004402787630222149400e8bff00d6000405394cf0cca030438c975f07160252060c773126624d48dc8893111a09fc13883d709360ae46f3833d1b55029e00080a6816b002c42280c0814f60146fb80b5014d030600880c10ec6013c061c0c521d503060058845001655fc6fb8001003a2ffcc02806b01821d4405340c18e4e341a053c613018a471200ecaa9001600743da881b2b82486407580a701824f641228140816b00040178df681470e443828fd080cb3ebc0328fac811f434c87c80131f6d023680a900f018e405a03dc07b011a432c05190d8811b030c05a90c4810b173c0b9407ba1aa431c05590e680ef1a0c45b888d113a045a034cfd5018e3f9a032c0c71f4d00de7fd900101723fb2011c023017202948b54023a33602ac8b2401f81c601444be401d8016186c321810f02122a5a00dc6412a7900560058001002a0f84364801b2f262e4a00dc00100221004032801b0ee20f843eb82e7003a243c45a91bd2372007cbb095ff2c6655940ac80e10f4e1d2440580371d5206342ff822b1cf5007e1e68044803b0044200806519160f341f893b3116a46f4b1083f10802019431d81f502b238a40a4975f0f42098400f401baf2634b200ac3e10fae185c29f82e7070a01dc0f080852922507428385090fd206a2005c01529be0324000801b001600740a680d70192208c03d80690b9e10d429e80cc803b008c047808d003901a6181975280170324411800b05fe430a005c001002a537c13d80c9003601a40058df704ee090439380c50631002e047800b011b04640d8808c80bf205c320800113e631f4271805f174a311429a8c7880bf31f406e83f10c8231f440b89f30002186433480e500be2f2c68d8ce30c22102403280ed19de14ec077405f8002205c32089f30c3219a463e80e52fe603a460a8d61081201946c980ed01de0df402f8e8f1b824a6c70a40ed8b8e0122074c619102e19043348c7d13e60004bf9853517ba10240328be90b9a533c07786d91835039649e887f1a3503760008d0717fe55fc29f85351bc5035e06e809d02ce07140df811100e2035c02340dd81ba027438240dd81ba02740e293d701c7038c86c90f1014a432a071c0e30172031c86240e3a1ae02ac8644047808e185416440dd838a06e404e8167022218fc03888a5012d00ce2f6803281b302dc2b440d782ce071404981b9037e54f42f9853f0c2e4c1406a80cf2fc64fb41c440d58a7e19b4a9e85f30c2e1f243f48572802711fc00940d18df2004a065c4810025031e23e8012818b14bc00940c388f2004a05fc475002502ee2398012817311c400940b588da004a057c469002502ae2338012814b119400940a388c6004a04fc4890025026e14381b6812f171c0c3408b87a229ea042c3850635020e1f995808103065c5434077870a0992037c61f038d01b60cb8a8480d7040c00d40678c8a) (q (ReplayFast.packedGroup 6 0x58fc61d401f8016006440b8c29000249ac5e5400f80060e040074019a99e002a004c5bf0015001665a8003000a006400f8cad0012336200fc011186900660008c950032001400780110016007c01183c70c1e00843778c78804700140088c8900430f2c00780032b9e18ec45a91bd253232b200cc00d199900160068ccd00320ccc00580212536205c3e28a390e92004442a800f000200146268c451912039c3858931174a31e473b8c54800b003c20b88b5237a0004002929719c50016010800b000a35c477e8159011100160078417116a224c3fc801110aa003413882b9057a018c00287b30db603e44a64021801e00440008021188a020c64540218002008467187651a59008620b88b5237a020c09f4019801e000464a80190106336200cc00f000232540088c3507e2045445b91c100164a6c40b87c51472335c16581b11dfa552c5db8159017a3312007c00d0006065c008800106da32d4007803f010230d464a8ccd08020b9c54188b5296233643e2969d1471003e0018cb506fa0db40068197002200040058855001e258c1b98cef18aa34d413881d307962a0c45a91b91126559c6d3929b102e10143e28a391b4a1d243e9848c801f006465a800306ee00340088001001e31fc6268c4518be4a6c2f1400f803232d40018377001a000400780e51ace338c6a0929b24d635ca00cccb500222154000800b001e00640728ce31ac249ac3808d73102e35c200ccc4d188a31e445f8418801f000465a8e772fe6004442a800306ee0db40068415116a46f44a2800f188a317c93580191915003e008800d196a21540008e772fe6105445a91bd128a000c1bb836d02a2003c00cc00b0a7e185c20287c51472518493b81890302033c00c4017afe6105445b91c10042005cbe380a6802b201c03d400d802200340138ba5004615ec005801118d2000c0008c450c4e31e429f83cb032e016461a83812c9e22d48dc801518aa5f141c88a81224a205c0224015802231a400583e1002a214c0154027804600440068c6900023114005958318fa31e4ac58c8a80470044000800d188a31a4644802318f2183c1788627174a30d44ad888f00220004622872718d2000c005838102460a4c1ce80b301164b8c62a4023802200340008c451912002c29f802711822e9473b80d318aa008c062809b1869009e4af883d002231a43a980028047000400585cb0141003600680110006002c013853f0c2e008c0ae857b032e4c142e58cb50e0a00f4068907d02da3eba013c001001a341c0118df70e4e000c0058de30e86185401394df1b0a341c0cb8183196a02041c8821d2245009e29a8bfe80470034001857b0022012c00fc05f001500360019825237a22d400683f1000660948de88b50cc2000400f8bcb29be33ba00fc003304a46f445a8a82802f013c68d400d879a4eca001c00b00061734006400f80025fcc8da8cd8801b2dbc007801707e20034000800b167a2e4459781b10e4e2c240438e6516b204a403b400f8016003429f800f00020034ac197f3002e4eccaac88b4801f55fc5c940038016000c007800c802f004458f40038016003429f86170cce000c5b78003001619045c997931611000e00680030016006c29f866d00e201bc40d400f8a7e19b400d95831035000e005800d0a7e000c0c580710cda185c096930480071c14005853f0cda006c00181050216024c02c872b0462035440d40038016185c29f957100064924a558a49039a016401b8388801b000400580ef001e009c01180330052007c2a081110212016400b8099001a00d40169249006d00b601d9333005900d60008034806f53c49e794ab24090036200800d24a200ec4f1805100a60d4401b8035005900de35e8091050500d668387291bc5005e0bd81c9002e0034028803b2492493c9bc87c72409005e2008035007605ec0e687910c7e1854a6785490daa4cec7a787c70692206c92787eb002e015476c8ecb0026019201ac17b0802111433f94cf30a63d3cb07924910360b5c1d68040803f002c993801f00660004014810b0086013406f80a9000660ac08080590802500491882d6803f0164005818b00e200a401b81130ad20274049801f011a00d201bc029020a010c00180f701e604140058001264e01841188767010a02da014c033007200a4000982b02160404005866d00b2100438280372b5a05ec02b8047100a025a01bc705092a1adc0268a3726ae5a2c06f4029801600e402c8705013a044c07982cf01ee011c01b80610051011e51c8056806f002c01c866d00b200cc382809d022603dc16180e10ff6100400880992b5a01444f1842302b200dca908df9008e31a47a0887312d65452023c3ff18d100de00083e900fa00da01cd4af001500de00594af260900ce0e8800a804f003c00580ef004e1734049811102160414005800100e2062c019869f02720512019c38505ce02c42b483b5075a5d540d99724804f03bc007838523c6008e01980ee801f002c07785cd001d00769e794f11029003e005801d001e18fc78b400f803a03bc011800f14220e22011c00b003a4c9c00580010212044400e80590f2218fc07780270cc6206c01b8549004500de8e680ef0a92036c2b082d7075a0efc1408054804f1c143a195070bd6008c01b8713004e441a01bd41d011d008e31f938500ea) (ReplayFast.packedGroup 4 0x1300060024003800d002202b4004800f0026004400680070006000463f8c1b15663852000c0011dbe002a000c00d000e000402e40038012001c00680110002537c001931d000a310469083f10e02345c00a91b51a450016004800f0006537c0048007001a105c45b91c1000a366c1788d8f002a020c6ce4005800e00340088c7f0012105c45b888d113a0fc40018007001a001471340158016190478b87d90006075430a8007000214fc9ea80d31cca006c2b583a90062159400e84cd002900160048007001a1c9c3808e15000a07bc73240038012003c90c80b329be001c0068003032e000468f8d99000a08741c897b08027001c00680011a3d00260068deb000f002c30a800b0c7e0024333810f000e4b8c2a081110006065c002803d00da03440514007801618fc00486670222150400080192a7a1d0c0098df7005e001a009c1110016150400087430022001c18a83f1002d001e8798fb1013e004c05d90fb219a001c86d40198012002c31f801f2a7a006200fc009001618fcac787088033007c010800b0032000440b97f3236a3882010cde3003f007c5ff8535004a007e2a4800b0032205c004863f00060044000800f003e189c30884172f4e22d445b886113da04a48e387a119e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35810 : (runProg 6 (evenMask 217) (s35810,get4 s35810 0) p35810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h60 h64 h72 h80 h84 h88 h96 h103 h106 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35810 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3235 u64 64),(R Z6873 u64 64),(R u1 Z3 1)⟩,⟨(R Z772 u80 80),(R Z4280 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5146 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2325 109),Z5760,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z141,Z3500,(R (R Z7305 u16 16) u80 80),Z141⟩,⟨(R u93 Z1082 93),(R Z4515 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z5301,Z1834,Z1834⟩,⟨(R u113 Z2508 113),Z6132,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3729,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1322,(R Z4910 u96 96),Z1322,Z1322⟩,⟨Z1968,(R Z5455 u96 96),Z1968,Z1968⟩,⟨(R (R Z2677 u84 84) u120 120),Z6416,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z554,Z4083,(R Z7781 u64 64),Z554⟩,⟨Z1430,Z5027,Z1430,Z1430⟩,⟨Z2197,(R Z5602 u96 96),Z2197,Z2197⟩,⟨(R u113 Z2921 113),(R Z6672 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7000 u64 64),(R u65 Z29 65)⟩,⟨Z907,Z4350,Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5184 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z5815 u60 60) u124 124),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z194,Z3572,(R (R Z7414 u16 16) u80 80),Z194⟩,⟨(R u88 Z1133 88),Z4556,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1853,(R Z5342 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2524 49),Z6208,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3767,Z7516,(R u65 Z441 65)⟩,⟨Z1349,Z4935,Z1349,Z1349⟩,⟨(R u39 Z2001 39),Z5497,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 Z2745 56),Z6524,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z574,Z4140,(R Z7842 u64 64),Z574⟩,⟨(R u29 Z1476 29),Z5064,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2235,Z5645,Z2235,Z2235⟩,⟨(R u106 Z2991 106),(R (R Z6779 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,Z7099,(R u65 Z62 65)⟩,⟨Z959,Z4402,Z959,Z959⟩,⟨(R u106 Z1756 106),Z5216,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u109 Z2411 109),Z5978,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u72 Z275 72),Z3620,(R (R Z7442 u16 16) u80 80),(R u72 Z275 72)⟩,⟨(R u88 Z1175 88),Z4615,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1869,(R Z5381 u84 84),Z1869,Z1869⟩,⟨(R u113 Z2556 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u106 Z495 106),Z3847,(R Z7622 u64 64),(R u106 Z495 106)⟩,⟨Z1381,Z4965,Z1381,Z1381⟩,⟨(R u72 Z2074 72),(R (R Z5529 u60 60) u124 124),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z2783 u120 120),(R Z6568 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z606,(R Z4190 u84 84),Z606,Z606⟩,⟨(R u93 Z1497 93),Z5090,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u106 Z2270 106),(R (R Z5677 u60 60) u124 124),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3042,Z6801,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3452,Z7204,(R u1 Z99 1)⟩,⟨Z998,(R (R Z4460 u60 60) u124 124),Z998,Z998⟩,⟨Z1818,(R Z5258 u96 96),Z1818,Z1818⟩,⟨Z2473,Z6040,Z2473,Z2473⟩⟩,⟨⟨Z300,Z3675,(R (R Z7459 u16 16) u80 80),Z300⟩,⟨(R u29 Z1261 29),Z4702,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1945,Z5421,Z1945,Z1945⟩,⟨(R u113 Z2603 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z524,Z3880,Z7748,Z524⟩,⟨Z1407,(R (R Z4999 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u106 Z2175 106),(R (R Z5556 u60 60) u124 124),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6608,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4242 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1533 93),Z5114,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2306 45),(R Z5720 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3180 u64 64),(R Z6847 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3245,(R (R Z6932 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z830,(R Z4310 u84 84),Z830,Z830⟩,⟨(R u93 Z1594 93),Z5152,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2331 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z163 u8 8),Z3517,(R (R Z7400 u16 16) u80 80),(R Z163 u8 8)⟩,⟨Z1101,(R Z4520 u96 96),Z1101,Z1101⟩,⟨Z1838,(R (R Z5310 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2512 113),Z6144,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3738,(R (R Z7483 u16 16) u80 80),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1330,(R (R Z4918 u60 60) u124 124),Z1330,Z1330⟩,⟨Z1973,(R Z5462 u96 96),Z1973,Z1973⟩,⟨(R u49 Z2682 49),Z6428,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z558,Z4102,(R Z7786 u64 64),Z558⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z5045,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2205,Z5608,Z2205,Z2205⟩,⟨Z2942,Z6692,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3319,(R (R Z7071 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z929,(R (R Z4358 u60 60) u124 124),Z929,Z929⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5191 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2382,(R (R Z5861 u60 60) u124 124),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z226 65),Z3582,(R (R Z7418 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u88 Z1137 88),(R (R Z4579 u60 60) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1857,(R Z5353 u84 84),Z1857,Z1857⟩,⟨(R u49 Z2528 49),(R Z6232 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z459,Z3793,Z7552,Z459⟩,⟨Z1355,(R (R Z4941 u84 84) u96 96),Z1355,Z1355⟩,⟨(R u39 Z2032 39),Z5502,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 Z2750 56),Z6535,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z581,Z4152,Z581,Z581⟩,⟨(R u93 Z1484 93),(R Z5073 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2239,Z5652,Z2239,Z2239⟩,⟨Z3011,(R (R Z6784 u16 16) u80 80),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,(R (R Z7173 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z980,(R (R Z4412 u60 60) u124 124),Z980,Z980⟩,⟨(R u39 Z1770 39),Z5226,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u109 Z2424 109),Z5996,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z282,Z3637,(R (R Z7446 u16 16) u80 80),Z282⟩,⟨(R u88 Z1180 88),Z4674,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5389 u84 84),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2575,(R (R Z6309 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z499,Z3854,Z7708,Z499⟩,⟨Z1390,Z4973,Z1390,Z1390⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5533 u96 96),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2787,Z6576,Z2787,Z2787⟩⟩,⟨⟨(R Z613 u80 80),Z4196,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1501 29),Z5097,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2277,Z5697,Z2277,Z2277⟩,⟨(R Z3046 u124 124),Z6812,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3458,Z7244,(R u1 Z104 1)⟩,⟨Z1005,Z4475,Z1005,Z1005⟩,⟨Z1822,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1822,Z1822⟩,⟨(R Z2484 u80 80),Z6060,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u39 Z318 39),Z3682,(R (R Z7463 u16 16) u80 80),(R u39 Z318 39)⟩,⟨(R u93 Z1286 93),(R (R Z4724 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1949,(R Z5432 u96 96),Z1949,Z1949⟩,⟨(R u113 Z2613 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z536,Z3884,Z7755,Z536⟩,⟨Z1411,(R Z5003 u96 96),Z1411,Z1411⟩,⟨(R u106 Z2179 106),Z5576,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u56 Z2841 56),Z6624,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z718 u80 80),Z4247,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1552 u96 96),(R (R Z5124 u60 60) u124 124),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2313 109),(R Z5738 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3195,Z6852,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3260,(R (R Z6937 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4319,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5159,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2338 45),Z5788,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z167 u8 8),Z3533,(R (R Z7404 u16 16) u80 80),(R Z167 u8 8)⟩,⟨(R Z1118 u24 24),(R (R (R Z4541 u60 60) u96 96) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1845,(R Z5318 u84 84),Z1845,Z1845⟩,⟨(R u113 Z2516 113),Z6160,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3758,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1337,Z4922,Z1337,Z1337⟩,⟨(R u39 Z1983 39),(R (R Z5470 u60 60) u124 124),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2719 113),(R Z6448 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z562,Z4116,(R Z7807 u64 64),Z562⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R Z5054 u60 60) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨Z2214,Z5620,Z2214,Z2214⟩,⟨(R (R Z2969 u42 42) u60 60),(R Z6712 u64 64),(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3326,(R (R Z7075 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z933 u84 84),Z4364,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1736 u42 42),(R Z5198 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u45 Z2386 45),(R (R Z5872 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z244,Z3596,(R (R Z7434 u16 16) u80 80),Z244⟩,⟨Z1160,Z4587,Z1160,Z1160⟩,⟨Z1861,(R (R Z5364 u84 84) u96 96),Z1861,Z1861⟩,⟨(R u49 Z2532 49),Z6252,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z471,Z3823,Z7582,Z471⟩,⟨Z1359,Z4953,Z1359,Z1359⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5509,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2769,Z6541,Z2769,Z2769⟩⟩,⟨⟨(R Z590 u16 16),Z4170,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5079 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2247,(R (R (R Z5660 u60 60) u96 96) u124 124),Z2247,Z2247⟩,⟨Z3018,(R (R Z6788 u16 16) u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3412,(R (R Z7193 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z984 u84 84),Z4419,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1799,Z5234,Z1799,Z1799⟩,⟨(R (R Z2458 u16 16) u64 64),Z6008,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z287 72),Z3644,(R (R Z7451 u16 16) u80 80),(R u72 Z287 72)⟩,⟨Z1187,(R (R Z4684 u60 60) u124 124),Z1187,Z1187⟩,⟨(R u109 Z1917 109),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2579 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u106 Z503 106),Z3866,Z7734,(R u106 Z503 106)⟩,⟨Z1394,Z4978,Z1394,Z1394⟩,⟨(R u109 Z2122 109),(R Z5540 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6586,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4211 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z5103,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2286,(R (R Z5705 u60 60) u124 124),Z2286,Z2286⟩,⟨(R Z3050 u124 124),Z6833,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3464,Z7283,(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),(R (R Z4502 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,Z5272,Z1826,Z1826⟩,⟨(R u49 Z2490 49),Z6080,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3697,(R (R Z7468 u16 16) u80 80),(R u72 Z328 72)⟩,⟨Z1304,(R (R Z4728 u60 60) u124 124),Z1304,Z1304⟩,⟨Z1956,Z5441,Z1956,Z1956⟩,⟨(R u113 Z2617 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z543,Z4050,Z7764,Z543⟩,⟨Z1415,(R Z5010 u96 96),Z1415,Z1415⟩,⟨(R u106 Z2184 106),(R (R Z5584 u60 60) u124 124),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6636,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z722,Z4252,Z722,Z722⟩,⟨(R u29 Z1556 29),Z5132,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2317 109),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3205,Z6857,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3311 u120 120) u124 124),(R (R Z6941 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4328 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5178,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2358 109),Z5806,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u72 Z180 72),Z3542,(R (R Z7409 u16 16) u80 80),(R u72 Z180 72)⟩,⟨(R u88 Z1122 88),(R Z4546 u96 96),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1849,(R (R Z5329 u84 84) u96 96),Z1849,Z1849⟩,⟨(R u113 Z2520 113),Z6192,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3762,Z7495,(R u1 Z415 1)⟩,⟨Z1345,Z4928,Z1345,Z1345⟩,⟨(R u39 Z1996 39),Z5476,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2734,Z6508,Z2734,Z2734⟩⟩,⟨⟨Z567,(R Z4126 u84 84),Z7819,Z567⟩,⟨(R u29 Z1472 29),Z5058,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2223,(R (R Z5640 u60 60) u124 124),Z2223,Z2223⟩,⟨Z2979,Z6753,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3335,(R (R Z7080 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z942,(R Z4378 u96 96),Z942,Z942⟩,⟨Z1751,(R Z5207 u84 84),Z1751,Z1751⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5968,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z264,Z3616,(R (R Z7438 u16 16) u80 80),Z264⟩,⟨(R Z1170 u24 24),(R (R Z4610 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1865,(R Z5373 u84 84),Z1865,Z1865⟩,⟨(R u113 Z2552 113),Z6280,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z488,Z3830,Z7608,Z488⟩,⟨Z1369,Z4957,Z1369,Z1369⟩,⟨(R u56 Z2047 56),(R Z5521 u96 96),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2779,Z6548,Z2779,Z2779⟩⟩,⟨⟨Z599,(R (R Z4180 u60 60) u124 124),Z599,Z599⟩,⟨(R u93 Z1493 93),(R Z5086 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z5669 u60 60) u124 124),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3025,Z6793,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3427,(R (R Z7197 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z991,Z4450,Z991,Z991⟩,⟨(R Z1813 u103 103),Z5248,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2466,Z6024,Z2466,Z2466⟩⟩,⟨⟨Z291,Z3656,(R (R Z7455 u16 16) u80 80),Z291⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4691,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1936,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1936,Z1936⟩,⟨(R u49 Z2589 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z512,Z3875,(R Z7740 u64 64),Z512⟩,⟨Z1401,(R (R Z4988 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u106 Z2170 106),(R (R Z5548 u60 60) u124 124),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2828,Z6596,Z2828,Z2828⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4220,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),Z5109,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2300 45),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6841,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,(R (R Z7299 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1065,Z4507,Z1065,Z1065⟩,⟨Z1830,(R (R Z5282 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u49 Z2497 49),(R Z6100 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3719,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u72 Z334 72)⟩,⟨Z1315,Z4906,Z1315,Z1315⟩,⟨Z1962,Z5448,Z1962,Z1962⟩,⟨(R u56 Z2647 56),Z6350,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z547,Z4065,Z7772,Z547⟩,⟨Z1421,Z5020,Z1421,Z1421⟩,⟨(R u106 Z2188 106),Z5588,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u49 Z2895 49),Z6656,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z750,(R (R Z4272 u84 84) u96 96),Z750,Z750⟩,⟨(R u29 Z1566 29),(R Z5139 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2321 109),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3211,Z6865,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3237,Z6879,(R u1 Z8 1)⟩,⟨(R Z773 u80 80),(R Z4293 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5147 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2326 109),Z5774,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z151,Z3505,(R (R (R Z7306 u16 16) u64 64) u80 80),Z151⟩,⟨(R u93 Z1083 93),(R Z4516 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,(R (R Z5304 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u113 Z2509 113),Z6134,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3732,(R (R Z7479 u16 16) u80 80),(R u72 Z383 72)⟩,⟨Z1323,Z4911,Z1323,Z1323⟩,⟨Z1969,(R Z5458 u96 96),Z1969,Z1969⟩,⟨(R (R Z2678 u84 84) u124 124),Z6420,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z555,Z4084,Z7782,Z555⟩,⟨(R Z1437 u60 60),Z5028,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2198,(R Z5603 u96 96),Z2198,Z2198⟩,⟨(R u113 Z2927 113),Z6676,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7030 u64 64),(R u65 Z30 65)⟩,⟨Z908,Z4351,Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5185,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2363 109),(R (R Z5854 u60 60) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3574,(R (R Z7415 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u88 Z1134 88),Z4569,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1854,(R Z5346 u84 84),Z1854,Z1854⟩,⟨(R u49 Z2525 49),Z6212,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3771,Z7517,(R u65 Z446 65)⟩,⟨Z1351,Z4936,Z1351,Z1351⟩,⟨(R u39 Z2002 39),Z5498,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u56 Z2747 56),Z6528,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z575,Z4144,(R Z7851 u64 64),Z575⟩,⟨(R u29 Z1477 29),Z5068,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2236,Z5646,Z2236,Z2236⟩,⟨(R u106 Z2992 106),(R (R Z6780 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3353,Z7103,(R u65 Z63 65)⟩,⟨Z960,(R (R Z4409 u60 60) u124 124),Z960,Z960⟩,⟨(R u106 Z1758 106),Z5217,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u109 Z2412 109),Z5980,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u72 Z276 72),Z3632,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u72 Z276 72)⟩,⟨(R u88 Z1177 88),Z4616,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1870,(R Z5385 u84 84),Z1870,Z1870⟩,⟨(R u113 Z2557 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z496,Z3848,(R Z7629 u64 64),Z496⟩,⟨Z1383,Z4967,Z1383,Z1383⟩,⟨(R (R Z2077 u103 103) u120 120),Z5530,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2784 u120 120),Z6570,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z607,(R Z4191 u84 84),Z607,Z607⟩,⟨(R u93 Z1498 93),(R Z5091 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u106 Z2272 106),Z5678,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3043,(R Z6805 u64 64),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3454,Z7211,(R u1 Z100 1)⟩,⟨Z999,(R Z4469 u96 96),Z999,Z999⟩,⟨Z1819,(R Z5259 u96 96),Z1819,Z1819⟩,⟨Z2475,(R (R Z6042 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z314,Z3677,(R (R (R Z7460 u16 16) u64 64) u80 80),Z314⟩,⟨(R u29 Z1266 29),Z4703,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1946,(R (R Z5428 u60 60) u124 124),Z1946,Z1946⟩,⟨(R u113 Z2604 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z525,Z3881,Z7749,Z525⟩,⟨Z1408,Z5000,Z1408,Z1408⟩,⟨(R u106 Z2176 106),Z5557,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6612,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4243 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1534 93),Z5118,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2309 45),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3181 u64 64),Z6848,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3246,(R (R Z6933 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4315,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1595 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2332 45),Z5781,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z164 u8 8),Z3527,(R (R Z7401 u16 16) u80 80),(R Z164 u8 8)⟩,⟨Z1114,(R Z4529 u96 96),Z1114,Z1114⟩,⟨Z1839,(R (R Z5311 u60 60) u124 124),Z1839,Z1839⟩,⟨(R u113 Z2513 113),Z6148,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3739,(R (R Z7484 u16 16) u80 80),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1333,Z4919,Z1333,Z1333⟩,⟨Z1974,(R Z5463 u96 96),Z1974,Z1974⟩,⟨(R u113 Z2708 113),Z6432,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z559,(R (R Z4110 u60 60) u124 124),Z7792,Z559⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z5048 u60 60) u124 124),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2209,Z5611,Z2209,Z2209⟩,⟨Z2946,Z6696,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z35,Z3320,(R (R Z7072 u16 16) u80 80),Z35⟩,⟨(R Z930 u84 84),(R (R Z4359 u60 60) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1712,Z5192,Z1712,Z1712⟩,⟨(R u45 Z2383 45),(R (R Z5866 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3589,(R (R Z7419 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1140,(R (R Z4580 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1858,(R Z5358 u84 84),Z1858,Z1858⟩,⟨(R u49 Z2529 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z460,Z3794,(R Z7556 u64 64),Z460⟩,⟨Z1356,(R Z4942 u84 84),Z1356,Z1356⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z5506 u60 60) u124 124),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2751,Z6536,Z2751,Z2751⟩⟩,⟨⟨Z585,Z4155,Z585,Z585⟩,⟨(R u93 Z1485 93),(R Z5074 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2240,(R Z5654 u96 96),Z2240,Z2240⟩,⟨Z3012,(R (R Z6785 u16 16) u80 80),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,(R Z7187 u64 64),(R u65 Z67 65)⟩,⟨Z981,Z4414,Z981,Z981⟩,⟨(R u39 Z1782 39),Z5230,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R Z2433 u103 103),Z6000,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R u72 Z284 72),Z3639,(R (R Z7447 u16 16) u80 80),(R u72 Z284 72)⟩,⟨(R u88 Z1181 88),(R (R Z4681 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5403 u84 84),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2576 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u106 Z500 106),Z3856,(R Z7722 u64 64),(R u106 Z500 106)⟩,⟨Z1391,Z4974,Z1391,Z1391⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5536 u96 96),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u56 Z2794 56),Z6578,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R Z614 u80 80),Z4198,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u106 Z2279 106),(R (R Z5699 u60 60) u124 124),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3047 u124 124),Z6813,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,Z7245,(R u65 Z115 65)⟩,⟨Z1009,Z4479,Z1009,Z1009⟩,⟨Z1823,(R Z5266 u96 96),Z1823,Z1823⟩,⟨(R Z2485 u80 80),Z6068,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u39 Z319 39),Z3684,(R (R Z7464 u16 16) u80 80),(R u39 Z319 39)⟩,⟨(R u93 Z1287 93),(R (R Z4725 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1950,Z5434,Z1950,Z1950⟩,⟨(R u113 Z2614 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z539,Z3885,Z7757,Z539⟩,⟨Z1412,(R Z5006 u96 96),Z1412,Z1412⟩,⟨(R u106 Z2180 106),(R (R Z5578 u60 60) u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u56 Z2843 56),(R Z6628 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z719 u80 80),Z4248,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1553,Z5125,Z1553,Z1553⟩,⟨(R u109 Z2314 109),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3197,Z6854,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3261,(R (R Z6938 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4320,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5160,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2339 45),Z5802,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u72 Z172 72),Z3536,(R (R Z7405 u16 16) u80 80),(R u72 Z172 72)⟩,⟨(R Z1119 u24 24),(R (R (R Z4542 u60 60) u96 96) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1846,(R Z5322 u84 84),Z1846,Z1846⟩,⟨(R u113 Z2517 113),(R (R Z6173 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3759,(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1341,Z4923,Z1341,Z1341⟩,⟨(R u39 Z1984 39),Z5471,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2720 113),Z6496,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z563,Z4122,(R Z7811 u64 64),Z563⟩,⟨(R u29 Z1468 29),(R (R Z5055 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2217,(R (R Z5622 u60 60) u124 124),Z2217,Z2217⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R Z6716 u16 16) u80 80),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3327,(R (R Z7076 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z934,Z4367,Z934,Z934⟩,⟨(R Z1737 u42 42),(R Z5203 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5956,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z247,Z3613,(R (R Z7435 u16 16) u80 80),Z247⟩,⟨Z1166,Z4588,Z1166,Z1166⟩,⟨Z1862,(R (R Z5368 u84 84) u96 96),Z1862,Z1862⟩,⟨(R u113 Z2549 113),Z6264,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z476,Z3826,(R Z7587 u64 64),Z476⟩,⟨Z1360,Z4954,Z1360,Z1360⟩,⟨Z2041,Z5516,Z2041,Z2041⟩,⟨Z2770,Z6542,Z2770,Z2770⟩⟩,⟨⟨Z593,(R (R Z4177 u60 60) u124 124),Z593,Z593⟩,⟨(R u93 Z1489 93),(R Z5082 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2249,(R Z5662 u96 96),Z2249,Z2249⟩,⟨(R Z3022 u60 60),(R (R Z6789 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3413,(R (R Z7194 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z985 u84 84),Z4431,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1800,Z5242,Z1800,Z1800⟩,⟨(R (R Z2459 u16 16) u64 64),Z6012,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z288 72),Z3647,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u72 Z288 72)⟩,⟨Z1190,Z4686,Z1190,Z1190⟩,⟨(R Z1920 u103 103),(R Z5410 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2586 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u106 Z504 106),Z3868,Z7735,(R u106 Z504 106)⟩,⟨Z1395,Z4982,Z1395,Z1395⟩,⟨(R u106 Z2164 106),(R Z5541 u96 96),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u39 Z2801 39),Z6587,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4215,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),(R Z5104 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2293 u124 124),(R (R Z5706 u60 60) u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6838 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,(R (R Z7294 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u29 Z1050 29),(R (R Z4503 u60 60) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1827,(R (R Z5274 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2492 49),Z6084,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3704,(R (R Z7469 u16 16) u80 80),(R u72 Z329 72)⟩,⟨Z1307,Z4730,Z1307,Z1307⟩,⟨Z1957,Z5442,Z1957,Z1957⟩,⟨Z2626,(R (R Z6344 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z544,Z4052,(R Z7765 u64 64),Z544⟩,⟨Z1416,(R Z5011 u96 96),Z1416,Z1416⟩,⟨(R u106 Z2185 106),(R (R Z5585 u60 60) u124 124),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z6640,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z724,(R Z4253 u84 84),Z724,Z724⟩,⟨(R u29 Z1557 29),Z5133,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2318 109),(R Z5745 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3207,(R Z6862 u64 64),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z6942 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z883,Z4331,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5180 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2359 109),(R (R Z5808 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z182,Z3543,(R (R (R Z7410 u16 16) u64 64) u80 80),Z182⟩,⟨(R u88 Z1124 88),(R Z4548 u96 96),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1850,(R Z5330 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2521 113),Z6196,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3763,Z7496,(R u1 Z421 1)⟩,⟨Z1346,Z4931,Z1346,Z1346⟩,⟨(R u39 Z1998 39),(R (R Z5478 u60 60) u124 124),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2736 56),Z6512,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z568,Z4130,Z7821,Z568⟩,⟨(R u29 Z1473 29),Z5059,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2224,Z5641,Z2224,Z2224⟩,⟨(R u106 Z2982 106),(R Z6763 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3337,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨Z943,Z4386,Z943,Z943⟩,⟨(R u106 Z1752 106),Z5209,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z5970 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z267,Z3617,(R (R Z7439 u16 16) u80 80),Z267⟩,⟨(R Z1171 u24 24),(R (R Z4611 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1866,(R Z5376 u84 84),Z1866,Z1866⟩,⟨(R u113 Z2553 113),(R Z6292 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3842,Z7612,(R u106 Z489 106)⟩,⟨Z1370,Z4960,Z1370,Z1370⟩,⟨Z2067,Z5523,Z2067,Z2067⟩,⟨Z2780,Z6552,Z2780,Z2780⟩⟩,⟨⟨Z600,Z4183,Z600,Z600⟩,⟨(R u93 Z1494 93),(R Z5087 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2267 u60 60),Z5670,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3037,Z6795,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3430,(R (R Z7198 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z992,(R (R Z4457 u60 60) u124 124),Z992,Z992⟩,⟨(R Z1814 u103 103),Z5249,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2467,(R Z6028 u64 64),Z2467,Z2467⟩⟩,⟨⟨Z292,Z3660,(R (R Z7456 u16 16) u80 80),Z292⟩,⟨(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120),(R (R Z4697 u60 60) u124 124),(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120)⟩,⟨Z1937,(R Z5417 u84 84),Z1937,Z1937⟩,⟨(R u49 Z2590 49),(R (R Z6324 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z518,Z3877,Z7741,Z518⟩,⟨Z1403,Z4990,Z1403,Z1403⟩,⟨(R u106 Z2171 106),Z5550,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2831,(R Z6600 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4231,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),Z5110,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2301 45),(R Z5715 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6842,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3495,(R (R Z7300 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),Z4510,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z5283,Z1831,Z1831⟩,⟨(R u49 Z2505 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z340,Z3721,(R (R Z7474 u16 16) u80 80),Z340⟩,⟨Z1316,Z4907,Z1316,Z1316⟩,⟨Z1963,Z5449,Z1963,Z1963⟩,⟨(R Z2652 u60 60),Z6378,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z548,Z4066,(R Z7775 u64 64),Z548⟩,⟨Z1424,Z5023,Z1424,Z1424⟩,⟨Z2189,Z5593,Z2189,Z2189⟩,⟨(R u49 Z2901 49),Z6660,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z767,(R Z4276 u84 84),Z767,Z767⟩,⟨(R u29 Z1567 29),(R Z5142 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2322 109),(R Z5752 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3232 u64 64),(R Z6868 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3242,(R Z6880 u64 64),(R u1 Z9 1)⟩,⟨(R Z774 u80 80),(R Z4294 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1592 93),Z5148,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2328 109),(R (R Z5776 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z161,Z3506,(R Z7352 u64 64),Z161⟩,⟨Z1091,(R Z4518 u96 96),Z1091,Z1091⟩,⟨Z1836,Z5305,Z1836,Z1836⟩,⟨(R u113 Z2510 113),Z6138,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3733,(R (R Z7481 u16 16) u80 80),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1327,Z4912,Z1327,Z1327⟩,⟨Z1971,(R Z5459 u96 96),Z1971,Z1971⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6424,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z556,Z4087,Z7783,Z556⟩,⟨Z1442,Z5042,Z1442,Z1442⟩,⟨Z2199,(R (R (R Z5605 u60 60) u96 96) u124 124),Z2199,Z2199⟩,⟨(R u113 Z2933 113),Z6680,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,(R (R Z7068 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z926,Z4352,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5186,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2364 109),Z5855,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3575,(R (R Z7416 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R u88 Z1135 88),Z4570,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1855,(R Z5347 u84 84),Z1855,Z1855⟩,⟨(R u49 Z2526 49),Z6216,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3773,(R Z7521 u64 64),(R u65 Z447 65)⟩,⟨Z1353,(R Z4938 u84 84),Z1353,Z1353⟩,⟨Z2030,(R (R Z5500 u60 60) u124 124),Z2030,Z2030⟩,⟨(R u56 Z2748 56),(R Z6532 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z579,(R Z4145 u96 96),Z579,Z579⟩,⟨(R u29 Z1479 29),(R (R Z5070 u60 60) u124 124),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2237,(R (R Z5650 u60 60) u124 124),Z2237,Z2237⟩,⟨(R Z2994 u124 124),(R (R Z6782 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3357,Z7148,(R u65 Z64 65)⟩,⟨Z962,(R (R Z4410 u60 60) u124 124),Z962,Z962⟩,⟨Z1761,(R (R Z5219 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u109 Z2420 109),Z5988,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u72 Z277 72),Z3633,(R (R Z7444 u16 16) u80 80),(R u72 Z277 72)⟩,⟨(R u88 Z1178 88),Z4619,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1871,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2558 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z497,Z3850,Z7706,Z497⟩,⟨Z1388,(R Z4968 u96 96),Z1388,Z1388⟩,⟨Z2083,Z5531,Z2083,Z2083⟩,⟨Z2785,Z6572,Z2785,Z2785⟩⟩,⟨⟨Z611,Z4194,Z611,Z611⟩,⟨(R u93 Z1499 93),Z5093,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2273,Z5693,Z2273,Z2273⟩,⟨Z3044,Z6807,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3455,Z7240,(R u1 Z102 1)⟩,⟨Z1003,(R Z4470 u96 96),Z1003,Z1003⟩,⟨Z1820,(R Z5262 u96 96),Z1820,Z1820⟩,⟨Z2478,(R (R Z6044 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u39 Z315 39),Z3679,(R (R Z7461 u16 16) u80 80),(R u39 Z315 39)⟩,⟨(R u29 Z1267 29),(R (R Z4722 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1947,Z5430,Z1947,Z1947⟩,⟨(R u113 Z2605 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z530,Z3882,Z7752,Z530⟩,⟨Z1409,Z5001,Z1409,Z1409⟩,⟨(R u106 Z2177 106),Z5558,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6616,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4244 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1535 93),Z5121,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2310 45),(R Z5723 u96 96),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3182 u64 64),Z6849,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3258,(R (R Z6935 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4317,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1604 u96 96),Z5155,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u45 Z2333 45),(R (R Z5786 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z165,Z3528,(R (R Z7402 u16 16) u80 80),Z165⟩,⟨(R Z1116 u24 24),(R Z4533 u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1840,(R (R Z5316 u84 84) u96 96),Z1840,Z1840⟩,⟨(R u113 Z2514 113),Z6154,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3741,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u72 Z392 72)⟩,⟨Z1335,Z4920,Z1335,Z1335⟩,⟨Z1975,Z5464,Z1975,Z1975⟩,⟨(R u113 Z2713 113),Z6436,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z560,(R (R Z4111 u60 60) u124 124),Z7797,Z560⟩,⟨(R (R Z1463 u84 84) u124 124),Z5049,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2210,(R (R Z5614 u60 60) u124 124),Z2210,Z2210⟩,⟨Z2953,(R Z6700 u64 64),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3323,(R (R Z7073 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z931 u84 84),(R (R Z4360 u60 60) u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1734 u42 42),(R Z5193 u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z5867 u60 60) u124 124),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3591,(R (R Z7421 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1146,Z4583,Z1146,Z1146⟩,⟨Z1859,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1859,Z1859⟩,⟨(R u49 Z2530 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z465,Z3799,(R Z7563 u64 64),Z465⟩,⟨Z1357,(R Z4947 u84 84),Z1357,Z1357⟩,⟨(R u39 Z2035 39),(R (R Z5507 u60 60) u124 124),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2754,Z6538,Z2754,Z2754⟩⟩,⟨⟨(R Z587 u16 16),Z4156,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5077 u84 84) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2241,(R Z5657 u96 96),Z2241,Z2241⟩,⟨Z3015,(R (R Z6786 u16 16) u80 80),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,(R (R Z7189 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z982,Z4415,Z982,Z982⟩,⟨(R u39 Z1783 39),(R (R Z5232 u60 60) u124 124),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2435,Z6004,Z2435,Z2435⟩⟩,⟨⟨(R u72 Z285 72),Z3641,(R (R Z7448 u16 16) u80 80),(R u72 Z285 72)⟩,⟨(R u88 Z1183 88),(R (R Z4682 u60 60) u124 124),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 Z1905 109),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2577 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u106 Z501 106),Z3857,(R Z7729 u64 64),(R u106 Z501 106)⟩,⟨Z1392,(R (R Z4976 u60 60) u124 124),Z1392,Z1392⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5537 u96 96),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6580,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R Z616 u80 80),Z4206,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1503 29),Z5100,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u106 Z2281 106),Z5700,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3048 u124 124),Z6814,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3462,Z7246,(R u65 Z116 65)⟩,⟨(R Z1011 u24 24),Z4492,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1824,Z5268,Z1824,Z1824⟩,⟨(R Z2486 u80 80),Z6072,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u39 Z320 39),Z3686,(R (R Z7466 u16 16) u80 80),(R u39 Z320 39)⟩,⟨(R u93 Z1292 93),(R (R Z4726 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1951,Z5438,Z1951,Z1951⟩,⟨(R u113 Z2615 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z541,Z3886,(R Z7758 u64 64),Z541⟩,⟨Z1413,(R Z5007 u96 96),Z1413,Z1413⟩,⟨(R u106 Z2182 106),Z5579,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u56 Z2846 56),Z6630,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z720 u80 80),Z4250,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5127 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2315 109),(R Z5741 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3198,(R Z6855 u64 64),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3263,(R (R Z6939 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4322,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5162 u60 60) u124 124),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z5804 u60 60) u124 124),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨(R u72 Z174 72),Z3538,(R (R Z7406 u16 16) u80 80),(R u72 Z174 72)⟩,⟨Z1120,(R (R (R Z4543 u60 60) u96 96) u124 124),Z1120,Z1120⟩,⟨Z1847,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2518 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z406,Z3760,Z7490,Z406⟩,⟨Z1342,Z4924,Z1342,Z1342⟩,⟨(R u39 Z1987 39),Z5472,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2726 113),Z6500,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z564,Z4123,(R Z7814 u64 64),Z564⟩,⟨(R u29 Z1469 29),Z5056,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2218,Z5623,Z2218,Z2218⟩,⟨(R (R Z2972 u42 42) u60 60),(R (R Z6733 u16 16) u80 80),(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3328,(R (R Z7077 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z936,Z4370,Z936,Z936⟩,⟨(R u106 Z1749 106),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u45 Z2394 45),Z5960,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z255,Z3614,(R (R Z7436 u16 16) u80 80),Z255⟩,⟨Z1167,Z4599,Z1167,Z1167⟩,⟨Z1863,(R (R (R (R Z5370 u60 60) u84 84) u96 96) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2550 113),Z6268,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3827,Z7601,(R Z483 u42 42)⟩,⟨Z1362,(R Z4955 u96 96),Z1362,Z1362⟩,⟨(R u56 Z2042 56),(R (R Z5518 u60 60) u124 124),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2777,Z6544,Z2777,Z2777⟩⟩,⟨⟨Z594,(R (R Z4178 u60 60) u124 124),Z594,Z594⟩,⟨(R u93 Z1490 93),(R Z5083 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2251,Z5663,Z2251,Z2251⟩,⟨(R Z3023 u60 60),(R (R Z6791 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨Z87,Z3417,(R (R Z7195 u16 16) u80 80),Z87⟩,⟨(R Z986 u84 84),Z4435,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1811,(R (R Z5244 u60 60) u124 124),Z1811,Z1811⟩,⟨(R (R Z2460 u16 16) u64 64),Z6016,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z289 72),Z3649,(R (R Z7453 u16 16) u80 80),(R u72 Z289 72)⟩,⟨Z1193,Z4687,Z1193,Z1193⟩,⟨Z1924,(R Z5411 u84 84),Z1924,Z1924⟩,⟨(R u49 Z2587 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u106 Z505 106),Z3873,Z7737,(R u106 Z505 106)⟩,⟨Z1396,Z4985,Z1396,Z1396⟩,⟨(R u106 Z2165 106),Z5542,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u39 Z2804 39),Z6588,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4216,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),Z5105,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2297 45),(R Z5708 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6839,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3467,(R (R Z7296 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u29 Z1056 29),(R (R Z4504 u60 60) u124 124),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1828,Z5279,Z1828,Z1828⟩,⟨(R u49 Z2494 49),Z6088,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3706,(R (R Z7470 u16 16) u80 80),(R u72 Z331 72)⟩,⟨Z1309,Z4904,Z1309,Z1309⟩,⟨Z1960,(R Z5443 u96 96),Z1960,Z1960⟩,⟨Z2628,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z545,Z4054,Z7769,Z545⟩,⟨Z1418,(R (R Z5018 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u106 Z2186 106),Z5586,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z6644,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4258 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2319 109),(R Z5746 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3208,Z6863,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3313 u96 96) u124 124),(R (R Z6944 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z894,Z4335,Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5181,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5809,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨(R u72 Z185 72),Z3564,(R (R Z7412 u16 16) u80 80),(R u72 Z185 72)⟩,⟨(R u88 Z1125 88),(R Z4550 u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1851,(R Z5335 u84 84),Z1851,Z1851⟩,⟨Z2522,Z6200,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z434 65),Z3764,Z7497,(R u65 Z434 65)⟩,⟨Z1347,Z4932,Z1347,Z1347⟩,⟨(R u39 Z1999 39),Z5494,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2742,Z6516,Z2742,Z2742⟩⟩,⟨⟨Z569,Z4132,(R Z7829 u64 64),Z569⟩,⟨(R u29 Z1474 29),Z5060,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2225,Z5642,Z2225,Z2225⟩,⟨(R u106 Z2989 106),(R (R Z6764 u16 16) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,Z7089,(R u1 Z44 1)⟩,⟨Z955,Z4387,Z955,Z955⟩,⟨(R u106 Z1753 106),(R Z5211 u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u45 Z2398 45),(R (R Z5972 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3618,(R (R Z7440 u16 16) u80 80),(R Z269 u8 8)⟩,⟨(R Z1172 u24 24),(R (R Z4612 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1867,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1867,Z1867⟩,⟨(R u113 Z2554 113),(R (R Z6293 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z491,Z3843,Z7618,Z491⟩,⟨Z1375,(R (R Z4963 u60 60) u124 124),Z1375,Z1375⟩,⟨(R u72 Z2069 72),Z5526,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2781 u120 120),Z6556,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z601,Z4184,Z601,Z601⟩,⟨(R u93 Z1495 93),Z5088,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2268 u42 42) u60 60),Z5674,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3038,Z6799,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,(R (R Z7200 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z993,(R (R Z4458 u60 60) u124 124),Z993,Z993⟩,⟨Z1815,Z5253,Z1815,Z1815⟩,⟨Z2469,Z6032,Z2469,Z2469⟩⟩,⟨⟨Z293,Z3671,(R (R Z7457 u16 16) u80 80),Z293⟩,⟨Z1254,(R (R Z4699 u60 60) u124 124),Z1254,Z1254⟩,⟨Z1940,Z5419,Z1940,Z1940⟩,⟨(R u49 Z2591 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z519,Z3878,Z7742,Z519⟩,⟨Z1404,(R Z4991 u96 96),Z1404,Z1404⟩,⟨(R u106 Z2173 106),Z5553,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6604,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z671,Z4234,Z671,Z671⟩,⟨(R u93 Z1531 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2303 45),(R Z5716 u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6843,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,(R (R Z7301 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),(R Z4513 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,Z5298,Z1832,Z1832⟩,⟨(R u113 Z2506 113),(R (R Z6112 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z343,Z3725,(R (R Z7475 u16 16) u80 80),Z343⟩,⟨Z1317,Z4908,Z1317,Z1317⟩,⟨Z1966,(R (R Z5451 u60 60) u124 124),Z1966,Z1966⟩,⟨(R (R Z2675 u120 120) u124 124),Z6408,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z550,Z4076,Z7776,Z550⟩,⟨Z1425,Z5024,Z1425,Z1425⟩,⟨Z2191,(R (R Z5595 u60 60) u124 124),Z2191,Z2191⟩,⟨(R u49 Z2902 49),Z6664,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z768,(R Z4277 u84 84),Z768,Z768⟩,⟨(R u29 Z1568 29),(R Z5143 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2323 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3233 u64 64),Z6869,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3243,Z6906,(R u1 Z14 1)⟩,⟨Z776,(R (R (R Z4302 u60 60) u84 84) u124 124),Z776,Z776⟩,⟨(R u93 Z1593 93),Z5151,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2329,Z5777,Z2329,Z2329⟩⟩,⟨⟨(R Z162 u8 8),Z3512,(R (R Z7398 u16 16) u80 80),(R Z162 u8 8)⟩,⟨Z1095,(R Z4519 u96 96),Z1095,Z1095⟩,⟨Z1837,Z5306,Z1837,Z1837⟩,⟨(R u113 Z2511 113),Z6140,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3735,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u72 Z386 72)⟩,⟨Z1328,Z4915,Z1328,Z1328⟩,⟨Z1972,(R (R (R Z5461 u60 60) u96 96) u124 124),Z1972,Z1972⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6426,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z557,Z4100,Z7785,Z557⟩,⟨(R (R Z1460 u84 84) u96 96),(R (R Z5044 u60 60) u124 124),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨Z2203,(R Z5606 u96 96),Z2203,Z2203⟩,⟨(R u113 Z2934 113),(R Z6688 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3318,(R (R Z7069 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z927,(R (R Z4357 u60 60) u124 124),Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5190 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2365 109),(R (R Z5860 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3581,(R (R Z7417 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u88 Z1136 88),(R (R Z4578 u60 60) u124 124),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1856,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1856,Z1856⟩,⟨(R u49 Z2527 49),Z6220,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z455,Z3774,Z7546,Z455⟩,⟨Z1354,(R Z4940 u84 84),Z1354,Z1354⟩,⟨(R u39 Z2031 39),Z5501,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u56 Z2749 56),Z6534,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z580,(R Z4148 u96 96),Z580,Z580⟩,⟨(R u29 Z1483 29),Z5071,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2238,(R (R Z5651 u60 60) u124 124),Z2238,Z2238⟩,⟨Z2999,(R (R Z6783 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,(R Z7169 u64 64),(R u65 Z65 65)⟩,⟨Z979,(R (R Z4411 u60 60) u124 124),Z979,Z979⟩,⟨Z1765,Z5220,Z1765,Z1765⟩,⟨(R u109 Z2421 109),Z5992,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z281,Z3635,(R (R Z7445 u16 16) u80 80),Z281⟩,⟨(R u88 Z1179 88),Z4620,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5388 u84 84),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2574,(R (R Z6308 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u106 Z498 106),Z3852,Z7707,(R u106 Z498 106)⟩,⟨Z1389,Z4970,Z1389,Z1389⟩,⟨(R Z2107 u42 42),(R Z5532 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2786 u120 120),Z6574,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4195,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,Z5096,Z1500,Z1500⟩,⟨Z2275,(R (R Z5695 u60 60) u124 124),Z2275,Z2275⟩,⟨Z3045,Z6811,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3456,Z7242,(R u1 Z103 1)⟩,⟨Z1004,(R Z4472 u96 96),Z1004,Z1004⟩,⟨Z1821,(R Z5263 u96 96),Z1821,Z1821⟩,⟨(R Z2483 u80 80),Z6052,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z317,Z3680,(R (R Z7462 u16 16) u80 80),Z317⟩,⟨(R u93 Z1281 93),(R (R Z4723 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1948,Z5431,Z1948,Z1948⟩,⟨(R u113 Z2612 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z531,Z3883,Z7754,Z531⟩,⟨Z1410,(R Z5002 u96 96),Z1410,Z1410⟩,⟨(R u106 Z2178 106),(R (R Z5574 u60 60) u124 124),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2839 u103 103),Z6620,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z696,Z4246,Z696,Z696⟩,⟨(R u93 Z1536 93),Z5122,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2312 45),(R Z5724 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3183,Z6850,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3259,(R (R Z6936 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4318,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5156,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2337 45),(R (R Z5787 u60 60) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z166 u8 8),Z3531,(R (R Z7403 u16 16) u80 80),(R Z166 u8 8)⟩,⟨(R Z1117 u24 24),(R Z4534 u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1843,(R Z5317 u84 84),Z1843,Z1843⟩,⟨(R u113 Z2515 113),Z6156,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3756,(R (R Z7486 u16 16) u80 80),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1336,(R Z4921 u84 84),Z1336,Z1336⟩,⟨Z1976,Z5467,Z1976,Z1976⟩,⟨(R u113 Z2714 113),Z6444,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z561,(R (R Z4112 u60 60) u124 124),(R Z7802 u64 64),Z561⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),Z5050,(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨Z2211,Z5619,Z2211,Z2211⟩,⟨(R (R Z2967 u42 42) u60 60),(R Z6708 u64 64),(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3325,(R (R Z7074 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z932 u84 84),Z4362,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1735,(R Z5194 u84 84),Z1735,Z1735⟩,⟨(R u45 Z2385 45),Z5868,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3594,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z233 65)⟩,⟨Z1148,Z4584,Z1148,Z1148⟩,⟨Z1860,(R (R Z5363 u84 84) u96 96),Z1860,Z1860⟩,⟨(R u49 Z2531 49),Z6244,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z470,Z3800,Z7580,Z470⟩,⟨Z1358,(R (R (R Z4949 u60 60) u84 84) u124 124),Z1358,Z1358⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5508,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2768,Z6540,Z2768,Z2768⟩⟩,⟨⟨(R Z588 u16 16),Z4168,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5078 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2242,(R Z5658 u96 96),Z2242,Z2242⟩,⟨Z3016,(R (R Z6787 u16 16) u80 80),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3382,(R (R Z7191 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z983 u84 84),Z4418,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1789,Z5233,Z1789,Z1789⟩,⟨(R Z2456 u64 64),Z6006,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u72 Z286 72),Z3642,(R (R Z7449 u16 16) u80 80),(R u72 Z286 72)⟩,⟨(R u88 Z1184 88),(R (R Z4683 u60 60) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 Z1906 109),(R Z5406 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2578 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z502,Z3861,Z7733,Z502⟩,⟨Z1393,Z4977,Z1393,Z1393⟩,⟨(R u109 Z2121 109),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 Z2796 56),Z6584,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4210 u96 96),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1504 29),Z5102,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u106 Z2283 106),Z5701,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R Z3049 u124 124),(R Z6817 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,(R Z7247 u64 64),(R u65 Z117 65)⟩,⟨Z1042,Z4494,Z1042,Z1042⟩,⟨Z1825,Z5271,Z1825,Z1825⟩,⟨(R Z2487 u80 80),Z6076,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R Z321 u8 8),Z3688,(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z321 u8 8)⟩,⟨(R u93 Z1293 93),(R (R Z4727 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1953,(R (R Z5440 u60 60) u124 124),Z1953,Z1953⟩,⟨(R u113 Z2616 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z542,(R (R Z3963 u60 60) u124 124),(R Z7762 u64 64),Z542⟩,⟨Z1414,(R (R (R Z5009 u60 60) u96 96) u124 124),Z1414,Z1414⟩,⟨(R u106 Z2183 106),Z5580,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u56 Z2852 56),Z6632,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z721 u80 80),Z4251,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1555 29),Z5129,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2316 109),(R Z5742 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3199,Z6856,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3293,(R (R Z6940 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4323,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5163,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2357 109),Z5805,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3540,(R (R Z7407 u16 16) u80 80),(R u72 Z178 72)⟩,⟨(R Z1121 u24 24),(R (R (R Z4544 u60 60) u96 96) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1848,(R Z5325 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2519 113),Z6184,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3761,Z7494,(R u1 Z408 1)⟩,⟨Z1344,(R Z4926 u96 96),Z1344,Z1344⟩,⟨(R u39 Z1993 39),Z5475,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2731,Z6504,Z2731,Z2731⟩⟩,⟨⟨Z565,Z4124,Z7818,Z565⟩,⟨(R u29 Z1470 29),(R Z5057 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2220,Z5638,Z2220,Z2220⟩,⟨(R u106 Z2978 106),(R (R Z6749 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3333,(R (R Z7078 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z941,Z4374,Z941,Z941⟩,⟨Z1750,(R Z5206 u84 84),Z1750,Z1750⟩,⟨(R u45 Z2395 45),Z5964,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z256,Z3615,(R (R Z7437 u16 16) u80 80),Z256⟩,⟨(R Z1169 u24 24),Z4603,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1864,(R (R Z5371 u84 84) u96 96),Z1864,Z1864⟩,⟨(R u113 Z2551 113),Z6272,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z486,Z3829,Z7606,Z486⟩,⟨Z1368,Z4956,Z1368,Z1368⟩,⟨(R u56 Z2044 56),Z5520,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2778,Z6546,Z2778,Z2778⟩⟩,⟨⟨Z595,(R (R Z4179 u60 60) u124 124),Z595,Z595⟩,⟨(R u93 Z1492 93),(R (R (R Z5085 u60 60) u84 84) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2260,Z5666,Z2260,Z2260⟩,⟨(R Z3024 u60 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨Z88,Z3422,(R (R Z7196 u16 16) u80 80),Z88⟩,⟨Z988,Z4436,Z988,Z988⟩,⟨(R Z1812 u103 103),(R Z5247 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6020,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z290,Z3651,(R (R Z7454 u16 16) u80 80),Z290⟩,⟨Z1200,Z4688,Z1200,Z1200⟩,⟨Z1931,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1931,Z1931⟩,⟨(R u49 Z2588 49),(R (R Z6321 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z506,Z3874,Z7739,Z506⟩,⟨Z1400,Z4986,Z1400,Z1400⟩,⟨(R u106 Z2166 106),Z5546,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u39 Z2807 39),Z6592,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4219,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z5106,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2299 45),(R Z5712 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6840,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3488,(R (R Z7298 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u29 Z1057 29),Z4506,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1829,Z5280,Z1829,Z1829⟩,⟨(R u49 Z2496 49),Z6092,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3718,(R (R Z7472 u16 16) u80 80),(R u72 Z332 72)⟩,⟨Z1311,(R Z4905 u84 84),Z1311,Z1311⟩,⟨Z1961,Z5445,Z1961,Z1961⟩,⟨Z2644,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2644,Z2644⟩⟩,⟨⟨Z546,Z4056,Z7770,Z546⟩,⟨Z1419,Z5019,Z1419,Z1419⟩,⟨(R u106 Z2187 106),(R Z5587 u96 96),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z6648,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4270 u84 84) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),Z5136,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2320 109),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3209,Z6864,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3314 u96 96) u120 120),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨Z906,Z4336,Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5182,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z5814 u60 60) u124 124),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3566,(R (R Z7413 u16 16) u80 80),(R Z191 u84 84)⟩,⟨(R u88 Z1132 88),Z4555,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1852,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1852,Z1852⟩,⟨(R u49 Z2523 49),Z6204,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3765,(R Z7500 u64 64),(R u65 Z440 65)⟩,⟨Z1348,(R (R Z4934 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u39 Z2000 39),(R (R Z5496 u60 60) u124 124),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2743,Z6520,Z2743,Z2743⟩⟩,⟨⟨Z573,Z4134,(R Z7839 u64 64),Z573⟩,⟨(R u29 Z1475 29),(R Z5062 u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2233,(R (R Z5644 u60 60) u124 124),Z2233,Z2233⟩,⟨Z2990,(R Z6778 u64 64),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,Z7091,(R u1 Z45 1)⟩,⟨Z957,Z4398,Z957,Z957⟩,⟨(R u106 Z1755 106),Z5213,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u109 Z2409 109),Z5974,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3619,(R (R Z7441 u16 16) u80 80),(R Z270 u8 8)⟩,⟨(R Z1173 u24 24),Z4614,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1868,(R Z5380 u84 84),Z1868,Z1868⟩,⟨(R u113 Z2555 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3845,Z7619,(R u106 Z492 106)⟩,⟨Z1380,Z4964,Z1380,Z1380⟩,⟨(R u72 Z2071 72),Z5527,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2782 u120 120),Z6564,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z605,Z4187,Z605,Z605⟩,⟨(R u93 Z1496 93),Z5089,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u106 Z2269 106),Z5675,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3041,Z6800,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3451,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z997,(R (R Z4459 u60 60) u124 124),Z997,Z997⟩,⟨(R Z1817 u103 103),(R (R Z5255 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2472,Z6036,Z2472,Z2472⟩⟩,⟨⟨Z298,Z3672,(R (R Z7458 u16 16) u80 80),Z298⟩,⟨(R u29 Z1255 29),(R (R Z4700 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1943,(R Z5420 u96 96),Z1943,Z1943⟩,⟨(R u113 Z2602 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z522,Z3879,(R Z7747 u64 64),Z522⟩,⟨Z1406,Z4997,Z1406,Z1406⟩,⟨(R u106 Z2174 106),Z5554,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z2835 u120 120),Z6606,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z692 u16 16),Z4235,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1532 93),Z5113,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2305 45),(R Z5719 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3158,Z6844,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z139,Z3498,(R (R Z7303 u16 16) u80 80),Z139⟩,⟨(R u93 Z1077 93),(R Z4514 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,(R (R Z5300 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2507 113),Z6128,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3726,(R (R Z7477 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1321,Z4909,Z1321,Z1321⟩,⟨Z1967,Z5453,Z1967,Z1967⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6412,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z551,(R Z4079 u96 96),Z7778,Z551⟩,⟨Z1427,(R (R Z5026 u60 60) u124 124),Z1427,Z1427⟩,⟨Z2193,(R Z5599 u96 96),Z2193,Z2193⟩,⟨(R u49 Z2907 49),Z6668,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4278 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1569 29),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2324 109),Z5759,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3234 u64 64),Z6870,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35810 ok35810)
