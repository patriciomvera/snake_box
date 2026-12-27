import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s39385 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 1108015261108060268) (lf 90117)) (node (lf 26941055131685) (lf 963882476215304259) (lf 118760409694256) (lf 26941055131685)) (node (lf 100344827939107644646129676) (lf 7822230229749414133804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091565) (lf 1144026463994478664) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1188989884648439812) (lf 963856087936163868) (lf 6051207673089068548108) (lf 1188989884648439812)) (node (lf 31339638579221) (lf 1144052852273938499) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307415701) (lf 9297969756748374245422) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 9372081014206750490710) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 131954482970668) (lf 972867689397911572) (lf 1220629)) (node (lf 12416622761) (lf 8265006121918684200988) (lf 12416622761) (lf 12416622761)) (node (lf 8389369933) (lf 7527136372163099492404) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 936833944174329870) (lf 3195139) (lf 3195139))) (node (node (lf 1581213) (lf 100066497462326) (lf 9076680872263355498518) (lf 1581213)) (node (lf 4362575921) (lf 1008905283852566580) (lf 4362575921) (lf 4362575921)) (node (lf 7315693637) (lf 1080976072969388086) (lf 7315693637) (lf 7315693637)) (node (lf 3375413) (lf 101165472088112) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3309941) (lf 675614714117668872) (lf 1335443)) (node (lf 846771849111306380) (lf 123151745400899) (lf 8781541992974418231352) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 7527136367765052981292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503516619794991923246) (lf 1144037459110920264) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 42334217805837) (lf 95668786282531) (lf 972886380558991372) (lf 42334217805837)) (node (lf 101716973625493) (lf 6420241642551826022428) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248573974) (lf 7896071250339426730030) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140204310323415) (lf 85221278351368) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 954862087049461892) (lf 918841538044854318) (lf 7674728321559367811092) (lf 954862087049461892)) (node (lf 1564827) (lf 9298077833243826683932) (lf 1564827) (lf 1564827)) (node (lf 6510338127) (lf 918833285265195060) (lf 6510338127) (lf 6510338127)) (node (lf 3178765) (lf 1130512368053829652) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414894044026257412) (lf 131954483052598) (lf 7674593222366639472676) (lf 88255274414894044026257412)) (node (lf 46734143692805) (lf 131954281611328) (lf 46734143692805) (lf 46734143692805)) (node (lf 7986864231) (lf 9298122883533751631926) (lf 7986864231) (lf 7986864231)) (node (lf 3375425) (lf 891813891691561016) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 7305739390291907379208) (lf 11074084997)) (node (lf 91277957943850287122169894) (lf 1135023662652096579) (lf 9002947964452679057476) (lf 91277957943850287122169894)) (node (lf 53331750395977) (lf 7822338316140471222316) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194321) (lf 9298122895628379537484) (lf 16175194321) (lf 16175194321))) (node (node (lf 112710479093893) (lf 123158389915744) (lf 6789140487533087719438) (lf 112710479093893)) (node (lf 65424767508503) (lf 783712102304301084) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101272277) (lf 1080976072432517166) (lf 15101272277) (lf 15101272277)) (node (lf 1024123) (lf 1098963530357309448) (lf 1024123) (lf 1024123))) (node (node (lf 117659959222406) (lf 819754099167117364) (lf 6125057705276382412822) (lf 117659959222406)) (node (lf 8389107765) (lf 1080987066340999196) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 9371900851529957670964) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473693) (lf 891797948437413910) (lf 3473693) (lf 3473693))) (node (node (lf 88859811120685952352403462) (lf 954870336271843392) (lf 972885282657959972) (lf 88859811120685952352403462)) (node (lf 56630687899719) (lf 117659019165774) (lf 56630687899719) (lf 56630687899719)) (node (lf 1974503) (lf 918839882334961728) (lf 1974503) (lf 1974503)) (node (lf 3375437) (lf 1130533261996294212) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4764852231) (lf 878301993364799516) (lf 8781587002582412951560) (lf 4764852231)) (node (lf 167129056133164) (lf 131956429054048) (lf 1062968273274765392) (lf 167129056133164)) (node (lf 16309215443) (lf 9298122878036193493036) (lf 16309215443) (lf 16309215443)) (node (lf 13724904574675183108148) (lf 1144037459110920270) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14026924173) (lf 878307491996762156) (lf 9076861011850404134926) (lf 14026924173)) (node (lf 9076653869361651826838) (lf 9371756723147742019612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 1080987067548958766) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 1062934733606715404) (lf 2089087) (lf 2089087))) (node (node (lf 1279072873654419468) (lf 963869287243235380) (lf 118757322522646) (lf 1279072873654419468)) (node (lf 4362592303) (lf 819750800967778350) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 8265006136212335362102) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 118758262923300) (lf 3211559) (lf 3211559))) (node (node (lf 12416524455) (lf 10939383880) (lf 1107976775717486630) (lf 12416524455)) (node (lf 99740291179273090748661770) (lf 139654084231294) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 9298113881832055013440) (lf 16040943787) (lf 16040943787)) (node (lf 3359063) (lf 1130537660177088582) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1108016360619688046) (lf 1106053)) (node (lf 59926403964965) (lf 131955086164035) (lf 118761215098928) (lf 59926403964965)) (node (lf 130305886871693) (lf 9297969755648862617644) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 138546787237960) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1006739467) (lf 131951864864796) (lf 6789140486433576091660) (lf 1006739467)) (node (lf 31339638464533) (lf 810740302372831260) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 7527091332868290822190) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798700558169410289718) (lf 1144052859924365436) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5704491029) (lf 1144008874291871788) (lf 891794094777827348) (lf 5704491029)) (node (lf 516147) (lf 918820090991411228) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 8265006135112823734324) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 1071941932995690510) (lf 3318163) (lf 3318163))) (node (node (lf 15033958556) (lf 918841538581725238) (lf 8781541974282720559126) (lf 15033958556)) (node (lf 12953559225) (lf 864791195288076342) (lf 12953559225) (lf 12953559225)) (node (lf 6778560549) (lf 963870381587415094) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 138001863180336) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3309943) (lf 972859992011096072) (lf 872488965)) (node (lf 8707709974640019669132) (lf 138546787237955) (lf 1062968271664152632) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 8265006130714777223212) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192058031) (lf 954875276826361932) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9887797121271134789636) (lf 107214464679988) (lf 1062968268711362572) (lf 9887797121271134789636)) (node (lf 6936804533563976614036) (lf 774704902646890524) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 9371810776238875213870) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372058511608756486326) (lf 882790748243132424) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 188435) (lf 954858784151855150) (lf 972886381095862292) (lf 188435)) (node (lf 2056371) (lf 1008892084881047580) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 1080976072835170356) (lf 8523604055) (lf 8523604055)) (node (lf 3326221) (lf 1062934734143586324) (lf 3326221) (lf 3326221))) (node (node (lf 99517145063557) (lf 1144014371850010678) (lf 891802890870849572) (lf 99517145063557)) (node (lf 97926681079912863791333380) (lf 11274928200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 9371954895824997842998) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 1062950677531951160) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 98966985793588) (lf 7674728314962298044424) (lf 13221601413)) (node (lf 105015105872015) (lf 1144030866671910996) (lf 1098997069488488516) (lf 105015105872015)) (node (lf 132506252353741) (lf 9298077842039919706156) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986913395) (lf 1135039061183922252) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171471) (lf 138551552704636) (lf 8781388847497343172622) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 1080959578549895196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 1008901980485697582) (lf 761931) (lf 761931)) (node (lf 2089211) (lf 698136016963354636) (lf 2089211) (lf 2089211))) (node (node (lf 3825393673) (lf 864790088998453300) (lf 7305649325995941199894) (lf 3825393673)) (node (lf 12953559221) (lf 9372080982320913285148) (lf 12953559221) (lf 12953559221)) (node (lf 15101305041) (lf 9371909858729212428340) (lf 15101305041) (lf 15101305041)) (node (lf 3408159) (lf 118757658902550) (lf 3408159) (lf 3408159))) (node (node (lf 127005875314855) (lf 1008911880586788928) (lf 9076689887159191650340) (lf 127005875314855)) (node (lf 98531217821735768159698950) (lf 139649252048974) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175112361) (lf 1080976073640476736) (lf 16175112361) (lf 16175112361)) (node (lf 3408207) (lf 1130537660042870852) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9597689991) (lf 89620667236380) (lf 1071975467697684488) (lf 9597689991)) (node (lf 1466419) (lf 1135030259721961539) (lf 8781713142954398154832) (lf 1466419)) (node (lf 64327135158341) (lf 9371954890327439704108) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 1080981572540874836) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1155209) (lf 918828892922937388) (lf 7231799298206673846292) (lf 1155209)) (node (lf 3825655861) (lf 819740899323330588) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 1144046258425413678) (lf 1728667) (lf 1728667)) (node (lf 1148555360443678910) (lf 698139315632504846) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10537312397) (lf 131953476263988) (lf 7231952421693516349462) (lf 10537312397)) (node (lf 516151) (lf 95668786544686) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 918834384642572342) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 137999849750566) (lf 3326247) (lf 3326247))) (node (node (lf 11342749833) (lf 117658683621448) (lf 972886382303821862) (lf 11342749833)) (node (lf 1053954476615417994) (lf 7084333445201925619756) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13429788191944845590572) (lf 9298122889031309770816) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3490135) (lf 118761215451216) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 666607514862911496) (lf 1597573)) (node (lf 59926403915789) (lf 1144026466477916236) (lf 134154915053616) (lf 59926403915789)) (node (lf 130306960629957) (lf 7527091331768779194412) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368015970476) (lf 131955623100488) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13624254603) (lf 1135014318951071772) (lf 9002749775282748817420) (lf 13624254603)) (node (lf 93089501971846011145191444) (lf 918826693429919772) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9002984002601856041108) (lf 8264961095818015064110) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783975) (lf 1130480481410842632) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108525670547) (lf 810743594935025710) (lf 1098959680723877908) (lf 117108525670547)) (node (lf 11585104751533025017898) (lf 131951864905756) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16980353237) (lf 918833285130944564) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 1130485979774369812) (lf 3482023) (lf 3482023))) (node (node (lf 1351843) (lf 954863187500105782) (lf 1062968269382451222) (lf 1351843)) (node (lf 614467) (lf 1008906383364194358) (lf 614467) (lf 614467)) (node (lf 1876133) (lf 1144014369366589494) (lf 1876133) (lf 1876133)) (node (lf 3178809) (lf 14496784432) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 972868788104249352) (lf 1409392645)) (node (lf 26941189349391) (lf 963886879429279828) (lf 7674737355146901635140) (lf 26941189349391)) (node (lf 100949364644900102929465414) (lf 918828887084433452) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788374758) (lf 1135019264605536332) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 95118293049483) (lf 105564391104576) (lf 7674512145478718750734) (lf 95118293049483)) (node (lf 9002857884217955877012) (lf 7895981168451274506268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 1008901980485648430) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023641) (lf 936833943771676680) (lf 2023641) (lf 2023641))) (node (node (lf 5838921751) (lf 1008913530592428078) (lf 8707800032884510294036) (lf 5838921751)) (node (lf 9224227824150015983770) (lf 7896161312436369653788) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1040479) (lf 963869282075787316) (lf 1040479) (lf 1040479)) (node (lf 3326223) (lf 738675561106538518) (lf 3326223) (lf 3326223))) (node (node (lf 8412526040113757855906) (lf 107215269199936) (lf 1098968476816900132) (lf 8412526040113757855906)) (node (lf 117111747289221) (lf 16107503688) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892551) (lf 918839882200711232) (lf 1892551) (lf 1892551)) (node (lf 3293509) (lf 891820488761327684) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7231862348606289805445) (lf 783715955829489692) (lf 9076680864566774104072) (lf 7231862348606289805445)) (node (lf 1071961176664260774) (lf 131955757334595) (lf 8707800060372300988486) (lf 1071961176664260774)) (node (lf 131956429430988) (lf 1135001672419491884) (lf 131956429430988) (lf 131956429430988)) (node (lf 16309182643) (lf 131955623100494) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301723143) (lf 783720904101576748) (lf 828740400520232974) (lf 5301723143)) (node (lf 135802102669479) (lf 7084360458003596869660) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696389844770111562) (lf 8265096203806836424750) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 8389566573) (lf 738675560435449868) (lf 8389566573) (lf 8389566573))) (node (node (lf 153935386165268) (lf 918833290969448500) (lf 747680004737122326) (lf 153935386165268)) (node (lf 12685058221) (lf 94569274867756) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 1135039059573309492) (lf 876645) (lf 876645)) (node (lf 3522847) (lf 1071941933532561430) (lf 3522847) (lf 3522847))) (node (node (lf 8486322024707362447522) (lf 131954483134528) (lf 9002947946860493013028) (lf 8486322024707362447522)) (node (lf 1035945575395639430) (lf 1008923975550238806) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 963875879145553984) (lf 1925227) (lf 1925227)) (node (lf 3244369) (lf 1130517868967493702) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10134610055) (lf 918841536836894748) (lf 9076861008551869251592) (lf 10134610055)) (node (lf 12148170899) (lf 1144037463741677664) (lf 9076870070726705397868) (lf 12148170899)) (node (lf 12544308438262509879316) (lf 6715425586424339398702) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980549813) (lf 9371954912317672259668) (lf 16980549813) (lf 16980549813))) (node (node (lf 1204243) (lf 954857689941966892) (lf 8707538824106122330132) (lf 1204243)) (node (lf 106115288719541) (lf 1080963976596471836) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 7527091336166825705524) (lf 1810525) (lf 1810525)) (node (lf 8523849825) (lf 747682759824424974) (lf 8523849825) (lf 8523849825))) (node (node (lf 103914386137229) (lf 1135006070465912884) (lf 8707691947592964833302) (lf 103914386137229)) (node (lf 1040447) (lf 131953073651758) (lf 1040447) (lf 1040447)) (node (lf 1990891) (lf 1008906378532159542) (lf 1990891) (lf 1990891)) (node (lf 3457327) (lf 891803996086911014) (lf 3457327) (lf 3457327))) (node (node (lf 3154485291) (lf 138551552344136) (lf 9076861025044543668262) (lf 3154485291)) (node (lf 59928820162629) (lf 8264925065921484406828) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 9371954901322555981888) (lf 132507057873101) (lf 132507057873101)) (node (lf 3440987) (lf 1130534362313244752) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 7674512142180183867400) (lf 1597575)) (node (lf 90673421238057828838834188) (lf 116561319460942) (lf 972885284000137272) (lf 90673421238057828838834188)) (node (lf 8707854109071898132676) (lf 1080963977670213676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324271) (lf 131955757334600) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 42333143932939) (lf 1144021518205829148) (lf 118756651433996) (lf 42333143932939)) (node (lf 93091568025196665124454420) (lf 1008898685977493532) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426781003847) (lf 864786790799114286) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781943) (lf 698140414741495816) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136348821) (lf 864786790463569966) (lf 972878684514353172) (lf 117110136348821)) (node (lf 1548443) (lf 7822338307344378200092) (lf 1548443) (lf 1548443)) (node (lf 16980353181) (lf 1008905279020531764) (lf 16980353181) (lf 16980353181)) (node (lf 3211529) (lf 85222083657748) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 1008906383028650038) (lf 747687701318516772) (lf 1351717)) (node (lf 1663171) (lf 105564391194688) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 9298113876334496874550) (lf 16443547845) (lf 16443547845)) (node (lf 3473723) (lf 134150821412912) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 936823494652854280) (lf 4630683653)) (node (lf 61026184060943) (lf 131955623747668) (lf 9076689904751377694788) (lf 61026184060943)) (node (lf 1712209) (lf 131952938647596) (lf 1712209) (lf 1712209)) (node (lf 1144046262788341934) (lf 1080980472492359756) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 11611119757) (lf 117659019796566) (lf 7305586271203111387150) (lf 11611119757)) (node (lf 65424767508531) (lf 9371720694350722990108) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798001593970114710) (lf 918829986730311726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007225) (lf 1062934733338279944) (lf 2007225) (lf 2007225))) (node (node (lf 100065692762246) (lf 1135002771931029550) (lf 1071975468502990868) (lf 100065692762246)) (node (lf 4362575901) (lf 9371900838335818137628) (lf 4362575901) (lf 4362575901)) (node (lf 139653010940118) (lf 1144013269854961716) (lf 139653010940118) (lf 139653010940118)) (node (lf 3490073) (lf 137998776008726) (lf 3490073) (lf 3490073))) (node (node (lf 1368103) (lf 105558351306816) (lf 7674674287159932289060) (lf 1368103)) (node (lf 1026937276495052932) (lf 1008918477992099916) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 1008911876090298432) (lf 16040911015) (lf 16040911015)) (node (lf 3227975) (lf 118760410406980) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617319431) (lf 810733699330375708) (lf 9002902895471056437256) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 1135024766928781398) (lf 1062968272603676742) (lf 8781505959233624260750)) (node (lf 5839151123) (lf 1080980470344876076) (lf 5839151123) (lf 5839151123)) (node (lf 68727329300533) (lf 131955757334606) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11745222791) (lf 878300894926897196) (lf 972886380693209102) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 7822230220953321111580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 8265105211006091182126) (lf 2056413) (lf 2056413)) (node (lf 1139548161054703804) (lf 882790748511567884) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1269907) (lf 98961281540148) (lf 828744798566744086) (lf 1269907)) (node (lf 16980091053) (lf 963864889532268588) (lf 16980091053) (lf 16980091053)) (node (lf 843843) (lf 7527136373262611120182) (lf 843843) (lf 843843)) (node (lf 3260709) (lf 828752501791981604) (lf 3260709) (lf 3260709))) (node (node (lf 101716168335525) (lf 1144019869408149568) (lf 1108004266595762212) (lf 101716168335525)) (node (lf 44535120453641) (lf 131956429095008) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 1144019866924728384) (lf 16040960235) (lf 16040960235)) (node (lf 3424597) (lf 1130533262130511942) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355901063) (lf 954852741669879836) (lf 6051198665889813790732) (lf 13355901063)) (node (lf 16308920467) (lf 139654084190334) (lf 16308920467) (lf 16308920467)) (node (lf 119311307530437) (lf 810743595673223214) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461525) (lf 1080987070233313366) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161191059) (lf 1008900885470511148) (lf 6789140490831622602772) (lf 14161191059)) (node (lf 12953526455) (lf 7527136358968959959068) (lf 12953526455) (lf 12953526455)) (node (lf 6510321693) (lf 1080963978207084596) (lf 6510321693) (lf 6510321693)) (node (lf 211114689036352) (lf 828747553117241358) (lf 211114689036352) (lf 211114689036352))) (node (node (lf 157236471185422) (lf 1144021519816441908) (lf 972885281718435862) (lf 157236471185422)) (node (lf 12819292335) (lf 98967321378868) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 918834384776822838) (lf 1990819) (lf 1990819)) (node (lf 3244337) (lf 118758397141030) (lf 3244337) (lf 3244337))) (node (node (lf 11745452171) (lf 112163272900684) (lf 1071957873766367280) (lf 11745452171)) (node (lf 59928551661581) (lf 7084360466799689891884) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 112155421147208) (lf 139104396091621) (lf 139104396091621)) (node (lf 3318163) (lf 130856380489838) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3539297) (lf 1108015258960576620) (lf 90119)) (node (lf 26941055131661) (lf 963882483530252364) (lf 936857579513495600) (lf 26941055131661)) (node (lf 130306155323595) (lf 7896017206044386557996) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057627309) (lf 116553870327880) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11342520455) (lf 1008895937198424092) (lf 8707538819708075819020) (lf 11342520455)) (node (lf 64325255864371) (lf 1144052856904466556) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704738771093) (lf 9371756733043346669614) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826975031351) (lf 1135039062526099552) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1946329107) (lf 1135001675037114412) (lf 8707601874500905631764) (lf 1946329107)) (node (lf 12953526441) (lf 1080969474154692636) (lf 12953526441) (lf 12953526441)) (node (lf 6241755165) (lf 864790089736650804) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 1130517865209397262) (lf 3219847) (lf 3219847))) (node (node (lf 1843357) (lf 100060390514742) (lf 7674737329858134196246) (lf 1843357)) (node (lf 4362543153) (lf 131953476304948) (lf 4362543153) (lf 4362543153)) (node (lf 7315693605) (lf 9298077847537477845046) (lf 7315693605) (lf 7315693605)) (node (lf 3391797) (lf 101163324604464) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3162487) (lf 7231799291609604079624) (lf 1597587)) (node (lf 1062952877763674276) (lf 123158389325902) (lf 972891881070002232) (lf 1062952877763674276)) (node (lf 8707854109071898083468) (lf 864785691690139692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735787) (lf 138554572243016) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9887652997285959254020) (lf 95668787241006) (lf 8707754992490189996044) (lf 9887652997285959254020)) (node (lf 134702591025317) (lf 6641602571436743295004) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 8265006131814288850990) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310323383) (lf 137997836484616) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7822230220957683957892) (lf 95668451000366) (lf 972885281584218132) (lf 7822230220957683957892)) (node (lf 2056383) (lf 9371864809538799108124) (lf 2056383) (lf 2056383)) (node (lf 8523620447) (lf 7822338320538517733428) (lf 8523620447) (lf 8523620447)) (node (lf 3195149) (lf 936833944576983060) (lf 3195149) (lf 3195149))) (node (node (lf 99517413531813) (lf 1135007172595253302) (lf 972868789983297572) (lf 99517413531813)) (node (lf 55531042086981) (lf 1135012670488936512) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927751) (lf 9371909859828724056118) (lf 7449927751) (lf 7449927751)) (node (lf 3408193) (lf 1130512370469748792) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 7674674271766769500168) (lf 13221568645)) (node (lf 91277957943850287122169870) (lf 1135023667417153620) (lf 9076734940747651481668) (lf 91277957943850287122169870)) (node (lf 1513254010252525640) (lf 7896125292435443646508) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16175177937) (lf 9371909871923351961676) (lf 16175177937) (lf 16175177937))) (node (node (lf 112711552835717) (lf 16107503779) (lf 7231862345302922264590) (lf 112711552835717)) (node (lf 30239992635415) (lf 7822203199355556839452) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159866687700) (lf 9298077843139431333934) (lf 123159866687700) (lf 123159866687700)) (node (lf 1040507) (lf 1130537656016338952) (lf 1040507) (lf 1040507))) (node (node (lf 963870385950048390) (lf 819754092724666420) (lf 738672805482364950) (lf 963870385950048390)) (node (lf 4094009373) (lf 9371954881531346681884) (lf 4094009373) (lf 4094009373)) (node (lf 15101321433) (lf 8265105214304626065460) (lf 15101321433) (lf 15101321433)) (node (lf 3490077) (lf 1130512368188047382) (lf 3490077) (lf 3490077))) (node (node (lf 100617059377319) (lf 963875884313002048) (lf 7674737337554715590692) (lf 100617059377319)) (node (lf 56630687948871) (lf 123156577386574) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175128745) (lf 7822338327135587500096) (lf 16175128745) (lf 16175128745)) (node (lf 3391821) (lf 1071964473856475204) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617434119) (lf 864780749122306076) (lf 9002947931467330224136) (lf 2617434119)) (node (lf 1369129474381430828) (lf 131956428505155) (lf 1071975472529522768) (lf 1369129474381430828)) (node (lf 16309182611) (lf 9371909854331165917228) (lf 16309182611) (lf 16309182611)) (node (lf 16980549875) (lf 138554572243022) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171593) (lf 94568939323436) (lf 6124994653782087483412) (lf 1171593)) (node (lf 9076653868811560468630) (lf 7084369465202851627036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 9298167915131978907694) (lf 1826971) (lf 1826971)) (node (lf 8523800687) (lf 1071941932861472780) (lf 8523800687) (lf 8523800687))) (node (node (lf 1279072875734867988) (lf 963869282075697204) (lf 1062931982679670806) (lf 1279072875734867988)) (node (lf 532543) (lf 864786797241565230) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 1080969475899523126) (lf 1990885) (lf 1990885)) (node (lf 3227943) (lf 1062939682415673380) (lf 3227943) (lf 3227943))) (node (node (lf 11342766217) (lf 13086867528) (lf 7231952430489609371686) (lf 11342766217)) (node (lf 15772262603) (lf 1144052855092527228) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 9371900858127027437632) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408215) (lf 1107994370387132486) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 972854494452875272) (lf 1138821)) (node (lf 26941055082509) (lf 131955087138892) (lf 1062963868517138480) (lf 26941055082509)) (node (lf 130306155323589) (lf 9371756731943835041836) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167116) (lf 139646433083464) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2885804043) (lf 131954482839580) (lf 7305649320498383061004) (lf 2885804043)) (node (lf 64325255864357) (lf 819747501627588636) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406084) (lf 819750794927980590) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783987) (lf 85221278965768) (lf 17114783987) (lf 17114783987))) (node (node (lf 5704687637) (lf 1144008871808360492) (lf 936830091722620948) (lf 5704687637)) (node (lf 516139) (lf 85767142047772) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 1080969475765305396) (lf 16980386013) (lf 16980386013)) (node (lf 3326211) (lf 1130534357884059662) (lf 3326211) (lf 3326211))) (node (node (lf 1335331) (lf 100066497511478) (lf 9002902903167637831702) (lf 1335331)) (node (lf 106115624304824) (lf 918834390816620598) (lf 106115624304824) (lf 106115624304824)) (node (lf 1941733) (lf 1008906378532208694) (lf 1941733) (lf 1941733)) (node (lf 3408183) (lf 108862053597232) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3342711) (lf 7674584199774221926408) (lf 1409359877)) (node (lf 1062952877763625100) (lf 138551552344142) (lf 1071975470918910008) (lf 1062952877763625100)) (node (lf 61028331806735) (lf 1080969475228434476) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735727) (lf 963882476215320652) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10537246859) (lf 100066833752118) (lf 8781713105571002810380) (lf 10537246859)) (node (lf 9002857885867424759972) (lf 7527046286976412385308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 95662746697774) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023669) (lf 1130511267736879112) (lf 2023669) (lf 2023669))) (node (node (lf 188423) (lf 963865988708352046) (lf 8707754996888236507156) (lf 188423)) (node (lf 1400987) (lf 131951864954908) (lf 1400987) (lf 1400987)) (node (lf 778327) (lf 9298077846437966217268) (lf 778327) (lf 778327)) (node (lf 3211535) (lf 1071941933398343700) (lf 3211535) (lf 3211535))) (node (node (lf 99517413499013) (lf 1144014369366499382) (lf 936838887815643172) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 116559507521608) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 1135039059707527222) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 1071957876786708536) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 92369916755996) (lf 972885280778911752) (lf 11074183301)) (node (lf 131403384938639) (lf 1008923970718318659) (lf 1108004268743245892) (lf 131403384938639)) (node (lf 15101206733) (lf 9371864818334892130348) (lf 15101206733) (lf 15101206733)) (node (lf 16577896691) (lf 1144046260438679628) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154239499) (lf 139649252352126) (lf 9002749776382260445198) (lf 3154239499)) (node (lf 93696104703966975552176150) (lf 9297942725255005323292) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1007709) (lf 131953072914478) (lf 1007709) (lf 1007709)) (node (lf 2056435) (lf 698139315498287116) (lf 2056435) (lf 2056435))) (node (node (lf 3825377289) (lf 878307492533633076) (lf 7674584207470803320854) (lf 3825377289)) (node (lf 12953559213) (lf 783720904437121068) (lf 12953559213) (lf 12953559213)) (node (lf 15101272273) (lf 1080987067951611956) (lf 15101272273) (lf 15101272273)) (node (lf 3440927) (lf 118757323137046) (lf 3440927) (lf 3440927))) (node (node (lf 100617059360903) (lf 1008911876090257472) (lf 972891879727824932) (lf 100617059360903)) (node (lf 126458200121538) (lf 1008922876038611028) (lf 126458200121538) (lf 126458200121538)) (node (lf 1876137) (lf 9298077853035035983936) (lf 1876137) (lf 1876137)) (node (lf 3457359) (lf 1107993270875504708) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10134560903) (lf 107212853280796) (lf 1098997065461956616) (lf 10134560903)) (node (lf 3691421747) (lf 1135030264486920288) (lf 9076861048134287851600) (lf 3691421747)) (node (lf 64327135043605) (lf 1135039059036438572) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 9298122900026426048596) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1712269) (lf 918841537910636588) (lf 7305586274501646270484) (lf 1712269)) (node (lf 4362543159) (lf 7822239228152575868956) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 9372080992216517935150) (lf 2056395) (lf 2056395)) (node (lf 1148555360443547838) (lf 698140415144149006) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12684861589) (lf 131953475477556) (lf 7305739397988488773654) (lf 12684861589)) (node (lf 8523341879) (lf 954858789789138990) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 100060793208886) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 1130504672680280102) (lf 3391789) (lf 3391789))) (node (node (lf 12416524425) (lf 117660831105096) (lf 972891879862042662) (lf 12416524425)) (node (lf 1679437) (lf 7527055302971760164908) (lf 1679437) (lf 1679437)) (node (lf 13429720636300764741676) (lf 9371909865326282195008) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3539287) (lf 138003206504528) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 6789068426640514777096) (lf 1138823)) (node (lf 90671650296583557193433100) (lf 1144026463994478659) (lf 1108015258624950320) (lf 90671650296583557193433100)) (node (lf 121509793800333) (lf 819749695416352812) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298226494919463764140) (lf 1135023662652096584) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7453250302387237781643) (lf 1144000075715076124) (lf 828739301008605196) (lf 7453250302387237781643)) (node (lf 93091568025198314593337380) (lf 92369446354972) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002017000365523092) (lf 1080963977804431406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783959) (lf 698136016694919176) (lf 17114783959) (lf 17114783959))) (node (node (lf 117110136283283) (lf 819750800632234030) (lf 7231952420594004721684) (lf 117110136283283)) (node (lf 1564861) (lf 1134992876326420508) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 98961281581108) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 738675560972320788) (lf 3514795) (lf 3514795))) (node (node (lf 1368227) (lf 954863182198366262) (lf 1098997066401480726) (lf 1368227)) (node (lf 680003) (lf 131953610522678) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 7896161326730020814902) (lf 16443613413) (lf 16443613413)) (node (lf 3277113) (lf 129752774836272) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 8707610875103090622472) (lf 2483134469)) (node (lf 34637904994343) (lf 963886874261880899) (lf 972886384317087812) (lf 34637904994343)) (node (lf 100948774286038799349235726) (lf 94563235069996) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9372026984762366017710) (lf 1144026463994495052) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10537246853) (lf 107215269986368) (lf 6051207674188580175886) (lf 10537246853)) (node (lf 9002857885867424645268) (lf 8264916049926136627228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 131953072865326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023609) (lf 1130517864806744072) (lf 2023609) (lf 2023609))) (node (node (lf 3691175955) (lf 131953073610798) (lf 8781587009179482718228) (lf 3691175955)) (node (lf 1548349) (lf 8265096193911231774748) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 1008905279020580916) (lf 15101321431) (lf 15101321431)) (node (lf 3375385) (lf 747682760361295894) (lf 3375385) (lf 3375385))) (node (node (lf 8412490009117514285188) (lf 918839882200670272) (lf 1107975676205858852) (lf 8412490009117514285188)) (node (lf 1026937276964839618) (lf 138549740404808) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892519) (lf 105558351347776) (lf 1892519) (lf 1892519)) (node (lf 3342661) (lf 1130512371275055172) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 783712101566103580) (lf 7674737322161552801800) (lf 1105927)) (node (lf 1071952929991475342) (lf 131955758227542) (lf 8781587036667273412678) (lf 1071952929991475342)) (node (lf 1728595) (lf 1144008871808450604) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1135023662652096590) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 878297596391964716) (lf 118756785651726) (lf 5301985295)) (node (lf 100617327796375) (lf 810733699665920028) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 1080980470479093806) (lf 1827037) (lf 1827037)) (node (lf 8389500989) (lf 747682759690207244) (lf 8389500989) (lf 8389500989))) (node (node (lf 153935386165256) (lf 918833285130903604) (lf 7231871356900223533078) (lf 153935386165256)) (node (lf 12685058205) (lf 918828893258481708) (lf 12685058205) (lf 12685058205)) (node (lf 942181) (lf 1144046258828066868) (lf 942181) (lf 942181)) (node (lf 3178789) (lf 1107970730551590934) (lf 3178789) (lf 3178789))) (node (node (lf 8486285992611741450374) (lf 1135012670153392192) (lf 9076734923155465437220) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 131955758006358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 1008911876090347584) (lf 7449976939) (lf 7449976939)) (node (lf 3342673) (lf 118760544624710) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11208351879) (lf 89620667285532) (lf 6051171644292049518604) (lf 11208351879)) (node (lf 16308936883) (lf 138554572562556) (lf 9076897092324469669996) (lf 16308936883)) (node (lf 12544308434414017740820) (lf 7084360467899201519662) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443547861) (lf 1135039061720793172) (lf 16443547861) (lf 16443547861))) (node (node (lf 1543675923) (lf 954857684640227372) (lf 9002686729286012026900) (lf 1543675923)) (node (lf 101717107974313) (lf 9297978754052024352796) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321749) (lf 819754093462863924) (lf 6510321749) (lf 6510321749)) (node (lf 8523849793) (lf 1130494775464869902) (lf 8523849793) (lf 8523849793))) (node (node (lf 8117414155484147122316) (lf 1135014320561684532) (lf 9002839852772854530070) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 1144009974139043886) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 131953609736246) (lf 1925315) (lf 1925315)) (node (lf 3506479) (lf 1130512369261789222) (lf 3506479) (lf 3506479))) (node (node (lf 11745468587) (lf 139646433034307) (lf 936849882931986480) (lf 11745468587)) (node (lf 44535388872717) (lf 1080959579623637036) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 1135039060378615872) (lf 132507057873069) (lf 132507057873069)) (node (lf 3473755) (lf 1098992668690514000) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 972858892499451912) (lf 1204363)) (node (lf 130303739125925) (lf 117658683621454) (lf 9076680890955053170744) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 9297978762848117375020) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438291503) (lf 1135024762163740744) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 24740957888517) (lf 94569275613228) (lf 1098955282677366796) (lf 24740957888517)) (node (lf 93091568025198314593222676) (lf 131952670900252) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 7527136368864564609070) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577650871) (lf 738675560167014408) (lf 16577650871) (lf 16577650871))) (node (node (lf 810733704834072708) (lf 878307492130979886) (lf 8707691946493453205524) (lf 810733704834072708)) (node (lf 2056381) (lf 7896125283639350624284) (lf 2056381) (lf 2056381)) (node (lf 9298167940976408625308) (lf 131953475518516) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3227913) (lf 828747553519894548) (lf 3227913) (lf 3227913))) (node (node (lf 10773132750418740527108) (lf 1008906378532118582) (lf 6789149506826970382372) (lf 10773132750418740527108)) (node (lf 1728707) (lf 954868685393788992) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 9371900852629469298742) (lf 16443547813) (lf 16443547813)) (node (lf 3506491) (lf 135250333057072) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 118756382998536) (lf 4630814725)) (node (lf 25841409253391) (lf 131955623100483) (lf 972891881875308612) (lf 25841409253391)) (node (lf 44535523156041) (lf 1135001672419442732) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144045712696983726) (lf 9298113888429124780108) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13758603405) (lf 117660831776854) (lf 8781325797102559870990) (lf 13758603405)) (node (lf 34638441930775) (lf 6715398554930970476572) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709622509781) (lf 7822338317239982850094) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443449529) (lf 1130533257969762312) (lf 16443449529) (lf 16443449529))) (node (node (lf 117657878806662) (lf 1135014320159031342) (lf 1098997066267262996) (lf 117657878806662)) (node (lf 8389140541) (lf 1080981568782778396) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 7896161325630509187124) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 828747553654112278) (lf 3375389) (lf 3375389))) (node (node (lf 10846928735012479320070) (lf 107215269249088) (lf 972878685588095012) (lf 10846928735012479320070)) (node (lf 8412670172895966150788) (lf 131955086917708) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 131954280824896) (lf 16577781959) (lf 16577781959)) (node (lf 3293511) (lf 118760410144836) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764803079) (lf 878300893853155356) (lf 9076689871766028861448) (lf 4764803079)) (node (lf 35737416622125) (lf 1144031964036055126) (lf 1071975471858434118) (lf 35737416622125)) (node (lf 14430150867) (lf 9298113870836938735660) (lf 14430150867) (lf 14430150867)) (node (lf 68727329169461) (lf 1135024762163740750) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95667109314694) (lf 819749701120606252) (lf 972891878251429902) (lf 95667109314694)) (node (lf 9076653869361651925158) (lf 7896017197248293535772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 1080981569990737966) (lf 1810587) (lf 1810587)) (node (lf 1139548161054572732) (lf 891797947766325260) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1269899) (lf 107214463942708) (lf 882787994900496406) (lf 1269899)) (node (lf 16980091037) (lf 1008900885806055468) (lf 16980091037) (lf 16980091037)) (node (lf 942147) (lf 864791189248278582) (lf 942147) (lf 942147)) (node (lf 3309861) (lf 882795697320525860) (lf 3309861) (lf 3309861))) (node (node (lf 92919941079177) (lf 1144019866924638272) (lf 9076861023945032040484) (lf 92919941079177)) (node (lf 44535120437257) (lf 1135030262674980960) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 7896161332227578953792) (lf 15906726091) (lf 15906726091)) (node (lf 3473749) (lf 1071965573368102982) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13356032135) (lf 954848888547205148) (lf 666609713886167052) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 139654083887171) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470319301) (lf 7896017207143898185774) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 9371954913417183887446) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013723795) (lf 1008900880973979692) (lf 7231862348601457147924) (lf 12013723795)) (node (lf 12416639145) (lf 864776895597117468) (lf 12416639145) (lf 12416639145)) (node (lf 6241820749) (lf 9297978767246163886132) (lf 6241820749) (lf 6241820749)) (node (lf 211114554818624) (lf 882790748645785614) (lf 211114554818624) (lf 211114554818624))) (node (node (lf 157236471513110) (lf 864791194952532022) (lf 8707745990788493377558) (lf 157236471513110)) (node (lf 17114325175) (lf 98967321428020) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 7822338321638029361206) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260721) (lf 1062940781927301158) (lf 3260721) (lf 3260721))) (node (node (lf 15772016811) (lf 954875282128011340) (lf 1107986671322202160) (lf 15772016811)) (node (lf 100344827939109294114947140) (lf 810742495758942252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823949) (lf 954875276826345544) (lf 132507057823949) (lf 132507057823949)) (node (lf 3375457) (lf 134154915373172) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548871) (lf 3162467) (lf 1130538762238869612) (lf 548871)) (node (lf 59926672416811) (lf 1008918473160097859) (lf 118760543928368) (lf 59926672416811)) (node (lf 130305886871749) (lf 8264952087519248678956) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 117653516173384) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11342520453) (lf 1008892084880957468) (lf 6125057699778824273932) (lf 11342520453)) (node (lf 29140480991253) (lf 774711505353801756) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 7084369475098456277038) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798732086116386390102) (lf 1144046261780856928) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 46731190509587) (lf 1135001672419401772) (lf 972868788909555732) (lf 46731190509587)) (node (lf 864792845495992488) (lf 9298023790048298139676) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389369885) (lf 7822284277342989189172) (lf 8389369885) (lf 8389369885)) (node (lf 3227907) (lf 118757658837006) (lf 3227907) (lf 3227907))) (node (node (lf 15101075613) (lf 107214598111286) (lf 972886381230080022) (lf 15101075613)) (node (lf 11806208975238779568176) (lf 1135006073419169844) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564549) (lf 9371864823832450269238) (lf 7852564549) (lf 7852564549)) (node (lf 3424565) (lf 138001057775664) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7305586267904576503816) (lf 7158066364012550996100)) (node (lf 1062944631225090188) (lf 16106766403) (lf 8781587028970692018232) (lf 1062944631225090188)) (node (lf 44535523139655) (lf 7822284272944942678060) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192090799) (lf 139654083887176) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9887797112474035109892) (lf 107214062026798) (lf 972891878117212172) (lf 9887797112474035109892)) (node (lf 134702859460757) (lf 6715389547731715719196) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415303) (lf 1080969475362652206) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310192311) (lf 828747552714588168) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 954862087519248516) (lf 107214061289518) (lf 9076680871163843870740) (lf 954862087519248516)) (node (lf 1466539) (lf 954848888547295260) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 7896125296833490157620) (lf 794719) (lf 794719)) (node (lf 3244301) (lf 1130517865612050452) (lf 3244301) (lf 3244301))) (node (node (lf 95119098552453) (lf 1135007169977540662) (lf 828752495148138532) (lf 95119098552453)) (node (lf 46734412128261) (lf 1144019869743693888) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927719) (lf 1080987068085829686) (lf 7449927719) (lf 7449927719)) (node (lf 3440961) (lf 936849887965347896) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 3277185) (lf 972878683709046792) (lf 10000375941)) (node (lf 91277957943849737030778894) (lf 1144030864524427348) (lf 1062968272469459012) (lf 91277957943849737030778894)) (node (lf 1513262256791076940) (lf 8265060173910305767468) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 132507124990160) (lf 1080987069562224716) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 112711552966797) (lf 16107724968) (lf 7305649321597894688782) (lf 112711552966797)) (node (lf 65424633159703) (lf 7895990175650529263644) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 9371864819434403758126) (lf 778333) (lf 778333)) (node (lf 1007723) (lf 1107970729612066824) (lf 1007723) (lf 1007723))) (node (node (lf 1543675913) (lf 878301994975412276) (lf 6789140491931134230550) (lf 1543675913)) (node (lf 8389107757) (lf 1135039057962696732) (lf 8389107757) (lf 8389107757)) (node (lf 15101321425) (lf 1080981570393391156) (lf 15101321425) (lf 15101321425)) (node (lf 3522845) (lf 936833944711200790) (lf 3522845) (lf 3522845))) (node (node (lf 96218610196615) (lf 963875879145463872) (lf 972886382169604132) (lf 96218610196615)) (node (lf 98531217785703672605851654) (lf 16107503694) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892521) (lf 7896125303430559924288) (lf 1892521) (lf 1892521)) (node (lf 3457357) (lf 1130534361507938372) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764917767) (lf 864776894858919964) (lf 9076734907762302648328) (lf 4764917767)) (node (lf 167130062790702) (lf 131956429316192) (lf 1098997070293794896) (lf 167130062790702)) (node (lf 8929188018558074372242) (lf 1080987067414741036) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662549) (lf 139654083887182) (lf 16443662549) (lf 16443662549))) (node (node (lf 14026924169) (lf 107213927022636) (lf 675621311187435540) (lf 14026924169)) (node (lf 1515577) (lf 819740898920677404) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 9371954891426951331886) (lf 1728715) (lf 1728715)) (node (lf 115457101795695841518534718) (lf 1098963530625744908) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1279072875734867980) (lf 1008905283517022260) (lf 1071939182068629526) (lf 1279072875734867980)) (node (lf 8523358271) (lf 95668786495534) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 9298023804341949300790) (lf 1876163) (lf 1876163)) (node (lf 3260711) (lf 1071946881670430756) (lf 3260711) (lf 3260711))) (node (node (lf 101716168319113) (lf 116561319460936) (lf 7305793449980110340134) (lf 101716168319113)) (node (lf 13758980235) (lf 6641611587432091074604) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 8265105220901695832128) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 1130538759688732742) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 8707493781512778776584) (lf 1204357)) (node (lf 59926672416805) (lf 1135019267223158860) (lf 129756868476976) (lf 59926672416805)) (node (lf 114912724033677) (lf 7084369473998944649260) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368016167084) (lf 963886874261880904) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9597722763) (lf 1134996726765027356) (lf 7674584201973245181964) (lf 9597722763)) (node (lf 64325255864341) (lf 864783497901375516) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 7822239238048180518958) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880279) (lf 129752774959212) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801187861) (lf 1144021519279570988) (lf 118757188304916) (lf 46732801187861)) (node (lf 1007679) (lf 954848888547246108) (lf 1007679) (lf 1007679)) (node (lf 15101304989) (lf 9298023803242437673012) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 1098963530759962638) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 100060793167926) (lf 9076689879462610255894) (lf 303139)) (node (lf 565315) (lf 100066833055798) (lf 565315) (lf 565315)) (node (lf 2007269) (lf 131953609785398) (lf 2007269) (lf 2007269)) (node (lf 3424567) (lf 138001997414448) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 972867688592605192) (lf 2483101701)) (node (lf 1433647) (lf 139646433083459) (lf 1098997068683182136) (lf 1433647)) (node (lf 43435743043599) (lf 9298023798844391161900) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203773485231) (lf 1008918473160114252) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11610988683) (lf 107214598897718) (lf 9076861010750892507148) (lf 11610988683)) (node (lf 9002857885867424759956) (lf 774704903049543708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 954858784151896110) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896665) (lf 891797947497889800) (lf 16577896665) (lf 16577896665))) (node (node (lf 450583) (lf 1008901984982138926) (lf 8781541973183208931348) (lf 450583)) (node (lf 2056363) (lf 1134992876326469660) (lf 2056363) (lf 2056363)) (node (lf 8523604047) (lf 9371864822732938641460) (lf 8523604047) (lf 8523604047)) (node (lf 3244303) (lf 1130534358286712852) (lf 3244303) (lf 3244303))) (node (node (lf 125906229502117) (lf 105564055601216) (lf 118758262046756) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 117659019165768) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1958119) (lf 1144046258962284598) (lf 1958119) (lf 1958119)) (node (lf 3195205) (lf 1130534360702631992) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 107213659275292) (lf 8707745983091911983112) (lf 13221666949)) (node (lf 131404458745999) (lf 1008923977362178134) (lf 9076861041537218084932) (lf 131404458745999)) (node (lf 16174948557) (lf 1008900880974069804) (lf 16174948557) (lf 16174948557)) (node (lf 16443662547) (lf 9372081008709192351820) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723147) (lf 139651064332414) (lf 9076536752677232869390) (lf 5301723147)) (node (lf 93696104730989123407757334) (lf 9371729701549977747484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007711) (lf 1135002771931119662) (lf 1007711) (lf 1007711)) (node (lf 2056427) (lf 666609718919331852) (lf 2056427) (lf 2056427))) (node (node (lf 1261038683465875464) (lf 98966985834548) (lf 972867689532129302) (lf 1261038683465875464)) (node (lf 12953559197) (lf 810742502201393196) (lf 12953559197) (lf 12953559197)) (node (lf 1013431976714764496) (lf 9298167918430513791028) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473695) (lf 138003206029334) (lf 3473695) (lf 3473695))) (node (node (lf 127005875364007) (lf 131954281570368) (lf 8707800041680603316260) (lf 127005875364007)) (node (lf 117661100425350) (lf 131955623788628) (lf 117661100425350) (lf 117661100425350)) (node (lf 1974441) (lf 9371864829330008408128) (lf 1974441) (lf 1974441)) (node (lf 3178833) (lf 1130538759554515012) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208302727) (lf 918823944650850332) (lf 1108004264716713992) (lf 11208302727)) (node (lf 7717953587) (lf 1144037461594194016) (lf 1099008065946943596) (lf 7717953587)) (node (lf 12544308438262509879364) (lf 1144046258291195948) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980549861) (lf 9371909876321398472788) (lf 16980549861) (lf 16980549861))) (node (node (lf 1712265) (lf 94568939372588) (lf 7674521155976508391444) (lf 1712265)) (node (lf 4362543157) (lf 7896026204447548293148) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 7084369478396991160372) (lf 1663131) (lf 1663131)) (node (lf 1148555359906676926) (lf 1130485979371716622) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12684861581) (lf 131954483036212) (lf 7674674279463350894614) (lf 12684861581)) (node (lf 516143) (lf 963865989043896366) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 954863182198407222) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 882796796832153638) (lf 3457325) (lf 3457325))) (node (node (lf 828755251310133384) (lf 16107724872) (lf 8707800042780114944038) (lf 828755251310133384)) (node (lf 44535388921925) (lf 783720898397323308) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429788191944442740780) (lf 1080987068756918336) (lf 13429788191944442740780) (lf 13429788191944442740780)) (node (lf 3359067) (lf 1062963871671484496) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3162479) (lf 7231790284410349322248) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 1144026468625399884) (lf 7305793459875714990136) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 7896026213243641315372) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 1144030862041055304) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1155085) (lf 1144003926019784732) (lf 891789696731316236) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 954855490448949276) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834291348) (lf 9297978763947629002798) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114783927) (lf 1130481580922486792) (lf 17114783927) (lf 17114783927))) (node (node (lf 99516339626117) (lf 819750794189783086) (lf 7305739396888977145876) (lf 99516339626117)) (node (lf 1548467) (lf 1144000075715379228) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 954862082686779444) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 747682760227078164) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 963870386754863158) (lf 1108004265656238102) (lf 1400995)) (node (lf 1614019) (lf 105564391145536) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 8265096208204882935862) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 130852286480432) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 882780298319101960) (lf 4630618117)) (node (lf 26941189316623) (lf 1008922875703066708) (lf 8707755023276515573828) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 954857684640268332) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080995317913796782) (lf 7896161338824648720460) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11610988677) (lf 13087604808) (lf 6124994650483552600078) (lf 11610988677)) (node (lf 1499191) (lf 1080958479038251036) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 1135002771931070510) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577667257) (lf 118757658787848) (lf 16577667257) (lf 16577667257))) (node (node (lf 5838921751) (lf 131953072824366) (lf 9002947938064399990804) (lf 5838921751)) (node (lf 4362575925) (lf 1080980469271134236) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 131953475567668) (lf 17114603743) (lf 17114603743)) (node (lf 3408153) (lf 1130494776001740822) (lf 3408153) (lf 3408153))) (node (node (lf 8412526037914533249156) (lf 918841539252813888) (lf 7231952429390097743908) (lf 8412526037914533249156)) (node (lf 954875284410613892) (lf 139649252048968) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577847527) (lf 954868679756546112) (lf 16577847527) (lf 16577847527)) (node (lf 3162439) (lf 936856485035114564) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1006706695) (lf 878297595318222876) (lf 972886380290555912) (lf 1006706695)) (node (lf 1071961176664260750) (lf 1135024764781297750) (lf 9002947965552190685254) (lf 1071961176664260750)) (node (lf 5839167571) (lf 7896161321232462676012) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 1144030862041055310) (lf 2007157) (lf 2007157))) (node (node (lf 9961593105863866925062) (lf 810742501865848876) (lf 972878684111699982) (lf 9961593105863866925062)) (node (lf 135801968418983) (lf 7527082315773431414812) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 9298113871936450363438) (lf 1810643) (lf 1810643)) (node (lf 114852565098911132447113276) (lf 85221546786828) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 153935386148872) (lf 918841538447507508) (lf 972868789043773462) (lf 153935386148872)) (node (lf 16980091061) (lf 94569274916908) (lf 16980091061) (lf 16980091061)) (node (lf 827427) (lf 9372080995515052818484) (lf 827427) (lf 827427)) (node (lf 3195173) (lf 747687708499165220) (lf 3195173) (lf 3195173))) (node (node (lf 8486322021408760414342) (lf 1135012667535679552) (lf 1062968270321975332) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 1135024765116842070) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742795) (lf 131954280874048) (lf 7315742795) (lf 7315742795)) (node (lf 3375445) (lf 138003206422598) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13355835527) (lf 85767142006812) (lf 8707502790911056789516) (lf 13355835527)) (node (lf 12282388627) (lf 138554572243011) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 810743595270570030) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443547829) (lf 1144046260975550548) (lf 16443547829) (lf 16443547829))) (node (node (lf 10134659219) (lf 954870334929666092) (lf 6125057704176870785044) (lf 10134659219)) (node (lf 12416639157) (lf 9371765730346996776988) (lf 12416639157) (lf 12416639157)) (node (lf 6510321741) (lf 7822239241346715402292) (lf 6510321741) (lf 6510321741)) (node (lf 8523620417) (lf 85221681004558) (lf 8523620417) (lf 8523620417))) (node (node (lf 4228046863) (lf 1144013272338382900) (lf 7305793441184017317910) (lf 4228046863)) (node (lf 12953575599) (lf 819754099502661684) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 1135007169977581622) (lf 1925283) (lf 1925283)) (node (lf 3178801) (lf 936839992360697894) (lf 3178801) (lf 3178801))) (node (node (lf 11611234443) (lf 139651063988296) (lf 118759604289584) (lf 11611234443)) (node (lf 59928820162573) (lf 9297942734051098345516) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 1144046259633373248) (lf 139104127639757) (lf 139104127639757)) (node (lf 3490139) (lf 1107999867945271376) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335435) (lf 3178869) (lf 8707529810309797806088) (lf 1335435)) (node (lf 130304812884133) (lf 117653516173379) (lf 7674737348549831868472) (lf 130304812884133)) (node (lf 8707800064226900869260) (lf 9371765739143089799212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438094895) (lf 1144031961552699464) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 42333143932933) (lf 94569274826796) (lf 8707691942095406694412) (lf 42333143932933)) (node (lf 101716973740197) (lf 1134999475544096796) (lf 101716973740197) (lf 101716973740197)) (node (lf 12617996332616565440534) (lf 864786791201767470) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310421719) (lf 747682759421771784) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 954848892909928580) (lf 107214061240366) (lf 9002839851673342902292) (lf 954848892909928580)) (node (lf 1564851) (lf 8265060165114212745244) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 1135006070465953844) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 882790749048438804) (lf 3293449) (lf 3293449))) (node (node (lf 10773348923200854310916) (lf 131953610481718) (lf 7231871364596804927524) (lf 10773348923200854310916)) (node (lf 1613893) (lf 963875884648546368) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 8265105215404137693238) (lf 15369543845) (lf 15369543845)) (node (lf 3522875) (lf 882806692436803640) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 1062924286098276360) (lf 9463472261)) (node (lf 61026049777679) (lf 131955624009812) (lf 8707800059272789360708) (lf 61026049777679)) (node (lf 53331750412365) (lf 1144008871808401452) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194349) (lf 9371900864724097204300) (lf 16175194349) (lf 16175194349))) (node (node (lf 13758734477) (lf 123156577935456) (lf 6125057700878335901710) (lf 13758734477)) (node (lf 31339772698647) (lf 7084333436405832597532) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384981) (lf 7896125293534955274286) (lf 14564384981) (lf 14564384981)) (node (lf 1777849) (lf 1071941932593037320) (lf 1777849) (lf 1777849))) (node (node (lf 117659959222418) (lf 1144009973803499566) (lf 9003074038853966594068) (lf 117659959222418)) (node (lf 4094074925) (lf 9298122869240100470812) (lf 4094074925) (lf 4094074925)) (node (lf 6510338129) (lf 8265096207105371308084) (lf 6510338129) (lf 6510338129)) (node (lf 3391773) (lf 828744803063103510) (lf 3391773) (lf 3391773))) (node (node (lf 10847144907794593103878) (lf 954868685058244672) (lf 8707691955289546227748) (lf 10847144907794593103878)) (node (lf 1630279) (lf 1135019267558703180) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1135012667535720512) (lf 16577781927) (lf 16577781927)) (node (lf 3342663) (lf 138003206406212) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543626759) (lf 819744752848519196) (lf 972891877848776712) (lf 1543626759)) (node (lf 1369129474381430828) (lf 1144031961552699459) (lf 1098997069622706246) (lf 1369129474381430828)) (node (lf 16309199059) (lf 8265105209906579554348) (lf 16309199059) (lf 16309199059)) (node (lf 13724936101522781798484) (lf 1144031961552699470) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9597722761) (lf 864785697394393132) (lf 8707800029585975410702) (lf 9597722761)) (node (lf 9076653869361651925142) (lf 8264952078723155656732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 9298122879135705120814) (lf 1827027) (lf 1827027)) (node (lf 1139548160517701820) (lf 936833944040112140) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1286173) (lf 954862087988478004) (lf 891795194289455126) (lf 1286173)) (node (lf 1564735) (lf 131952939434028) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 7822284278442500816950) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 891802896575283236) (lf 3326245) (lf 3326245))) (node (node (lf 11342766245) (lf 1144021520621748288) (lf 828753594659766310) (lf 11342766245)) (node (lf 1663051) (lf 1144037461929738336) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 8265096213702441074752) (lf 15906726059) (lf 15906726059)) (node (lf 3490133) (lf 1130534361642156102) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7305658333200028598407) (lf 954870333855924252) (lf 972858892767887372) (lf 7305658333200028598407)) (node (lf 1482805) (lf 139654084452478) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 8264952088618760306734) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664330421) (lf 1135039061855010902) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161207443) (lf 131952939393068) (lf 7305649324896429572116) (lf 14161207443)) (node (lf 106115288703145) (lf 7822284264148849655836) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369941) (lf 9371765743541136310324) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 891797947900542990) (lf 3162371) (lf 3162371))) (node (node (lf 157236471513102) (lf 864791188510081078) (lf 8781532967083465801750) (lf 157236471513102)) (node (lf 17114325167) (lf 954862088324022324) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 7896125297933001785398) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 1071947981182058534) (lf 3309873) (lf 3309873))) (node (node (lf 8633859947400709554314) (lf 954875276826345539) (lf 891820483057057840) (lf 8633859947400709554314)) (node (lf 100344237589254090412032012) (lf 7527082324569524437036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823917) (lf 131955086164040) (lf 132507057823917) (lf 132507057823917)) (node (lf 3408225) (lf 1071986464089030764) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 1099009161364930670) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 131955086876748) (lf 1062958370958917680) (lf 24741897609229)) (node (lf 112713566560397) (lf 1080962878158569516) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 16106766408) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 92368171745412) (lf 131952335355932) (lf 738667307924226060) (lf 92368171745412)) (node (lf 64324987412517) (lf 783718704608559132) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 819750794525327406) (lf 121510330671253) (lf 121510330671253)) (node (lf 13798732086116386390070) (lf 9372081019704308629600) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 3557007381) (lf 1135014320024813612) (lf 882786895388868628) (lf 3557007381)) (node (lf 516157) (lf 9371810766343270563868) (lf 516157) (lf 516157)) (node (lf 15101305045) (lf 7896071253637961613364) (lf 15101305045) (lf 15101305045)) (node (lf 3293443) (lf 1062934733740933134) (lf 3293443) (lf 3293443))) (node (node (lf 1843393) (lf 918834390481076278) (lf 8707754997987748134934) (lf 1843393)) (node (lf 12953575609) (lf 1144013272673927220) (lf 12953575609) (lf 12953575609)) (node (lf 7852564517) (lf 954863182198456374) (lf 7852564517) (lf 7852564517)) (node (lf 3506485) (lf 107762541953072) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3277175) (lf 7674521149379438624776) (lf 1089541)) (node (lf 1062952877763674252) (lf 16107724878) (lf 9002947957855609290808) (lf 1062952877763674252)) (node (lf 61028331806791) (lf 7896071249239915102252) (lf 61028331806791) (lf 61028331806791)) (node (lf 140203907735783) (lf 1144052852273938504) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9887797121270128132100) (lf 98967322124340) (lf 8707800028486463782924) (lf 9887797121270128132100)) (node (lf 134702322458773) (lf 7084324429206577840156) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 9298023799943902789678) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805189939383) (lf 1130504670667014152) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1237015) (lf 954858789453594670) (lf 7674737328758622568468) (lf 1237015)) (node (lf 1466523) (lf 963856087936253980) (lf 1466523) (lf 1466523)) (node (lf 6376054863) (lf 8265060178308352278580) (lf 6376054863) (lf 6376054863)) (node (lf 3293453) (lf 118757658886164) (lf 3293453) (lf 3293453))) (node (node (lf 125905692598437) (lf 1135014320695902262) (lf 882795691481890852) (lf 125905692598437)) (node (lf 97926090784102505085681668) (lf 112161460944968) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798663) (lf 9298167919530025418806) (lf 7986798663) (lf 7986798663)) (node (lf 3522881) (lf 118759605100600) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 3342721) (lf 8781478916191355863048) (lf 11074117765)) (node (lf 131403384971431) (lf 1144030862041055299) (lf 1071975471724216388) (lf 131403384971431)) (node (lf 1513262256791060552) (lf 1080976072298299436) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1990771) (lf 9371954907919625748556) (lf 1990771) (lf 1990771))) (node (node (lf 7527046286980775231620) (lf 138549740724348) (lf 972867688995258382) (lf 7527046286980775231620)) (node (lf 93694038668630720082395158) (lf 8264925057125391384604) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761939) (lf 963865983540903982) (lf 761939) (lf 761939)) (node (lf 2072827) (lf 1130538755527983112) (lf 2072827) (lf 2072827))) (node (node (lf 3825393685) (lf 864790095440904244) (lf 7231862349700968775702) (lf 3825393685)) (node (lf 8389107741) (lf 1144046257217454108) (lf 8389107741) (lf 8389107741)) (node (lf 15101305049) (lf 9298122882434240004148) (lf 15101305049) (lf 15101305049)) (node (lf 3359007) (lf 1130517865746268182) (lf 3359007) (lf 3359007))) (node (node (lf 127005338443943) (lf 963877535526600768) (lf 8707755005684329529380) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 138549740404814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974501) (lf 8265060184905422045248) (lf 1974501) (lf 1974501)) (node (lf 3359055) (lf 1098986071620747332) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4765048839) (lf 878307490923020316) (lf 1062968268442927112) (lf 4765048839)) (node (lf 167130062790700) (lf 1135030262339436640) (lf 1108004269548552272) (lf 167130062790700)) (node (lf 1744981) (lf 9298167914032467279916) (lf 1744981) (lf 1744981)) (node (lf 16443662517) (lf 1144052852273938510) (lf 16443662517) (lf 16443662517))) (node (node (lf 1712271) (lf 918828887084204067) (lf 6789077440436839301140) (lf 1712271)) (node (lf 35737953558581) (lf 7527091322972686172188) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 1135039059170656302) (lf 2056403) (lf 2056403)) (node (lf 1148555360443678942) (lf 1107970729880502284) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10478164998020038557708) (lf 1008905279020490804) (lf 1107967979624464406) (lf 10478164998020038557708)) (node (lf 4228309039) (lf 918829992770109486) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 9371810780636921724982) (lf 1876131) (lf 1876131)) (node (lf 3309863) (lf 91269867372582) (lf 3309863) (lf 3309863))) (node (node (lf 12416524453) (lf 117653516124195) (lf 972885282792177702) (lf 12416524453)) (node (lf 15772246155) (lf 6715398563727063498796) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 1080981571198697536) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473751) (lf 118761215713360) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 5534689829625983565832) (lf 1335429)) (node (lf 59926672416781) (lf 1135019269370642508) (lf 130856380121136) (lf 59926672416781)) (node (lf 130306155323533) (lf 819749695013699628) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855504637150434525356) (lf 1008922871206674504) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11476770955) (lf 1134992876326379548) (lf 972867688861040652) (lf 11476770955)) (node (lf 64324987297813) (lf 92369446305820) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 7896026214343152943150) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880247) (lf 698134917183275016) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339626131) (lf 810743601377476654) (lf 1071938082557001748) (lf 99516339626131)) (node (lf 417835) (lf 1008892084880998428) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 9371810779537410097204) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 675621316220600340) (lf 3449251) (lf 3449251))) (node (node (lf 319523) (lf 107214598160438) (lf 972891878788300822) (lf 319523)) (node (lf 581699) (lf 963870387090407478) (lf 581699) (lf 581699)) (node (lf 1876165) (lf 1135007169977630774) (lf 1876165) (lf 1876165)) (node (lf 3506487) (lf 114359611818032) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 8707601867903835865096) (lf 4630585349)) (node (lf 26941189349415) (lf 139651063988302) (lf 9076861034940148318264) (lf 26941189349415)) (node (lf 61028197523471) (lf 9371810775139363586092) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773452463) (lf 131955086180428) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13758472331) (lf 105564391891008) (lf 6051198666989325418510) (lf 13758472331)) (node (lf 9002839869819446395028) (lf 7822194192156302082076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 963865983540854830) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896633) (lf 1130512367248523272) (lf 16577896633) (lf 16577896633))) (node (node (lf 712727) (lf 1008901980485607470) (lf 972891878654083092) (lf 712727)) (node (lf 2056347) (lf 1144000075715428380) (lf 2056347) (lf 2056347)) (node (lf 778319) (lf 954862082686828596) (lf 778319) (lf 778319)) (node (lf 3293455) (lf 1098963531162615828) (lf 3293455) (lf 3293455))) (node (node (lf 6641602578041397330052) (lf 105557948653632) (lf 1062939679261065252) (lf 6641602578041397330052)) (node (lf 125908377247941) (lf 123156577386568) (lf 125908377247941) (lf 125908377247941)) (node (lf 2023655) (lf 9372080996614564446262) (lf 2023655) (lf 2023655)) (node (lf 3227973) (lf 1098979474550980664) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 774708756574732316) (lf 9002893888271801679880) (lf 13221798021)) (node (lf 855780147877691534) (lf 131955757965398) (lf 972891882009526342) (lf 855780147877691534)) (node (lf 16175079633) (lf 131952938696748) (lf 16175079633) (lf 16175079633)) (node (lf 16577880243) (lf 1008922871206674510) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154239495) (lf 783720896249823267) (lf 972868788506902542) (lf 3154239495)) (node (lf 101717107859607) (lf 6715425576528734748700) (lf 101717107859607) (lf 101717107859607)) (node (lf 680011) (lf 1144009971320078382) (lf 680011) (lf 680011)) (node (lf 2072701) (lf 698140415009931276) (lf 2072701) (lf 2072701))) (node (node (lf 153933104447496) (lf 107214463893556) (lf 8707601875600417259542) (lf 153933104447496)) (node (lf 16980123837) (lf 864785697729937452) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 9371954894725486215220) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 1062934734277804054) (lf 3490079) (lf 3490079))) (node (node (lf 6715398561535624495238) (lf 131954280783936) (lf 8781587017975575740452) (lf 6715398561535624495238)) (node (lf 126457193447558) (lf 1135023665605214292) (lf 126457193447558) (lf 126457193447558)) (node (lf 131956832239784) (lf 954868679756595264) (lf 131956832239784) (lf 131956832239784)) (node (lf 3211601) (lf 936857584546742342) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355786375) (lf 918820090991370268) (lf 8781713103371979554824) (lf 13355786375)) (node (lf 12282405043) (lf 1144037459110920259) (lf 1108015265201700972) (lf 12282405043)) (node (lf 12544200348022960848916) (lf 9372080991117006307372) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16980549845) (lf 1080987070099095636) (lf 16980549845) (lf 16980549845))) (node (node (lf 114358739894408) (lf 107213927071788) (lf 972859992816402452) (lf 114358739894408)) (node (lf 1405158271937331252) (lf 8264961085922410414108) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9224371956932425629850) (lf 819754093060210740) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9408965512754617893054) (lf 738675560569667598) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14832345229) (lf 1135006073083625524) (lf 972878684648570902) (lf 14832345229)) (node (lf 8523341871) (lf 1008901985317683246) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 963870381587365942) (lf 1892515) (lf 1892515)) (node (lf 3359023) (lf 1130511269750145062) (lf 3359023) (lf 3359023))) (node (node (lf 1400875) (lf 138546787188803) (lf 1071975469710950438) (lf 1400875)) (node (lf 42336231399437) (lf 7895990184446622285868) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091627) (lf 9298167925027583557696) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391835) (lf 1071971070926241872) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3244399) (lf 7305577260705321746440) (lf 1335431)) (node (lf 90673421238059478307651596) (lf 116553870327875) (lf 7674728341350577111096) (lf 90673421238059478307651596)) (node (lf 130306960629901) (lf 8264961094718503436332) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 1008923970718318664) (lf 1957999) (lf 1957999))) (node (node (lf 24740957888523) (lf 1144000075715338268) (lf 936825693676109836) (lf 24740957888523)) (node (lf 93091568007182266614972436) (lf 963862689703706652) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 9371765740242601426990) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 698139315229851656) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670533) (lf 864786796906020910) (lf 7674674278363839266836) (lf 117108525670533)) (node (lf 1548459) (lf 918820091125661724) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 963869282075738164) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 1130494775867523092) (lf 3178761) (lf 3178761))) (node (node (lf 1466531) (lf 963870381587324982) (lf 9076861016248450646038) (lf 1466531)) (node (lf 1630403) (lf 918839888374759488) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 1080980471015964726) (lf 15906676901) (lf 15906676901)) (node (lf 3391803) (lf 138004682096688) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 891787497708060680) (lf 2483200005)) (node (lf 61026184060967) (lf 1008922871206674499) (lf 9002902928456405270596) (lf 61026184060967)) (node (lf 100949364644899552838074382) (lf 963864884029227052) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144046262788374702) (lf 8265096220299510841420) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 13758472325) (lf 11275624526) (lf 675618012652552206) (lf 13758472325)) (node (lf 31339772796951) (lf 9297933718055750565916) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061472918) (lf 1144009971320029230) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007257) (lf 138003205914632) (lf 2007257) (lf 2007257))) (node (node (lf 118209782145159) (lf 1135002774548742190) (lf 1062968269248233492) (lf 118209782145159)) (node (lf 4362575917) (lf 9298113862040845713436) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 1135006070466002996) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 85222217875478) (lf 3424537) (lf 3424537))) (node (node (lf 8412526040113556504708) (lf 105558351282211) (lf 7305739405685070168100) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 112161460961356) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 963875879145504832) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 1130517868833275972) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543577607) (lf 810737553593761820) (lf 8707754990291166740488) (lf 1543577607)) (node (lf 1071961176664227982) (lf 1135024762163740739) (lf 9076734941847163109446) (lf 1071961176664227982)) (node (lf 5704933395) (lf 8265096202707324796972) (lf 5704933395) (lf 5704933395)) (node (lf 68727329415221) (lf 1008923970718318670) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11745222795) (lf 810742495423397932) (lf 972885281181564942) (lf 11745222795)) (node (lf 135801968320663) (lf 810733700068573212) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 9371900848231422787630) (lf 1810635) (lf 1810635)) (node (lf 1139548161054703836) (lf 828747552983023628) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1286299) (lf 98966985883700) (lf 8781397859094644441110) (lf 1286299)) (node (lf 12684992669) (lf 954857690277511212) (lf 12684992669) (lf 12684992669)) (node (lf 876647) (lf 864791188845625398) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 90170355744804) (lf 3227941) (lf 3227941))) (node (node (lf 8486322024707295297670) (lf 1135014321366990912) (lf 1098997067341004836) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1144031964371599446) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261412394) (lf 1135012667535769664) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391829) (lf 1062958374113345606) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208417415) (lf 107212853329948) (lf 5534689831825006821388) (lf 11208417415)) (node (lf 16308953267) (lf 138554572824700) (lf 16308953267) (lf 16308953267)) (node (lf 12544308438262509764628) (lf 7527082325669036064814) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16443416757) (lf 9372081013107238862932) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013707411) (lf 963864889196724268) (lf 738671705970737172) (lf 12013707411)) (node (lf 106115288719529) (lf 864776895194464284) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389402717) (lf 8264961099116549947444) (lf 8389402717) (lf 8389402717)) (node (lf 8389402689) (lf 137998239137806) (lf 8389402689) (lf 8389402689))) (node (node (lf 157234323701774) (lf 1144013269854871604) (lf 7674728322658879438870) (lf 157234323701774)) (node (lf 17114341567) (lf 864790095776448564) (lf 17114341567) (lf 17114341567)) (node (lf 1990851) (lf 1144014369366540342) (lf 1990851) (lf 1990851)) (node (lf 3211569) (lf 1130517866820010022) (lf 3211569) (lf 3211569))) (node (node (lf 15772000427) (lf 112161125417036) (lf 1062950674377408560) (lf 15772000427)) (node (lf 51132458639373) (lf 6715425585324827770924) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104127639725) (lf 9372081002112122585152) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539291) (lf 129756868862060) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597579) (lf 3195253) (lf 8781316786604770230280) (lf 1597579)) (node (lf 130303739076749) (lf 117660831105102) (lf 972886383511781432) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 864785691287486508) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503584176538450182190) (lf 1135030259721961544) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 42334217674757) (lf 107213927809068) (lf 972885281047347212) (lf 42334217674757)) (node (lf 103916265447589) (lf 1144006674798854172) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248672278) (lf 7822284274044454305838) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310421687) (lf 1130494775062216712) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 954862087519248530) (lf 918829992434565166) (lf 7305793440084505690132) (lf 954862087519248530)) (node (lf 1564843) (lf 1080976071224557596) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 1144013269854912564) (lf 6510338135) (lf 6510338135)) (node (lf 3326217) (lf 891797948303196180) (lf 3326217) (lf 3326217))) (node (node (lf 10773348927598900822020) (lf 131953609695286) (lf 7305658340891777351716) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 1008911880922333248) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1080981570527608886) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 1130511270958104632) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 7231952413996934955016) (lf 10000343173)) (node (lf 91276186993368266130636814) (lf 1135023665269669972) (lf 8781587035567761784900) (lf 91276186993368266130636814)) (node (lf 53331750412361) (lf 918828887218683948) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192107217) (lf 1080981572004003916) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 95118293049477) (lf 123156577386563) (lf 738668407435853838) (lf 95118293049477)) (node (lf 65424767508519) (lf 783712101901647900) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272279) (lf 8265060175009817395246) (lf 15101272279) (lf 15101272279)) (node (lf 135256306548920) (lf 1130534357481406472) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 963870385950048390) (lf 1144009971319988270) (lf 9076861015148939018260) (lf 963870385950048390)) (node (lf 4094074909) (lf 9371909845535072895004) (lf 4094074909) (lf 4094074909)) (node (lf 6510321745) (lf 1080980470881746996) (lf 6510321745) (lf 6510321745)) (node (lf 3440925) (lf 882790749182656534) (lf 3440925) (lf 3440925))) (node (node (lf 10847144912192639614982) (lf 954868679756505152) (lf 7674728330355460833316) (lf 10847144912192639614982)) (node (lf 47834058006599) (lf 1144026466813460556) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 1144019866924679232) (lf 15503777959) (lf 15503777959)) (node (lf 3162443) (lf 1062957274601717828) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617368583) (lf 819740898585133084) (lf 8707800026287440527368) (lf 2617368583)) (node (lf 1369129474381430828) (lf 1144031966183538774) (lf 9076861042636729712710) (lf 1369129474381430828)) (node (lf 14295916691) (lf 1080981569856520236) (lf 14295916691) (lf 14295916691)) (node (lf 13724936101522781798452) (lf 131956428505166) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1171597) (lf 864785690951942188) (lf 1071975468100337678) (lf 1171597)) (node (lf 9076626847213796245654) (lf 1080962877084827676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 9371909855430677545006) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 118757658820620) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1279055281468375052) (lf 954862082686738484) (lf 936831191234248726) (lf 1279055281468375052)) (node (lf 4362592311) (lf 810743601713020974) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 7896071254737473241142) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 1130512369127571492) (lf 3162407) (lf 3162407))) (node (node (lf 101716168335497) (lf 112163272884296) (lf 118758396264486) (lf 101716168335497)) (node (lf 5302231115) (lf 138554572603516) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 1080980471687053376) (lf 16040943819) (lf 16040943819)) (node (lf 3539285) (lf 1098987171132375110) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122313) (lf 963859940924637212) (lf 8707529812508821061644) (lf 1122313)) (node (lf 31339638579237) (lf 1144052854756982908) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771141) (lf 1080962878292787246) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298262528114529304756) (lf 1144046261109768278) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7748434236364146507923) (lf 131952938606636) (lf 7674584206371291693076) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 7896071240443822080028) (lf 12953526453) (lf 12953526453)) (node (lf 6241820701) (lf 864790089333997620) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 1130512367651176462) (lf 3187075) (lf 3187075))) (node (node (lf 1288081174635397134) (lf 878307492667850806) (lf 9002893895968383074326) (lf 1288081174635397134)) (node (lf 1581121) (lf 963869287578779700) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 8265060179407863906358) (lf 7852630117) (lf 7852630117)) (node (lf 3326257) (lf 1130534359494672422) (lf 3326257) (lf 3326257))) (node (node (lf 1417261) (lf 954875284275494988) (lf 936856480001851440) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 810742496161595436) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091597) (lf 1135019264605519944) (lf 139104396091597) (lf 139104396091597)) (node (lf 3440993) (lf 1099008061853302892) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p39385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x472a9d3c63d27354e9696f91c2a7471e7c41548298ff220a23d8c19303a91c2638487b0a74320bc411539f8036031a0ebc7e903ad4d062d49340a73b176430742d185a207520ebd1c303ae46849c391caa737176431a53998c7a4e4e2d6863483af075c9c99397a3724e5635e91caa727472c2d981932386016c9c286b10d6e02048e991d10e3e1c742d3864927171e7c3fc882b0efa4e4c34382b527154e4e37086e3239e4e4631e92d284bb0e0c12e5329872a4ca29c6c63d0c694bde9c291ca83af1fa40eb508d8e7a1d2240fc1710245075e8e691c303ae472a32fc18f0b5606fa32ec5b325ed075e02d938501021c743fc877d0e3e1e7c3de87191062207c1c79387234216cc0eb91d326d6452c97b91b90d6e474432486d10cba197c233827d051a43fc07a91ab02420e0c022908d04cd075e9c391a100b64e14040871d0ff21df49c6914b03ae0b440a491b8a71f20dc3fe854083af16cc0c981d503ae078411691ab271246e29c6c5b303264bdc16b91b92717075c11691ab27130e0c132538780b64e14040871d0ff21d9c38f879f0f7a0e3c0c785ab0d62474c9b581bf22960ad49c35385804e00bc0159384a70f16ac1c7871f0f3e1ef41e3849702794e1687f91bf09024e0e1ca858f07714e0611a81bca6ff08b406d537d8f764dcc0de508d841e42329bdc169008a4c5a9bcc58f01de0e5402483b8a6ef002400c859908fe0ee29bac009002a120408e47b78f5a1eda9b9c7f90ecd4dc626f8418896f08dc0de44b5896a137425b52d180f64b429b7c45b09654db62cc847f265520161ca8804a6d7169c24d83c6a6d31fe438e42e180d6021a16fc2df063a0b829b3c6eb0c754d963b1872d904a1cb29b1c00d001204e29b0c00902750f2e1cb83caa6bf01d41e742b38d261a5409e42af85660c5415744a5894a0f2a9aec33b066a0cdc604535ba6b61bdc37a8be2a6b72f6c3798bdc82831364269837b0dd504f60a0801502794d6634a92f48c2b03d408d46118c2a158430846ed86360c4c376476d90361db29abc59d036d11f623e84eea6ab0de416c535381ea04ea9a8c595256106760c68033042206729a7c11905594d360c9934b8b7a075a9a4c37525894d1e1ca85070a120eea3cec3110f521e72420c2c910821e36416878c88bb117432953458236123a9a1c19503ea00923dac05b0f694d0615f81bea67f005c2bd533d8b560f161c783c4a6770e3c03383c6a67309bc198533786320cac1105335809a0472999c1930b7215ea998c6390e2d128e07e84a308c91d56040875510621c623bcc8250ef14cbe4178774a65b4c943e647b5871e0f1404087b5105e1c5a41cc8390fb320b43ec532b872a010c1dc5329809a0ee2993c18d257206821d4c38d07514c9641787b4a647136c276841aa64306340ce531f849e18d2326c6cb0c994c7639287568c9b1934277531b8ebe20bc3c853198cfa1b6a98bc0f502394c5636485370d4a1baa989c6e905a2095a988c369025a05ea987c36d01a605f233cc6c90d161baa334c6790cd215ea36ec6c906ee14d437585b5069e142c36e85d902494c3629a9308a6171b1c288866f0dbd4c2636483770dd94c1e24f93058e1e1d2a981cded1d0a1bcc74153018a2a1b72092c6c70db61b7432585930af5047e08f800d02491c0e02683b48e03001c3818700a5ff177c1f443d380f20f4a39bc6c90d161bac26e8652895b20b439b43d3872e12b42dd83d2a5fb0df437752fb8b1e0eca97cc59103ba173a97bc193059e07840ea52f586f61ba21e8c4a507a1121623d848509dd4bce13b8330a5e3143c20f52ef84de0b6a976c01b02751bbe36486ee8f2720643c943cd872e0f32975c3950322013c012482188b613ba40ac82f10291c263848820a5d33c2c78484eea5cf167402783b6a5cb1fe43d852e390621d521e6c4a707991fa62d892de8ebb012c15381208e1b1c343ae409382b6024a3a3c7e90e8d4b861cb83cca5bf0e5c1e752d1872e4b4296ec5250a5e313296dc37507154b269648746a5b310cc96bc7110e994b5636486eca5a7176431852d18b7e0f3a967c5bd03a94b360c981d6a59703d409c52c9907e1fea963c11702220092962c1f304a94b0e1cb83d2a5830e5c2df83d2a57f064c2df81d68e4b209439247c7907e1f1a407c825101d4af6284841aa5771b1c36e47ad90621eb23f0c83f0fc11f2e39e87fc8e231c443e5476b906e1daa3f4c83f10651f9640087e88e1f1c3c3f252b98f621fe43ad52b78a2a108295ac34b25494ace3c2882d0e7d1ba636486e8a563176430652af83e60942956c56b0ae218c2955c55f0ac218c2954c71310754a9e0ca819706614a960f9822684b3032412c528986be4a22951c7a30e7b20dc39e52a183460d44110529f852a1e8c3c1c8370f054a761cc839b09dd4a6e22a849ea5330e5c2db8079079d4a5e1379292a52b0cec19c8b12a52707cc1a88330a52314140b1528f82020542946c45309dd4a2e1b0835f190d4a2613582c8900b16641dc47a78ea618e6417875e8c6f18dc2b486388e2b1c543d346ff8dfe20142ae477190361dc23b7c83f0edd4a1e22d848e906b20dc41a52858f424a0e41f8746a503210c3a7c8010e9d49fe18a82daa4fb0d4411147138e261d0a93dc4f90672058a93cc52506c605ea93bc3e3083149d62f1832b09dd) (ReplayFast.packedGroup 6 0x346a815c5cb0d621adc329857a908b43dc85f9199210e46cc8d38031031e02249a083b70ec20fac391870102060292055c0ab004920fe9be90f7215e43d441bd3970b5608d43de48318b5a4b4a417c429084e4322416c0d526ca06f23dec7bd0ed206f2412c5b903a5206e8e283d5238120668e781c090170dec98948098b4640aa403c6cd24e910361ca840c8d130afc344480180b24e023fcc06723991fde1c7936a8feb019c9c547dd8d8e4c6236ec6dd26191b5636086d4834306340d0419b831a066a0cfc18d033d0e9e1c683a6875b0e341d647a985ce4a220e0c18f038106ee0c781ba878f0e3c1e341bd831e06f2372c6c30dc90f261c783c88ea31ea43a847458f521d123cdc8010f351e7e40087dc8e73200439c470b8f3e1c2a3bfc79f0efd1cc63cf87308e531e7c394471f8f3e1c7a383c7f90e0d1eee3fc87ba8e5f1fe439747278ff21c9a3e2c81b0f891e1641687848baf20dc2eb4799906e1e62382c8370e091f0e41b87c28f7f20fc3df4789907e1e223f9c81910891f4641287d08e4720c439143e1905e0f8237ec82f0df9175e40585d68abb20242ae47f1900e1572268c7f709a11fbe3f884d08fdb1fcc26847bf8fda13423cdc7f509a11e663f784d087c31efc1f043118f360c423cbc79906211c163cb8310800f1c1400346fd8dfa001a383c707000d1c2e3858006a72f16ac033842907894e562db83caa71f01849dd465f80ce197a9afc39726bd4d5e0c8935688bb1b2c22e419d8b060672251c39b09454cf6033933c8ddb14d437652ff87324bfa980c6c726014c3e297930e8e070e5438152fb872a4bea97cc5b325f103fe0ac80fe8ca71b2c32941fd832a07f2373c6c90dcd1bae36486ea83a7064c0e941d1832607421f4c39907d105ce0ab8172836f06440db41b5832206d20d8c191036106ce0c881b2839f064c0e743b5872a0ed21ddc3950775178e36685e28db71b1c36d46d98d8e1b6236bc6c70dad09ee0cb827a88cb0e6c23241af832206ba36fc6c70dbd0ede1ca83b687670e541d950ff80ee43fa32ec0770cb94c561bd9314a57f01ec95f52e7872a4b9a9bec06100ce42f2206c40d076d4d2e192831f05b54bf622d84ae845715443104225844a0c5c11552cf8b764b7a951c06f25bd4a5e03791d38b6e4b7a8e8c5d90c15104e2ca8412a3970de494b47438e860c44400879aa38701b40ef82d08ed31e7c3b451bf856a125c09f51b987ca107a8d5c22d04c9468602182e0a29714dc97e50ff83260b5c96742d183260b42252c5bb09491f5e41b87d6890f4a8c1c2447d890e11f21d5c38d075506fe0c781bea057063c9dd823d26f9209e03b819305ae4d2a411c04d004912de0c784b68e3b4e3c3eb42d18b7a0b42384c7f90e3a0202255c07b258107569ca81d4895312ac25443cf8e3a09843fc877c879b01e41e641d78a1e123a0eac1d50b620e5c0eb806f079d075e8dc81d52056075c03c93be8d1301642d4870883af1fa40ead397239607540eb902b00da4684035914b057a470c2d580530d621adc8e991d109361924344882710321d949c5480d8ac2173a0ebd1c303ae0f5c8e591bf0d7a12049e591b88f2320c440641d5a72a07548e5475f83c6021a0ead1b923864f3481591ab0d6e474435891d30ebe46842d981d48ebf0e0c32485a700ce0afc9a087690ebe1e7c417882b0f221a24177849709360a348a5935321fd075635891d30d6e4744324819303c607549e082b521fe0a344118661237e4f3e02180868cc31614235866090471adc8e881e30d62474c32485a7103a20bc4118689092e126c8a58087001a04ea9e6d1b903ae0f5c8df84812797052c87f4817904a205a9b9c20f0b020fe49b953c98da217b29e3d32f04c14f161168260a787006c06d53ad831e4eb29e0c03f010d12062c78480a6534d04414c75f105e1dd49c4448189024ca23cac83f0f2a0c420ebc1d710524e5403c806f205646e49dfc149229520a641481d6a70f178431a5381831e4e02414d1cb0d7a470c029882900d601b48e591a122961ac48e691d29053470c81591cb105201dc9c391a0905346e41c7805322961ac435b91d323a2169c24d82c126d6192441453bd8b16176431e860ea777168c21783c4a7470d54154538b857a197a0ebc7e903ad473e9b280d48e134d04324868927461da224ac69b05bd075e0eb902b272a1c22248c49109aa1252384d1c32372472c1c786b10d6e474c8e885a70c921c2404385cd03c646848d58067057e4d043b4875f0f3e20bc415877527161a1c8e786e10c6e08b49c44709804e010c01f91bf21fe1614146846b07561c2433053b9869608829dbc69b09690ee61ca83b8a76b0f149d9c0d527631cb43dc45618ac218d29d7c4e509be12ba9d6c1bd04ca4cbe997875ea74b0c5c1274413872a104a414c7bb10521a229c5c6b10d6e474c8e886e30c921a1a9a0c18f26814e1611b8b72a6e7174c2f552f78ada15bc01251cd871e0b149b5865f0aff4dcc3dd4553872e162c209c049082a0eda203c413080e13ba254c4a909dd0f461cb85af07a1075e0eb85550a9e4eb48e9855323424e5c02c82bf037e1d7c417871725ee02022a9d3970b664e948e5805b0b66064c9d691d30afe47342a9854f270a020438f938b0e394eb635891caa75718c49d4c68b0af515fe2bf91d10d6e)) (q (ReplayFast.packedGroup 6 0x1e4e3ac90710292051491782a1227d1d660748759233642b487e8087215a484c0218041249a476c112820b0f2543f6909805300de01b4034925f23e249d4870479388720fcc20e8b528eb31d640f5922e8ecb017c9d847598eb247c43b285ab21f91d963c987648f6f00cc10593208f2749bc2be879323b6161c2c4927e8f27484c3ac91f1008207a498681b5232e09f415e931300c51d96909875923e246848cb82bd00c61d843b292e30f261edc8ed804103d216440da827d05dd1ede93787b7249a4db42409273227e0a3496047b7a42649bc01d8039033e4c8489f827d0516082c93990ad09061eda8d0d2130eb247c493783cd24be019c07190e127021d8497191a1249a4c348ed8039007644fc0cf803f01ea09f41458121090649ca01cc0390512067a986c04103d20b828d0d26f26da12048d09273227e07a414691db258300dc0cf406380c60af40df527fa49a4db493951d98fb21fba8d9c59b03691d66036926f2426401480081e3236616cc9e093cf23b61adc3d8913f249a162401d9273056a0a3c0cf930d0eb1473603681e32781076e036804103b6021a8e4c26f06f20b728e1c4d3096546ee1a892a4a36f010404351b5846a2d928d9c1e9008201b48cc519f8cee11728cec5910365466e076926aa33316cc2c891498f62074c0da91cb0365451e2ce81b4a2870c7c11351018b3a06ca87ed25f084701bc3f442858e321c5c9718639033e4c840de81bf067a0a140f883670e0a1e2c164441d883a135c21147bd8b56019c11b84270f7943d612585b9259943361258824a197198c2bd50c786e60e2a862c03507e643123cbc76d0f2d431622187cf0f9a1eb4992938aa18701849c782392765430613b845ca17b07ec2bd50b3a65a0f12244c489077542be2b4860a811f178404781fca10319dc24550738a760622422c37b066120de28586d68ff31efc39d47f58a0e12323e9c05f106d1ede0b4811e8e57142420c406583aa21143e987f900da4b0439590b3218a01940f18087004e010c01e803f218641cc85783f30fea051c35b90c12196470c2c2846b219a0eb43db87f68e571fe403692c10fa621140ea81e30b66021c0e98027008600f401f822d0e56420421490f50d7a4712840c7d30ff2078c5d447f5a3821fd48e186b9092244048ec91d7093611ac70647f58fea46ea395d149228e4204214806101120fcc39580d49053044c07f47f98fa6211441493cd218a42f485987f9219a1ac4863483f87160c5416c48298fa621140ea8829107e42162148ba893cf16141d5483f908a4f348a4919f238920a60f58829071e10a403093df21fa466c07490850112051c41f91b3090246748e48035088604a409787cf13ce1c0287ec061233249fc8d2482983d64f344149148a1f704bc0968d6ea1f306fc2bf83c6a1eb43d48db50f7825e2eb23fac14722011f4e3e986bd0fea07543e9884521664f3499e8481215e051c86047f58fa621140ea87f500da4b040f180872782010c9eb86bd236a43d41ea814721f543d60a390fc8feb1f4c35e87f4903316ac11a88188feb07543e993cd108a03a48a1919f07aa1fd48cd919d0902051c87a47f583aa1f4c9e6884501d2450c8cf842921ee1fd48da50f783aa10a41c7848121ee063c02e82350fea422487c808901e600c4003c00701a943de8d2814721ed467e35e88288e631cc406a4829a33e01748db82bd1051450e8a4914122864204214806123994ec604491a2a653010c8a2c58f076d1fd6422914500ba0af441487f50ece1eec2d591cf825e0f22414c829235145168a491452282450c0309328a34708d441647d383aa468c3e990c6a3474f54021875f80da1d7a3e9c1d5108a473c9e6914d00ba03a48d6908f01121acc8e28429234647642d58235093603549d883c88e63111439887d2a39f075442293cd229a46ec02e91ad01d2423c04493e10852468c11a91cf0fe94f8602e919f057a20a611a882903754e263bc9388a7bf01848a09199228549fe15e927ea36b46dc1ea91b4a7bb331c09a8c8aa7b713742a653d98a9e0ea29ebd14907aa451a003c72d000d4f569e6881aa7a71d4426853d1891220129e6c06f25c14f2e29a854c9ebf3d747af84eea77f1c1c3b353bb87e60ea2395c72b0e5a1eb43dc938b8752153c1e2536b8b1618f42e753658d6e124a99ed0c507aa430a422c845001a4a26035813aa39342141f9919c908b01ac0ea884525c2021c0f181eb234a466c86091b70b56017c11a8429037a1d8c39680d5011203a4844484580d60754970928905c2078c42291c9267a10a49a9883f05ca173435b90cb055e0a3468d533d8b9a381a93fd33d217f15fc32f484580d60b840f192e105ca47241ea8845087e10a41df90bf21864db4240838321960abc857828d1a86061c683484580d64b8417081e301d247241ea937d071e211493f8481233a4ca4861527f83c61ac493f53298b5608d498cc383275949fe17285cd0d6e0abc69a82e905da36346ea8373234f49fc1c54845a34e12048d3858f0d6221128e4d0c5233e46a402f82350d624ca48e4528980d64b8404380e903c64a22989c765261b1e4c177c38305dd4a260ea91c526fa431c8d6908f234649d621491cd846a02242d5882ca3674df486391ad234646662d582350f7b1ef499e50c98b2a0eda843cd7305d2) (q (ReplayFast.packedGroup 6 0x952a0fc1cb01b2093aa0dc7450fbd505629780d302fd503611085970369501e0d182aaa7fb116c25851db82020ab22b1c56323b54fd630092baa7e3180c05e8226a7df01e496553eda5ae10d22ddc5bb07954fae1ef8d34a7d314bc09a83bf25b205fa9f2c10702c54f8e18f8222a79f17941fd53c38bce2d129a1c7d908d90a661ba8254840f081c14c4287850e1e52998c26b0f294cb61438218a5830cf427d80a1021a059a939d2ab0b5a173a938c5b303a149be926814ca4d70ffc92fc7c50e811f963f28842a49b1cf439a522f844207dc3055213891e122c8f8c04d2191476e2b8860aa337070c127513f97e6187463650718b2206c2801cc4f1c5e02845955001978a034c5b8475980f24b821d5c5890f6d0a162c8808d808206ca031c3ab0eb241c493591db24de0234031900124250236046913f00c616242c3924d27a249ca046c06324de466c1d585e124be49ac046875920e2400c8ed9271245e07848f885ab25824cb41428080a65b49c491780630b0e4f3a960c759028a41c2938c759029641c28edd19b0756178492f875924e241c2031c08d23b6079c917875920e250348cd83ab0bc2497c04681dd23e216ac0f3922f24de49ac3ac907127d249341eb93f500c61c5a937c75927d641c28cbc5ab037942b63aa87b680c718e49928063037a06fc1e39197045a0ad424b90aca4d7466c1d5875920e2016c2f0925ea37f03dc13d50f9a80e0cc2856c0712786050a14fc0570101023604691db053e161c93986b724dd40165ca8187175d0a7e8cd9213075643348f8875920e2016414f808d23b600b4800c0810e324b8c3db80df21591e4e29a86ea853f0eac8cd85e1053e497a2f0c07523a50a7e8cd85ad0eb241c41ec941b258102368cd875920e21e4c04691d324be0f6493585ad0b22093632085ce811b1e4c8cd808d23a6497a046c79323360eac86691f10eb241c42c890f9227e00ac9f1824d0bc2465c80082a3053e49cc80281b3237e279c926839525d64d0c0468226a37f1d6483885ab00b21eac31c93250cbe46fc1e350058eb241c40158059009e4cb49265001a7c61d6483890f9227e00ac2c8919b075643348f88059036a013c92686b9266117863ac907121f24fc2126d3e30eb241c487c913f0b22466c2d683ab0f2606448029001001a06d414e82a3053e4ff4011801b01fa194c2bd85e10662093406d53e38eb241c487c9415227d279e23589e6a1f3466c3c983ab219a47c402593ed27c603d42d5875920e2016409d92cb092e0ad487c47098e121d9a87ec7110fd91e4e1d58071232e00242c887930369433603990cca1c31e0414a43aba7ca1d6483890e100aa508c926802f01021c5c31c93ef23e2507ca1093e50eb241c487080552846493401780810e324b8c3d690fd0a9e0eac233941923b6067c13e811f24261edc0b490aca8434fbc8f893e328424f943ac907121c20154a11924d005e020438b863927de507c8f853e3a45e1d649f19070a7cb4f9438b86390e321d648389423249a49bc1eb925f079a465c1ed926b005e0e349f791f1031e438402a80eb242642b411a8089037604cc38053e5a84649343ac907124de00bc870805527ca1af49175423a7d243f63ac9071227e43f4a0a54218b564f8492f541fa702484aa0ec28903354ffe2ce93fea8371904935541980964fb29f9c58f0b9d4fbe9f7875920e24f8c3ac907124264fcc8ed802d21c201549f2871925c64f54939814b24de44fc2408483249a4dec2c487b721594fce9f992f8a82f07740da481f808a207aa0ac14b245d504e03b82cf0f615046025859b054e06d2a07c04907694fce2e693f2a817167402783ba8123024497f53f3a1c2484c9f7875920e201541c1940b0eb241c48cd85b9200a40040e9822d04ca1df49b493e5004e00b49f9540d829644faa05c07727c550263bc8260a80f17840fe52c18eb241c41eb92c10b9d501607c8464a80700a402a8080a80300a404053ff809e0ee29fec145232d4fee1f583a8a7eb1d640409070a7130a8408d440d8b1e10328cdd3890eb241c49fa925f233649c61ec93faa33749c49fa925f0b461d64838805b24264ff4926858f233647c411b87bd037a49ac3b39369081a020401490aca3374ff4926927127ea497c2d1875920e2016c9c49005200201cc8cc91db27fe00b48cd926aa333013c8cc53ff8b1e103485692130eb241c48ed802d01021c64971822504161edc0cd8b510b0e0784939922f051244fc9e8c04d27a11036024840ca7fb49c49fa925f0b461d648389389005e1ed421393fb81ce49aa9fcc3ff0f8a1fb29fbc5870f6d4fd69869388a7e7476c8ccc1dd233112de2d284b6a7134e2487053f1828a44fa9c4d38927df43f491753ed83ce164415081b4a7131d64838938927d700bc015924d227e4fa6240926ea7cf169440053d585164f529c4d21324e208e43ac907100aa4f949c4871aa7cb1d6483880810292052c9379197227e0f34240925f07ae49329f1c149232d4f8603c87e8a7bf0fac9ebc589075149fe2d2802924fd4f562c3819ea77716249dd53cf8d7249ca9d9c5a30052466a9d8c3e30bc54e2e2d885cea67b09bc16e5331a4e64cb62c2846b07564c4e3d9871f01014c3603a87e8a583163c926527f847a49d60409331037946862d1919b884e1ed287ec6bd24dd) (ReplayFast.packedGroup 6 0x56497581d902963e72408c20f02ae0fe42c0937317d62aac5fe8811046e4b941d6810d03ba3c52474c5d3009601047478ecb102e0774769481782b608dc2d28059037a1d8c40b86211dbe036c764842f1db605141e68ece90ab0c64195822709da056419084db02b623dca59819103324baca5794c3004a10841cb88e910aa083ca588ee31db23b6c7698251046e07a474783d71239215626d84ed08420cac0ab83211dc23ff40ee82511ef608dc49080a110a923a618c832b044e52cc0ad815909b613b49758421298623dc19088e9296e3b847fe8fbf07e63fb4a5d88d3297f039c12a54bb8472039c78354b786320cac11384db09da056c0ac94b325d610840c880252986066447b832129620944a5d54b391ee0c64195822702b20c840ad94c7296e52b447494d104aa09440c98025072a52fc77094b31ec55346a56815902b6234ca6894bb1ffa3d8c11b8f7b032652cc01254bb91a6056c06d815902b653340c98025072a52eaa68c8d302b63b8ca67c23901b63b22a56d4cf295a3b82a5bd4c711ee0c64195822709da056419084db02b610841ca802503260944a6594cd11a6533ca5b8ee0a99f082c1078f62a99b533411c82351ef9533627684e309b613a4778823725d1532e0ad80daa98f23dc18c832b044e13b40ac832109b6056c7c98ed51f2a3d5ca63821108420e54012819304a23d9c469823d2993036c77a48f786320cac11384ed02b2136c0ad88f71f263b54a618f570422531c2108395004a064c2b78f6725be06747c587530b56019c31c81bd045a036c47680d31de9531e7ab821102b2056c47483f91f0e0e540128567076d530e76a8f9306320cac11384ed02b2136c0ad819125d652bc01284211f0e0e5c1fc8f8b13be52e61eb81e91d4152de7698ec91da208d410688d2a95f05640ad94b891ef23dc18c832b044e52bc276815909b6056ca5b820d041e3b440c892eb004a108476c83971db6530ca5e8edd298b0f544ef54c3841e0e5c76d815b02b2083476892eb1db2136c27684211da60cac19094c5049e3b24a6182350bce2482a62c0670b560394747802f07ae5302a61ced306560c6419084db049e3b2411a92bb127553060ad80db045a49d2a5cc1b30322159401254b786320cac11394af11ee52dc26d84ed084252e447494bf81ce52f2474c15902b623a44758024a97b52f41fa83f11db152f676e83f91f6952e619581590642056c12788d32976009447694b911d152ee47788eb2973034c77d83f91d9152de18c832b044e056c0ac8395004a159ca5784ed09b60edc20f815b02b20e5401285750ade0cac1908641296b18d4073824e91ef0c641958227295e13b40ac84e30642136c0ad8ee1296e00940c885670ade15d47b1820b296a3efc96f8fd711da0edc471841f077e23dc32086310d261baaa5acf7b03223d8c770856f07561d4c31c94b525be3f5aa5ac15b0b56019ca5a54b786320cac11394af1ef63b840ad8395072e3efc7eb80350b56019ca5c8f630416162499094b70ea552e67bd83971fae019c2d583951f7e00d42b2815b036607a475c83d701021c5ca5bc639296b4e040de937f1e0d52be0ac815b032600942b294b51dc252cca578f62a9670e547df8589041600d41cb8fd7113e078c75c83d7296552d626d84ed072a1084a5884db09da0e54210820d11d652dc76c83f1296a3b72a5bc20d072a0fe41fa8fb5296b190448054b380b642b2a58c565072a52c410788eb07f252bc7ad54b19da252be0ee81b291a705640ad88d311a20092a56c20d1da152ae09781788fbb14441aa87dca9530a8c0d854a7814205922fdc5f10bf615eaa52c43d09ea02840b2925f289d528e1ad8519290a4aec331867aa9431e343d245df8d9a177c277549f832a064c127549d89f24f92a4dc5230d8613e43cc547f854e51faa4cc1f904a9525e1ca83990831513e27a944e8cf717e42f7857a8cd719ac33d857aa92b05cc9e8841ca92716649e883b9018303040b954918c7e4e72a47c3d507b64102a46c5130cde5212a45c20b053552262348400907313f432d86d51072520aa43c5db07d152161ad86daa907115423854538a32514a10bc33704b6085aa40c7d908ed51fe2cd81b687db133c1f6846ea8fb0df412bc6930a6e1baa129c257063e094aa3dc6930965085e0f88216a4d70f7c93554798bfe1062a3bc4550f7d51d60e182dea8e718aca34547189f64fe2a37c1c328db4d2c128546b8a6a51a61be92d4a8cf1f143a654658a164aea0e8c5bd03a1518e32d8294a8c30d3c95d545f89aa12ca940c53106e21a0c94053098a6e4c22a2ec5970365516e1a192c10cb61d1441e9454a37f0804148464f8c9e46fa940c1350dca4a040bf47738ce20aaa121c7730485516634a86eaa8af1c143c582c68ee71d3c3b952a9a8aa4aa40b354558bce140436a545386b64aea149c30f04020a4aa28c62b26b1513e1ef83fea89b19c436d544b8b264e72a24c68105bd511e2fe85f30af550961ac9424a88302d4a20544583e60df412a544383460aa2a20c0ad004950fe0d181eca87b1a6c259543b84de0ab2a1cc66f285950de26f841ea86b0e7420d543383e6036aa18c59507711e6e3cd883aa85f139420f542d86b250ae28586daa8530f7c1fd54278f1a1d2aa12c50b27e9508e2dc81d0a84318ac1be825100e6)))) (q (q (ReplayFast.packedGroup 6 0x16c0ad80db04963b4c37fc5ab298117263a987570dfa1c9408180a28133083c0678855004e0c64195822709da055c26d83270b9206640c685830f6e1d4c44e86ff083e3cbc1c7805b215a0f5c1ec8fb51fe601341588f23051e2a8c5fe809902061bf2797c89d0b061edc3ab880f041e01fc07785e11f9e3f7c1fa93c88dff17242c187b70eb64da40678855004e056c3f48f2f215a500c02d80591dfa1bfc7b84f2f8c82136c18c889d0dbe083c19582271e620f5c7978f611ff53cbe7fc8fc7009a3cbc35e814b1f5d3fe632084db06321b7c7b0c6d118d53cc618c820f0656089c1908fd30d7a0e2c4038fa0913b160c3db87570e4a083c01383190656089c190889d014e000c8568f310c821ae435b838b100e3e9a798c07f01de178435b8ee79fa60f647f3489d86320cac113889d07ea0fac10792fb08fe3f9c1f592fb0632138c19086410d721aac985838b0dd631ac61586f318d922761fc820f06320c84a5e86410d720e2c7ce8807870630aa2e4c0cf041e215418c832b044e13b40ac84db02b61724403889d25d6012c0d481e708423b9c79883f91f3a052c78e4f3182ae2aac5fe84db09d23cc40868c410d6e1232798c6b71e4d3b9e26d84ed08420c640ab84e90dbe124c7738bfd155631246208f138cb604347974ee787f252f47ce8fc71e3a19041468c06913b01fc44e81ec900f083c06783190656089c27684db100e2d74320841f03aa0fd45a94807841e033c18c832b044e13b40ac84db02b64bac210880697d711ac620480796a6201ca5e45c9841e01fc06783190656089c2e490cd01de201e3208b5c8b93033c0ee85c902b61bfe12580da8b931bfc42a8eef0112083c01388070e321c8c05383f90b911bfe37f81dd03c23d6237fc0cf0b5a215418c832b044e074c5f586ff0c4a4be25f5cf59113b1af47b046ff80220c64193804b0b2241c499986ff0cce0ab237fc32709d20b44a5486528c8f038c12a42cf88d60a3c60040cf8656033c11688550632089c16780270c8e2274747804300823b64a568ed10b021bfa44ec20f04c21ddc3c892e326e60674408c811009e010c74d48119d5201047ad464789da136c7718ebd041e010c210889d1f850b3e1958321019e09441168855004e0b3ca5686470b061bfe99085bfa8121d5a167c32b0642033c128825510aa0c6411384ed02b2136c0ad92eb0842012c0ad815925d608b401385bf0dfe2fac408820f04c21ddc3c893731e3a05140a58f3f1f3a0b3c9b148119db20f5c4084beb82b6056497580810e321c6c3d6877904c2083c46bced91d96279c76f86b71dc91bfe7718fc3041e0fe40ee8b528b7f056c0ac92eb00b6204437f85bf1fb520462df8eda8dff083c13087770f224dcc7d885bf8b7e4d7a323d4ad1da23d9413087770f224dcc2e4cf5b009a3c4c0ac814b028a3d6479882cf0271033e42a83190656089c40894ad019e2fac2e48e9b0c8e3b3c7aa464790222fac2e48e9b06320cac1138855019e52b40ad86ff03c23d64403871b0ef2312c3234807804e13b427184db09d2201c040805b00ae3d7c79883cd1ec1201e0a581491e263d84798804d079a3d6c1eb8f5c8dff056c5a582390c8f036c777461b81ce3a4a2e4c5c906320cac11388551022033c2e994ad0b0606743ab880f0bd60fd43bc8c4b04ce0faca56815b0c36036c780461b86320cac113861b06fe055c22781888c37055c271832120064b5489f45c997d60c64195822710aa204406794ad09b6138c27684e9100e009c7688e8f0b064c843a986391ff217247698059096d17262e98ed10b06009c9908753031a003c0088319064e16cc0f092cd1dae186c76c838d11ae1bfc323857b0b1a172477282ab0516301a46bc5a10b463b9c76d83d11dbd186e76b8ed1031a003c0088319064e01342c78ecb055215ec144864711ae2f9437f85a10c363b9c34f8c0a9ff30c64195822702b6533c5a54beb86320cac11388551022033ca568beb1da2160c02185d3004e4c843ab880f0ef217aca5e80e518963b225f5c4db09da2154021842106320cac1138811019e174ca568beb0b0606743ab880f0ef24dcc2f594bd1896039477d4c4b847209825f5c0431eb622761fc8817810a2d4a067d4ad1eca205c0c68ee3004e13b40ab84db033a22745a58a850eae1d6c39280cf1e5601342108fc307f22d4a067cee317d6039c7848089019e040c3834beb9dc613b426d8bea902f160c771802709da136c0ce87570eb61c9497288170086013475e8f2b18962fae20f8fef07ea2faa625c15902ae052c0a28fab1ff23d442a5813905ee06225f5c4ed09c6136c274815b17d6029c06588e981b64ba240bcee3004e13b40ab84db08423f0c1fc8beb15560ea41d688171d7a00fc0848f2a902f13b427184db09d20f5c0538fdb01964c34974481190aa0c64195822709da05640ab84db02b64bac025842110223f0c7718f2b07f2083c5558b530352041c5fe481189b613b40ad815925d6108442a804b00820c6419582270ba620444748e8f1d96205c47b8ed291d3056c10788e907f22fac62580db2999312e5f584e30642074c2de86ef1896187461f48e9841e23a47b688f78b66074a474c23716952046025804102b605649758027035223a410788111d523c7447b8f6d1d9f08dc2d2805904c24cbc0de48f782b6) (q (ReplayFast.packedGroup 6 0x3a2e04c85d90c7e3a2c7d750039fa60f5c7dc4ffb8632136c1674ff9805a00a47684fc7a8b218c27d7c58b0c1a16b418c84e30642136c31886db0d561baa7ccc04b28fd3c4e2a581889d173a2c3588f129d173a2c04c4f818b5a18c2745c4e30b5a18fc2ec83211d153c4e2d6818b0132176431f8319065608842cb8f8102b60564975819109b613a4355848b0db63e640128f132542173a789c15902ae048c4f289f1129e3c4c4354f998b5a064400893aa9f03056c0ac92eb03220c64190832709d2474c7cc85ad0b9e4be475a81e70d6240ac74e8ea505b60e2c7c08ec49f33064418c8321064e13a47cc83d71fa616b42e792f903ce1ac48158f711f420b6c1c58f811fc53e660c8831906420c9c27485ad0b9e4be47dc81e70d6240ac7b68f9d05b60e2c7e58f81857e0e0c4bf4f61828a3c8a798c28f16993cbea668cb29dcb022421790c29d171bac3184d41809a18525f5c05b078d27de2ec933291cf3e1c4088f8e91af06ac110485582b2055c08e48118b2a0a7e20583b683173b54276815909b6056c14f818b004a0e541cb8f871f1620447c7841b07e65312424c31909b6205e167860a9023056c0ac829f0316009438f80991f22190c1cb8f8b072a3e1c2b9858b06560c6419084db064e173c35b86b10d7a1b6c7cd8f810c1a088497c94b91ece0b6c15f8984831702642c5832b0632136c0c8857504423e440c586430c1a0b3e35b86da83173e4418c832b032208842ba8193053e02642c58ed509da138c19084db1f1e062c7c3841b07e6183c31e8f9504a24b5448f8a110c3a27da0c5c1911eae00cc18c8157064e120478c83b908fe3e641588587051e215c46a80971092055c42b81931ece06447ab818b059e067c750875b01c63bd4081805f0e0d1eae33786da8e3f05640ad92f68bdb162c2e745a184a2036a14fcf910f563e1c76a832b06420a7c2d685b30b623e547b382511f16168475080ed1f1e4c8c1f983d5010a2e9a2d0c06702b60f5c93f94c8853f1eac7c3838d004e003c00880990b163b5419384e9102200fc0258ea11eae06342c485ed1f2a0a7c7c786430d6e173c35886bd20563e647cd8f810ba219242d093d50e1a157214fc3db27664eec7c587b3079a1c7c14f8f36902302642f687ab1f2a3c647c3831909c60c8426d832709d21adc35886bd1f32124c96a8f9b1f020ab423586e3051a35023d5c043009a3a8430dcf191f221af430d45ed801e00442c5832709d2129e31e85d92056173a167c059059e3e2c2d583d90f6a10a4a608ef488af0c6426d864308161adc36d8610859f0f3416740e58cde123a04cc855013203947c38f91009e3b5402683190656089c7ab8f9304223c6418c84db064e1adc36f8f9905620a3c3688c08859f051479b40e581323b547c9885506320cac11384ed09b60e742c083f9084203941088f571f22012c78c80411d420e74013815709b613a422b82cf07521eac31c84a70362166c7cc849308d6348c0838b18894f012c78c80411d4205640a2814b1e6e3e049b1813b03b20ad42538f670cbe3e2a22bc04b06320c9c35e85ed0559039626d84ed073a108404c8ed51f260fe442a83190656089c072804100963a8478c84570c37052c7c045ed8d6e3e4222bc4570b36079ca5444579e320e7426d84e91f32124c5f540e589b613b41ce842101323b547c983f90b02215401383190656089c0728ea11eae0fe42c0819d0eb64b941d482cf87ae1fa47c540e59eae055c5558027007e3c64083815703421d6c97285ed0759026642a83190656089c27684db01323b8416784211f7e115c75c8041295a1fa47eb861b1e0e03947f683f307aa30c230dc0ed1fae3fb41ea8429186517260768fec88af026442a82cf1f7e3b8401384571ec6012c7df85c907ae1fa47eb45c99f7e3ca42e487190f5a279c7ff86b71fed17260a280811fee3d3c02d83cd1fad115e1d5875b26d21fa47eb805b07ae0202167c027009e010c02694ad1ec63ae479482cf1fee009c0a28f4f02ae0f347eb805b01020f640a58fed26c63ea42a582f903110b3e38c92e3264250742c380cf9f521ae47ff409990aa0c6419582270132033c22b84e909b6010c01f848d09da1084167820f0b920fe46208f2702ae17b60848aaa8b93010c7dc4457819e026475a43e18112029a067c3190656089c42a80cf01320b3c10784ed09b6205c1f0841f1d620fd4077845710223aa42c1819d0eae203c2f692fb08fe1b447604457841e0fd461885e107aa3ab21f0c09906320cac1138855019e205c74582cf041e009c276815709b610e42e4839d071a16041fc842111ce2aac2a580e7188a3a4c29284f90a8202243fd80a70e421c948e987af1d5a0eb430d86fd08ae1efc2ea842d07c1172618c832b044e21540678099102e0b3c107802710223aa40c6804d033a474c756838f0c36039c74980890b91186e030861a8b93172474b4817859e13b426d8043084203b4021820f297a205a167ce8f0086010401f94ad059e1adc76f42cf9d963b4476c831909b60c9c2748ee50562124c1674099819e026446b91d31db5235e04c80cf10aa0c64195822709b6235c1eb83d91db23b7476f804f0c8252b435b86df1ec23b9246bc02700b6020438c87ad25c6235c76885831e5d235e013815902b64bac02588d69e5f52b49908ed0913b) (ReplayFast.packedGroup 6 0x23bc41193229db30c64195819904423a3c0c5820b00661fa475680510642056c0808ed91d7a109c5aa913f0b4316840774ed986320cac0cc8221013201442c585558bb218f42d693bd0c1a4c8c2aa8ed18632136c2e78faf03d9312e2c58c4a80af02640c580510fd2162c276832b02b20c6427184db09d2056c02b83d907b63b9c76d8fb109024bac78f82211ebe082c4748c311fb6312e2ec863d1ff61832618c15b189609849bf8efc91d300a43bb80a98e464b8c05481070335015e3f4805711d23b6a5d3c4271dc523a602d815902b623a476892eb01ca3b6404087190e361eb43e883a9020a153c77187b5127710a444e8ec891d3016c04c858b06560c640cc802d0442020438c87170e361eb499287d127ae3b640828ee30bb218f430685551da64e5c2d594c11d91015e0c580510fd20264276832b0632136c01488e9033224ec110805708363ec49de83b1a7663f0a02bc05711d20c64195819904422d44618839506320cac0cc822102b2056c1d888e300492a462c38fde87630c6419581990442062c02887e902ae01341d88aa9186a03bc54881091e3d2a46014815b00b64ecc85680810a9e1c64971819b01b653040868f151e56070c87a48e980a21fa404c84ed06560c6427184db09d223a41108f5f012f016c014858b276602047b287170bb218f49de93250c1a4c8c2aa809691d3015c014818b00a202643f484ed02b2136c0ad92eb08362a445d381dd1ee2016404087190e2e1c8c31c83e1096e23a2548c05b09da014426d815b02b24bac20d80570052026404093b30e321c8c1f08a9111d307740c8815902b623a49de81a513be0092548c4ed00a2136c98548e989da0cac271832109b613a40ad825111d104162138442812f016c548405780ae1c5c99286390e32062c10581ff0052014404c87e90b164dcc08293b3012e3d942ec863d277a1834991855515233d549cb85ab29823bba2aac3950632136c5af9332812f4ecc1c787ad03fe00a4276815902ae138c26d84e902b64bac20d93bd1f860ea42a785550b0a1ed480384291f324ba479594c11efa077404b41058f5a082c0ff84ed02b2055c26d815b1eba4bac20d8fb1277a0e341d48fdb0aaa161425b8fdf1ee23e640ee8f1f012f2a4404b8104a6e701443f484ed02b2136c0ad805b00b23dc47ae92eb03ba4c2e20d8ba680af062c10581ff0fd2500402d805900ae3dc47ae8f4103ba52bc32e804b074f3e840a58f1e820b1eb43808105074d24ee1ed893b07554b9633186529eb3064c7ac52cd9f720f6c7f3513f9d2e0784752941d0eae1de41c182669eb3162c19384e90bb215ec35c86b30ca53c9e0268f229d173c8c0a58fa496d73dd41ed8f6c96c73fbc1ed8fc296bf198c36d493ba5724eea498c20b18610146745818b01320cac18c83210b16190c028822112623af449d85cf03ba079c74e825125c924ee75e832b064216cc74e8251046e3ad435e92cc92630c641958051044202643218e8b03160c84073825512762d7c49892f9299a2d925afc18b01ce0cac745832104aa02643218b5f0b6653347938b7096bf24ec0c580e706563a2c190825502b6056418c805104424bac07281910132190c2c5815709b613a45b18f2703a653347ac80250356012c246900900b22a1c5af808116d61c5c08686391e564f9c77450099da63df47b88ee51de13d66a6688a49e4f3a2c073893b03160cac190825502b6056418c8051044206440d281dd004a533448e4b63832205640ad839716c524ee0ad815906320cac028822125d6064404c86430b1624ec80183970b622d8e01281a50b9d24ee745818b01ce0c6419580510442026432192f9299a0c8412a815b02b24bac2c583270d7a24c42e785b10b5e1c7c16d81ab071624ec5b18b5f05ce2d8249dcfa107ae3e72498c0990c860c64195805104421af4745818b01ce4be4a66832104aa06440ac815b034a00947fd893b0716152c48d86f71261205e12894ca900f162c18c84db0b9e15a440b40e5805200bc76c40519d160cac19094bf00a2532c745818b100e5334072480786320c847ac41a982760b72072c09901ca201c3f481a92012400c5b2830303d906a60ac815702b606448049003123a2afc5b280250352012c63a81071e4d402618c83210d7a0e2a028c05102ae112c0c44f598b66074c0f0838a80a30264321831909b6184402886da9e1b3f7c803938f1e193b5e76b8fa11f3a3d6402d84578b1242b2028c0990c8618440ad81590b16183c2b98575004a009c07281570d6e1aac338866f0d72115c93f811f00a1115e04c80e5100e3a2c0c580e7299a44fc8048f7d1e1216a422b513f9ef2169422b805926323be222bc05510021d9c9b487e920060202072c6430b16136c274840b23e20ecc308845701c9201e7458ebd1d1e062c1958321100e3a7412885a529963a4c044805f234610bc3f48eac900f062c74580990b16190c747913f0c1a15a42e781e11d1e062c0ee8e9b0416201a97bd31d014d44fe7548ebd0b160cac19084db09d244fc93f8e9d04a208dc97b81e7295250647608e97092611ac5b552f78c8649fc74e92e5846e4b36752831906420e2c1c18ca4a4ff0c6419385b303ba41c4a5787b10ce2012c17a82aca27f190c74d820b219a201e752831906420e2c40350cd8d7a3ad27d7c6b90db5))) (q (ReplayFast.packedGroup 6 0xc004832b0632055c193881126ea4ddc1138eb91d2e3b0410791011d360ac479844839d6a00c419580c90642095408184830c82191e2a584508907000c7508e8f014a01dc74c8031038a040c0298129071e022400484ed09b60fac226842104c60f8439086fd031a4be474d426383fe191a081c0c901dd00c606480ef1d6a152c00180a500ee3a64747808900a6055c0c4837f0062035439687b902063af42d191ce8207000c0298e8f01120354397877d014a3a842dc826327363a84747832b0632089c75c820f17d900c675a854b02ae06241bf8003014a01dc74c838f1d1e0224750805306560c642178ebd0b72040c74b84830c7e098c1138eb90eee083c467803089073a3c750832b06324e6c1138eb9041e04b40a38be705f23a92081c54b0012055c42a93750906119c7548ec1006a161408187af0e4a1de4131939b1d72083c1fc83e084c718fc131820f1d71040e75483ad07d6190422840a59d6a0324750800300a6055c74e85ab046a03bc2a5818906fe4eb2018c72300621c0408180a3014a07fc107820b07d63ae474d859729211bfe2ec85b906420c9c2c58f5926661a3c16e46478416517474d45a18d2612ba2aac15902ae00ac7fc93891d9511fe1c189b0876310bc492429f80be468a0f2c59500860a7a001c05101da000a028c05103ca16e404c85d909c60c841d887b10c7a3f1a22bc42913c50ec600181e300a10796001805106560c840f185b30c8e074a0c5c69b05b90416085883880a30414195818b01320c841278051299a015e2ec939880a3062c23f83210656093c0f2831907620884028856f11a2082c96f8f5c80a30144190832b049e079400184ed02b2136c0ad85550836015c22b80248aab05640ad83950086009223fc3210656093c0f280510006062c76d8ed31d9208d422b871f25bd115e27684db0086106c0428b6916ca10ec5b341e580a2000c0c5832b02b20c840ad81e5020a093c22b8ed31d9210a411a8b6912460214012445786420cac082824f09da079418c83b104420144001818b0132136c23f85550836115c1f989311eaa4df477785ab0852022411a93b48aab0c84195824f08fe05640ad8043004a238c4f0820b08523bba23fc15902b60f5422b80430e3e00942ba938d299a2344491820b105d115e7ad8efb1eda082c214823517d908ae1958321102d0796082831906560ec4110809909da136c1ca841b00a2062c190824f03ca08ac9de94cc87630144001818b013213b419581590642136c0ad819125d6010420d871f004a015c082824f03ca08ac9d394cc8457248449283f308523bea0f2ced31d9206a6214823512490416071800280af0e5c001818b1db63ec41f980e3072e3dc41958321049e3bf411a892080a3000c0ac815b00a23f3c1cb8057012f0644020802480af3dd476e800303160cac18c83210442075410580e3049e3c0411a8b4b010a234a028cf750006014476e8003031616ac033815b01b63c0411a93810ec61de4130826503fe082c1c181d51f4a01040f294ae80a30cac19080e3049d000e195832102b6014402b85a100a2000c75887e91f9e016c115818b1dba0cac0ac831902b6064c04b822103aa06a40f08fa51d16041401283951f6a0f5c22b410580b6041402683d71f6906a60ea820b1f9e064c0ac84e309d2056c44f80250352197416884b91e8a3fd424d8b58835307541058fcf00b60c641938fa5020a3b9c35b8ff305560a2c5a641058416020485687190b124b8c7da941d1e4d025e02887e900063ac47e7822b0b66015c7f785a300b605640ad92eb03ba3ed43d883d701021c5c9928beb092e025c08286b11fcd04160ac8321064e06a204bc65d05a23d143fb8ff480af015c04c85d900a21fa431e85ad0c6a000c7588fcf00b608ac1958321012e093c37f8f74812f02642ec80510c7a16b431a824b01dd015e02887e900063f3c75880990656056418c815b1dce0f5c6258fb525d60882001c1050456015c3f48099012e10ec00183cf07e63b6c49d83b0879f3ec402d842708523f0c77d85d90c7a16b431a824b0dfe3db2001c057020a08ac04b843b03160fac3f4809909da0cac0ac831909c60c8426d84e902b60e549758221277a0ec41e78f5f1fb6082c618842b0eee1df477e872325c64da406d819b01020944001819301460094083804d1e3d0f3e27684e309b613a40ad805b084e10a47b292e90416036c040822d079d0ec65d38eda845705640ad8ff925d6039204bc1050fd2025c76d83d900a21ed42d18ee3113a03ba04bc7e900ae0fcc04b81051f620f6404c8e070c7a0ec204bc1050316014402b87e901320cac0ac831902b64bac11083eb277a056c0ac92eb0b1613b427184db09d2025c7af8fdb041630c461987771dce4b8c1d987b708fe2a4204bc15b02b24bac1ec8c330416025a082c05707d6062c3f480990656056418c815b1d1e3ab41f98ea9072a4bac1108e9b277a082c75e842711da00940268ed91d2d015e04c818b00a21fa4276815909b6056c02b8e8f0aaa3a6c975841b1d5204149de863d032205640ad8a0b004a06945dd41059d5a0f5401a815b1d7a109c2d18ee5020a3a4c3e787cd01b61eb440a822d04560ea22aac3190656066411080571d1e062c105809900a21fa42c58ed91d2e1554756815902b63af42138c3f11da) (q (ReplayFast.packedGroup 6 0x8d409945558102500c2aa48558bb218f49d54801a0123d9a3d7c2f502791d560238597043e06ca32fc0dd0005172611e842f27b9115e08e82b0888f05640ad85730aea0092028c0ed01d20142206c4e3024e13a425c83210656093c7c78ef51f163d9c7ca8f9b0f5e08f424d8cc6845316d431a40cf89da136c20d800300d201bc7c78ef51daa3e1c7c584291229025e06784471f7e025c783806900e2115a04bc5c91ef6111c7df80cf0012025c7f6832b06320c8419380c91fee103424093771e523ffc32f8f6304520ac41478f93049e08d4a568be48cbf1204206832b0632197c11391008cbf0cac18c832703ce089c15693568b93111c7df80cf00da01dc22bc4571d7104ce0998716888f033c223807b1fae01cc78385c900da3ae4017805301021c5c992938f1ffa0e7404b8fed09da136c7fb854b0cbe114407584208cbf025c3208fec888f3e4c2e480cf00a63dec2238eb9005e1d547eb85ab0cbe025c7f6812701ce01f23aacf931ef6111c75c802f0b92033c02980971fda01d403c8f071e9e08d4040871701d604cc0448ee08cbf3d3c0388f070e1220022e4c4471d720f5c7eb8ff7019e01e47a781490d7a3ea2223c0970b9106ee3d39320819f025c7f6809981d6000a04bc097013203a477040979d7221540ad80991dc2033c02481570656025c18c8223018e0fac7b18f930cbe3c1c02a802d072a3a3419080810e321c5c38d92e30c721de43e887551fae111c4678f7b049e4e0411a854f03760994130819f04d60cdc1af8201157e1e5427c873b02c9233e0ac815b032601ec0124755812e3d8c016865f1e0e0154040871b0fa2056c04c8ee1019e01240ab832b0632088c06383eb035310a422140cf812e3d8c7df803b0872136c27684190cbe3c1c04c8ee102ae056c0d48eb907b60154040809b0e3207fc3d680c7008a3ca40a589e7019d06a6195831902ae056c01e8223018d026e2c4803b0eaa4c8204bc0991dc205640ad8191008e025c7bd809b119e4bac0128fbf072e3f5c03385ab0352037475c802f298106a604c8ee102b6011c0ac88cf1f26064401283971fae025c7bd832b06423c1c12781a8919f233c7eb809b012e3dec32f8f071f260cac19080c9085208d41278caa919f01e403a8f070136025c7bd832b0642233c7c9824f2369233e04d80971e9e3c1c7bd832b06420c9c0f38f93049e3ea416c8235057a321a04dc09b1d7221561ed88cf1f7e115e7fb8f4f09020514794409b81360264770804700de3f5c1ea8fbf03d2467405e9328813702647708047032205640ad92eb10aa009204bc15902b6026c22b8eb900da025c9758855872e3efc1ea8fd688af026c0ac815b07b20f6c7eb8fbf00f64baa04dc45700e601b403d80771e0e3ae47a7809b210a3f5a04dc1d90135115e04c8ee1008e06440ac815b004a0e5c7eb865f08ae3c1a32fc09901be3b8204cc09511c63c1c46988ed10aa3ae44718f07012a0264014805901021c5c992863900ea01c47eb8f4f078f16ac32f8135078d23b67bd80730005234e42a8eb9012a234a42ac8e31e0e025442a409782b2056c04b48e3812a238c75c88ed08523f5c037809891db23b47bd80c9087213b426d8095083e0cac18c81570642089c7c9824f046a2b0465c80a117d924561f983d51bf123b64718eb9012a01b404c48e3819210e404a807f01dd234e21c84ed09b6107c1ed8fbf0b1e0edc0048098919f0f647eb83cd1fed20b611e85a5085620b2099c18f0c7206f40dd855902661bf244ec53102f921560348098907301cc06d482f9f1e3fbc25b8f7490470c8496a48179f1e109c7c547f7826a1a0c7a947cf8e5e1ebe21584291fb51df664e8ccd0de6333a397c4ed09c6136c2748f0125d2109c77e46ff88522da2131c1570311097635d86da813705247d4403184ba17340188e931d42026c18c832b044e039c7478eb9041e13b426d8eb1083e0fd4623425d800600240188e9300e60c64195809b044e3ae474780751d5a3a740388e99233a3a6c0ce87530c7204b432f409b800600c474980751d5a01cc74e85ab1d1e3a8402980090136082c1318e9b03ce3a94253825d1d69129e74e8ea11d7a120e11b93188137000c0188e9300e63a74750805302063af42d6809a84bb02940014103846e4f1c25b40a58b16005c00c832709d216b4253409b8c7a176406c863480633a8400180311d5a01ec03c832101920cac1278e9d046a026c8668e991d3a0c841938ea505b20af45b0409b813600c47568ea1000601ec74e823500f23a6419080c90656093c0298319014a3a940f386b305f6088476282c517cd029611a8e99057a06ec3b1877904b9026e0188ead1d42000c03d8e9d046a063c03c8e9906420324195824f1d1e02240298157064e082c74d81e71d4a0b6415e8915157606ec04d876702521c1a018c103014a3a8401882391d7a3ad41c78e8f0112077400180771d323a3c750805309da0cac18c84db064e088474d820b09063a5c0f08ea509023aa435b8c4b1d820aac75c842105160fe45fe44838066082c0c680f30dfa1d4ca0e81e11d49040e75080311d1e0cac18c810304423a6c10580d316a9040e0528ea1006208e475e822d2846000c03b800900320cac18c919d0dfe089a018c1030062000c05281c51d6a3a3c3978ea9006a120a397ce8f1d42) (ReplayFast.packedGroup 6 0xf165d38be487530e9c00080e50056030c04b858b0632055c190815b1ee201641e2819103321d5410f8a9103ce031c0178fa107d6020438c87170f5a18e41d484b7268216147ed8fe31fbe176431e85ad0c960e0c2bd838b13a10f1607280011ee201641d3802b012e3d7401680810e2e18e425b8fdb0bb218f42d680df06560c8498f40e58056037c1cb80c3119e039402c80551de1039619083970186233c195824f074e056c0ac83c5004a0644223802b012e154c2d8938d01c90f1601580970aa60e5c06188cf074e0cac0ab832102b6014c03c8075049e04cca6680e50eaa087c0f380c707d60f1401780810e321c5c3d68639102a0ea4417854f037a3bc47be8551085618821e2cf3f02923e72099c5b1274d039609980e51f6a20bc01787088267055c0ad8f651f8600b404d808103fe1c6406387ad27bd03960ab815b01ca07fc06383eb026612dc3b187670fa24da42218081085600bc77d41339eaa3db4016931327ad03960818f5501363db2015c07f0006155406183a70002000c072802b00a6005c00c80970b1601fc76d802901021c5c31c80ef00e63dc425b8fdb0bb218f42d687b481cb014c00c8fcf119e01e403a8f45026605247d2402b87d6000c03f85550006014c00083a7012e3b6c323802901021c5c38d86390fa2014c7ed84b708863dc403987ce80030f14014802b0002039476584811dbd000604b80c3078a0f1c016802f00020e9c2c583cf03aa3d6c1ca841501be2d2c3e9842921863d547b281930b66176431e87b58c62205c30543cf812e030c1e2802f074e055c0ad821f10aa031c20a8b591eda1f4c06f8efa878f00b4017815702b620440728f5b081e279a1e2c05b0186025c0ab815b078e0f3c1e28811081e038406381ff043e020438b9325122a026c77d938f1f850f161e783c700b60ef41d380c3012e212442a80df01021c5c9928915078a1cbc3e7938f1fdd0f1602d80810e321eb404b815702b61ed41e285a303fe031c1f5841527ae3f0a42ac1dd0ea9212606f8679077a1ed439787cf1bf23dd21e7c3c7012e162c2ec863d079e182c05e860c879f16b404b863d0bb20f1c02d80c30b160cac0ab832102b6212442a80810e321eb431a822d01be093c99988e7018e49fc1f5840f079e4f5c1d48eef03aa153c5f543cf872a016c040871b0fa2025c2c585d90b5a21541de8fb5079e110a473c05b01021c6c3bc8921074d215600c933e909316b431e85d90aee15e449848178bb224ea400c5ad0bb218f41958321263e000c00b858b0b5a00642ec857b0c7a0c9c27488010ca6199c3319417266e1832400c0170b1616b400c88548cf3168c2d58f7c878f016c04087170c72000c03f80970c8e19e4077807300e220bc8d093250c72016c7be83c71ea119e604b80030c8e016c04087170c720e9c061858b0c86204407386790b66016c0408717264a4be448a871925c60ef42e781e11dae4f5478686b71dbe0eac7dc4679877a2004a6691968c8f005c00c858b0bb218f42d6857b0c62138c1908678874f025c1d38f950b5a18f42ec84e306423e44318861b8d621baa1d3c0971092191c06183a71f16186c2d18816909300a455f8ed4902f205c3da4647812e030c4088f87005e0e9c7c5861b00b6191c207800301021c5c7c89325014a3e549c780e71de9191e04b8f910c86191a30dc3d707b2239a1d3cf91074e01e479b80c30b6205640ab81451e32047425e83ca874f0e5c06188cf02b6056401280970006111c2a98f87074e3e447b38321064e0f441e68f9b05c63cdc1628980874f162c1ed8f8f1f22190c20788488187002400180450c3600240018045004e025c19583211862030c2d98cb91d163a3c12a81d303c20e9c74b814b0012000c02280271e5623b47744e979f563be4476c5a311d90f1638c871725c64c941e2854f0b464c847b24e8f80123a3606f80029d1700240018049200630fc321840f1ff602d43084cb9818616cc0048003012e162c2ec863d1d19030e0618c310012000c04b858b1d2e002400180491eda3dc41eb80271efa08ac2d188ed1de1030e61880090006012404b81b900b232e480180c31d1608aca668e8f0e2e18e425b81bd0b563f6a747c02701013a2e32180090006162c2ec8e8e818700240018049186232e480181b9008e025c2c5807f1d16176431e85ad1da2030a65cc1b91862002400180970b1601fc65c88071d163a5e2ec863d1d1f16b4746c0c30bb2003c00889318632136c49886309d1706e40138009045637e477e8f010f7a3c226fcc0590372020438b8639264a12dc41793971fb5201e0048003008e201a65cc0090006011c024807f187e201e321840f100e1af40f64c3f987e0f5c1ed8fce987f3ec41ec8fb48187182c061860c8073162401c4c33827212ca618c0090fd12fb61f593d897d710a43da4be58b1200bc0ab815b0102026c38c81ff0f5a4fec0634ba780aa037c77e4abf82ae056c55f4b59881e10547da4a9189da055c27184db09d2056c7af8a911f612d2e0ab815b1df62a447774abf804e00bc0168f871eae2a4620a89e7843e031a4f0c22d037924ee18c84db1263049427183210dd524860ff8260922b3bbc9c78f6491db10bc3da48e38b4a12dc0de823d1de9234e2ec85b70c7e18d22aac07501dd04ce7808f451dba3dd42aa80290112))))) (q (q (q (ReplayFast.packedGroup 6 0xeea469c1ab04490a76111829d0661233e08c8172914318bc2bd48558d3e15ea424c36302f920be3d08384905b1d441e2481f826a2066295817a902f139420c480986a204640628172900f15ec40081cd05b5200634786990af51fde0f982228c531894314857a8fa7145ca4a47d186d24fa23e7c3d521891ef603388188f77017c41643ed89920fb23dac34329490a4e19e82928823166420847ad8a3e4a6a38fc4390f9d04161a081048e3710f4a2747198a5652aa38bc33f27c91c261a89406806f00dca0e470180e204ea362c05f2701175e36285d68dff0d0c2a843ab86aa0eaa193c347064d19e603391968cbf01ac9a9464b868a5152018c5990061191e02791008b0b0d3ca3245558a325212142c1e90509154e02793568aa3140ca5344e98a06121ca5344a7a5ce104c11044a5822e05ca244c4fd02120d1c0b1447d83864d52223c53506f61baa221c50908921532208c3b30a2e524a207c677091d071e0e38629255d1036096927887a34c1c0bd43cf863e0c4c11143cd8a5604bc0bd43c786f2466a1e2c3df09f613421d5c6710db10ea619283150346088a193c50502c90b3630182268597013423e943084c71824980421f86fa18ac37441e58a5e1bac373835d0c2e4fb40be41d98d224ea20b8c405082213ba072c1d905a1030e2c989f6814b0b3418482ca810314bc96c817880df01140b8939f103d00c60268488805701c406d4001800200ac75a803100d2197a018c02b0062014403780a5073a03b404040a586420cac04b802b00a201b4127808300de3f4c7c88f051f723de40f282350dfe3f9a040cfd31f720f547f340318056014419584e3064213a4037806d00d6020c12784b116ca43dc79b8f33046a3baa015c031005601bc028407b817a182a018c001006200ac1cb809702b2056c03d8e9b0322011c42a8755043e079c0128e9d18963a940298ebd0b4a129a03dc0010062037c00080970056030c75883cd1d323a84018839706560c841938e93014a312c75e8255085608e43f484a500f63b1417180811d3902961e68e9900ba025c2098ea9007616241cb81ff016a4c8446787531d3a18e49c084b70b523af476280a507a1030e07580308057025c2c5800106320c84193802b018616cc97c85cf0d6e078c0f082ab1d423b0474d8ea507160a2c1c18d0a818700ac04b858b018616b43238c4b0b9e000c10f86bd019f03a40f640c38056025c2c580010656138c190832709d2094407280cf0012014c061806900d6533404185ed0b5e1af437782db0972098a061c001012e055c0ad80311d7a3a7420984b71d52030c3b0840f25c6031c0ff821f1d3608ae01d85892641033e00080970b1600ac07280030826033c01e88070185033e04b8003082600ac2c58001088e3fec305840f019d0396195832104a20c9c2748ea11f163e547b3867901ca000c115803d1dea111c38f842f047a173c4918925205503967c580671f2a01a40358ef511c63cdc21787670f76473a015c001012e0cac2718321064e13a4321863d25aa00ac2d985af0b8609440728003006201a403584b905c6098ca66840d1e6d098e5b98b6d0fee2d82072c02b0b66025c31e86430002104c072402b812e18f432180010056000c2098263019f08ac0678f8b1f1e3e547b38f871dea019c1ea8808819f033c00143a782b2056c45188a50049098e1d382631d410e9e001832b064203740f1825503a5098e18c83211d5a3ac475e8ea9084e0f545d481e11d4a0e2c1c18db28057025c31e864300020cac190802b0826039403680731d423ab47588ebd1d523a4c12a87cf07aa08e465540e5819e03a475040cf81d2030e7568eb11d7a3aa474e83d50f7900ae04b863d0642138c96a8643000200c4034806d0056033ca66832100da0cac034824f00d6020c5b986b10d7a0c84195824f06320c9c16c838b04c62d8425f87f716d900ae00b800900320c9c274936d219217ec35886528003025c06180010056039480188111dcd039604b8001005601fc0728c3f0826120400180ef00e20e9c1ec8f1f028a3d021d3cf611e8906f62178fce826710bc665402b80fe00ac001807501de00ac00180790b62138c27480e502661acc25983ca82673d240a48fa681cb0c6419086bd0716055c789402b81be025c1cb80c3119e0cac190824f02664f841cb80c3119e0e9ca6683210656093c00080970826138c19380eb16d64b345b184a50dde0b8c01583db1df63cfc7e5842b01030b14645402b9e8a3fd416286e3192d00061d380c3012e0cac190802b0c8600041cb88cf261a093c4698f2e8003025c061802b078e20443218001074e162c7d880e50006006400b805301021c6438b87ad0c720ea40398f71096e3f6c2ec85ad0c6218d440b822d0c162fb40de43a989c6000426d84ed09d2025c061802b10223ec40728edb074e0f1c001805301021c6497183ab1ebe1c5c31c838d06560c8477e880101123f6c12a88e304723dc40ee807711423d04094870081cb025c0ab815b081e03840638efd043e01545f28f5c805700041d380c3012e00ac07283a910aa3d7401683cf1fb6110c1e28fb08887064c04b815902ae056c1ca8415004a031c029807303fe020477e871b047250221e7c0e50002025c01583a910aa3d742d981930186162c2ec863d078a3ec41ca84150f69) (ReplayFast.packedGroup 6 0xa029abc3130dd53e9e0868fa71ee94d561c49158a69f0db41e6533f8aaa512ca2953378b26183a998c5110cd21b6a992c12f1e520f32991c6550db508ee94187890f2a05dc11d82c6a63f09ac8d153198c2e1b9a7e1c34d1f852afe0968abea34b0da48d2531385f6070c9a583c6a617165c0db50f9803609d487c53078a2612327bcc35f1ef14bae0cb8021002e04ec17152e98c0e19b436c511185160a248884f6784d609fe1b48f6684271444245416784fe084c0b3485586ae21527d5c12d1f5512962898357017e1292966c1732822088279fc36b1e7d3fe60838ff8829b05340bd52b38d3604ea957c34f25230dcc7fb4f6384d63d8a93fc34f0f5549be19a8294a49b042c8cb51db809608828e7cc7d05ce32428dac68d08c212ba8d9c68d0d2e511a117c22f058d469e0859482a34b1d2c3c68ebca34707c419e87049d7b09ac1748ebca3430d0436a519b85f611f239cc7390529465e3a487830529452e1748294a28f002c00d8120a27f1a6c25e86be96bf0d645af510185ce239a87bc359066143d617d82da834f069c1124f7985ce3de2866c2210bb2165c3054f63867e3d8c7ba4ff58d263fd2865d08d0e2d0b2617482c8a1930d9c99844cb867e1e043c387950e26132c38b50c5a5661c5a861c7170e870d9c1358742a17b0ddc7ed4f7b867e3dd49598f7aa10b18047af86d8a01309dc16d500783860de4957446388c6194a420c36b1e7e1a0c09888409fff0ba41484f3f8a523cfa7fec5e50caa1b527fcc10b1665098e1ac82629fef0be41c547ab8a221eaa120c30f04d209027b1c10d1ec53fd625e936e9fe717fc36b4fb5871e3ed27f6c12f02a1181628a86049fc714ac73d4fdf86ea3f6e181838a9faf0d3c36d46058c0a3f3e33686d68d4b0dec3524fcb8a2a4c0436d85f50c0a432a7e3c3731f870bdc1c54fbf8b6215ea3cbc31505b90a0633786d684270a241408797042509fe19e827e9f7309ac3a185509f6b019c9df86789d430dc4298837503860bdc7da874f10860e2c18a831705b63a841284fb585ee0dc4298889d02f603240938fa99f520f1a7d8c3730d2a469a7d5c3690f124a0c1638177037203241274fa9864a11f2793cf270e7d3e9e39d873f0f2a1e148df4fa184021e5213fc73b0e821e543b6827e84830b6c0dc824084ff0c3c13f82128e731ce43c34f9d86c60e127c3c5971f0d3e6e0e5824e85a70b4c1274f9984ea0cc27cac223008f011c7c9c59103693e4613b8f8b8cca11727c3c04103693df62c882249ef33de43d44f7b821a518a339c6730cca22827bcd4a107093dd619f84ff021a058a40fc369103d3dc634885ce9edb013c8a34f67826a14ac164942702f53d963c2874a9ec74acc14a4f618ce615ea76dc505068e3b6c1934f5f844e088c02391b29ebb14c40bd4045808e01141544f5ba11a1bfa450c62d11413d66004811c9eaf0ab402582aa9eab14c41b8817a913b0dc444e459b8b3601041544f518cee476a0c5c12703151bbe3778b9e9e9f3b0c3688eba9e8b0d7c1c24ba98b222ea27a0d1f7234a0844849459b8552166c0d94f3f8d061b9279bc34925b53cc62878f009e5f0d54a2648218a1e2082060c51706a60302794c74b1e4f12b40a84b6b8cee2daa789c6770a263c4a745c6551d153c661bd94588b370aa42cd82ac9e2b319c3798c689e2704647804f0d8e9e0c42784c2ab0b2e29920a6c74b095a0532783c61710861b92782c39f08da133c1fd4f01897a4a1a77ec69505b910d629387c70fc210d4267849e9db71d1476d4efb86ee0e2a77cc6270dd117c631185f0856f0adc3ca4ef588aa0f4629583d09de349340aa4eeb89fe3baa777c4ff06723bae08481628dbf18049f1838a853b1b1c1a8829d0446136c15186de9dcf0eeca05804904413b962b685730c613b461a881ab1da13b8e008802302393b861a392909dbf1184346866715213b7613782d89db720f436a4ed9864a0882404c51310113b5e1a3926f25213b563c4873a9da709bc34a82da9da300f411041d1a84607443744ec98fae1cd2762c06d0f613b063c487329d7b04b416448cf8a26233a75cc5312621201e13781ad23961b2c40346ef85d62e42352c6a50ddd3ac6093817a9d5b0d546fc4ea98c020eaa403c26f23960de436688068be317c49d84ea58b6a1aa2750c6810c2e1b9274ec1a304493a6e34a81410db53a6630b93589d2f19c42aa4e938c060892747c60128a53a2e0cc82aa9bf317fc9804cb983860b6a655c12705b1312e0cb82c28b7b07cc1be862b043e24842de92ae987f07349574c318bca46ea5f6c4d3286d2fae36681f7066106b61a881ad0cea0aaa11fd2830ede08fc3ca4855818a21525f2c1ad175319d415747478e8e1b5208ac15904e24a4a060c1150181085e10b876d0e812e9e03b81d296e7043c08a802496db14bc9884b6b86a64d3a5b1c5d9044515862af856096b30c9418b832b12452d2e192831705552afe0978d9c952309cc3294a6585560ab402581b293cf070c5ec498194ca29842bd493b84e6199c39b49318a02141458e49258d26452a161c2710049090e987836d048508fe11f82c302ed215628b81728d471a8c42a492184a2248412a4923a54e42f419842d180e60b42490c0730f61245609a817691db0cc495381f70af50a761a8829c91cf4a141c248e38092)) (q (ReplayFast.packedGroup 6 0x15ec2e085c896d303b448e94bb08fe191c2ce92e706460cb4034806d049e01ac18d86c927e218dc2e48fd11dfe3dcc7c68fdd08562da22e4c323065a093c2e48f351e723d1c776842916d308d466545c989c20c8c196824f0d9218dc19484e716d23bdc7b48f970b5e0b8c25c85c896d31b2431b8b691eee3bcc7bf84290472332a5b4c6c90c6e2da47818f0b046e109c6654b698d9218dc27083230652139c11a8b691fe216bc21482e309724f725b4c235085e2da27c2c6430b9d3dbe0c78fb49ed73ef47ea83d51fd53a7e11b8b70923b46dc23fc1dd08fd170e366832d06461b242db85e1049e18ea23fc1e70b8a06442c8891d1d3e170c0f486cd0d960c8c194859d0af611fc7b98f6f1d6e1ac416d8fe5057e3daa7b7cfad1f1911fe23f83d70b9a27b2763d0bf23ad11fe7638fcd1f120c6c19186b107163adc23f4ec79f0a3dba74fc5c303d206442c885c50b3a247436686cb0af63a7c7638fbf0d623ada7dfcea31f5b0c6c191838b08fd3a7e74f8f8586460ca434082bf05b63dae2e689a0923b1b3436583971f7d170e2e18f9f0b8a16722e1c1e91d4e52ec7d183d71ed60cb419181910b223e1448e85c30b5a09447d68237196524767c28f6b0d9a0cb436583230af652f41288fad046e2472a5ec5cd0d923b92a5dc6cd0d9606441cb85911f7d52de7638fe507ae3f32a56ce9f1ee60f5c7b74eb79d6e3f541eb8fbca89b10ac645459d8d9a1b2c0c883950b3a15ea9eac5ab0d8a1e9e3d3822aa6770834990508f841a423a997c599250d4c9e17f92daa5730d8c19a826b070a08ec3d042d3864a0b4a949c1091e4e3baa936c44d0c061912916c3550a165132914c3770dd51d8e096931105d23ca215dc58905751d6e1a8929317d618d2393c03304160f8439287270a9e1d6c3db47258d8a0f843928762a44f019c11b84b7265e097a908c8ab115e0b9c45351d78b564cea7acc3bf1bad203e0ea92270da70a3c88b41a180760682159c2b30d361a5470e42b39ade1a4c6bb406f8de6389201cc6b10d56171c2c5858f0b9600e403786d305662e84175880f17250ace35886ab0d66162c2e3858f0b9601bc15986d2901f1a543798be085670acc914406fa8a60eac14092e90db218145d88a9b17062f345ae8bbb021a02841cf912300de427a3d9c6f51aa51b4e2e385cb17bd17561eb91c08afb31642f38e38875b141c9ed848a87431bc473a42bba64e0eb215bc06d03a50ace368922c8073172c2c7858b0b8e1acc35894b7056652b401c4209802a3d620cfc377033d00e635886ab0d6616442e3858b0b1e172ca5b82b30afa2f643d98bcd0d621aac2c5858f296e171c2e586b305662ec4a5d83a107d61a043788be106ee1a543498b9317a600e432d8b83033f0d241c5403988aa147c27b86c10b1616442be926d23ae48b436980390eae203c15b84710faa1efc0cf85d5041217aa15bc10105122ea45c1419f8fc21eb415d82b68073115401c819f045611c413582090faa1f843ca82bb0f591ecea5d83eb08ce4ae493691d700760eb43d9870d0456083490852b98da24754914803b27aa4ae41d642b3830e2eec5ec86f117c20ddc15985e716ba0d2c1c542b38d2a2e4c159812d232152ee92486d1248952e683386d120d552de2e586ab0b1652ac2e38bdea9670584a58c7cb0a8152be1a4940b071552b6225850926e21532a55c34f0db152a6279851f0e3b1c74a4154a78a1a05ca943c50709764a1aa52cee1211a05eaa50c717211a0f32a4ec5ff050152561a78df8a9270df437454858b620f2aa3fc5f52761519606993eca8c70cfc0b1545980e623daa2ac37102fd06be0d781b10012157c3d84ed385ea3b4aa01c33928054ba61ac92e8922b0da448a493189ee24c2a27c33f2939118e13c846286570cac00085e50632089a815c5c5205513a61a184e8a8970dac642520f8d3612ba8f7d3750ff5477e1b2836106be325a869c2ab27a20aa2867d1df219e437c11b90d2a3bf47bc90791dea8630d0c0b2542786260b72a01c3432805508e0098009018d50762cc83ba91c70d8c1e64415882a238aa0bc34302c5502e18e83130555502633b8492a80f03e408e53fb83224feaa01c3471859233e1a988ce9053117c414519f84e6467a9d6c2372759500619c8164a7f7065411153e989ea13cc6e153e789ea13cc65d53e5a7fe10729f1c049083d4f7e2f28000a7b3083410590a68e074b9c1d987030b320aba9ebc58d0b220aaa9d6c5a527594f2627b84f31bc14efe27c84f509e62c629ddc36d192d4ed627a84f313fd2dce1a98c4b055a0aac0c88b72a71b06449c653b3876e003c2bd53ab903e270a9d4c0b7004920a61388828a74f13dc27c8a9ca733159c2ba8612811b165c04642a3a5ce4e62150c2a105454e7e27b84f909ea2c829ccc48d054e122a476c35111d94e5e27b84f909e62cda2a8c3450aa14e3e6b2881f1bd14e360c981eca7130db464d53818b2a0eca471c59511c51a7e1bd869f20114dfe19c833706762ada9bed2c902f52116364826f10893b7603880731db90a8e97382a309214dde27b84f51b954dd6941931085874a9c1618330a3df08e411a91eea41f08f490751ad86da0da46425099a13208448d6537389ee13d42798e3aa6db458481d814522194da67ba908d103d08ee1b6823a9ec319947b042818a22) (q (ReplayFast.packedGroup 6 0x1a409f81b11f0a050c3d385d5005a230407083d7248a491c2c1820d0b46174c74893210ea61d5c40a87790c3e1bd412f40e18ada0e5c00c92590e1a08343d881d3113e0de40f9825501c208923d3cf4f072a0e5c03485650ada04fc0a18f850362400c75a8eb7003200440da81b322920eac1a888a507ae47a43d3925a914b0e548f392470f4f08dc46488c1114a1bdc99388b28e1b0e5c1ca923323d2496492d8059041a1e9c25b413f8b9a04fa2eac069072e0e542ea91c4828701a41cb839524020f5c902413f80d2288c09f8f6b028629c438680230032052409c8a4c94e34abc22841438ada3d3c2b98a7100d2168409f870d004600640a1814914993dae09f870d144615b47a7857313a21bd453e82eb134229c634a92f50c6a039c989413f94460c0c09f8a6b93a21bd453e413f85f6008c00c85a1027e293409689a0949b01a41cb8395230a0f5c8bc4a238aca15b475a85731ee51c360348397072a487c1eb92188bd314dc27745818b0217a2034ca230d9e01a47a7856500220e5482586430c8217341d59067207641a40da85810ba640b42f4c03b041a17a4409870d2675084e337821294473ad41cb8f6b14d629c42d08a4d14464152535ceb51ed629ac0348f4f0c861904a5c90690d561b8c8364f6b9ed63dfc7c68f978de223327c6cf8d06ee01a47a786430c8252e435586e89f1b0e5c37886f713ba16844e390551f130efc4dd4f7f9ed623227bbc34b25b53dae2e6806894a70bf40cf42bb80760aea034ceb5072e41540348f7f1eee29dc37b89d106ee095c7b58a5294470efc5114f7f8ae615b42b285771302114653e86f114ed01a67a78eb500d21ae4822866f0ce211442b280230022098c0db902d0242406c144896c9eef15cc2b685651ee715dc4c04213872a0e6c1094069872e01a482a8f6b877e289a034c06914a53da61a790bc80d315b41cb857307363da483684af0a6e18c403490689ed33ad47a784510aca15b42b985770d26260453e86f50de2274453b834f0a2a1b6a2bfc57f0791168629b85a09d6b0e541cb8eb71d6a3d3c7a1c39907363d0a7a7c397072a3d3c825905507aa41727a7c397072a3d3c1ec83db24653d3e1cb839524760f5c9274eb5872e0e548018eb49e8f1424a4b4f438a921514277472781d2038c850872721b13ce6074909e9e6b0d2c85e4f0b86924c9a2d0c3970736168277fc73f0fb211ba77bc5210a3e287a779ca27087a282a776c5471d871b2429a929c9d7f19542494eb3a6222612757c53508853aae07680e91d4f42940ea820b24113a8e2ec85dd04a93a7e2af85690c1d1b1636285570bd53a56085810715292df65be810915113a461168239046e435ca2c91e6806310540188172833b082c01983f5033a4c741f04b69841e040a48ec587041616fc3db47cf888210fc7174689a576514c28581888b932f843788bde8b8719dc15644eb89d6191a2cec429084e3c2a275c0bd25cd139e2158efe89c3016493a44d9a5a2170a23fc06108521f3a023c04708fe1b1c3648bb3176a1bc43799004859b11548ec9482849b4d6c5d28b9f0de22e8a034c6e314f9011e23f94bb00d2164402392e71d6e1ac4a5b82cd09c206c426c824d1d7e13ac75d84e70d6e3b0a275c6cd0d8e190c30544e78dc6139a126c069008e4b9c16694bb1d6e138426c847f0b2206c435894b70d9a1b1c1eb8fc50dc609347e4859d0c1613aa2cec64309d7139c7e0424d80d2011c97382cd29763adc270847f0b2206c435894b706360c8c35d838b0499139e36386c90da2170474444e189c20f641eb8fb689c33acc1ea8eaa89b301a402392e7059a52ec75b847f0b221af435b81910d961b342bd86b1296e0c6c19186c703623e141c5824d1d463a9c7a7838313ad0b36034804725ce52ec23f85911d6e1ac4a5b86cd0d961b1c36481911d5e3ecc1ed8fd103623f7437182cd0b6615ec35b8f8515063f843688fd8859b01a402392e7297611fc2c88eb70d6252dc7578fb307b63f440d88fdd0dc652b47ee832d06461b2412893851f19093636483d71f8a3e247cf86e307062e920d8c5ad0499011e23f859100d252ec2ce93ff1d6e1ac427084e709b2152c26184b9092e1adc35e94b7065a0c8c023804b26f606cc16681ff0b9e4be42d694ad04a206c47578fa30d123f820d8c1b11d7e3a7c75141b180ce2da2023c069297616749ff8eb709b20c6c35e847f0b221adc1f586cd0d960ca40c882ad1f2606c40238011004e07fc166857b25f2167c2d680e7295a13ac02c8b69123913ae7488ea30e4a3a5226cc47f09d61364776459d88fe13ac26c859d0b923bb620d8755083117262e4847f009616440d980bd00d252ec2ce85c908fe012c7c981130b2206cc0ff832d09d6064416685cf25f215b42d694ad01ce024c0128053123a2da475f81031d452da61eb8fc502063e2248ecfdd02063e322cec5c908fe5064a08859d090216bc35f42cd88fe13ac26c82cd0c8e106c32184208b9301a4a5d847f09b2139c2e48f6d26ca3ada2e4c31b09b20ca42738677091e1af415642cd865a0c6c1664069923a01a4a5d80ed00d601b400c86cd065a1b2c19183290322093c5b48f6b0b923f4477f8f731e863e3411a85910d6215ec1718fe50b5a0b14a268fdc8b932474a5d80ed00d601b4034801908fe1b3436581910b22) (ReplayFast.packedGroup 6 0x3bac51e48ad87320e5421c84191de522a61bb80230032095c09d8ef703020c0c426c8bb115a21344548fa986d213e4a50498f85f2263a50fca1f138d3e7e364929d06420c6437586ad0db53e262d089ed087e289a50fcf89136127fe27c84f310f9255677581091de116862d0895513f30dfc83949e3804600441ca839b0a2219bc85f49559f9a3f944aa835b13c525567e6895514e2278e2d0852513fe1bdc51549559f9a168428e895513f2287c27a897f0882278a4aac51d1f9a16844aa86550aaa27fa501c3bf086127fe9ad85a11f3e10f42d0897f0dee29624bfd2c911c525567e6897f1406238c3a487d71f3e3a5c3d5895513fe042c27994829f3f1bdc507497f8a3a134c27a843d0a82008c00887fb0ffa4a0c3e186f712363a5c3d59453024217940b980950e35246e4718a5891670df47db486b867215043e58eea8b431684226886b072e008c00c801f20064dec4dd93dd136a26c41ef8069097a50244e383bf12fe252c45986b5043e04ec48d80db025e034c85c497f8a420e541cd87dd0cee275c4bf8867068e15043fd87fd0f8e1cf421881630c2e040496a84d3092525fe08c8f9e9167271c1cb8023003204ec097916b01020ba406480d3116625fc7d4891aa6f7400c011801906ee49fc12b81810b9a4e9c03493f51df60d2409d8ef726f54fd60118011072a0e6c17f86bb0d6a046c9fa540986ee0dec1be89bb136a26c44e3897f12360f7c06987d0a00714ec9d3900300d14e9e2e688b48b4316841bb9409069e3f6c77d941b0d761ad49d386daa81316841bb8257281214eca0c83030986506e03488b4a83316841bb82570302008c00c8efb069204ec77b85cd26f550262d0931d0b42008c00c837704ae04ec77b85cd24fe06049bd53f589264e9e2699228a6f74e9c42688ad11760da4a5088a890b7255446c86ff10b516862d089bb10d64dec7f2853b09854f7627b84f513ae40144da5385a5924c3a9bdc3970046006425e89b10276271c1df812f23054d9618b8efaa6b713dc27a8a0ea677042c3b153278a821f2ca2752c9a5921502435c023003221ac993931502763bde1bd82f90d2a263e3cb9290929f0db4a50486ba496253c9938fcd131e21dc21f886a931f4cec4c7837704ae3bdc9a0c1070ec54cee290843f289e1cec9418eb2929f253c993c9bb087e26c24adc1312525253e98e895b087e253a98ec34926370ddc93a524ba49627e421f89dea60f0d2493a52b785e2067a93ac2ff0715492e220843d13c5489e08381508bab17544da51d7812a50c28dbd30f07be034c21e93eca35313e427a8870a293144c25e848aa18f17fca2950bf8fba046c249509586b2180436c506d86b24fd2802c44d0907145424148c19eea506c23845778aee2302801c4c31fcb0e5c011801907364c5429b8693027212e27f0c8e3025e3ca27ecc25b048707c406982429f9b0e641ca8517089a02ec20d4fc98176233a7e2c7dd02393f0e2888fc18c0251827dfc73b1f7b4a0c9874fb78c5609523fbc6010fed3ed675b831d07153ece1bb82569f5b04b4873482d8a5e115441688e28aef15cc2b685650aee3e8e2e689809f3f0e541cd851328113e361c5831d0b853e161bf81889eff145c05d81729ee70e541cd93069ed70d6c0b94f4f81d6233a7a1c51901d605ca77ec2f1218d29361a48a4c9da714547974eb78ce23ad61aa82ac9d2309bc1bd8efc8cfb0e541cd867d0a22124a304c399072a182405e92b694e31b1c0ab85192539293613782f10559288e1b982d893d70c040d182ae93c304244ff48a5819205e244fd28302f1206e1a5834911b225544ad87a78bce1ed2393c37b1da518ce08494b28bab10f44dd45a180d226c2241c399072a51e220bc5032941026627180990a990bbe0ab850d1d85084e0348213030e26c2109c0690426006404c85491e863b0c36389f50de627c2109c06913c627b403482ef13ea0d9437989f10a1648b4109854d129e279429989eb082e060c435441789fe5282177c0690a6a110c2a689df09e2142c286850707be27c443589e50d8216844f5852708aa1efc39d848884bf142c9e5422b9416179c48041eb8a6612c20e9d2072352084484a41b18de2275a0a1c583267501a60e985cd00d10386299854c80d3097c1ca806903a617540f180e123ce019c0f587a703d2050c0d8822b13a2105c355924b26824c6c1774417872a4924a57828b12d90bbe4e8802300220e5415f82ef134209f4144837322463f0c08d422b872a01a40e9825f0baa07ac3d38383036103861ca825f0baa074c03481eb0f4e07a40a181b107aa1c9c93080e10706078c8f585ab00ce15cc2b689d1082e08ac91389010ea6498c79a863913c218ca20bc5730aca07fc105860f0c1a429420b834f255e1b6c4d086ab057e499a070c25f07aa1754393926100d2074c1ca81e323d616ac03381eb0f4e06c431e848301c11c9e12f85d500d2074c1ca81e307aa47ac0f4814303621c9c07190da8f4f48641ea92228e4f08349ea470d936a0e7c4e0425f80d20e5c0e9825f03c647a230fc0e92141097e1cb83952466097c8e280690baa493c90280e90e4e0fcc85045d581da01a212fc1d303d201a20e9c0690032004404341b1a4120f549004143872e0e5440d81d4827f082c85440e1a4c60f5492340698ada15941ca8eb51e9e)))) (q (q (ReplayFast.packedGroup 6 0x1cf438f86f1119115b62b681870aee00bc27085a100760dfc2268985030210e42a087fd0e7a1f0c2ce88e511de23ac99383df11b21f7447a83ab073e4f3a2cec3430dfe058c08089e1020e19f442d456d830e15dc01784e10b4200ec1bf844d130a060421c88990a821fec941931110c21bc4957889089c3061c2bb84e124fe1062270c1870aee206c51e81870aee06044ff802f087200ec2a087fd0e7a222c7758343120112de1a18eea88a30bc499e4419903611421d8c371079908ae1a78fda81bb0ddc374402f81ba27b401780dd030e15dc40d822b0a2a1142115c02f01ba01a42b9856507320e5420c860d069e0b3a06ec02f030e15dca4a85a10b9a231201dc523120d00be0c38577249603942b685650e5e00bc32285ce805f0c0c1ca822b0e5e48f401781d5007616241cb925101ba078c82f920b07ae016c856859d214d0376115872f072a48f401781d50b120394934839724a247b403384e1241608dc25b876125c61edc85380dd21ba094c1d844e183da00be072822b0e5e49a41cb92510b460e5491e81dd050a482c8f6905f046e0f5c01784e08e5f15cc2b2860f0b9a061c2bb85730aca183c3098181274e01a48d4801103661adc957927f0d7a52bc292887c8457179407286450bca08aca5586b700d227b2395c2110416482a38fc899142a1bfc486459d81be004400f80ef0302031a273c32d2831120e241859d1fe210bc781448381ca0e5c7ee84e71fa106f607283970e3e1cbc0de8fee85df184c32240e585de15dc0c1887101ca1cac177857708923d1c3018483119a500c28485e500023b0c1098989134e275c5218eeb0e764a0c25f891a934f0e541cc85090836025410983270e764a0c4d389dd11c612fc52f49a784261bcc1b883cd097e271a4c4c4c10425233643880e50e560bbc2bb84491e8e14242f280011d86120c43388910de62262395c72b10e30bbca04472b8e5626d443889bb087626c2438c2ef0aee03942278213072e0e5425f84c110e11cae177857704261cac46684bf0982262436186f3141e290c52c882d1455262650a8a5f14922a0c51786c1105925ce109854701be251600c8003253a0c6c19680470441233617785770426150c2a380e50032004400f86c7284a4a7406380028e570bbc30dc5770a6a084c77683210c350e6e22a810907da1efa177c0e50e560e6c466852305de1bd44a589850de225140c088910a824c9c3fd89732506213498889a6928b0394395839b119a148c17786f5129626141a7818124fe4a44771887d05fe3ed243ec5410ff61ff4941873d128a513c4c4887c928b4c444a24989a89e042c3b18860929726142d0802300220e540d889b511c20d6c74b87ab12962704090810b0e1a4482470c86713c64c9c4e0894b0c663aa405088e0930b46a40c093dc90e31c3450f92308e1b1c344d842ef919a1bd439582ef03021752177c8cd0de21bd43958397004600641ca85d505de21c4507927f255e3b8c4f0898913be04e409690e907aa43aa177c0e5087a1104177898510ed0bbe2d089e305dd2616466872b0dea17547718441119a1bc429f8523004600641ca89e513e204249578139130a3acc096874921d21cf41f9816094170bfc33894ae93eb41dc1f990e8919b03942d085cd1199274628c866f024205ca4b6c8e711c5241e2908a2e909b0d2477e439b81ca18fc21c872b0b420e6c0d8945323520eac3d385230dea219c993894a8f4f28bc44c89790a424c9a1cdc0e50b4215cc2b6863b0f4e039431f946109a60d3ca558181072e0e6c1ba92db06063fdc1d586af0d7612bc42647a781ca168431f84390e5615cc2b6863b03023e3c46486f1145e285444c87a7121923269ad8a0f15062244483852329621bfa462c8cd0de22322395c0e5089a1cac0728483119203942d08f970e57173407242ef93e21bc44fa41b183622a0c37b89dc83631bd40d840e59dca22ec07284391dca0bbc462872b111523162848f4727be3b0a395d0031dca282c4f684c105de0e5451e8ee302120e7c78e8eec81cb23140728ee5200600441cc8395003e25b417789d114ee031c225872a93a3142c4e88319257523168018ee501ca15cc2b2860d118a206c7cf85350aed506e0c388ba918b15cc2b288c50c1d29de36485350a8e15cc2b2860d07320e5494e8421012e08ae1158a76a813061c2bb4fa58a4a15027c7c1f3069603ac11349d18a163b0a072cee511763b9480185730ada18d42a581f306fa502406f824f0a6a0064776831900023e3c2f2818704461bac4e880e507063e92a04c5350d9200640019408a833011c11154098a8e4a729fac101012a05829bdc34f0715400e109896d8aee206c77248c58a2a183245dc81b0aed22a60a590ee9037231445d881b0b4222a429289a112da1d8c0839002918b16842b9856d004600641bd869504ae1ba409d86351f6e231285fc4f9264d400e445810b06b61eac51e4fe58d7615527dbc2fb28e93e2619c92929177206c2d0853b115222b674b81889153274437b8a7690370ddc98385a10302222c1bb88a907160d3c2b985a10aca0d2c30683330a4a0e641ca84f9117622b42a087fd0e7a059404a84210e2e206a45dc8bb09f20ddc454838b0b4214942878ef3264e206e1a7881b12e522ee1bb88a9071616841998f8909f214942a087fd0e7a) (q (ReplayFast.packedGroup 6 0x2ec6c080b91832183c12d85d9192623aca344945887a3632491c1831b4a06046b1899d0dee36ac386891b8d2218bca49490d873e13ec23b46a189f63c1234ec6a10d3a1592483c7dd1b2d240617688e09183520c02c83cc8e3b230460c86f51b5a267437b8dab0a4a0d6c3d58d970aaa198ca2985930caa1464363815702e604044808d810e1a1a4438e8d9f11de185c3178fd9192524066cb83eb11d6183c2ec85db0dce13bc349940491831bd46d6899d0dee36ac1ad87ab1b2e514c2aa85930bee230413181d906fa360464983df01a623ac0f240e583e6039247ac1f3258a039612792a501ca0882245c48f1a82122a477c5370dcd23b628c94530aaa21dc99b48eb9b1a23b46d2853311d6367a476cd8d087a0f7c27d851d11da36b429b8d9f08aa15043fd92830f7e0c341e648ed9b1a10f427d851d09a615043fe873d11da1bc46d548ed91da2bc40c086f51ac523b67ba8f2f19f123ae29a81871b5a358c361882c91cb142c299854d050219bc9438395009a2042470c36311b33ca40bd48cd877e4612464c5070a6a153421c8497027a04bc2958d8d030e358c471874d0e22112c6c08d7307be0efc8c284310b764c62460c35904c636043d592e904ae365c4608d9f0bee115436c945307561954578821d19f1231629a850b0dd621c496a48c18d922674445825703b2198c6cf86eb0dd214ac29a86170dbe36346d291b7192522eea32930e843b13fc08688c0837704bc77a40598fb21d2a016c02d00b206ec0df421b8436087419848b58a0e0eb42a684dd1a82123a450cba117c21bcc5ef48998b5e173c35981ec85830b0415e91e09123459c15f915091171b6c26984db0dd64a9c0ec40a7841e029a43ecbd917421bdc5ef487786b22d7c97492bb0bee1592438c5b52576176409244478d2a111a433c5ad26d501d603a92e090c317642db856490b71eac140831506261cdc37486270c11208e22a851f0939206e29992fc900f14949be8540802300449d9480180222dca3e7c01111d91ede0088c4a8587004416147a780224cc2397c0111ec11c7e00891b28e1b00447e546df80222282339c0110ce51b7600889228d4700445ac467d8022201a33dc0110d45076600881d88cd700444fb40c38022030a334c011288d18a600886288c37004440046138022528a304c0110cf517ee00885fa8bab004433545a180224b1a2cac011288115ee008902a8aef00449994573802219a22b6c0110db9049600881248acb00442bd40258022009229cc5370d261b9a215c42b21be10a492d442b884e10ac86c44839aa2301c2f38d2888ff16cc0f18ec487f3468c3d143999cb2336c30e8e7e872b116c25d848a82c304240b0404580220de40f9826f239604540ad832b008a009476e8f9a85df0d1c05092a884270c9418b82a8837b16bc01c85ce836318442ca841a8167004405793a88157004405980aa82d73a545be40e58022165c4fb402f801a4d82011c7cf1bf9007e220843d1c0d006600c801f214a0fc484f401f87ea0fe491d4019a4c242a41f992448023004440d861a8023004400c84bd002200bc109857703123dcc0b587ab03610066008802f003e130400c401f805e084c00cc577031214e40724011803215dc30480110b4200bc4dd86f5145d00463048019003e11342bb8521276a10e42a087fd0f860bbc0de873d0b4200440118ea90dea1c7a011c2ef003e182400c8011089a15dc29093b5087215043fe87c3037a168437a87a680230bbc00f802300220d6c74b81211e8506f62bb93b508721484017870d136a0f7c1fd88e10bca514a00fc0190aee18242d0802f036200642bb86090a4200bc80283950c12401400f84d3003206f42bb4397885e42c20ded3b50b42008c00886f51e5e292450a812112f210f4176810b0f4e445c7f2912e803f00642bb85210c12168400f84f1037a0bbc80283970dea226450a856d087a52c493d43978c120bbc80280190aee148401783958baa252a177c019005e15dc30485a1036106f600c85770c12168401780e594e206c200fc60901ca15cc2b2801f02ae29c47e6929d037a037c4a282ee803f006401781888033182407285730aca0e641ca82130a8e152c2a186df00324a74363801f037a037c32289730836184a0dec0e50905007e01789bb0e5e28ba00cc2130a8e150c36f854b004600440c1811d0c120e5c00c8395003e19f474681bd145e21dc3978a1902124014a128ee91e3e3c7479180c708fe3b2a397c6f3145519f60118011023a00bc1cb89c110ce26ec084867d1e3e109c79146df81ca1cba304c0e50c121b7c10985470a861cbe4118ec28dbf22ec304c0230022182410981830a8e152c2a1811d0dbe222c0848a3c8dbf0e5c33e872f253a3c7c36f8f228e5f0e5c7928f210dbf109c513467d81ca3cac796929c8c1300bc53585768b3b0424a0b456d8212292220cc5350dcd01a61bd92d4805f00bc03481870aee14942b68419283629f495789a125923ae22b6c069030e15dc27c8181111500be034802f030e15dc7798609083111461b98450836b0ddc9bd40698b9a00bc0c385770b4215940088069036a3aa44624069805e0d2c03481870aee168436f88c480d322d435e806889c302e4110403b8202058a017c181005e10e40c3857706fe13842d0844d130a00ec2b685410ffa) (ReplayFast.packedGroup 6 0x13f432d88c10de621fc44a84bf088e1a4c09c89de8117022c4a38eef0e764a0c33f8941262214bc4ab467f880625bc223829f8de625d2045c5670af2100c233867f067e3dd439d873d0e264a0c3c487a3129a196c4da89d306c6238c1c28a55097e022c34d86bf05f6231a045c363067e064c00b80210272268c096826b26221ea478790e302ee0c4429785a901160a7a4a6c5670af2100c233867f002e00844a6813921e604b4201897b13460bb4379911d135207ec2e68304929b13fc7ba873f0fb2520c223894d138612fc89d494d85da447417d846593ae231a201c099098212fc201894d002e15bc9618567001e0ee4010812108ca01fc0c1854b135a22e2232c94d002e15bc9618567001e0ee42bc802108ca048428586c70322060c2a1854b030e04ec4d688b901d2038c032800309de0f744f484ff13e225844a384551dde14ac097873b1e1e1efa4f8c4ff067e3dd44aa873f05da0a2c3ec9483138527a642b887f13e2218a4d6c1090216215a4a6c94d13d2042c0c389ad13e30bb47f0492b825e238245cc8b91256449c1ed911e92570f5c1ec91209173405c80a83d52031100e04c84c1097e28c44ae852b025e060c0c38879137a041c48040998306100c0078021023627c44fb833f0132041c0c389bd125602540af873b2506238c07588b8925727c408382ed1256283c88c492b86c6142c2a685331462528451c8503089227ea45cc50b0a9a097c28e853314b64c444ca8a1b113a4c3c064892b06f2527a04cc50b002e02643638575003a061c45c85330a9a27fc225865507d24a3410e48b9821a005c010813b21de04bc09689c3132a0bb488c82fb117127de010800f023627c420189f710f127c628589f093ef061c43182ed0a16042c88c89f70a9a283e35c89fe93ef147429988e1025e21fa4f8c66f091e27fc9ed44498a16110c22485ff286d20460938f54892b4eac4bd4403880620440c182e50326065c4f8869b092a0b6a4f8c2e512820af41a782d8892b100c408818305ca0c4c1ae89f70e764a0c5078193088e12544ba81271eb92046408895d08060b940c98017004225844f889e1030a0d7409d82d9037651244a049f190ae20444ae840305ca27c44fb873b2506207c4a08447076225d24fbc8571022257420182e50d8e06540cb89f706623bbc4a38373141f0af44a049f78a16005c04c49f186260ccc1a7894706c627c43a4873d1dd527c62958193032e207c0bd8cab128120460078021291a046c40844038a16003c01084030a9a13744f8895d0cde52349a249f193ee2584201825f12ea0dc44f881bb0d06250417d88a6880727dc4b0812f0a56008400b813b0a161b1c0078579087227fc2a2866f12ba048423284551e9643bc7a4810909de215c1ee835b28a605cc2f28403012a51c44a849f78a16003c01085330a9a27fc4fb866f024127de0c1850b13ee2574299854d13fe215c08486b9223127fe28585750ace1b5ca16844f0896183a4fbc66f1e0127c64b08017004204ec097916e9023142c140866f09821244247881127b50af64f182bd114e17344b442bd857a212c4f2c5cd110d0af60838021001e278c08d82bd13c927b638b86e58dca1cea4f2c017004204e47d646e5a5063ae2354c5371fe90af6010801702720af216cc2e905d6251a15ec021001e278c08d82d9032606540cb86a9057a0cc41ae82e905d6251c1ba8377121e25d409685311d72438c3a782bf1086439411b86e4857b3c5c15e8f108d53051c4f1819303221aa48a0828910ae0bac08488a7128e45544f2895c8d530ba415f8021001e278c08d82d910ae0bac08488a7128e25744f2927f12de15bc0ca8579032e3d348ca833106ee1aa44ba85cd0d564a1c3788d4a93cb49fc4b784c112ca1bc485e897485b3064c00b802105b204e44f2812d1e763ccc15f8f530d623d224f2c02105b2003c0ab89e302360c8442e8941020e3c6c176838b12f50b661908193002e00840cb82d893c7003c010819703220aac154867702391dce0cb81910ee625024f0c1570d8e0d6c95349dfa5be12d24eec53528e5275e37988ca938f1494298852f1cc1270637a86f314cd0b6616c89bba5660b6a4dac96f05da274a164c26b059126c6348868b0c120a022f1c2e71ecd135e2f784d725aa134c26f92bb062e178a26bc313063e4aec26b85e2934f19ec97a40bf85ce3d8a058c37903e609540ab8357066209d413b80e5016202fc01249a183864bba0adc15902b60094746949e93132624813916d029643b24c4c9892032052488b4989828e0514821498584aa19ac127497984de0114365804709ce030c15549738d364c4a4a5cf271dc1248e29290be91931b0427e879883f7358c37b8da51ac607ec6cf88c902da2bc42608922919305b457881fb1b3e2324491c8e31b2e23ae3a488e78e7a3bba0fdc4bf0d2614d447781fb0e3b116c40d9299096507ee29a86932452358c0b68af104ae0df46498d971dde3efc6c6416f83f651fa0b6cd8d02da060c6d281811ac61bd437b8dad1b563a5c1ad836319f21eac19a8d9709e61c7421e8d811246098c6498c1905da4c3c12d88e682db06046b181831b4a05b405d8d810dee36ac075816902de15543378f2f1b2e33e40858d8d087a442a0b6c16d030636940c08d630dea1bdc6d68dab0aaa1eaca2985931b2e))) (q (ReplayFast.packedGroup 6 0x468c4e689d9043e245a160c05101320c0400881890aea15bc2b385790aaa3e8c37b82bd8b9a29ca149d0ef23260a3c8a6421186a6529a091c5191ed502662e6938d00a2064c0ca819101c60a4c04c8123049e502c1be8011031215544e689c1053e29fa04cd38d0b9a0a4c07480e301da15d42b38193032a02648ee909323e6434404487bb23f20844306860f0a2a1b6c189824f00ad08460c88f4111f902669c685cd0526038c07680510aea159c0c9800f0042065c0c880990c1a183c2aa85150db63cbc18982bd023643d434d8065222225a204cd38d0b9a0a4c07680e900a2064c00780170042064400e80990d6208441a682bd10020abc1d5811d090212f420e8961279a218c160916303a6018c24d8994857b0b6415e434d8d6217340c9800f0042065c0c890f505be0c4ca0589610db2004489f818902423dfc4b48863222246ba108c193032e064446e838705da43d4a0588d481334e342e6829301da03a402888fd0ace003c04c83b9241a06441088281074d02662e6841d241a218c1d580990aaa0622149c0e301da03a402885750ace064c0078195032e1adc3558293069a278c3388677062618341dc824f05b6107409191f5070e218c906438791ba0bac46d434d80a200440c442bd92820bb44bd429381c603b407480510aea159c0c98195002e00840cb819103060a4c189835b06a6093c16d860d024604e4160894111b625ec1768f4085270a4c1a682bd11f90d36007802113a10af602885750ace064430687d310c620ec4b482ed13990a4e0288671139a29cc37b8a60824724cc47e825b1399014609182ff057a0144189837305250b061a682c111224562160c2c5058247721a6d1fb0582459a15ec05102460dcc1bb89a904fa0c4c17f877313461bc44cc818513c5048e15e805106ee232c00882bd0712048a15ec12300a20ddc2e68a79002215d42b785670af21bc44c04123824601441bb837313520c4c1c3829383020af2091c12300a20dd41a688d106e60dd4489890f0d86005c0108139025a0a4c3a48f5485270dcc1ba891305d209ac19e835d0f061c14149838722b10d363a1873d0d8601441b9835d11560d34481931f12dd0d36008873d24fe06041a6896511063dd451a434d8e7a1b0c028835d069a167498f895c8b3b13cc427859d10ad22ae4d1894124fe26447ba818110b91d0e02883730e924c3c3a1898a914f18740699280824701441ba837306ee0d7409188a7120629fc4b789a3109e24da453c8a700a20dd41b9837706ba1b0429288ab12ea24244d4893d068207c413587050e924c42455c6f1114f0044028837506e60ddc1ae88f914da2664496884f12c90a1e2828716824719542aa800f003a014418986db0a2a031c278802124fe048c1ba837306ee0d741a6828712ea26a449e8a11112a291419e826b03e24b04050810d0e763b343ca42878042003c09182871282254442b80a10dca50c2143c33d0d860a1c43c8927132227ec0f88fb8850f0cf43618191114e244c4c3885d03e24b04050810d0e760a1c83c48a7867a1b0c0c8826b109e214448f8f75021a028439d90791f4241ea427c26b0d86468c3a1c7491d710d36028837306ee242446a88db11e2213c0adc6e51ee90146028834d0606056c00886c70d92231c389c8cb07131bc445e434d80a20c6c1c5415b80a20c6c93a4051801e065400b8197003a01441a789e10662000400185e52602031a028c34d02b6065400b8197071201421a6c15b069a23f42e68742869b056c1a6871290c729cc2f38a068e87003c00b80868e27065400b819700a30144198434d82b61c4c0c98197032203a443185cd074e084435586b721ea26741a68349001e00844b488870236041c1749118874f17343688a7284230e9c108820f23610e9e848820d2135056e4d6800f032a005c0cb83310716000c0ad809502ae003c00b830305f20bfc42588c711360e9c45588a706861b0419381f10e851c4e0008713254d20ee8de91f704164272389c863069a0d241998389136a19542e68969110e173453985050daa20ec3898716936b27942ba85670b9a18344b4800f0042064408d8107223644f41459102935b064c0c889ad10c7231c1a6884b0a0a0d244538389030e22f438b85250e764a0c9888863115526b61c481ec92c3005c010813a880715d42b786eb08061b9a431c193002e00840cb83731376218a4a6c68304fd218e0c9819714451e262b7801725bd19fe34182c8892b09ac7bd440386fa18d214fc6f314f100460c18011135a00440c1818708061254083895d128e25bc28384c1053e14d433f4495880621e4431888d0a0e13043798895110e14d4045c44f0a9900460c1818701160084007811b092a21e4260801113d112560c1818701160084007811b08061e244a689d3137a3b8439d92830982004424a89c3088e0f341b889d8929b005c010894d147e13040088a55027604bc87740118a0e15d42b785670af214cc22d854d091a112c008494d86c615bc00b86f30a0a52844a6854b089e4b7c51c8a79149e1a4c40d494d929a296c518853512af141c260854c929b005c0108533097e153426a8507148a111c3498c328f13100c4ae894712de141c2608ee10e764a0c47189610a6619fe2a6844f12d1022e2018021001e046c2b780170116215c431888d06c6) (q (ReplayFast.packedGroup 6 0x21da30dc00f11d9184e00788c4808b003c02240ab801e02aa059c00f0165182600787a68bf7003c39745d5801e1c7a2d0c00f0e19165600786de8af7003c3394573801e19f22b6c00f0cf5076600781d88acb003c334455d801e18a2201c00f0c350d360078612853f003c3044197801e17ea0cac00f0ba9064e00785a08323003c2ca4125801e15ea067c00f0ae50266007856c80f7003c0924051801e1592012c00f0049004630e8242801f014400780110311003e0078099032a06442704011853e003c2e68011001e02641a8807a80a3003c0c9819110260c0c067401d8bce018a007c00f003a22bc028855d1185007638988830e26212c45e834d118600741bd86ac803b003c2ae889b003a228c12d833906c60dfc0cb874925061cf43d0927b070a04041728402832f00740cb88a28e270d8c1bf800f032a06444f084e111360cdc0c1834d06fa0dec4518e9704b648441c287a12506065e98788b6801f231c0cb88af001e1bdc0c188bc801f065c45788c7001e1bdc45e4197918e06540c880510696088c2f28001032e061c3894813832a06449dc80508807100c90847298e52204a441c29f001d1ab698a86950d59195e19a8656869b0d3445e42178142085c37f4033811200ca43fc533097e110a251c4a309dd21e622d84bb096521ce1a7870c8f6f14cc04541ab83561eda2dfc0f300ba1bf2003c05d0112001a0a1c143041a16fa436c6770d7d218e347827705b91176288866f050217e42f786db062a170422e856489cf14041ef84d082b316342c586d6829b05642ca832a81630de4a4f81f3049e072c43684e710fe0cac198834b01624b144318869078e05345bb8a8d10e62e8c5d283710a62141408394a1294a062c5ce414d86f2527c0f9824f039621b4273887f06560cc41a580b1258a218c43483c706c621e45c28a9d11062f8c29886f517b6228422780ef020e0bb403f814d024e04bc16e869b17a9220e1bc949f03e6093c0e5886d09ce21fc1958331069621a41e38873916621ca43cc36306f2527c0f9824f039621b4273887f06560cc41a580b1258a218c43483c70de621e44598883049a2e1c54f844f0a0a03bc03f810705da52840a6818b17ad221e7b6841c90ff0de4962887f0c4a07cc459949f049e072c43684e70b2a0564198834b066602f404a80b110d20f1c4438ba517c62a7c19383630e76171c941861b05ba049c441817a910f22345de8a9d0a06221c0b2488d8de62a3419388878b8e1cec30d92831023204416e48838a5e2f2243fc379293e07cc12781cb10da139c2ca815906620d2c43483c710f321f422388a090e7111c43e44e786f21b2c36492c50d9a07cc127857709ce17f4955486d86f20c5413a82770b2a23d2434c37903e6093c0e586c706b221a42ca81591f3121a61ac86c706f207cc19592f311e9218e1a8897890b726c4337885a90bb44640a290448e571cac84b421b808e086a011c01f0045058627f816085df140c17742d3863a0b4a42bc04723310b6628382d8903712ec40d43958a0e0e52428c2f51d2106862c481a0909f14c4a2a46a3863e1a8a400c16d15e1139e18d84e686130d0c7d341678686059a11fc367047d090618482408fef056487c47d386ae4b323ddc3351ef119f617a867c8f130da475e477385f23ec2351c32d0d451a7629b869d0dd51d0e13b86528d6b0d4c7bf46ad83264baa2aec3590ab9196605e8e92832f06540cb86c906ee0cc22bac6c721ed159e1be833089c30d5c270407b8aea159c0ca8191044201ec9fd403380664bdc990465786c6440440f456f85ce09ac937455d8c024fea00ec193032a0072232c3590fed100e0cb819127450d3637a88ca858318fc129429fa45a0042063c3390a06058a010c107129500761be834c802f196432b855c801f0a7c25f8017053e14cc160800f0322007400889e306260d440108363120629cc2218a0d018e4e64050840313460bac84e84e9041a4222201c193032e1a6c16d40218022005c4f18313053e1bcc12b8a790b9a232a00bc403053e004417a8017004204e43c484b488af517c2a64403853e0044180869308c90a7e14f853500221ad422b84030dd64b5434086ad0aea15bc0c981950a0e52d42a646ad86c6293c0dd8a3888070c4c00889e30d6614d420144578a6a1ab49ab84568d5b003c01081910d591ad614f85350022003c01081910d6a0c4c37587430d5b130408e86ac8e87113c29a800f004206442a68507023a1aac35982ae8d6b113c0088535001e00840cb819113c6115c2a68507023a1ae4158445793c6003c01081970322130435d84568d5b1ad435682ae8b3b115410e42bd85e6268214fc29f057a231a14fc6f314fe232c2e6829e85832234443859d0ade064c00b8021003a004422782c10a121bcc44a87270a6a277442e81390a9a214409684bf10fe21a4961887301b6034c1df90b88583113c43687430d82005c01086f30582225409c85350a9a1354283887910e620b4a3d887e8e871b0426084bf10f221fc41688728b3b1bdc44142c18dee1bcc44184471129026604c86b9058115e62929310874f096c1c243898a2a3fca1c3c25b09d10d36315825085b314cc25d854c85830264028830105f6004416088dd128e25ec13589c906d214940c493110e921d2c3c68ebd0d0215544e986c10de2) (ReplayFast.packedGroup 6 0x225c444853728e6095c42983131bf221bc43dc43d126d21663cb888110b23ecc44b485981162214378888f11125254437927f277e21ec36188750116221421e8521071a0e4c1c887ed115e1f1408583fb10b217941d548bd811613dc2808a049163022c4588a3709f62812458c4f309ea27f2457c38d07260e4427989128f2f04bc3cb47ef94821bc452347978fde1e5c1c783930a3e12743f58751121205ec18688bd09ee22bc43d886524fe223a457c8af030226fa457c181291a27523cbc08b110a022c484879690e70bd443948a38dea27523f7c08b07260e44484852b025e22543f5870f0ea205ec18687ef09e622143cbc1811395022e0c3808a8a1b049c3cb408b914622c404589c5071a0e4c286886509fe042423787d50fbe4a0c3a28163060e0f32286c8a31162022c4e288cb0a1a276c45789d4914722c40458187138a14ac45189db112a1fac3a89311088e25f2451c8b101160e4c1c788a3138a14a41b8812f11fa0f32451c371114614c446248a3920622c44514903830e022c4df88b101162714294839107261b0c48189b30a061e643a483b09207022c48189d5293a273a481c3711162022c4e285290d860e4c1c885050f321d241e648b1897e022c1c78391030e22c44ed891f137214bc49b8919262a51ac4be8617120524de1b688d0923f061c04588b113b6247c4d98eaf139d247e0c3808b135e10ec4dc48b18116061c1c983910d8624144d988b10872273c0c188650a0614c43df873b0dfe237ca1289d509120b644df48b1830e022c48289b30d860e341c983910306219428185310fda1efc3e2873b07f60ff437f87170bca025446f89491d3a22c2487c5070f6d2416284853311ff112c2a648db87c601423fccee10a0a1fe245ec393071e236a43cc53310f1022e045818311fe24dc45e890f27962414509490f8116141c28489fd11da21ba482c44b030623fc44b88ed1212291c16c8a5c91ff22f40c1808b11fe21bc48488ed14020b644fe48ff917a060c28488ff126614cc25f854c91ff22f416c89090de6295ca4e8a5091fb4c1424e48c38cc6157245ec08b0896113c504480580922012045c1830115084608080c6811722f4283808b1112140c1088535127a0e3c1c8854d087228941b1852f11a224d4a34861708621f2439e884b0e2e1b044b587dd14e922f6045890e90bf0edc1ca408b842214d4045893d089e153426a85390d26189c25984af030b01e496f408b8116113c49e821104be1b840c289268117084429a893d0a0e022a108c93d07d6084442f83ad117a113c53d48bd917a217c108893d07d60eb6283854d09ba19bc14083ad23e2123a45ec4390d86217c10883930722113c29887ab291a0a041ac88890bca23fc28180a127f1217e1c683930722230c42f89f3150228b41b188bd03061b0421d88d109ce1fb444b893f0e8a1f1437f8717064e0fec47e890a90bf217c482843b0de628a2482c531123e1f0439d88c3071a0e441fd83fd0bca02540c186c307260e443cc8749113a1bcc4478a290dfe1c5c069890512e246ec49c491f8d86230c1c98391122d230e28185010306223a42fc6f313dd08461088183121d0846108885f123e14c436183930722140c3df873b0dfe23cca1286f31481217e108818309f60e4c1c686c3072214c43df87d508da195423787990e921cec1b2893d118e0dfc476812d1186042c42f88590d360bd435f4211948e084447688968423291c27d89f3127a0e341c9839112822a043608a2d117a10ec3df87c10faa0ff4236846f012a196c080821112ed25061c6839307220d6c2aa8655082211b47dd87d5117a1efa49ec183126f12fc2608933921228cc4768880925b242452849279212295a48fc18310f5243e4878888922f14c43df4913a3b211ba487c8ed147524262958895260a238a481c43125ae4c4213fc68104fd234606988d091fb0254618897691f30df430947bb82621eea47ac655043923c6285854c91db0e341c988dd89fe042477f8eee91b7212c3f1849c91ab1f1420048d1871e0e4429792d902f9232e2988371118b23141e648c3879a27147778880830b1b041c98391030a230c519888109fa122439d87bf0a5e2872461c6c107260e44295812f0a1a291c43d85050f7e231c39d8369088e232a286c52b07260e4446488c2830b1b0428681850a9a147429a8a4714ba276c27e812f06c6231a465c85f0912264a463c393072213443a8817a918b1d2c387889491871f8c44a48bd8a5e14c451648b787260e3c09a849d0fd61d4440f48af8a5622543f5875106b6184c1ae83cc91571fac3a883b091470614440489ba6861fba44ac393071e04bc24e447388e6131c23b489186aa19c474d488d858a00b2441c16923b6048243bc5b300a11ede25f87b690e709bc75a487183e621a62e68f5e90c307cc459821f01be1a443458565044d216e1a58fda85931c5c76a82c890970e441c98798905f0de4a37481386ae02e4952472ba7b21caa205c40b27011e9e1bc82f728dd08fe19d86c106c60bac11f882e8e5f180c95a471f8c021912386d2f50e191c4e0258f928e1b23bc09e46df8dbe041c0858b0c8dbf2b4c0848d14801f003c439445d801e1172356c00f10b51a760078868829b003c0a6467d801e1a7233dc00f134d19ce00788608cd3003c4384629801e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3436083fb092e3ecc34286ad0ab626fa1c6c3fb021a05940d886c1116e00144e2931114ae1d2493f84750e7a108212ec43f0a8106c6002808b09f20e441c9825c82cb022c1fd89cf1f66294428f88b7021b0fec002808b09f20e4c1c8810d0d821b3c1a387c10d2a3c6498a93590282137c28e86170f7e1344425873b0ea21f243f18165012a0e3c1c689cf144a4c3c208843d126a10e45048f7717da06c4958438d9e32147426f84dd0d2a05049ac931506f6189c311838c871f0be444a89c4871b001404584f9068e0e441c986c10f7e1cec0b2884b0fc620cc3fd87d50fda219432a86d5071a0144333838f084328cc7ba8962871b179432a8095000a022c27c838d07261664210854108da0fd44fe438f87260e3c4318127093921962e3874300a11fb62e38f9100a11f061fd810d0d8225f44c68005011613e41c883931f66265c28f87bf0ff6150421f8982821b1f044be89a5133e49fc23a8993021a250a3e0c38f07221a5478c93590a3a185c3e08a751452087c49c930f01a621923e0c695028200141c988910f82273c4b58fd724fe195410e8a3a8f831a5478c84dd0b3605049ac86270c460a7c7e780508b3709dc97243fb81161bd437b83fa8ab7095c1be831308ea37e4086808b12b224444a9843d11a111d63638f2f07560d5433884d509a617e42f7888b03b20c7432986e70c4e0a7a086c08b000a3dd4086873f0fb21e5a1fdc3fb08ea156c2cd8005011613e41c68391150229ec28882810fba527483685e512ee284c485944f014223543a0459b924e1ab4496455b800a05744994475811611d412b831306fa156c3d58a3b125237e450b887b13f911d65238a8114f61006140845d0bf217bc34b868d00a10fee476800481170fec045859b13961fb453786c3000a0e341c983910de629a45318875140a140c3df873b0f821f5423a896707563aa42f288fb0142100223ac0050a06022c44088fb20da4254288865508ea28da440c0050a06022c1c6839101424b042008a370bca0a0243ac08b0fda29bc2cd89cb14c61bcc53483fb0d8600141c98391293a14542ff8a371e5e1b5c27f89670caa1efc440459b81161fb453786c3000a0e4c1c88a210a5a166c502850310ea134439d8751261e3ae438b892f1336259c397c2f11e6d166e04587ed14de288429686c3000a0e4c1c8888f0202041c4b38349111229a4282887509a21cec3a88327113a4c3c75c80950192298c497899b0e5e113475082f104de166c077488981162222447c08b0fda29bc510852d0d861fe45348889a92a298a3fcc00507260e443fc43fb81161fb41fd8a6e90eb022c3f6887514dd22063ea84748fdb022c3f68a691102272c1bb834f24ea022c44b899b111e28dc4448a4b000a4da44b3489781161fb4534888113960d3c4478a37000a0e4c4488e9b11ea259a440c08b06c62224525852b111e28dc3f68a69000a225c4cd889112ce28847ba873b250622040bd489781162224525852b116d223e04587ed14d21ab453148898d2614dc04586eb06260ddc1be89cb125e222404587ed14d21b6c28a8a050db2001404587ed14d2179410b88fb212a298a444c08b111228dc00286930a6e1bac1bb89cb262a266c3f68a690caa02fc33889669113022c34985370dd60c4c3f687ab14d1221631184d68fdb022c510808b0fda272c1b180050a0a1b041c983910a5e1e64463874911034c3c497837d024e022c12b8a4b026a266c34a8fb7117d1fb600285050d9e1b040458393071e0e447d98a4b0a561efc3f687990e761c443a48a21064e207c9878095133624bc78c869505f24d640a08f77043e137c30b88fb08621bfc21c8a0508364d4420f4475800a0e341c9810d08e921d61c983910d86245a437c357017205ca432d2d7086d214e340922890571bd44e747db86b614e42d0834d0bb2186a3b4c393072226ac12ed3d326210016002825d0de2214c0c0800504ba1da44514797871a0e4c279846e8ed3214c002825d0a461b0ca468e970dea26fc4a4810b115d09760028853011606044e5825d291a022c0c089cb0a621b0c1c68393072228dc3798a690aaa298c32a90c71162226a2accec902a10fee2968a2084bb1bcc534400590a61e5c045800507f61564342825d14963ecc4e5425d84ba13dc3608393071e0e4429b8fb3139e51cc29c89b91232185c29080d321fa10da342ca571f6627522acc55914ae156e53a8537011629a41c7839128e614e4514893906c6185c29080d3086e4b5c0be455981161b0437b8a4b0ab222f4531853701160e3c1c894730a72288449786170a5e034c42587c9086d1566045853714c651cc12b8539144224bc189831f0c2e4fc47ec88fa88230e3c1c8852108610fee3cb808b14de214c0028a8103021bdc4ed403182023dfa002c03128a6001450985ff14f500161ad8031000a28046fc8a50800b1554a29835b0f561464208800484bb06044e2403186b614641f583fb28a615543d5803114f62944002c6630b26156c1c680050ab20e3c34985390ce6030c91c923323ca1a1412e882b242a1da415f81be87f70fac045838d07260e44a29948d0aaa0d342f288b10caa21bc23687db0f8a0fec4328a4b10b229ba437ca3310b2291a432c441087a28744f988598c4e14e2429c79701162214440887510b2219437b86f5111e) (ReplayFast.packedGroup 6 0x3232065c09b193613d40958ca70de2032c654412b8a4a13d46528401193e15043fe873d0f861f5c3f88abd0aaa514c32a85e50d423262065d315190a0da4208409b81961bd437b809b025639344c38e668257026c1b086f70a6e4c54349890326e610446c181e51b1d026e37a84710136100445785250a821fec3fe880325061cf438a930f06c239547778b2f1d2e3a3c69c847718a5026e725809b0cde225c140855518da179410b8b46813713d429283611cea21ac28c855528a6201c2a08f2f0caa179409587fd0ffe200c6a987830f861f5c256871505da0cd408586a1070a11cc14d815504b6026a23bc2ed066a0e9a238d31504ae0c4c3d5847110b20d349df852506c2201c2a0812d0ff61ff4941873d261e2ba47778d8688e3095c18987ab262a0d8413684f509e638e2136c525100e150409687fd1002239c6cb40cb819609b429293770a821fec941930f074737643788dd684db032c9bb8525270a095c1ae888c819714940658dc908024fa42a087fb25064c3c6e040cb9302262c839851906b61554a298f2f0f5619542f2838f09ea1b0c1b685251baa26dc6818dcf069a3a3c085859f1846201c2a081f1067a04ac09487fb0ffa200c3ce92830fae09b444e847708e2032c1d184cf0c32175a4c5cdcd1bb2261e27a85252709260e37f8c2e93030db498a825706261eac9f48981082235624c0c6930a6e0db40f2888da62a201c0968d5a8fe31bfc7ba888c874b02e446743a3874a0e8c3f8497d83ea07dc1f4497ba6223562319c4f50c6525e637f871717f121ae5a3886b1ce925de65386f1195125d66de86f11b7d25a66f186f11bc122366398ea917d118ce0508632894f042468242138c8a17047c989690c750106020803f04263b421ddc0430775088e97384a7044516a62d4888c92e3143c1d7848c92df164c158496ba622325a1e4c5ab079125a60fb8b628da70a2c36946a7839a1a9a2f4c6c90bd1259e0a4918e92cb162c7be48cb89a64dc231ad39b0c691a9629b86a48d4f1a9c16f4635919618d2413c8270961258e11385970c151abe34686ae92c33e54113495f9c461bc4712487b9cc61bc473246af8d2e1abc43d495d8de2392243dc87b0db10e861d08e7292b34f8425749538abe42ba4a8d22f044925260d18b4b2541251e95f934d0969250e65b86f11969250666a86f119ad24fe5da86f1176524f688691f5028e458249cd12f20ba05148c74937824e033a49ac4d5117a4fbc2574597844e165c110493389ee13d4661492fa622322a496c26b020e452a494cdcb0de237320f2c3df01a60792493c9270dea1bdc74449279bea1bc46f949259aba35641cf8d56922f19c448b8eb6923f191448cc5c10ac9245e7ab9316902f135440b4913a6c64c5a488c87b0755242e22d84af00f24dba484c4f709f22c12481c4bd08b614dc34986a911f723bc479d299095d23b627c84f315f9237e6aa8e771eea2d2246acdb515ee3dd467f48d18c020a0224ac2e70929232e0fb82268acf1b240f98566918f4b448f5427b918e09ec9b348c78ad615c49b3422984524b52462c6f71c9122fe5a58220917b13548e147cf835a1f3a45bc36506de512a329c2eb05da33f213dc27b17d5118623086528243002c09081229163180495248af89e613d471e48a38c5624922b6c56d043d220e00a8009024103de0ab81f3110603dc2ba489b821615ba44bc3590f5521c61ac860110e2425226bc62b09ae51cc269821f0d221a2c448829f1f9d225697481d891230764a49488f89e613d471a427584ea0092444d2e90c522d7c2ca869129252206345859482a3042c0a8487b8c0e17dc02848759bce1bd473f43fd873e0ff2432d30f1ba11fc638387f08e171b2c97940178e16005a2dfc6f318c5001600285be800f00140034017800a005a385c0050e151bf600286fc8fe300143f84707800a1c1a425c6f319bd20ce3798e7e90571bcc72147f98a5e1f023f7c5c112411f8e1a592908fbf041c0848d3a8fab13f432d91a08f830da43cbc12d0ed30424a5246ad85da2dfa342c6f71bcd19f66a2944f1675156e3788b3e88db13e459e44518de21bdc6f54421a11a513a10dc52f1cad0396952822101ca09dc10d4411825a201a1fdc6f11cf908be3a4874b0e0a1e34117439385fe3e321c7c523087a0e361ef8319a61e034c30e93ec8363469498841658a6e0c4c18c92d50bbe19f2086c35904c60ecc9c085990db1033e34d84508117144406786d6800b06c4086816501160e343f7838f15021b04002808b09f214943fc87690202041c4bb83918cee29321c7c165011606c437883fb0e8a022c002944f12e20e4c1c8949b0e92213475c89a4871b001404584f907260e441c786c30a461efc3ea838c871f0594086800515020e3c3ef8745091105960d8810d02ca1cfc3a287d907f649fc1c78a4687f7001404584f907260e44361852309a105960d8927f000a022c27c8165147652544fe86ff11e63aa438b895e82cb04340028f7502ca25dc1d58f2f0a2a284c37f890b0c0229ea1c7c00501160e36084879682cb001404585230d8605920d8c10d07f6001404584f907260e444ed86c30a461bc441587bf13aa1cec1c681b1137d0e360028511293a41b44d986ff11bd06c6002808b02cb042445740c381860b7a086c08b0a4a059408681b1071a)) (q (ReplayFast.packedGroup 6 0x13d434d82f925220c5418b82db05ba073409381790192095431287ed130e314c69c945b1ca926d638b86ff181526562928f0b1f6613d43f180231286261e21e85409287364469c84b9825a0da413640238ff61ff4941873d26221c5c67e401f80463ecc00f8023097233143788523198633044968c7724fe32ec957933b191112e600f80231286261c6748181159249fc669852309722fcc319843d199512e693f8cd309724abc63f933b1925261e0118943003e24b44c38c8324fe335c9578c97131b149499d49878046250c496927f003e1abc95781810a4613d44c385410882321c36f876318e9261e3fd87fd25061cf475c898692d733a43788ce69287007c0118943131a13d465b844112d5250e011801f0de2250c0c08aca9287148c3788023003e13d44ca8bf512861bfc22094b0932b1bc427a87e3192a0dc40968981128525ae2928541217e1fec6419283109a25aa48bc8bb1c61007e00f80230302265a488c5e71d11007e0118fb31222007c725801f1222008c48b8994934f04b446c4917803e269c488802306da149448b927f125a38f44d4933b1a59245e2928807217e04b4696884d1b0924460118fb3136912e679784d309aa0bfc76f927f069e24449838697063a245c2d884b8936b008c4da801f137a22341b68525100e1504093812d0ff64a0c98780cf1b1926f64da89a7003e008c4e0888d06da201c09689bc93834abc4dfc5251aa64d046d649b580463ecc01189a7003e0db4292927f255e1abc49689b5137a04b44c08d1f267638524ded2af137926d629289ab262204b43a489810e7a26d24dec18115e926ae2928c1d1b3626ac31949b9821223624d5c43d1b21269e4d5801f00463ecc726818116460db429289a71b0a4c440968749294a1cf40838393069234b24d3c3730d360be4948884d062a269c6964393a89e12247708d2d1c7a04041c949b7868a179c36086ff01421cec3a08edb0f2a1db499649ab8046007c1b685251f6626ac4db9311025a1d244c0873d0dfe060458a49b786da26ac4db8fb3137126de2928fb306e61a6c17c929103020c5416e812702f626043a4873d13671bfc58a49ab86da3ecc4d58c6f0fc636bc09689811c4d26ae1b685251f6626ac4db834b13660bfc9838181063a0c7c4dc9311025a1d244c0873d106a2c544ddc347294a0c9c0808095055a3ff411349b99b22149421e9384936f30740968981187926ce1b68fb3030226cc0968981162a149498887490e7a0db40968981136b513c68f49b399fa2bd438b89b18e764a0c9878d90935f110449149ab9f660dcc3f1869b05f24a444268181062a302c55c89a785ba041c09394a4934314948db4999887a399a408cc1118824cec5fe401f803e0dbc29186f100462664724927f1c72268462381f11022360493f8e391d724cec3a48d290e7a3a5c25b8b1e90231b0c1b9869b05f2060458f8343102212da4d0d27f1c724abc6c0933b1a52282c0d18bba9333007c01189a10d5e4abc1b785231332060493f86af125a4abc29189a7135626b656a933b15cd26ae357892d0a4604244d48eb90ec61d245fe873d096d26a69578d69087e35e24d3cc411af6348c4cfceb9133e1d224ccd27f0a82201c3fe812d0e7a35ec60884b713312686378801f13421bc4718843f1bfd2696093812d1b06263e1b9869b131d268629193851c612606220880692ff4cec40048698e763dd2408c73b0f2a4a0c1348810803f008c4bf88690a46007c2a087fb25064abc1c78eb91b1925fe43486f1071e398a434c0230302008c4d0927f255e1abc434892d8b9a2602434c52310d2110421e86df1ad61d8c68948698a4615043fd9283071a24b2357c34f212a180475486af063e21a2357d095069e0e2c35786bb12fd268e220843d1c11268601186f113421f8c1b7838f1b1e04b440384411c1126861b786c3071e314459681f10dfe0d0c39d92830f2a3ae47aa82691b1e049c1b9869b05f20b724cfc36f0d864c7a4cbc997273d26769cf8401277d266e38b8bfc93330604573450d85f24a4434d850c932f49fc9df499583022c8a4c9c1811615264663f944f159126360c08acc931716e45d3498795761bfc5f34981869e19c41d58ea9260e0bfc18e8f0892ff3f044acc4d509a6256445e492d8a463ae46c38ae90c66304a473c8010dfe3062458caf50dfe3072446c4411c49209e41384ae90e32cac564861d168d1abe1ac86ae89cf1b0427347ff867e24b22cfc36b0b3d1fc649393028f3b0d64458467f9d5221c22cdc68f0b35186e0f983c6857b0de415e461985ce4ae22cfc1310cfd14f626088e488ef0d3430d404586a2011204dc52b12fd008e2cf809b004611dc29e86f50dee186421f8e331c62240c98a84751c5235e499d8d208c3338046ff8903262a11d46fd8d69267634422cfc09b004611dc220843d0a7a1bd437b8e0b1c124c5448184751ad6380c99d8d1288ef026c238c29b1b8210fc6d8429b888210f46d9426d820e52920cac43d074505561aa81950db504ae6e480cb887a375204dc09b01961bd437b812b126633ac1b1931508223252095c0cb0dea026c0958cc519d2149427a840119ae15043fe873d0f861f5c7778acd0aaa514c32a85e50d4232da095c0cb01364c5412b831306ba1eac9f3826d10b20d3429288070a8204b43fe8abb11ce) (q (ReplayFast.packedGroup 6 0x36ba052c2eb014915b6442856d0bf24aea179c2f3287526ae33186e71353189c02845bd8c5617349ac85bc934b10f472c457d8afa39ca3efc7df15b6042c598499d85f24a4434a83151337087c0bc498789ea1fec4e192830af22bb2492c7fb0ffa4a0c39e8924930710f4595488b86a21b2433883ab25d217dc44541918d920df408a81f306a222cca1080d7029a064446b82c290c30d2c43049739aa2513c5a24925a61e21ca452cc79020e2b02439cb270e2e34c2436c7b51cb92046641944f15991f2e17a886c8ae719c443943ef8fae1cf427a845502120584a4d83ef08dd148e93f8d3e8933068c4a493f5055d108640f8dac880331ec85f8ac4865f10c424c87be853b0a0422e85f90bde100a0bcc2dd05b617342e08ba6808b15cc1978044803f05e400f840128fa0a7437a86f71c9a15d4725429d853a05e400f947d125210042ba8dc883270bb4210417383f20c5c2898173135603640c9440182f2007ca3e85230dea1bdc5918e4d1c96100471e8eef0e764a0c292931124f23614093869b1f6e2efa291c01f28fa05e414e8af91b9224a46e684f90cfe10042918c211b8612dc39e87fd08e21502210c2eb19e10a7614e81791f66392c0bc801f06ea0a7429186f1260e3924694927f255e38e499d8d80853b060400f88a302f20a743e58e01087e38ca14ec523003e3c2c0bc88a50de2108414e801f1e1649fc4ce87cb02f2204442d88030e764a0c98889a8914b007c7858179255e1bc421047cb803e05e43e5818111463c2c696892316451f2e0c0801f02f23c2c3788421255e49fc4ce8523053a20443e5885b935a2c623e5c8030f963e92210cb21134a34ac2108f54853b0dd414e885b17792236624948d1021200e38b84b71a451c564cd8aaa819710f406586f51cc90546174815088d3171c351446598da1bd461542d3838651d416d8127114a0b4a103c379267105e600f947d02f213d410384650a4a260c37a888d0a811196103898702f2149423486f50dee15d427a846488d315d429284f5032a1502103c98702f2007c3fd87fd250611a42929311040e1bd493c816d024e1a8634d86539f6e2f82103c525262205b429d87f128a617942aa86630cda19541ad87ab0a323cbc36387d70f86055c00f837901ee3a7c36e8207111a1a82103c2690bca1f0c3c186c306e2342c6ef8c2b1baa0cf4085871b040e1c12234c98702f2200c38a87fd0f861e0c3fd9283003e14ec292931108d20d8c37a86f702fa03244928daf0cfe523474b855528a630746cd8cfd0ca619542f2833702160e146c8948b0e3524962ba8973049911a63fd92830a4a4c4400f87fd0fae11a46b386f11aca523474b85551aba33b432a810b124a11ca234c575074610f434d8575022e1fec94187fd0a7611a47aa81271f6e0932234c3df0a4a20d43e184f51bee30bc36085e70c961e64a14865508a60e74234914912d1182e1ab80b9254a182c1ab81f30172165a2bac5c10699045e1bc815706ae07cc05c92a50b2e1c2c2b2855d187d044608b8111094b035c06c802481cb0de40ab835703e602e407292c481ef09d41ad86c706f2055c05c91cb01ee048a13ac37902ae07cc34e8575094a035c06c82748d43378c3508dbe93570de412994990396064a3cec0b90f39261e0bc9072930713d4065854092ff2c143788b06928b0bd48e4404585ea0112286c983160d05e60c0801f02f2261c1ba93070a1a2d1493f92af0a4a2b7c4bf8b348a1b0dd49838fb30a1a0d3c93f92af07160b944df852506e2251469f8cf9134f04244d349458a4a513c39d92832622251485f450d86ea3ecc7448525260e3544a27873b25064c447aa850d1b55261e00f8375260e3ecc0bc8525130e26ac5a48ae124fe4abc59c933b15e926ae2928375260e3ecc27a89b90cfe49fc95789b50e764a0c98889aa937314941ba93071f663554a27873b25064c446d7869b05f24a4418a82db03862f8a4c3c01f06ea4c1c0bc84f506e2261c4dc927f255e08ac4e28acf025a201c21e8ad6938b0dc427a89c5139204b44c0898d1619272629284f50a82110457249c58a4a1fec9419311151526e61ba84f5138a2bcc09689b8938b13d434d82f925220c5416e812713732604589498786e2149400f8375260e13d44c3834f0cfe49fc957822b25b60b944e189c513923ae409687490e7a1bfc4dc8c009393007c33f8bf719ea18cc21e8cf2938b149427a944f0e764a0c9888fa5087a2e324e1c7fb0ffa4a0c39e93110e2e1bfc5fb49878a4a007c1ba930702f213d44e2898713861cec941931119f6363c21e8922930f13d40bc801f06ea4c1c29289c51392216c4c38bc693931fec3fe92830e7a4c4438b8cfa938b1f8c34d82f925220c5416e81271eaa1d2439e89c38e2e1bfc60449c18ff61ff4941873d2622239a4dec12d06d226e24cac525217e15048f78cf888cb26642a0429d869e4b6c1ba81f3212a1194300829d03ce3d7a14ec60105390bbe4268d5482f3007c1ba8fb302f21bc49838d53168e1494083944f0e764a0c9888dad05f23ddc636945b05de39d432a913e82f3007c3788fb309ea05e44ca8fb306ea1a6c17c9291062a0b6c0e18a9e932b2bd4096836913022c520bcc6f11e163ecc27a8525132a26d439d873d25061ff40bc9311183a179c3da8d9082f314947858fb306ea) (ReplayFast.packedGroup 6 0x377c1f787488843007c27a829b080204bc21e83590a4a11645a387ab0fc639d46d6842102124da41b4874911b223046a9873d05ca195424c8be08c13041c7934459825e0d641b887ab0fc6116459a88010baf1a0c77a445987621d241f78e508803149443a8e7f167649fc3f183711cd2367c0848579267604b446c87491a8a0b9439e867109322f4a011c52509ea100427a812f0a82201c3fd87fd060e0dc41b492830e7a11646b380231e1626e222cc3590f561f8c6f18eeb160d100629288750fc615043fd928307f715e46cf429b8a761fc40c0801f03fa149414d43f1968e1bc45a2429b825e13d414d887b087a150440387fd06e21cf45a386ff18d90a6e097853b0fe213d41a5887b087a0866403835d25224c1c011c80706e2008a0fec3fb1cfd04861a58efa802f007c00b821903020fc4090812f0a3e13d40fe821f0d0211c42a087fb25061f84250881f1ab60efc6ab41fd830204bc27a81fd087a46b440341fd8a3e13d414d8400824306041f8945108b1023e33d86270fee182414f870b011e04840fe4459a6b2185c28f84f508b20f7c21e89a10a821fec3e38431077e326222cc12f09ea32741b689811b650cbe28f84f507be10f42a088070ff60c343e3832e87e313d41f88d5f025a0da44c08db68433005c29d8219263a0622200c541100e1fec1b69283125d086620080170a7608640c444418a4a12e210cc01f09ea11040da82e509ae086428f927f08b210f42a087fb25061c7a22cc51f09ea11645748ad7131a2c9222cc12f0bae0da498894a111b21d24084873d1a5e3f0c22c45d799e6253c6454219a4fe1f7c29284f5043210f46c487631a61110600f85d70a3e13d433f8861043e1a043df8541088210f44d1812f1ad6264c0108d128f7f1fec4e192830fc21efc097931109420efc57247bf903e2ba233fc51f09ea19fc220843d0f7e31e464588a50ec51efe1b689932942344a33fc51f09ea15043fd92830cfe1c7e28f9311261e31c485f8aba8cff1fec941851f269e24ba2ebc4f50a4a175c430821f130e1a0433f84410a8119fe6b781b11a2d175e27a85d7087a13d410c45d79cb62c9c4398d891a62331c36083470e7604b4174826b0475100600b801f0a76100442681888a2309bc1bd869505ea266a1f8c69526b2087c30b83f088b3041c37f8bfe880313d41e185250d2a4d6410f861707e210042a0843d15f6340c4a78c9c88031fec3fe92830e7a0f341b68abd0e2e31ca1f8cdd1134232821e1c37b13390bbe459880b26c908662928401124a15020cac1310d064a6a022c6830375005e00b8575003e005c0c08045032a17345d24195825e13d40ca40458aea0bba00bc045002e41ca068c3550ce20eac17a826f019b17347844017803e149400b80d124fe4abc496821909ea04bc011843d019a1d2439e89b511622b844c68b38843314947368da326763522068d27f003e4abc496821901a10a2e098859f1d82054210cc4f5025e0dc41d888070e921d2c3a8873d0fae1e3438782190dfe0a2c5678ad90d061eb2145c6c30b3e2bac22a810b07da134210cc21915462a944c68aae84330ec43a4837109ea52841f78c0081a349fc957898701a249fc95784f50a8208645988adb26762bb210cc43d255e1bfc39d92830af23622068cc03182a263462a4017803e0fc42928511002e3c2c983884d06ba13d409789b9100e26043a4843d0e7a26cc629401789ea04bc00b8023087a03343a4873d136a2cba066c81f1b21005e27a929106e60ccc18b8017087a314c597812f136a1cec3a092830eda0f341858d391cce027e05085e71db60864083828b1295005e09784f50a82201c3fd87fd06160c341b692830f8e1cf43e1883510221c644da80c916922b8455c8893165e09542f3864b07be033406886170e361efc2eb8431013e11641e180168a233a046318b3f0bce21b21f8c6f10a4a26b46308b3d0dfe1cec94185791b4221346a389af1c350e3e32d91a685df11446f4427b82620082022c01f008a0bbc33f8ea920da1444300945309ea084c13d8b071a1e253c654427b89ea04bc1b883b113021d2439e88d4842719fc29287e3042610e42a087fb25060ec44dc42138fc64254331867f1d5241b426d84d306b21804363871f0b9a3a9484282130b5a0c7c006827a85df1804a29906d0a223aa408f867f0a4a13d429d87df021a130c89b912305de0fc4492840085df13d489b912307e21502022c01f09ea0114177838f030237dc097819586e20654403438f830237a2177c045003e14ec1c781890a4a26b427a8b491cce04bc21e82ee935b13d44a187fb13461502421c74f10863cfa4a1d28307610e3e29284f51bd22cf474087e31b424c443a4873d0e2e351c7858cdd071e396a022c01f0de201144a18181074604bc27a843d100e0db41b48ca9022e359a4a1c1811bd501163788525008a26b2010c2e90041011637884f51376250c4bf83a3025e10f440390bf06d2343c0228d6692871f8c78584f5025e008c21e8943165d008e2a0880700460da457a49bb8de213d44dd8ca9074604bc1b6843d100d26ee27a834b0fc626fc2a0843d165e333c4a1812f13720db498382ff0e920c7418f873d106a26ea4dfc7e30ff64a0c4dcd31127760f324d6c4f51bd61f8c6d18369025a260470e42ef900e42fc1b8836905de)))) (q (q (ReplayFast.packedGroup 6 0x2c6c2928e3f260e0f4469293591dee041c3158127294a0db465e43d19c8235f458d84411a490556442815505df157c177439b91c64e241e64393820e042469142ef8c4e19ea109c62b05dd008606580210426392a12cc33f05d24a4a109c0210196084c37a8dc88427084c01080cb003e096471f927f1b0238e41b8804484b30604109834f0042032c12c87ab0fc62c7c71c8c47061b0ec413ad08d096d0966065801f1c7d084e065802112b9034608083908043032c109802101a213dc726948d115d084e10980d109e6131c01080cb003e5234447812f06e20f443418d7b0dea4abc9f440d1804209d428c835b0db6195400f80cb01a2390c12c8dcd11c63cbca4687491a5a0e6c71e42758196034472686f71b9a09660c0802081a300841098e970042084c28c835b0db6195437a80cb01a2523412c92af1a02370c1b8830c84b304bc1d8837104b2348c2eb8cf084b31d2c3c687490fae469c2cf8d7a81a31bd401080cb003e0342109c6f50042032c0c0892881a306046e240218042032c00f86f50dee390c5918e4d0672084c6968ea90fba034471e80e51b09084e17681071fc1008e011873a8043032c13a802104b2032c09782131d521f74068892d1b86356422a8dcd06d21a0c1e842138042096429280cb12520d24785884d042639344dc87490e7a0e4c59142138de217345de402184b21494065802104262be493f92af10b5084e06582590042007c29282131b9a34b495781070ec63612109c371076252843a48d010e7a084c93f88030e290086494802116461bc45904021825e10047268d2d289e041c4a780210e76252c6628d8525060b9438c92db177e10860648317078d10061b886f1294234aa13ac4f9132e2be212cc01f0a4a032c7218b1b1b8a1bc4720927f1c6a04249578d7d0af21d8c3a48d250e7a3aa425b8c428197096400f801704ea032c37b842108020d6c2aa8e970f56195427a809b087a0d8c69a830d1ca1100600b8275003e032c12c86f7084213d4200809a884339f41ad94530aaa3a5c3d585930cc63514734898d1b3e4d6472c86170b2a268466d4401887a398a065c6f506fe14ec43a87f1019614641ad8f2f0f56354c73a83fb85da042c7f040cb8a3e0dfc29d87f10dea13d45a383fb1aa61f74065886a87f70dfc28f80cb217d09d613a857504b10fb6176833507090e9e442906d212a4ba444a84d313550cbe176830685370bac1834275803e005c37b827513460a6a16ad285060d0a6e27a829b01360b52183c33706c20e9a16ac4f518c20d8c16a862b26b2368470d812d13010b5666e8e5b04b60cdc1b1930f04864a0c30b87a126b20e141758da085370a6c27a809a853713d429285bd19ba15043fd9283261e396a13ac017003e1bd437b8e810dee1bd427a8999013509664fc801684330bb491340e585d6256a031c9eb10f9008e3f0929a803b1ed472c4017802e008c00e80630302514c2aa859306b6055c00f80e50c1e17742ec8de7025604bc29286c909ea150440387fb13820d741b6928325ea0cc4652871905aa0962072c017003a018c0c0801f1bce155432a84f5025602e40918101025e201ca54836d06d2377c65282751ac5018e00b8023003a060400f809f025e147c27a8df301ca184461585e700c62704095854080c71a549ac8dd50842018a072c017004600740c0801f013e04bc27a80e51ac60da4095880681cb147c27a93590256375430b8541065e26843fd8ca5086a0324072401d8046005c29d801d03120a6c292801f04320c1c21e82f107da1d2439e88e706d2260c93f83fb0dfe3cbc62c84d310a606ea1f7c2e503690c1e29284f50a820bc44e0429b803e086414d42f1869e3c6474d935909a619b49ce94608537149427a8b3b18be1bfc39e87fd134a150210cc219036a0ddc27a829b11161f8c200429b825e14941728541100e1fec3fe830706da0da4941873d0e32032414d880107de4a4c483429b85e21a744c8421986ee13d459d888b0fc626944ca401d802e008c00e9072813f1a146f4401d8536184400f821906ee0074983809e86174d64393898b10a1027e21e812f09ea260c1fd8e63189e34d41a1874129421db4185809e8843185c197401d89ea147c2a0837713821a549ac8617260e13d428f85410ffa1cf4097897308422cac55a832f0039108627a85410ffa1cf485f86ff180d0a6e00f82190fc64c7427a812f0536100628f843d07da1d2439e83fb887a13d44c187171a690fbe400871719f10fb69888d8c8537201c1b6836919262004785899484330ddc10c83ed134a0a6a1f6ce7d1676154462f429b8a4a13d4a5842198fc64c1c1fd908d0cf9008e00b8023043206046fa4219803e005c14d80230432155432a835b0a3213d40c083b10f563cbc3a48ddf1a160e6e3eb91a6861b042c4604219830221d2011c01f002e0a6c29284f50046100410c83ed1bea2d1c63686ff0e761cfc94187d9079a0c341cd927f1ce90fb627a812f07621d243a5873d0e1e0fb493f87dd12f22c0a1f6c7d70d8613d41f78b3508aa1eb43cc868307da2004080810b0ae62b7a1f7c73d0dfe0fbc62c421989ea10842a087fd0e7a14341a7812f0431108627a812f06e2201a200c52510ea317c1a787ab1cd22cec4d286328047007c27a80170536008c2008359084237d458187ab0762) (q (ReplayFast.packedGroup 6 0x4042aa865504b23244664856f0a5e4dd43c0425985da0cd46d2826b0ade04b43c0867f0475030e06180111d1e06220bfcb1d16662c3c1cf91230d76444a0a0ce8f0021030e6f680c303120dc429886c3056a004405c8123020239146a58ce11cbe0bb41ef861d01a64c3c45d87490e9a225c2aa843b0f061dc43888e6f0caa49bc21b882d061e3b1c12240c380220d640618df1194634246e387ab262a3a6c1b68ddd1bca086c6e9865509f604bc06991a700b205fa061c01106b23a143d593151cf2238c3a4873d01862d0419c8eeb1cdd030e34a8141002202e4091810106b21eac98a88831cf24d4c06182e51fc1004612c8011125a15d20cac52903291c7e28a85ff0dae198c6fc83130c0a22140ec8ef900a10e3606b949884b31e242ba871f180a305c096927f18ae0e3412c8ab28e3f00442ba94950f6a49fc1c687ad0f7e2b7438f8d4e8fb742347aa47bf802215d43da838d0f5a525493f87bf133e1f6c38fc6e50e3d1f6e1a78ac71fbe2a623dfcb431ce204b412c47ada4fe0d3c85e81b51f660b943df8add06861eb23dfca9917964da45e847b5802215d4a4a87891afe49fc6ca838d15de1bfc05087410f8a362c1fe8d708f5b34f44ad8d428b5f0cf43c191bf0e0901ee03d85af043d1e2695785748c5f2c74594843b161d15d60c4838d8aea0042184c25b16dd059e298838c802300443c48e8518ca059c6f683090022059c4268dec861336940c08b411d721d2439e84b70c5d00460b38ded1cbe31946a587891d0a2f6493f8e6f0d860d3c1158fdf1f8e0d740c08ce11b4a2d04174826b061200423c4cbd902ce3da46f6476d970209ac5c844d789ae014238fc4b70dfe38da38ac4c709391c2e2e2805082cf3e141ad81671c8a2f642e285a08c5f1f7473746138a623f8a10dc52b043505be1be86050c26168418a862f0b2a05bc028462f8cc61cda309c5690c5e2242061c37b0d2a3a6c431935901864aea0b3c61318ca2d0437f873d0f461cec9418363079a39e43858e8502ce3ae47aa8da5024e1a6c7db8bd88e174c54a3e8da505363382309c35b0a320d8c3858e850c26369475c87490aaa3cbc3d587830caa352c44d8e6e8c270faca29933f1d3e11dc2ee861319c20de44f382508c270d8c3858e8518ca184c0088e5e8e170d6c1f58e970f56514c2aa8d4b1cde3a7c3ed865509f6042c4608e788d0b1e8433fc4cd26e919f6176929f07d919ce1e68d9d16da395a309c25b18c90c66296831885ab0c94139898480f7221410f947309a601ea10bc2d5261d059e1b286c318ca2d0467081f104b6085c0b385e50c2518ce25a88bd0ce64aea309c3ab1a9518261be888909a651a4375862d1129175e293947687fb13ec1ef843b07f90d561aa86128ae7171c2ae456d8c56087c34889208aa3149c1ef843b140514fe17d882e8a1b07c44db44e99e1a4c3a26bc37903860bec20190088957210c40f449f8ea2139a1e8c3d107950eb626083ac88e309ac4a643f986c20b9c13583f9060d059e28180a102ce13a2234cfbf0dfd110612d8656886b096c00843ef8a0650021e8c5b70956094c06c92e087374b4412942b18012036a0c9c591056105564a8832512dd054634984188233032c047849908b1023e010811908ea032c01082f10232023c00f849902a204bc2928e8f06b61eac26b8155032634045fe8c77086a0bac16a419381961264178802102321494047801f02a204bc1ad87ab02aa0ba426b8e8f0d9e10d4446898d2506370c65d87a1060d05566ac8cf11af6064c08588e082a30d6c6be8e970f5634944c68e34811f514c2fc8e8f0a3222141ad81570d920dec0aa856d011d0466065849902a20fbc1cd801f07a2147c21a92830f421d2c387812f08820bc40108119098e13dc9b99377093e233c17586810172087c624830712650466065849902a20fbc1cd801f07a2147c21a92830ff61e843a5870f0e9204bc09e844105e200842a0851f0232143422a882308d2372c71882eb084a1e645de83011e7911a637b88c9084a370208cc513119e046443780df08e20df410f88b312761a4423444f58b8e0142238c4710dee0bac29f4151819612641cd844106d2007c1e8851f086a4a0c3d0874b0f1a12b43a4812f05e200840a887890ec609ac17486810202087c27a850d0a2621ba27ac4f51b9614fe6618307189113d636086f706821c1464d81f1184111062208d588737007c065849907a2147c010851126b21a541f786170c56189c311839b099213dc29f891712650e6e1cd874b095a1d243eb84f51fda042c3f6850d9b861bdc71d44f585da1fb46e5838f1b8512660c082f088b323146e444418dee360a178c2f120e510d6471897a87df34ac37b8d0087a3390437b8dc485e30f4401083770196007c93f843505e20fbc28f822b263a11621f7cb1b0a4a0fbc22042f18fc60bc221ac99724fe0d3c1bb8475255e135c7ed8525086a11660978b8b10b606d4172839306d2236221ac435163511066be89bd1c6910d665e8e2b1a4a432c98743d180420ddc983801f019600841e8939f086a04c42208369100e2c5c21f8b08888310f41b488071a4210fc688443d85d2100221ac0cb086a36042e68b8a886b007c065802107a24e7c1e18b1f1a521a5438b873b2506253c38c80c919824c4c5dd44018c121c5a1e8c3771c82) (ReplayFast.packedGroup 6 0x5a31dd495011d17de00b8475061e0d2473e86f1263639fa23ac017030200c423a884d1f66007c31d85f7003e525413a46018a4a4c3c21f92c884eb4e5c1b682750de2180472a8d9b0f5a3852300c36d0a4a18042448797136118065978af50ffa2c5213ad39706da180413a8d991ca6384c3d6c12d0f5909d63ee8d8f18a209d42bc47dd8a4a4c3c3a492830e7a1fec25b8541087e30ea300cb2d15e62cdc3fe8b128bef143c22d82ff0cee12f4840863b295e12ae2e6864688eb00c400f81811f66149423a87dd10f64c3c941895f0ff610fc2a084f709f22d1223ac4750d9e1bc443d83f11cea4c3c846848888eb1494769887b272e4c3c94187fb0a82114621f8e22874f191412ec5c1032d005e12e80cb095609741d3801708a21bdc720445188ea1bd47214017802e37121d3c25d003d0a6e95f882684bb12ac0188525074e3b4c22886f70dea3a0472d930f25061e843fd829b08da097470d429b9da61ed42888c6105363682228ced306da37a427b84511ba214446af812d100e10fc6db43a7895600c41d38ead0fca18021d3c5f71d5a24243f283a30c7625fc98794030e921cf40b18101074e3bac4b445f79e261fdc37a86f71d5a14943f28e671cee4c3c27992830ff617da3fec43f082313cc20847f79d5a3c4c3f283a3261e4a0c3fd93c90a4a150421f89748fdb0c7c18993f08fcb3b7c42c85390f7f188c27a479f8a761092255c0310956379c37b830f1cf912ae255801e8ce3268473144ab8d3e3b4c36486930a6e4c5412b853906420d7433884ab0dee36ac34e8b451ce6149417589a68d3b1494175812d081a236494181010f4221541838c6a89571a7c12b83210d921a4c29b85390ce24c546b18ed309560d7420884e19baa10fc6dd446d89ee11b2255c4f709e639ca212cfc90311033e27c84f3166903362128822806300c406680cf190213dc3788c7f19063ecc63d8c79025e0f0c6388369100e10fc63a40cf819e00c4066949518fd033e066837f0062005c63b40cd806231cc37a86f718fe320c640803b8e3e023a018c03105fe0d24187852500761bc498e80cd19be04bc0c09307159a0c741ae94a50202042415686771281033698e86f109321494187884d03024c1c64b8acd06ba04b4a52810102120e9c4a0403b8062138424c830f05fe0d2498e8ceb007633741d8874b0e1e21342269307192a0c7418f84ab032a4fc430b89410c8a19dc066403b99d60d240678f550e921cf40c0930715960c7c27c93f117ea1e7c1a1803b074d033e093812d019e3252270c30f263a25aa018c03100423b4c34e89768063138429d87bf0dee062423a87bf0a223254175812d0a4a023c1a9803111c11efe2888c8506d204b423a8ca709ee201c64e843f19311386652830f09c11ed640486af889a1aba3d6c43f100d1e7e5658cd5096e2fd23cec34300751e260658d288f0f354c3788d508f030efc927475d970e1bc45c2402380463baa36cc61d1ba91a7e49385150d3d09160dc82448d8f431c6aa46af817a180c9f286588d3f3cbc49341139052044c07e81d68d3b1bd437b8cea8cff096c55a467384b631aa338c821097a242c8e993ae8c770d449f8926d03ee170431d46018a760dfc2bac575124d17de2a0843f1c4d15d61bf84f18b9a0932270c6f719cd10de3478f9087d31bdc6a843a78cee3cc2187c6711e5e155428a82f0846304b41178177046a08c4a2b42b1889a02f430188870cb10a5e2c592b0852b0d8c4b6429183860bec34a869f105e172c2ca4271832e066212cc36d282908ce13586c31d7216bc3a44199883a4bc41d788da805701c4976802a82ff01341db40c380160ac2008c01104c6030a0add22b2272052c834414181ea4cd208dc1950fca3cfa07cc0b511a5030e061801101f23aa45ec40f981860044338830113d61c244a48271017202d47e240c3818603e41ba822b170203e406180111eee0b941ba822b255e49fc0f9818117222a641358fab10d22f2a07cc011018606041bf927f255e047c07c83a70d5e04f455f811b1ff21f7c63e8cf71a66229c6a7411b83fe1b3c87286fb108e1dfc13340f9a4fe047c6a592af1b4a49fc7fc80f90c6e3a1408d8ac702b6334208dcb41067e0dac13582e90d8604b42988eb9036208bc371910e81f349fc7fc92af036a3ecc79a837705ca04f455f81d116823c3c87290e3067e369413580f9197e3364281810d86d2528207ccabf046608bc33940f78012046a061c011018603e46848dc701ee2c0428186091be2043434e8d6113da2c02086cb010192432c44e40f7802207cc05c812301ee13840808d6103320ba413586091be23ae43a485550f06195414b40f98022030c07c879d031103e60c480c3002203dc07c82eb05da33da07cc01101ee36946a5801106b202e495285f703e613840cc8123020214640ab86c7066a09ac14887812506225c2aa875d003603e41f484ef0a3a4c42061c011018604346848dc71ac20ba4135817f0c020504580833f020e0a046ee90950caa36e414a839f0f0e1e7c239417f9bda0436008810d1a4e352c300814115ba0ce428182811a7a425468c81091dd619541cf94810e7d0436061801106b20bb412c86011d1e234495d86d9023e3fe42788655021a05fc38b873f0f0a1f643ff8d7f1b2a24346b842598312030c00880b90246))) (q (ReplayFast.packedGroup 6 0x4043a5868102461e3438786e90dce025406f80e9058e0c7426e81b901fe02ac03e83bd1046394471c86b519a5026e047812b0136033403d851f291a4fa42a087fb2506032c09782591935023e06690c7011d04662b78f65103d033603d851f019a018c08c8181067a04bc6738df31aa209c4176833502020a5442a8672867b03340c0853b0fe204bc37b84ce84e337cc4808d50819b033403d8181096e184c09783cd0e961c3c1d1851f087e0efc38a8806819b023c22680bb00f611dc06686f7011e01ec03182b1089a02ec19e82711efe04047f082eb05da33ea19ec063092e14ec261833d088219fc6c78e53131a34da220cd75187634742208cb4819b023c22680bb00f6033423bd3591e32015c5f640cd80f6018c047844d0176060428f80cd04e23dfc08084771ab61d8c681447780c6147c23b843f0be2180406984c909ee1f446b245f180621d8c64244778a3e355c3b18cfe84e30c54189831702ae17c42fd873704e1033603d8063030203346ad8d0308a326346e740cd892e023c29d84c3067a11340c0867f019a36f219ec5c10795033624b853b098619fc6ab80cd1b69055e3488ef88137032c6e0407b867a026c0b7807b28a615542c9835b06fa1b240ab8e971236182433184770dba4cfca4993590c9e048c06f8ea280f70d6c03d409b8a3e1ce437b869f1cc604bc471874b0e1e1144711809b077e1c5239cc33d03021a7c09784cf9baa147c270873909ee36ec4038541077e0da43fd84cf03f51ce628f84971b7a0efc39c84c9098e12743f387eb0e221d442188e99271d1ce628f88070a820da43fd8d65099f1f1c3f09359093a185c26784308d3f0cf42bac21f011d0cf62ba833d004206042fa90c70d3e1bc40608d0e8d3f030468645f58d3e342a19ec1810a760cf42788926867b09f42ba80210176060428f849706b6431c131855528a6048c23286550cde19b42fa81010b420cf4441876326a6358c1bc8403039a0b7c17182e504d21ce47f64575804203042ba86c78dee1bd436387b28aeb008405d818105da15d428f8123020224aa2bac53b0ae91ff69ac8f190d2a0bbc3118bed0bf643040cb42b18b9a0ac23fbc43f19651f7645b8ca906ce359a113c591044d1ed61bc946c8d3b14bc45d43ada93a0eb2345c2fb0d390e3e27e838e8c270d8c3454275816a09d22b4c5250c25086e292821a85df15a417747ad806231f2031c27d00c5005e13e801681970fac065422f86ce08ba3cfc4d312691e5e39581d4827f04fc3c0d099041e423a09fd1d5027e483238dc5e71be51ad638d946704b11a761be869519711a2e1b8836d1951087e226862b043e1a2c1d3467f887e1e0231dcd1b087e34d22fbc8651941159e31582bd0b1622422adc37b05c511b61d78594885b19fc564430f80922fb216acde9026a359215ec62b0c8905d60ba842d0939089e0ee846c81af0df444540af8d920df408a8351017a02bc1958566815f0d440f980bd015e09d4113859705aa0092060c0c101ae023a087c6a32761035e060827d00c6035c7858ead0a7613c206bc37d0c5624ec22683a681830c3c08c830f04fa018c06b80c103f2249c7e486b528fa040408782bd0dee027c6ea8ddf015e009406681fb03961c9a066c455025e14942bc84110e921d2c464870f01990af613e80630a7637cc73e8e7306c63f840978ef505d61a0443e82bd02d907e60c080d784fa018c7859072815f07e406b83e5015e024a16ac0d905a9145e93b863088230da420844b792ea1bdc37a8e26893f15741d343a387461bdc37a8e6689371354a1744758d6e0aba236c253049e16b43514425a7ae29921eece5102122caa1e8d18f0936493a1a1c3d1249d09d60f9835111ad031624f825880c7018c426806300620d0c983831d061e04640c080c5263a0bfc1a485cd04ea19dca578f5723390d0e98e830f03020fc41a1887a86230c446d5434389f218044af43118de236b215cc8a9205103161a49307063e4fc2031c063002e00c429d808f018a109429d818906c21bd437b808f0d6a04047f082eb011e3ab415c84f306210ae673b85111b310316062879f011d031629d8189011e1ed4097836d079a1d2c256808f0d6a04040a78fed1d5a4f24403870f0e92147c06286c1068625a4612851103e20d146ae8705057212841ec8db486874f24188c3cd0e9612b43a487d703761a0424b853b1fda520c17281c98caa130c35f40c586a63ab49e4836d079a1d2c38784ad0e921f5c0978de108aa208c7bf810108de053c1eb8dbc80c7005c0188311068614ec08c836d079a1d2439e80c50dee07245a2927b1dde0404739867700c5072637b836d124e072434e816c818b0f343a4812f0a7604640c487d70a3e0e94062851710aa4f240808807087237cc6ef8455119211bc1ee94348623005c018834320e6249c1b6835302ba04647e481c906221bdc34e880083930d4c0ab830b0e4e21149ac81c9270d0c4608c812f06da0f343a7815d0a3e3dfc08088d91be620046ef8c2b0d820d140dd81f105720c421a1c53b1159005e00b85f706864c1c3f6808e868717dc23a8017069200c431d87ad08da14941b6884d263a156c1a186f11b460bfc983812d0f2e0c74a528f511cd90d0e1a48c611b420d0c2bc82ff260e1d2418e873d096e058c7a88e6a8ab7156c59e47ad8302) (q (ReplayFast.packedGroup 6 0x1bd400e835b1efe1eac2d0810106c639d434b88d9131a049c6d682170ca633a203dc03b003a015c29c8257062616b42d04057803e007200bc031002e015c13d401780ae0074018804528fa005c68540578a76062402b803100760084302801d06b615543d585a11bbe13cc4c68d6303f207341bc86970cc637d41b8807b024e1a9c17186bb064a18cc128407b89c2201a02bc27d003a00ec018947d262a095c18987ab003e149402b88ed00f602aca31873b2506048c98780ba80f72b8c4c68afc80af3dfc080809a803b00ec018804510ea015c6a280171d2e0eac76980d71676179471f801d18bd015e022803110ea00ec02b80cb1c7e05bc1318cdb1cb2317c031c36104b601ec1f64057808a00c46f3403b8062011429d87f1007651f402b80170391015e018853b008a00ec29287f104ae0c4c98a81970d2614dc02b86f7013e4c444c6874900c639ca04fc53b00621fc4022803b28fa015c37b8ce70a72185c338845880af00c429d8045007614943f8825706264c540cb86930a6e015c988898d0e92377c031c73d0d5212f4485944f25963dfc0954057806214ec3f88045007651f465285390c2e11644d08dd48077027c37b8e7c806314ec0c485cd0a7600c401d801f218e093201dc0450062173401d86f517ad00ee0228b9c806315d401d8045002e018c01880570a4a007c98a85390562185c06786f719f63024175810c819f240c98a8d0319da3414208843f19fd018e022801700c6007c98a853904ae0ac430b835d1206033c37b852505da0a2c0868c95131a3352145cc5b131a306a086c25b060e090c3d093751b1d033e05d80cf021a1b04091930f0e92468c13585cd1711048e642898d193d04366b2898d1bc1033e606898d184902ee2288d5a80c7011400b80cb00c61bdc1768cdd1c820ac463082171cb501ee7de87a080c7032c00b8de91b8a0ac4613806315fe513c39d92830bed018e22686c1194202ec1b685f70e9220d48d1826b1abe3c643fe8bed1bb617943ea40579a0e1bdc6a34045808a01ec1ba930700c6048c02b80cf15be1e243c382630619033e02b8123008a01ec03180cf24fe0fc4a278fa90e760c4494192910b92108438c40cf819e0a2c08692af074252842ce83710cb63a22086c10d1eea4da439d89431b590a2e1f892af051509ee2fa8020848b2d1c37a8b0280c7011448d806306fa048c02b851f092e09149838adf1a6a1e2427c812f02de35440ba8d3f0a1e09ec67c93591e320a443b98ef70af613740e5935327e6124a13dc4f906d2201c21f8d1a82eb0d1c360812f08aa042477594a50e764a0c3f085d702ea1c62122c063008a048c06081c902de1e220e4c3e91a15018e02b8123008a018c13d824504fa125c1b782f926b23c6434a829125223bdc26e84d3062a00bc30a82f1039215ec7c5846d0925072624b853b179a07242ce436f84fa147c7d48dab1b1a041c85f812f129610fc843427b808a015c1228063008a048c29d8fa9032e0a4443e424582de0bc2031c0450246015c59582f102de2d1427b812f00c620041488a9a80c70da4403843f16210116122806300f6048c02b827b074600c456f80450fc60c366a98523061a301a022cd530a4633e41b78044874701ec13d92af00f609ec93f834f048a048c02b828b05e2145408693230b390a2e5a3880105162cd213dc24500c6048c3c3812300ae09141f884f9129e25aa122c27b00f6048c02b87e326b23c6426984df048a4abc01880630a3e2b7c14b84f905e204bc1b6817b100e1d2421c8c070e7a475c20f424580ae048c03d827b048a13e428f90bf129e1fdc6654245a6b2185c3f18ac9156a2cac0f8836d261e034c3a687730ee2091213dc063024609ec67c827b00620d9c031812300ae2b7c27c81310c76201a13dc07b0246015c1d18c9304f649fc7d4898d15850e8e03d837700ae0e8c93f822b08ee110454544779f52263454a43a3892e04f403d812300ae147c23b90bd094e0e8c40044a79f5209ac1b38333168a0ba409886c104624d5223bca9b088313e44a743a39b560cf61b6812f04d909ee673827b1591043627c810d1b2d09c618a942683f332946ea86011b75065e29d87f102db07ec6d5412b96061bdc5a2412380f607e403d80570246525417841238b9a04ac091875d09f21c5c39d92830762147c85f8bc9087e24fa095c05702461734066412380ae04ac2e6812309f201ec1e1816d032e2d844a78b74832f13e40868b7b087e2de20b6c4f90a3e42fc2a080310ff64a0c9a74119832e0462091c0570256048c15882f08257087c17841238b9a01ec1e1805715122a4c5428a8b153a2a1c987834503e209ac1b386c11e1904663df8644819b2a7c3788a9c8157129c047c10702162bf203ec1970c8901ee83980578302023c06685550caa0d6c03d851f00c6015c01087ab1efe0404309812f11b201f46ef82ed0d8d01f627988c080af03341ad807d1efe040403d808f0156046402b816c82330bac7f040ab86b63dfc08080630a3e026c02bd45300ae4d6204dc16d0ec6342a03ec0cd00f6018c04794530aaa164c32a835b0a32125ca46866301361e2403e933f0cd219ac05c886f0202220c08c935302da156c16f832505f61f4a03ec0630f120d8ca4694530bca155432a849726b204f40b682e704d604d408c881f0bc6) (ReplayFast.packedGroup 6 0x238c6a2931519f2071c98840cf8aea069c68582d515be141c0678d4505b2116c22580eb1a5234d429781d71aa64c5467c93110e921cf437f80c7180e0404195848d091e17a42cc897d02ca088a0ebc575019e351416c844b08b615d428381a71a161bcc0868d50819f15d428382d515be069c68583630a5604bc1e687490e961cf438780cf1aa61be460386ff1a52112c2a68d3509ba346c37983bf1aa2127433784c70f3a075a067c1a71a160d8c2ba83cd0e9a1c4429a854d0896346c6948d350aa2033c30b946b18fd1be644b86f31aa1003e0078ff88c5f003c31746f7801e1db2184c00f0611004600780108deb003c55f46f1801e473a377c00f0ddd1b9e00787308db3003c6ce46cd801e2fc2365c00f19c51b1e0078e828d77003c71646b5801e1bea353c00f0df11a860078c908d3f003c5774697801e33da348c00f1afd1a2e0078d708cff003c6b04671801e369a335c00f1b5119a60078e0e8ccb003c71b4653801e3652327c00f1bb918ee0078cd08c67003c7384629801e3172312c00f1cad186e0078e168c2b003c6f24609801e39e2302c00f1cf518060078dee8bef003c6e345f5801e36e22f8c00f1bd9175e0078c048b93003c69345a1801e34f22c9c00f1a8515e60078d088aeb003c6a5455b801e35322a0c00f1a9d14ee0078c168a4b003c6334523801e3132290c00f1889147e0078c288a33003c6324515801e315a287c00f17a113e60078b8089ef003c5b744f3801e2d6a270c00f1721135e0078bda899f003c55944c9801e2c7225bc00f15b912c60078bdc894f003c5e544a1801e2a6224fc00f177112660078bd8890f003c5d74445801e111223bc00f1cbd11b60078b2888cf003c7274465801e362a22cc00f1ba511460078bc28883003c65f443f801e2b1a210c00f19b110460078ce0881b003c664440b801e328a1fec00f1c890fc60078b4087db003c73743e9801e36921d5c00f1a650e8e0078e1e8743003c6f8439b801e3a121c9c00f1c8d0dbe0078e868687003c6724311801e31a2186c00f1c410bc60078d1885cf003c65842d5801e060c6a541c78a5e34d20d3c00f030e352a0d2c2d5200e069c070835706960c540f992a10c36070c1bc85e1038e06944b282e3076e0894345919b21ea1ac435581e90c2a124400c82e711720e4c5918af90de62c82173ce011b621bcc6ff41a5a00e0b540d381a505c608920e3c0e70c35069e16a8379200e069c0e3862509ad069e2fe81a680df388c0378dba85ab037c30d40e183e64334952409d801e37bc04e80e1097e37a2070c2e71aca0da424b82d50a5602746de83cd0e961c3c7ac80e085cf36f47ac800f1bde14ac04e84471bee04bc45580e1801e37bc24e84550982378204ecdf3001e37bc0708dcb1d5e37dc1b8809d1bd2375c2938dbd077e060c58283cd025e1d2c3878197093a12846f084c70d021a0ca508d650f963432070c00f1bde113c04e8de91b7a375c1df843b019e0d0c653409d801e37bc2998dbd03062c1417382f11bc20424070830d1b960e7c84f91230142027408f820906224c5ca0384b1259e12ca188c27d1b7a37846e5839f009647040cd87570ef2099c900430d801e24146f741618a1223fa070c00f1bde060c1788dbd01d60584284800f01c237ba0b0cde1160a02540b087410f8a372c1fe8dd685e3003c1788dee85cf003c6f782e71bc20bc628387b71be50b9e0078def0a660b9c2a6846727fe03ac205813f044a30b2173c00f1bde142428392fa85c7162c8e842d38d961b34028428b8f82334a13dcc85193a2af43fc8c9e84a30ce42438eee83f307e40fe42458a1618a20fec37d0f2507e6440946a83930c4c8a141978a4e11541df849c82df20ec106820f211104ae2c881e90b9d048e0078c911b16085c60b410d8cde484c14040cf8a564c3c1ef83bf0876034c96c40cd8bfe0e24465880517d9032e0078f148183003c5cf40bba6be0e6a04fc63d12c1026e347874280f7003c73040458db23292018c37b10c500862e6830a803b0b9c00e401f89a613747b687130919007619a8f44802f038c032400f802e00740108031008a007c060807b001e1e1a03dc017008a008400f807b001f1714007407b802e01140c083030062008400e83f10a4a513c39d92830af20c4434d83731f8e0b4c18a896b05ba0db47584045806201140608b8280af10ac7534045802e01141a79291030200c454d84f9020e518c39d92830af22e4a022c031003a1722018c5cd006100ee4b881d70cca127a018c021002e007c060801d292a1d7400b8021003e52540c0801d019a24fc491843f17921bc45e34021803a005c022803103fa0d3c0608d450042060428a8b3b0db6513c32a873f0f0a1ffc6cf8fc717a500c600e80170062525401040318b9a011400e8bd70de22f5200ec01d002e06047d98045167603046a2944f0e764a0c0188cdb0a4a4c446cf829117a500c602280171f6600740c08b3b289e1cec941930f1cb1007600b801d03020ddc7d980450e3e4c1c29283c30b9a2dfc54b8bd509722e3a00ec499002f00c400b807b003a03043d9401d80f6005c37a8031003a026c732401d802e00c403d82ed0076015c13184650dea0074122944f0e761cf494187a3060e33a493c840d024e1a846d6409b8a42005c018807b05da00ec02b826308ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4adc1c8839b03020fc426787490e7a122477080d107d9133e1d88f55126e1822166c18103960fc4143873b25060b3223ec0110fe1118e297847686df0bec24c42f783020fc214cc12f1781084e096812f1af9072e0c3807c836f0b4c36e407d83961a0439782f706de060434786990d361f8c0db85410b26175c2b48371025e0ec4292874f1e0e01f20dbc1cb03020bdc0db8213094212c434d829886df06dc24c42f78d2a072a0dbc2f70386072c397837507163ddc18a831708fa0f1c07181ed0b2206dc34d802e8533143c28284ce8427004426b81c31d421dcc1b741cd8a1600420e5c2f90396061c10987a70931072e0c3801104261ed40e681cb0f4e0de40c0872f1eee1ba41c5831506660c5c16e8299024e039c32285e508c601f423086550e6e156c25b85410a0a1d1c7aa473780221cda231c4630a4a1cde26b84a10962041c4e383712949084e1bc81810e5e0e2c0c38315069e0b6c16e81c30496084a292c4b70b9215043ed86fe88c7149414e85d706224b741b8826c82df05bc7a04213824e135c25084f9050e1cec9418f550962084c24c446188c2118c09d4731832e2d742f38bde85770de4a0f4247848e4d2a147c46b051e082c15d4395a5161f72055c39510bd023e055808f15a10e561ca804d250d122e067810709151c766b98b111b7638441af82508e2b461490f814920a91c4e90b921d07ae410a37dc2eb05da1a5a37cc5c10b8e0b4a363c1090b41032e065851e82ab0d44112815504411aa629984bf11e11a1622d82a28bf736dc57b852b025e52922ddc45511b906a61a882730cce0aaa02ac055085242cc1ec81a88b3b0d8c19c83850f421e8c941873d1dde334c9878e5087fb2dc45e2861d17c10f9e7b88418808b01146fa4229805e0b820facb9705d62e2a0dec1bd0d7d02b61b1836d0815024e0fa80ad01260f9c4b1419787fa04340c38dc8821b04341fe85bb07fa12fc2608e3f1c7223ac471410d8b3a392c717852d06ca065c71f810d1c7208a458f8eef0e764a0c987931102f633046c081270d363edc5dd422983060ff2086c59d1c9638bc1fe81971c7e116c283810d0451065e6fe852d07fa04bc47183bf0e961bcc3878e49032e12742858e3908a604322cec3fd0b3a17ec71c86198a6a0544349871c8bf70ff42dd859d28fa3304777873b25064c3c71745bb83062c7a2cece3f07fa111c6c08131027a37f426688cd1c5d08a63798e4883ef14d418f81f303ee08a43c944cd879616ec2db84188917033c0858b3487230044363433f84620072142c301288508ee33b92868457324c24a8ac882eb0044292415d82ba317c28c852b02ea0a741158c2b06c604bc471821d0e92033c39e922d1dde31ac62c86c10a0a529428386770202123c22984dd0f3215342258c4707be313a115c51902ea0874067834905fe08ac1ae838a845714640ba821d019e48b463582ff18be04bc14e815d0a5652940b2810118b20e4433b813d055e0a1415c415d98be14642608c5902ba0a740bac1830a310576295851902ba13fc10e80cf245a31ac0ba8c4e843b0a7419f821d097e130462f8c59025e167427f92930cb652841768b5d18d60d741158c2a843b0a742458c591eea1cec941821d18be4da41d88c19088e31b210ecf750e760cfc299823b024e04b460c869b0966114c2668c6b0cb60872266c533067e3dd439d823b024e04b460c869b0966114c45e93b711ea1afc17d8159271508ee9418f5518da111ca3e8c1917e609ac1749311099a08ea245c29d020e09f430c8c5f091631b41b885310bf652944728c6a8bf7049c09688790d363062245c45b0a66141c349815104ae1aa440d85b70642122c2ef85fa8c330a74083852b0c3231b4223876318311866097852b053a041c1b883b1294a1d2c63584ad24fe086461544cf86e2528222ec44f18550a7614e8ab4803b04b400e86850c310a7614e86f9154e133c25f84c115622aa45578aad025e1bec471429d8df22a9c2678713155e141c3db8ab1025e238c227874b27961e3455c8715245a117414e8aa30d021ea455247138e261be45538363099e1edc2858ab726fe1b043798ab911464c543f28aa1154a2a8c096826b05d608c430c47138df22a9c2678ab10a5604bc22a844f0e262ae438a922d07f62a8a38ac6f3156d1c4e26789dd1d5e097c5508aab155a031455b46fba60a065a37cc187099d17a65f985e719810ae615c916e8a2f4b4c28b457598da24447254551956a4f0c58f44d184d6041c7ff42c389a20eaa0dac2e5030e3bec1a48317058606d406488b3091a0ba4268c0d30f59123606986a0836b0b9477d8349030e0b0c0da8181091a0ba434f86711f660a1c29786f5113e1cea246c2e51df60d240c383318b9a13e2161c46505d20eaa03ec44d00f906ae1a88331058606ac05a848c898f254c2f6448d862a3b6216acee107e10b36208930f08ed088e333893b04e60c4c2e6842483af02f4301844d0839071e08082cc834f060c58141658a5604bc3b440cf85aa2b7c0d38d0b06c615d406781651a8a0f343a4873d1dde130469f41658aea12fc067c575034e342c16a8adf019e34fc27f8eef0e761d1494188e31a8a14cc0b28d530d8614c47aa8eb9024e33e434d84b3117a114c2a684d108964fac6944165834e342c16a8adf019e34fc777873b2506) (q (ReplayFast.packedGroup 6 0x43b208dc1ab0dbe43ec1ca815880ef046c2fc85ef08060044285815f0b821adc35e829f0db609dc18982db05ba01dc23041598a0605e40ac8f550e921cf4a0b80c7169d05e646c84010a6214ac6a4415f82360044227850b0a9a13742cd85c1053d05665c382ed1749046e00880170c8a142c41b92bb0d721aac18a8313062e52fc0bc4017802e0042066c0c105da13e2007c00f0d8e12da00bc5cd0c7a20dc0af86b90422142c95d8313062a1aac0bc85c102b2198c02885d103f60eb42a680cd25f616141a686a9272a48b4a12907104be185c367811f027a24f408d816b1172005c13a812f025a0a646af8c151fb2323a13ad0f10b0243a208dd4250235084631e86b7106d046e5d68b6517562ed45a8811b04b604549578b94840b2edc5df8b6716a610d45cb41fb889e00420f9c8370021057e33688c2814b111c08a8361045a14d40d58099252a057c17580a504b6388c5d88c390d8204b4118826904d6033c18081a306a21c240d682a90cee25440808e11016a3b5c0b2940700fe386414d943e814b02640af92950356111c08a83610a6a02943d1873d03e6255c30c80ed027a065c108936c83e70454175837f0e39057e284844b279502961758384813306ac12f80a502be112c04c8447022a0d9c91682eb03e62fec1c38d1083e7142c2238115038a20dc36d83130dda1e4c12b863f0d0238640ae825b0f75071632a866f040a02fc2818dfa82bf06ac04c8447022a48b4a129439285a195406780bf1c21026604c815f183e50946dd415f888e045404c922d19fe09ac1b3850b03e2132c3ff8655106e1b6c376863f1b75029604c80a5193227746dd40a5835648b412f8447022a0d7c22780e719660df447c947d03fa0c5c87d8681049e06e4052878f0e9e057c1e68d1683572c442e68a8e829b0d4414241159ae61a2c0a68d6f0a66113c0d58d57022a12fc3db82b31aee135420c88f311790536345818315ca113c0d58d5706c605346ba81651ada141c08a84c1279635da0a6c14d1ae6071438f8d68838b1a2c0a68d7313ba321ca128c0f03062b942348d6a829b06ac6ab814d1aed06ae0c3868a83230f7c34e414d822a35cc227868a822b1a2c0a68cef245a04520a6c68b0de635cc6ba83ad0d5235b41fd8d6e822b1bcc6ba40e1876e4cbc1da40d78d820f7c3cd864a815f50340e44093832202bc06b837d04ea1b2408a84a5258a18b430581f3049e0d44049814d038a2a6c0d582750d920df408a84a503e6093c06b80af06a20644049814d038a2f1c0d582750d920df408a84a503e6035c05783510322024c0a682bb258a038404a8d8d064e1cec941947d103e39620d5c1ab030e09d4364837d022a12940f980d7015e0d440c88093029a0aec96280e1012a14bc13f83270e764a0c98881fa84ff09d4364837d022a12940f9824f01ae02bc1a88191012605340e28bbd01ae06ac0c3809d0a5e0df40f982750d92045425280af06a20644049814d05764b14070809507de1cec94193111b5506ae0c880d0829b05340d5427d86760d1428f42738b920eac0f287ac848f07cc07380eb0582072412742158b8e157448f4119927604620afc33905d60d7c083826b058e1e2c3c6873d0f061e940af856f09a224741c24205a18a1ffa100c0d10022173426b4111802213c2068c39101a20fa4096836902220854100847683df0da43ca81ef1f550806297826d05ed04461c886c1042a09f40088247082217c419a80d107d20d7c174826b025a11f41be84770a5e06c40bd826d0d0251f43a4874b07e2524c3758609027a1c143c684dd09a6195c1fd81ef058e0fb40dc857b049e044443784930a324d442a98201040a453a123c5f1042a0cd406883e906be0ba4135801d04621b041c84215819e085424c80d107d20da40c083f1048e0d241c882fd07160c741bb839b0a6252943e081010b860fb2123c0d1025a0fa210ac0cf042a00441c885f1048e18243f880d107d204c4175829104d20c74139827f059a146414b80d107d20bac2ca8411042e11da166c0d107d217c417582470c1200443f8829104d20c7413f8325062a04c4166830684ff03441f4827f0dd10c1e192801109320ea416ad1d1017a4a82166c3910b2e2f9405c810112960fc2148c0110fe20a441be893b05aa16540d682cc85ab00442f882470c121fc406883e906be524c34081bb03122dac1f642cd80220e442f882470c121fc4148837d127603441f4813105d6165414bc675052e04f48b886d122e50a462f882470c120a443d0928311c50a4620880d107d2091c3048131072217c417583070932146438483510346195433b82a907da040427e85592905091e2f880d107d20bac008847d048e51f424c82570a72104418e831f060e14640d681a3254249f405e91d0848f03441f487a12506118c9884215819e0c0424c4207906a1dac1a286d51d160852068c0d1072200440678207059a1fc2103c0d10722033c98a86090a56081c0e5818108220cf41f84207a62a03442f89359040e11dc06880cf05da12641488411042e146405c83570b8a18d2103c5f106c618241c880cf07e21414a5040d186de09bc008839101a217c43f893591e321b241bd88510e4e1a5423b86170b72138c28e875b1276049c1b1851902f63f643a484110e7a091c2ca820706a62ea408082d481a3) (ReplayFast.packedGroup 6 0x74e00881d30d7250b20e9c011245a225c0c1811f04c607341ac92bb0d5250b497482450b8a061c0e985b10d5616cc03781fb1f0e03a4110934b027a07d20fdc16b1171074ea0e841507763b9c0058009286603ba0ddc12f1bcd06b60a38149203506ae0d1831d063e0f3c0d682d482f3072c0bc418b877e01ba0c2c21b097105e69ac877313163bda0a2d04122d6051488a416583a60594845820d21450596105820f238d057e38b81071de10456389948f207e0f6490a410d8c8e434a05fc011049902661cf806e80fb09ac1b182ed066a0cfa037c06f00fa17d404c8dbf017e36dc08684bb0c310436037807d0bea02646df8447022a36d40c281ab021a36f43e0852f1b6502fe037807d013236fc2fa8447022a01f4037810d1b7a0da405f40e588f2205a04cc06f00fa039408a836b02be36dc3418099037636d204cc07d00de057c6db80e5022a0dac04c8dbd017f02fc6dd415f80de01f42fa815f0a0e1edc6dd415f80fa01bc6da853101ca04540c281ab021a1f046de410d80fa01bc13a40e580fa01bc2fa80e504ee36f204cc06f00fa02642fa40e580fa01bc1b885310bea06140d58dbb089e02fc6db869b097e01dc16c81270ed236d205fc497030a06ac282806f00fa17d422785fb294205940808cff02f236d2045c1a3295d01f60c381850356022c178801107460a1c39d9283017e01f408a8fb3103e186a03ec0bf01160bc40c281ab00220e8c143873b250601f498a82e7269e186a05fc08b05e206140d5801107460a1c39d92830a0a0c3405f811506e60be49488371062a52847aa818b0c3502fe00883a3061a022c1788185035602963728286811706140d58349109a0454100812d06d24c74186853105fe4c1c3e094a5063a3d44334406f80de084405f808b02be243c712408b842202fc260850701164f2c2278183014a32ca05fc0bf0116084408681fb1966039470c84bf03060292072c211030602fc08681fb1c220844223811503560ce407241fb81160844223928b022a005c227818303564a540fd82eb04a20a5470641fb8a6a12fc0e2c11b04090436037810d1c4905362f986230c8902fe03781c5017e04362e68bb4817f08440e2810d017e022c29a8183088e255c0d59295022a053465a8cad092a039463a87e5195d05361088447022a04340e28183252a06ac05f853512ae096c0a681fb186a12540728bfb0fca30da0a6c211030606ac04584472516045494a853512ae0bac13f84bf21f608547098bab1c1a14ac40c86c104da252c1178d15020209a40a6427f8422111c08a853512ae046c10282150b9a2eaa10ac0e51dde1cec941930f1c09081634988fb0965071608680bf00de08447128e230a6a0cec4ab81831c2206ac108806f1c4a111c08a808b1966039470c84bf01490436045806f0422005c9168cb31c4a033c12d84471872060c1318115285a07140d540bf8422113c0378e250306022c6598211089e152c052408b8422060c102821113ba381c0d58215040a08444ee810d0896022c05081968117084410a844b035608144ee808b0a06065a045c1ab0a5e0434a18873b2506212406487410f8a084410a844b04fe10e4102837d13ba14d471181970a1623e41aa83df07fe4b543758317019e17942da862d0dae022c5d886551c220f1c05f811484ff085421c8211040a277408685050896065c70385e70dfe028493542158422060c0d58211040a277429a810d066e51f422389571c3204540728e10840b08140378e24840b01bc10280171c4d08160378e25040a0844037887f02bd08160378e01021a06140d586ff0e821f142f380a11db61d140378e250a0a08440af8533089e255c70a8e0b0a5e0f7ca4484e6830b060c108410d80de043461e821100de057c29984bf1c4a113c10a811b0ad61a348da81850965043610889dd18720df410885350dd61a044ee809328fa111c68d8e190bc60452037c06f002e01bc37985cd176501be370827f042201bc225810c80df1b84108837f00de1aa49168e191a360264102427f86fe01ba108c0d10b9a121a086c01706fe0264108818304fe04341fd8e18821b0dfc2998099097e005c36181ab04fe043477785310e761d147039283078a3d5475c8453024e50f408a427f802e384213bc18704eb005c6dd4211a45a005c0674099a45a005c06780171b761304a4680990a7a057c0d587ab06660c54a1c866f245a005c1b282ed1c320574a50829508e2140c5d8825b022a0434659844b116a466a102c3fb1c2107ee61c80171875057e0fd815f035507ee0fd8e27002e38920fdc30d03f6061c6df41fb9c3a0c34712844f0a0a0c341b1852b025e0594a5094a51c2a347c08081798a0e130408d840e82bf060c186415987660ee41878442823713549ed40778a66115a00bc0770d9e0804916811b030e1734182844f03061aa409e80170c8a17e42ff83ad0766047c0af817902b203a415c411b8d7a1b3c100850b059e1b3c03b8201245a13041ad811f069e113c354813d284a171c2e686b707120ecc08d942303eb057c0acc16b02b205e6097812d171d057e10981f502d6439a08dc6cf00ee080435b85c10b9a0c4c00b8317124213042e38389076648b4a1286ed069e0d6c22786a925c2081408f811b02d604f445c80e901c6056414c843b224e0e5c899415993ea))) (q (ReplayFast.packedGroup 6 0xba42bc42a18de619aa14fc533097e483a14dc3d124cd0a661449134852f15cc1d3429597120ba45bb4291a0a208cc82d428ba486495c11d9064850b4164119906284ff373c04c8dc084ef020c4a942758a6620820b4c1690411098e00483b8847b1adc21241358a5e115409a818b11fa24520d4c70d11de4bd437a810b821606a411c823522ad06a685a8237217504860968d62821745448b2823d216d03e620780ce8123042c6f3408b85fe4c1c0c0834b063e022c3f185cd0122061c100835d063a04840d4866b0d3e14c413a80f902020884a5294110dea175435f41a985fe4c1c0c0834b063e022c2e68091030e080418e835d024204b42e68275020203e411094110d7e17542b494a5094103e63aa81a9123102460c3820102421f8c0e4809509c2128425886e5064d022e1a59307063e4fc40c3820103020bfc18e835d06460c8400b87e31e16022c28d8277039203e407586450d6e185c156827f01220404a038ee109de1cec28e928302fa4c44246846481170d2c98381870402060418e82ff02421f8c7858677097a022c15686f502021284770873b25063d54131427f899211b421f862f032109de35b86b10b820ab47ab8565280e2a4213ac2ad0cce2462139c347068a0a7212bc2570181098e302934f0685095e14a850e818b1154062845884a34d1c9e542458142179c1ff40e180860382120d25d24ca08cc92440af863e0c4c057406f87b601ba11fc3d900dd08ee1eb806e84670f540374231878201ba117c351117d01561ec80548457117428f40c58a5e0312091c5ab0245022e17e808a8423007426642058c7a0b8a0fbd1df0fb907962c7932a838b48b400841bd86d208ca0a8c37d0ad9048e033857f0381047617682eb16e9042e4198e7c81ef212c66e40938b1e05fa00ac01501ed008e00e8b3b1b3e008c6f3401d803a060c00e84bf0a6e07147d9801d28fa113c085844b087212fc30c8447012614dc349811d019e065c0f28cd319ce08ac652411d9f6600742278447165637540118d8c8217007412b831302a212fc285825f257650ac33680830896524200ed47d0402042c19d8093003a1eb420682ed0a5e4c5448186a10c7609ac988865b2499007600e810b0d82024c29b869301a24c5412b89030562048c98787490e7a20d408e85c904e605d621d806e823b1b0403e82870ca61a7c3ea80b90239048e1d5807d08c9042e7d9840b1f66024c2bc83410a6e3c64481867f08b2193c32d826b05d204b4085919704b1007600880930a6e3ecc00e86010816147c2bc86c104fa07c478c89030cfe193c13590c90cb6042c17490e0803b024c0fb801d02ea175c360807d262a14ea00ec1f7012600449ae8363037a081409181f104b6024c00e82c3047d007612d801c8247024c98a869705da048a102c1f104b6004404986930ab600741768f9d0ce21e843d1837b0d4a0bec3b786171f06090438241f7812600449ae83630d961b343d686c1262a240c37886a1081a18ec297865b04d64c4408587490b5e19f20ded31501263ecc27c80c109c213dc0d1801c81271f9404941b183460e143d092830246069c0d5cb6d0819069e987845083470c2427940938126034208ec5e50391006e061801b023905b61029222812714dc3498447097e024c0b6879f0a9905b634984bf01261f940a885ad04ae0c4c18e816d27ae173c35f82a70cee51f4223818301da244c1048193928e07b20b6c1510b5a1f94a3e83011019024e3f28257063a0c4c0a880930b5a173c33a819281271f940688fb3245a111c0b680d1097e1a4c18086bf0cee3ecc91680931be6377c6ea852f0f82069a049c0d104ae51f40a88301245a0bac01181ab03060a7456482171655008e0688535025a0ad40d181bd045a51f40fe813d0d0206c4067922d0126008c0ae895701d6112c0cb861101421cc484141b1825a06c20dec1a301a214d4175812d03ee3bbc5b88bcd042213044ab8083037a2f7c14380ce83ef04b41b4873b250640040bb41bd81a207dc0de8f89179906f61a88677089603ac0de82a10441068e06885350462068c26089570872112c0758619032e08ec067922d060219dc4a4822e8477140c0688535025a0da416494a10d02336c0f28e58846303440fe803903f106c621e84c50361068e175859d06720bac09683690476334c10880831ce61b0403e8231019e09a4180835103460aa408094a50a5e394211dc2eb025a3e22011cb7106720344096947d03fa1a045e28bd3179a14bc011422f842204b415a8ce7045e339c06885350982255c30c844b19b604f430885e900de133466583bf230d08be145852f1995084606882eb025a084412d815d097e18647c48c5884230ce41758369003a3e7414a8251019e1e843d192830e7a4c4498784c502c6040472880d104763962106c20d0b0608d413087770eea1e4431c86c481eb03d409c869b26a5035e22a80d683a7521c27741ad842206b415c415b8c1e15c42ed84a2810b0e0c0a390208107074c076815a804b02140418024839b1294129415b8022074c2a583590f5608bc00881d3030650940e6835901ce4aec3038245245a047c2e285ad0b660f9c0ad825307f908be0e683591f5d08560068015010d084642e82b8840b259c82e4115822a01ba0fdc12f0731006e00d801501b507d60e683590db5) (q (ReplayFast.packedGroup 6 0x7c21c84590a3e17dc28085e707be14bc08c840b015e03741509311025a1d243a587c3106a1e6425694290c96114c1ce82bb0caa144c7a78493054e4a3a08cc4590a5e17dc1ef822d01a64c3c08c874d003a1c4415986148103113c09a844d010205cc0be81f1045a05bc227843906da059c4268151136e0a1c7df86ba82cf11940b38690810305f40b9808102de113c2268367138e04b40c081d70f8212e498894a50a4a1d240808349260e0bfc39e831d0dfe0ab433b866482fb05cc040816f089e113421c8185032210340be8440832305cc0b7844f089a10e406e81810d2211940b381d682fb0f7c0be4185938e06440c283df081a060478581d709720eaa0c8c17d030b11040c08f0b03ae12e42e4417d82ae04d20b9c08102de113c226801f08721484291831107be14b418c86cd01ba0604785853b03ae12e42eb4081889e06040eb80af02de113400f843901021b34206844102cf0f7c0ab408187861134227801f087205cc29085230a760f7c0698191025a185c040930902cd05ce227818103ae11341b683c302de24c400f82730d8210e40f8817302fa055c28683df075505f62e490c30d2105ce227818103ae05bc226843914a6127c0ab83df08a105be227820082cf062c31441358302075a06ec1cb015e113c08840af8c86113c00f80e701d622cc31582530b9a0c5c31580af1df61acc06e40af8c5600c40c488cf02e6033418281af02de13ca00fc0eb015e08940b3801f0b9a113c0be927111ee002409a417d9026062209acf9305ea04d2057c0e701d6059c00f85cd089e004431f85fd0be6093401894450cf607440e78009015e0e940c44167803e173407580e702ce4ad431f934882cf1f8c93841518b920eac16183df06da14bc0be869d0e9a1874388854108664c540c58592803f113c2e6844d093e11441ef824709ee10e4321864102a200c407580e7039208940d492d50d62137426982a3003d054618c84b0826b09bc19586430b661be40e48ba710c61f3a08cc40b074211640b385f6822f18cc04c839281af035c37982ed0ab5035e1768540818313fc08484550a5204bc1d887490e961f5c256870f08de053c11d849c815b17ac39480a680c71504379857880b345841c1916e80630164010844d00621c0c0cf801d0a22130c37a813d22c245bc8bc8383057500c6010844d00b20804360801d05fe0c04060850f05de129a010c0590042035c01882230c8a189c3df403180b20bfc010820100c609cc172811700b2007408c80ad060206c4018411981ae0af2031c0d7057a060408b8059003a0c043d78062822f144402c40d780b2144402c85cd263a007409e8063018b05442ee856680c7008400e86f50182068c261916080b3008410080c50302007406b945126b2185c02c81170a2a168423380630c75045e08c82ed07f6045c31482170c4904662eb83ab0f5a0a5412140598c9e18542bc8459081604bc27e865b234e016412c40d7818a0604153801d027a1bd401082010d9e173418291590182068c10f80d6822f10841fd863a818b007408b8189001e047c18180c4822f06241e1811705ca00741bf811f001e080437086f5027a439435388470efe46ac37a800f03ae04643d6821b06da236208cc18509c1045e08f800f003a03161e186f5027a06d48734021803a080436085bd0232045c09a80210dea03140e34135826a102a062c3210c2a03142fb43218d82173428782ef88a220b424f41c78b9a129a09ac4210c761104416840c822f008400e86f504020ddc0c09307036a075c007894a81730534043c9a9123d00c633f864f0c2a116409a840a804300c410086c1003a16f478c80210fc6046422c84d30a3a062432786150af217dc1ef886f09fa196c0e3403186fe062408b80211e32134c4378883228e036c00e935305de4d6431180b90c82171c0778051007e021c17d8030852b1eb412d85d681af13e424f8451094e135c279850f0a4e13ec32d80d6823b047414a430d861a0c821a5cb5301322d5a150c2a10cfd0d1628491b8868303b4211831fa4c249141199258807316b42e7927300720c7a0efc1df28250cfe80991150476444a17bc2f720c10cce19991fe867b1b4404e433ba08a486411d921e866f492492e823b20d508de2e982370b4a1882033c06707910cd691d905d0476493a190c32124790bde17b923e85630ac49024333a07208ec9014321a4a208ec82f431f883207f42b0430fa5a240c2186c30d046608fc826430da46a01bc82b43099bb6027432d8d06860f04b46af42fd97ae1bcc5ea42f7847601bc92942e785ce419a118d185231e08fc814405584620152178c6bd08e90ba624b919120ce49843ac82e7847e496214ec371160609b4067428388aa0dc4361812f0a560ec446c87490e961f5c256870f029e127411d846f08e613fc14e8ad105062af2171c23b23050a0e14191a2850b0a1492a90630476490216ac1971cc6179c62742cfa0ce491411d9258850b0a1491b823f209d0a160378284859b411c912823f24410b2618992ee858f16241058032858305d40c842bb8c9e02642fb42b983460302159c18b086504663f68118848b173406841d781a2173425041578a061bfc92f8244826b034c09a411983ae19640ab844d0b9a04647b642b1a07608ec90042a986264e92153c6fb0cfe) (ReplayFast.packedGroup 6 0x1002029c10f003e065c07584b526da41f43f48053220a44e443880a1020505562e58197290a055417d86b9060207840f381f7027a033c0bf809303e221c420b839882ff05fc867925b1996062c66d417f83f60a4a0aac15502fe0edc01781ac82ab07c41588211008902960aa82030b960294087801101da039c12981e10386081c158821187060cea103c17f076e4d8c0d64203803e027c08780c5818a173c2c681f311410556073810f003e065c04f80211606140c6ea852f014a03ac12992f90406172c0f081c31ac64c443a4873d0dfe1c5c11580cf010625440aa82a5045d080e00f809f1baa043c0cb80eb018a173c112858d045607cc05081650e3642ac217907483e3496c0f8924680670fcc01942018e0224e20fec42b0316493a0fcc0d10836137c08641ef866a07bc825823320a907c611d906883df0cd411f806f246507ae369829883b3108c8f441d783aa44bc144922283a304dc0a641cf826e046c25741a788b6069a0e5c137015e053497d41c7a44648640379044836b06d46ef41b7a43e488c1199218836b02640cb41b1a40a48241199200835f075411991c4801f0d1400740398072003a0b0c161001d0386070800e8357094400741a983d6003a0d3c7f5001d068e13a800e833f0a7c0074199a57a003a0cad42b001d046e08d800e82b3056400740ab8156003a03bc077001d0646108800e83130874007418787ce003a0c2c1f9001d060e0fe800e83031064007417da796003a0bcc793001d05d6757800e82e7111c007416f9036003a0b3c449001d054612f800e829b110c00741378a66003a09ac4c1001d046625f800e822f141c00741118a6a003a087c44b001d04362a6800e81bb152400740d78a8e003a069c545001d0346284800e819b065c0ba8dd4818b02e42f640bb81622d5205cc2771d3d02d62a1800e815f0b6400740a58b6202ea04fc187001d022e00785090b5a145a043c00f03062c0c98887490e7a0c9c04a8e9d1741018e1278255255615da023c04706521af435b82aa8043060c00740118a96003e0688011001e018c2e6801f015e00840a685c703b2021c7c58315063a0c9404f86e8810f171c05c4011801e018c00f80af004205342e381d9233e021a007c063022200442e68063001e0ae400e830b04021bbc13e8256802317340318011049a1734031801109ae09f400782b9003a018c2e680cd04ad018e00785cd00c605e400e818106ee080437a81d7260e13e410d826d09720db4350406380c617340458127025a263c270408b8b9a12c429883710022135c05a84e1014a060404582ff06924c1c0eb831d0f82109433b84a6814b173425883710a62029405ac5cd0022034c26b40638b9a004405a8063018a0db426b84e1025e15a4069c84d030213e413681d6818b003c2e684f680c7003c2e684f700c6003c2e682b524e204f409680b50b8e042c06484b1109e1d2c3c6870f0b3e065427c84a701160bfc1a493070cee0c7453240b58b9a143a031c5cd0c2e02d4062806305ca0bfc27084b10dee21042874063816a031409e86f50b9a007c031808b06924c1c18e823d021a52148c2918f046645e2031c18103ae173406280630401031605a800f0b9a0dcc17c884d0302075c062883f024e17340088331020e12c41b88569294a135a062c37325220be406286990302213441282b705ae005435881ac818b0c54138898b05b502d600785cd016a0dcc94882f90d360c5413882db026e209205ac63d01a6031400785cd0302022c0eb80b509c1034e00f85c10b8e17340628edf01160bfc1a4930700a20c74212823d021a1aac4ac9276818b06040eb82010b9a018a059c01f017e02cc24d809a801f007c00782bd018a3c2c05740c5803e003c15e80af001e173400f82bd03960296100818103ae018e27084b1014a13e2007c0dd05ca035c00f85cd018a02bc1ba85e50002003c31e87ef064a0c5c2e385c10d663e2c0db400f81ae007c2e680c5015e3c2c0c0800f03ae08042f28ee10e761d14941883d01a6018c06b801f0b9a03140578f0b0302003c0eb82011dc21cec94180d3068e0dd4360826b03dd037606b801f0b9a0314057837525b60c5c31e87ee81af072ca28811081a7150475c8696816b13cc06980b5034d034e0d58f5b088102d63a4873d0dfe127a020c041016a03ba065d03b047e481205fc5c70b8209742ae810f09e902be12280be810303a40cc407b84664092031c7d50ca500c630e82c0803f113c00f80810311007e227816f003e020413e86c10022113408c86f300c60d8401880cb072601ec0f8825b042e179c280930f09d20b9406b874904d20d4c10340318232018c2278031003a3d3c057930f269e1892057c44f089a007c3a692830e221e8406980af0a460cbc1d540af87be02ba069c521065e1722057c0d30a5e00740b786c1089e007c21c869d0866185c0c593590c52164c1fc86d880c70464226816f0d82113c00f843900c600c4057801d0a263d3c3668363081a110410d84210f5a14042f383df11c60bb43a493250f8620d43cc81012852192c229839d1d7d018e0b781190de61134227801f010209f4360801108720d8c06589c7072601ec1a185010bce0f7c06e82a105d64c443a492830f861e841ff94291f3a045c1018f4f0e0a09ac0314119889a02040b786c1089e)))) (q (q (ReplayFast.packedGroup 6 0x1f3440a82370c4240c41168838800f045c068940e800b0014001801301c6108c00c4005803a108c00e8023000e000c0d88005246610a42d587651e71001600181b1003a0014013812b004608cc0d7801f0c3d009e01180070372032400285b10b5a094c867842b1995008e00381b9019200140019209046a008c2d885ad249e094c09992628047000c904923b000a0074003812b03aa009c011924e804f108c00e40239d564f5200ec0c9003a000c0f780ef004602bc0b487e88047000c018401d800607bc2d8801d035a1acc03b83ca803b000c9f081ee800f000c00388c7000e00740378423061d007e2c4820b0065007600392d123cd001e002800303de06c400f800723ce4be42d981e30ebe47042f6803d063e067400e4007803e000c0f78005046647a497c85b303c61d7c2e785ed007a00fc2c68965083a0594003401f800607bc002923b23d64be42d981e30ebe06bc2e785ed007a00fc395858d12ca1074003c491069500160018045003e004c0748023000a01ac00c8007004e48ec8f585b303b6078c23f88f703be43fc755822902de02c41a540278006007c00980e900460064003801d0362009c91981d907e6076c16391c4804f000c00f801301d2008c00c8007003a001403581b1046610a48f385b303b6078c23f88f703be470410580ba8033435c86c823321b5001e001801301d2008c00e80190112001a00ed0a5213e08cc85040198026001401385cd05c1001e001801301d2008c0d880070aae153c2d585a5249e48cc850925b07e618f41a0820f0159001e001801301d2008c0d8823500be007c0038019246642841f986e7085618f41a0820f0e49006611984290eca427a003c003002603a401181b1046a493c00380f11edd001e001801301d2008c92790a5036208d402f800500d64a2409c8497056a048c0e0842f0ec2498c391863d0682006405340058006004c07480230362007c003923b214a436c8c7924f006a0224030800523d608d42d58129031e1c1c3b3812d0381001600180e9214a022401a807f03b61d7c0d78eab007e06348978005028e1c843a983e1014606841fb815e800f000c00980e9004606c400f801d21ae427c8bc9233011210a402591e700da076c0f188f70ebe47041168027007e063400380f32245012e2148061046a1ef406a81310e5a1ee4033401d8006004c07480230362007c11990d921424614044803507e6017400e9129007e1d7c8f4818f046a1b9c215863d0682029c39081290df9007600980e9004608cc85083f3006a007c86c80030362051c0db801d03b2076c35c91c5051e090200ec0f30112000c00980e9004606c400f818f046a001400387210856029c00e4013800607bc0099484808b000c0fc81d1000603a4018d48503dd008e001801f01de004c9e6401f8006038c0f7801300e9007631e83408027007c0018013004600c4359801c8063000c01840238b620b9435f83d3084600841728023035900c621181c68047082496f401f80061aac00ed3e100ed00563798bce8027000c05794848007043c00992fb01ba039c0698013002a03ac087801f003a166423d83b70016002497f8003090a177c32686c906460cb40318636803b007c008810f00264b9c022801501d6008c00e92ab0155008e112813f02b9004e008804500620054075810f003e004c01180390b5a172c0c292ad0d4603b401080e705620f1c1c1804b044a0724113404b8562172c0c2833b059e1ae418081f3066e033c2a885750da2062408381bd1b55008e00a801f0c6e004c02280eb007200740b9804b02ba03b401182cf03ce1e02025c01f002a18dc0b98039008a03ac11281e70045004e00a801f0026064431b4013803e005408791d300264bfc06e802100f24e5409b84d9252e4b442f083bd008a00c430b809f01d610e411682a90d124a940258001095200e44858209035a4db40f386b90602122c89e907f123a440a025c1970aa20b541ef852f08621f2439e8eef018e15f408081a6808b005408793bd021e00540418204806300c404f801f1baa043c0cb83df002a185c21c869d194a01142c78184808b00c400a810f003e4aac1d9804501724b4a022c10f00624b9c00f809f00422c0c0cb8dd507be03ac21c8225050208ac0ab809c8063027c00f8dd5021e065c1ef80150c2e10e434e8ca501ce008407680110a5e00c415880390b5a172c13281850ef637d495692d30fe61a8c16786b5078e179c6b181210456021c14e4031813e007c6ea810f032e0f7c00a861708721a7465280211606039c29780eb077a4b442db819108620aa496987c9254a1cf437f822a802b007c00a85b30022039c2e28253219e2dc200ac015022201a40c086b30d62008e010801d0322027c00f80ed027a008c38a812f031601646ea4015803e027c08780c501da172c052801f013e043c00880d30042039c06e815500a600c40d6804525a21fa40f682090d0a0052022c1a9276e4ff4a0382090096064a018c01f013e043c0cb812727c202840f882b1008a21c41b183810706140c018810102c61cec94181771eaa08e467440a18766081c22d819e8063043c00f8197034e0cfc08483dd19a600c473a4053803e043c04f80110042039c0aa85cb032e0b9435c86b30602078405580cf25f6047c2458053024e4f840f888710a06) (q (ReplayFast.packedGroup 6 0x448480c823b224d00d64c4823f028900c62029380805b01ec811400380060ccc016823300de40da016d035047e47f2014c021023d009e0138003003b0c34014802d27fe4bec9c183eb00920134018823f238e428c895920702ca0072018c003004e0c340169383009a44c402490a727fe075497d83eb0052482c3cb801d803a03ba016c135000900a6013800320be0b9c05a8003012e009c1868ebb20ae417c1738029004203bc806903d0902407401693ff270640bc061820b045a00c4125906f0c8a00ce21383dc806340cc9e38678805b000c013905f026a0b9a014c049228a4e0c0728406804f521408c8004804b046409a92e10796157c13140238006172c0cc84e507ca0f8c01280ff04f21c2a00fd1070466442200ec0c311d24f12009c28b052201bc11f9238801f062c5958e510b763752003c12d15d90016003800f0b5a00149948013000603440be92d303ca4ab4040401381a2000c31e810d01d22fb2007c005000e003c021875f0026007400f825319b6001c00280430ebe003c009801d003e094c9e6800303fa332a00fc0e3000d007600380e30039004e002800700861d7c07190cf000a001c00193290b9a1914936808d01d2038c00b809f01a205f4003800500861d7c129800f279a000c00f801303fa2fba00fc00300ae1df200ec007000a010c3af90ce801f001c09b8005001e000c0578007000a010c010801f077205042af801c803f116ca03401da54606a2007c16101c1001e0028003001e03bc02493830006003c0778005009245141f580070826007c0118029290a009c01685cd0b82046c27583830062238c0978fe10e9608c41748101095a2e9c24781530d72435400e8055244500c60018383023600ec0808fe0805b007ca4280050006003c0778049228a0ebc011800702fa00b42d68039255a18dc35183c7006100b60118003001e007ca428027005200140778049228a0ebc2098281017a025401081fd005a094c2d985cf038600c609e812f046100b621688e30e921cf41938673199900a604f80291baa008c001800f000a03bc003817d003e027c2c79485005a17140fe92ad0c6e1a8c0dd83c7027a08c2016c003001e027c01c81fd173100a60028003001e03bc2098281013e0274011800702fa025401085cd151a0c9c39d89431749008e0028003001e03bc2098281000e05f400f8049012a008404f9145290a02f40138023005237ac04e8aff0a620dc4193873b25063ae40bd8d5f037610dc05f4029803e000c00780ef000a104c140800702fa027c04885cd05f9008e04885cd004603dc6504023973a096c01140278006032c90440238b7e318200ed0d9240a471410691e8803339b43798e6a801f037c01080050006006482e930d20aa163c007802325f60ee400e804d20d2406c21381cb07b9008e007801f800602ba007c003001e0014049858f076e00bc0d683b3022e046c35c848e801f4c3400c80df0042027c002801d20aa000c82e9069084e0344064839d001e007c6ea8e5916561c642dd812f0e96394481484ad00e24d4c09d821908be03e200fd03b201605d40b386030026082c816804f0b9a5172009cc2318a21bcc629400f87d6000c0078012803b000c00e863d17da053200ec5ad01a200142c78003004605f420f83e30c6100669868021000a000c2c78019047e007400f91eb00e616cc2e781e1244605b40a58027225d007e06f8003003208fc00f8ea703aa001400e90a50052016c2c78021037216ac44c9267005a01c4018912f039e00bc09e9145056a0fac0df80a90ec100c60a0816f26a500b611889390b524f442c39264803f000c0028019047e482400e80df214a016c97392f901a247ac0169261083e007c5b483e301b24e4c931402d8006006411f8005003a4be48f593ff009e4b9c7f38feb00b610140d1802d02e20b2c22f8200805b000c90481111062498c76793ad03fe0e0c8ce81e72445007e00192f923d6001497380d1214a48242c79261083e003c5b483e301b6498c0c28f80803b006411f80df00b6007c04f85cd00060014016801d25cd00b6001823f24124294930820f00523fa4002858f044a07545a78583028608b4a2c91eb0b5600b4096807d05d6463c5a6922302b202bc3d7401f800642940149209000a072c31e9263003e3a9c76791eb00620784168865d24ce060414d86e317ad00c600181d524120014911838304ce1ddc97193f7033649949e881d6803f000c31e926324120014973804f0c0646740ee81e723d600cc91140198006037c002924f240a428400c82e7003e18f492d803103fe082c25591c480670e0c9d640319d9e47a40398fd310ae47142e688f7045a2474130925d0eee4f4435c92e3225200dc90f401f8006493c00c82e701be428490280050b1e008400f91c50416008c92d8ecf23d201cc2d985cf03c2487c38a814b2252009e0a0935301ea05ba011c0030b5a17644188051022205440b08562803f000c927801905ce001497393ff25f247a47e98fd5080a068c02792050006163c0d5883124b63b3c0ff945d2616079c33b871502261c0200cc0df2142000c92785e507ea00640cb801d81a22fb40864019a40a000c2f280df214200a4002858f02b2045c0868bed25ce45148e280c3045a050a009c00320ba40ec833906920aa174c2d18427088a) (ReplayFast.packedGroup 5 0xdc01dc11f003e08249e081e90b9a502c0bc8090806f0ce401b803b028e0e0c883403ba3c625541628d928073002408c8025026a076c0f191cd05e21f7c35680308033046409780350d621adc0068135007205cc1388195003202644158e408073084c04c812d1b2500960128114806f486c0a39124806b008409786b10d6e003404f8119026a0c1c57f8dc51bb60b7c1388099021206546f484890e7e06ec3ec85cd08e60c24a1d8945041223da018d117222608cc88a40279a1e04146f5401f826a07142aa811e802b162c26385cf03ea3a7a006c009013e046409a8011027a0ad400681150d6e1ac414280130c92007c0188035006e052c14690532092169c2358661103a4e8434386e305ee219c0f98027002a1b446f04035803e0024008800d0d6e0a1408a809f006a219c0f980270da2000e0018383013900d609a8119013e002409e8173001a004435b86b1003e00c40098285022a035c05a802100060e0c06680170df2191404e803501de1d541788b9b011e196c00586e31a1d00d62f28001027a00ac3808379071a03f40e94031805e00c2019c18b04fd007e08c802f026a007c018c021262d007e0048011001a17142e582d30b9a1adc1428115023204f406b80b5024e027c09a800f003e00c47fd815b03e500c6308802709061b441768df2803f002400785cd0d6e04540b9809f023204d40fa8091034a14ac309817b0e921f5c00f80258706000a00fc0cf1be60e3c6ef400f8d621adc17882f303ba0b22006c119027a049c07182292512197c07d800d03d20bc2006c0e9004200340f4807f02e6002404f81350d6e1ac40f185cd26260b6c9a5848b062608840a7801f032a1ccc39a80cd25061cf42168f551dc2237a006c01103d2046403286b70b9a00340674009826a002497d400d83d6203a005d01f226608fc8964009826a4e0c004800d001612049ff82f103ca1ac435b8011004a0e7404f81190072010c01080db030600c40f9800f0b9a02cc024400f8122122c097800f21d500c635881352706002c004804301b6060c04f80250022120401081e5007226249ff82f1023201140188033006a08fc0a5814921d500d601a901100760e0c0dd4035810a023a019c989006a05141668033202500c609a80312706002c004804301b6027c0128011090200840f2803927fe0bc435880d7016a00f437c85cd0b8209742778651007e0b7c024c11d02d600d480940458b5a4e42021c13503ca00449bc403f8f62092416e403d826a004400085e509da136c9c193e325f500b6016917705c6409a016c02d047e01bc8ba403ba1d608fc8074039823200bc09a9382806f))) (q (ReplayFast.packedGroup 4 0xdc13d8ca6803300a400c80230239006e16f809b10ed006601a8031025e1f7a00ac0e900030464a4286b70012027c09a802d050a00840128019003e047c04e86d1016a006c0198001002900ce18d804680370464a4280090d6e0a1404f8025003e0274368801d0b16001c0108135023e1ac40cc80ef09ca006c5488185052e003200cc115005a05240a38989202e08cc80a4015800e02dc004802500421adc14280d1013e04d400f9407013a13bc36884090039001e08c8006801b04bc0484007a90a002404f800d00221ac4003802d006a00dc0199181002a17340f182df22a60afc6b14015803200240068007006645d40c586b722fe004401a8037013e00e400a81f3067a45ea01cc6b10012460435b917f013e005c04e86d122f618f40c0917d0dc63762019c011001a00240038035006e006435886b7013e04d40198233231646340da8017013a1b448c3863d030246243718de301323732019c1350066460a01bc38322be4574119915a803300240068011000e00d401686b1013e046409a8021003200dc01c82eb07060b7c6c98d7d0132456a01bc0211b8a376c57f8099021243a201ad16d22d608cc8b440198232027c01086b10d6e04d401d40078d621adc008800d0012027c08c8135006a008400c812f004a01fc01c82df000e) (q (ReplayFast.packedGroup 3 0x1adc0038009013e04d40008021027a00bc0b99317001a08a408a82850026009400780170b8e1abc00181b30da20abc00e8b9b011e011401386e30015003e0048119290a00040068229004a04f40b98021013e04d46f38df5160603046ef400d800e008409a8001023200bc98b813d02e652143588009013e1734007808b0a7e00ac006802501de023c05e8de71bea0a0c6ef400d800e002408c928901d203f407d819907c60492000c0010232521435886b7000e002404f8135004200540cc841d09ca0f8c2c580e3003611fc00c81c515220974028860d0b8a16b40208215030e073400f800d0069007ea42800d0216) (ReplayFast.packedGroup 0 0x50d7a004408c94850d62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39385 : (runProg 6 (evenMask 217) (s39385,get4 s39385 0) p39385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h15 h20 h44 h56 h64 h72 h79 h80 h88 h100 h103 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s39385 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,Z6682,(R u1 Z4 1)⟩,⟨Z1096,Z4599,(R (R Z7645 u44 44) u88 88),Z1096⟩,⟨Z1949,Z5436,Z1949,Z1949⟩,⟨Z2775,(R Z5760 u100 100),Z2775,Z2775⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4167,Z6918,(R (R Z164 u8 8) u20 20)⟩,⟨Z1310,Z4731,Z1310,Z1310⟩,⟨Z2177,Z5519,Z2177,Z2177⟩,⟨Z2999,Z5862,Z2999,Z2999⟩⟩,⟨⟨Z459,(R Z4356 u56 56),(R Z7208 u44 44),Z459⟩,⟨(R u124 Z1454 124),Z5143,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2337 45),Z5599,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3319,Z6138,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4474 u100 100),Z7360,(R u80 (R u72 Z817 72) 80)⟩,⟨(R u64 Z1621 64),(R Z5347 u20 20),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u49 Z2528 49),(R Z5676 u56 56),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3563,(R Z6450 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3848,(R Z6767 u88 88),(R u65 Z31 65)⟩,⟨(R Z1142 u88 88),(R Z4631 u103 103),Z7701,(R Z1142 u88 88)⟩,⟨Z1975,Z5455,Z1975,Z1975⟩,⟨(R Z2810 u56 56),(R Z5782 u100 100),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z267,(R Z4257 u20 20),(R Z7002 u44 44),Z267⟩,⟨Z1347,Z5088,Z1347,Z1347⟩,⟨(R Z2214 u44 44),Z5536,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3042,(R Z5982 u88 88),Z3042,Z3042⟩⟩,⟨⟨(R Z509 u76 76),Z4388,Z7249,(R Z509 u76 76)⟩,⟨(R u93 Z1491 93),Z5163,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2384 45),(R Z5617 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3372,Z6200,Z3372,Z3372⟩⟩,⟨⟨Z908,(R Z4500 u56 56),Z7493,Z908⟩,⟨Z1727,(R (R Z5369 u20 20) u56 56),Z1727,Z1727⟩,⟨(R u49 Z2586 49),Z5696,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3614,Z6498,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,Z6830,(R u65 Z64 65)⟩,⟨Z1170,Z4667,Z7745,Z1170⟩,⟨Z2041,Z5474,Z2041,Z2041⟩,⟨(R u116 Z2872 116),Z5805,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z291,(R Z4296 u20 20),Z7084,Z291⟩,⟨Z1370,(R Z5107 u103 103),Z1370,Z1370⟩,⟨(R u124 Z2280 124),(R Z5555 u56 56),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6018,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4422,Z7307,(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1507 29),(R Z5183 u56 56),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5637,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3455,Z6258,Z3455,Z3455⟩⟩,⟨⟨Z962,Z4528,(R Z7524 u44 44),Z962⟩,⟨Z1773,(R (R Z5391 u20 20) u103 103),Z1773,Z1773⟩,⟨(R u124 (R u116 Z2659 116) 124),(R Z5717 u103 103),(R u124 (R u116 Z2659 116) 124),(R u124 (R u116 Z2659 116) 124)⟩,⟨Z3671,Z6552,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4144,Z6859,(R u1 Z101 1)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z4694 u56 56),(R Z7798 u44 44),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2121 109),Z5497,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2970 u60 60),(R Z5831 u103 103),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z383 72),Z4328,Z7165,(R u72 Z383 72)⟩,⟨Z1411,Z5126,Z1411,Z1411⟩,⟨(R u109 Z2320 109),(R Z5577 u56 56),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,Z6082,Z3211,Z3211⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4446,(R (R Z7336 u44 44) u88 88),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),(R Z5328 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z5658,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3500,(R Z6374 u44 44),Z3500,Z3500⟩⟩,⟨⟨(R u116 Z1024 116),(R (R Z4558 u100 100) u103 103),(R Z7576 u88 88),(R u116 Z1024 116)⟩,⟨Z1894,(R (R Z5414 u20 20) u56 56),Z1894,Z1894⟩,⟨(R u113 Z2720 113),Z5736,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3716,Z6592,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,Z6694,(R u65 Z19 65)⟩,⟨Z1102,(R Z4607 u56 56),(R (R Z7660 u44 44) u88 88),Z1102⟩,⟨Z1960,Z5441,Z1960,Z1960⟩,⟨Z2780,(R (R Z5766 u100 100) u103 103),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z195 1),(R Z4175 u56 56),Z6948,(R u1 Z195 1)⟩,⟨Z1321,(R Z5075 u20 20),Z1321,Z1321⟩,⟨Z2182,Z5523,Z2182,Z2182⟩,⟨(R Z3023 u60 60),(R Z5871 u56 56),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z472 12),Z4366,(R Z7229 u88 88),(R u12 Z472 12)⟩,⟨(R u29 Z1473 29),(R Z5148 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),Z5603,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3326,Z6154,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4480,Z7366,(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u80 Z1644 80),(R Z5352 u20 20),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2532 49),(R Z5681 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3572,(R Z6456 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3856,(R Z6772 u44 44),(R u1 Z36 1)⟩,⟨Z1146,(R Z4643 u103 103),(R Z7713 u44 44),Z1146⟩,⟨Z1984,Z5459,Z1984,Z1984⟩,⟨Z2820,(R Z5789 u103 103),Z2820,Z2820⟩⟩,⟨⟨(R Z273 u8 8),(R Z4264 u20 20),(R Z7017 u44 44),(R Z273 u8 8)⟩,⟨Z1354,(R Z5092 u100 100),Z1354,Z1354⟩,⟨Z2229,Z5541,Z2229,Z2229⟩,⟨Z3051,Z5990,Z3051,Z3051⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4395,(R Z7258 u44 44),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1495 93),(R Z5167 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),(R Z5621 u56 56),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3380,Z6214,Z3380,Z3380⟩⟩,⟨⟨Z923,Z4510,(R Z7503 u88 88),Z923⟩,⟨Z1735,(R (R (R Z5374 u20 20) u100 100) u103 103),Z1735,Z1735⟩,⟨(R u49 Z2590 49),Z5701,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3620,Z6514,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3923,Z6840,(R u65 Z68 65)⟩,⟨Z1191,Z4672,(R Z7751 u44 44),Z1191⟩,⟨Z2070,Z5479,Z2070,Z2070⟩,⟨(R u49 Z2895 49),(R Z5812 u56 56),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z300,(R Z4308 u20 20),Z7091,Z300⟩,⟨Z1383,(R Z5111 u56 56),Z1383,Z1383⟩,⟨(R u45 Z2299 45),(R Z5561 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6030,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z573 12),Z4427,Z7311,(R u12 Z573 12)⟩,⟨(R u93 Z1527 93),Z5192,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2476 80),Z5642,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3462,(R Z6266 u44 44),Z3462,Z3462⟩⟩,⟨⟨Z971,Z4534,Z7537,Z971⟩,⟨Z1791,(R (R Z5396 u20 20) u103 103),Z1791,Z1791⟩,⟨(R u116 Z2667 116),(R Z5721 u56 56),(R u116 Z2667 116),(R u116 Z2667 116)⟩,⟨Z3682,Z6560,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4150 u100 100),(R Z6865 u44 44),(R u65 Z115 65)⟩,⟨Z1254,Z4703,Z7808,Z1254⟩,⟨Z2144,Z5502,Z2144,Z2144⟩,⟨Z2978,(R Z5839 u56 56),Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4334,Z7178,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u12 Z1416 12),(R Z5130 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2324 109),(R Z5583 u56 56),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3259 u128 128),Z6102,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4454 u56 56),Z7343,(R u80 Z708 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5332 u20 20) u103 103),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2511 113),(R Z5663 u100 100),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3506,(R Z6404 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u116 Z1031 116),(R Z4566 u100 100),(R Z7598 u44 44),(R u116 Z1031 116)⟩,⟨(R Z1920 u103 103),Z5420,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2756 u56 56),Z5741,(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3722,(R Z6603 u44 44),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R Z6752 u88 88),(R u65 Z23 65)⟩,⟨Z1114,Z4618,(R (R Z7670 u44 44) u88 88),Z1114⟩,⟨Z1967,Z5445,Z1967,Z1967⟩,⟨Z2784,(R (R Z5770 u56 56) u100 100),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z227 65),Z4184,Z6956,(R u65 Z227 65)⟩,⟨Z1328,(R Z5079 u20 20),Z1328,Z1328⟩,⟨Z2186,Z5527,Z2186,Z2186⟩,⟨(R u124 Z3030 124),Z5956,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z492,Z4371,(R Z7235 u88 88),Z492⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5153 u56 56) u100 100),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2361 109),(R Z5608 u100 100),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3335,Z6172,Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4486,(R Z7378 u44 44),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5358 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z5686 u103 103),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3581,(R (R Z6466 u44 44) u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R Z6811 u44 44),(R u1 Z40 1)⟩,⟨Z1151,Z4650,Z7733,Z1151⟩,⟨Z1998,(R Z5464 u100 100),Z1998,Z1998⟩,⟨(R Z2834 u103 103),(R Z5794 u103 103),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z281,(R Z4271 u20 20),Z7045,Z281⟩,⟨Z1358,Z5096,Z1358,Z1358⟩,⟨Z2237,(R Z5546 u100 100),Z2237,Z2237⟩,⟨(R u124 (R u116 Z3086 116) 124),Z5998,(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4404,Z7267,(R u12 Z522 12)⟩,⟨(R u93 Z1499 93),Z5172,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z5626 u103 103),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3390,Z6238,Z3390,Z3390⟩⟩,⟨⟨Z931,(R Z4516 u100 100),(R Z7509 u88 88),Z931⟩,⟨Z1756,(R (R (R Z5378 u20 20) u56 56) u100 100),Z1756,Z1756⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z5708 u100 100),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3639,Z6534,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z87,Z4134,Z6846,Z87⟩,⟨(R Z1196 u88 88),(R Z4679 u56 56),Z7771,(R Z1196 u88 88)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5486 u103 103),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u113 Z2939 113),(R (R Z5819 u56 56) u103 103),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4314,(R Z7107 u88 88),(R u15 Z318 15)⟩,⟨Z1395,Z5116,Z1395,Z1395⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5567,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u64 Z3169 64),Z6046,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4434,(R Z7320 u88 88),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1531 93),(R (R Z5317 u20 20) u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2491 49),(R Z5648 u56 56),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3467,Z6278,Z3467,Z3467⟩⟩,⟨⟨Z984,(R Z4540 u56 56),Z7543,Z984⟩,⟨(R Z1815 u100 100),(R Z5403 u20 20),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2681,(R Z5726 u103 103),Z2681,Z2681⟩,⟨Z3691,Z6572,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4156,Z6876,(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),Z4708,Z7844,(R u93 Z1286 93)⟩,⟨(R Z2159 u44 44),Z5509,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z2985 124),Z5846,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z406,Z4342,Z7183,Z406⟩,⟨Z1440,(R Z5134 u56 56),Z1440,Z1440⟩,⟨Z2329,Z5589,Z2329,Z2329⟩,⟨(R u64 Z3267 64),Z6118,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z714,Z4463,Z7348,Z714⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5336 u20 20) u56 56),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2515 113),(R Z5667 u100 100),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3540,Z6414,Z3540,Z3540⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4584 u100 100),Z7625,(R u29 Z1044 29)⟩,⟨Z1936,Z5426,Z1936,Z1936⟩,⟨Z2763,Z5746,Z2763,Z2763⟩,⟨Z3737,Z6616,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,Z6756,(R u65 Z27 65)⟩,⟨Z1120,(R Z4624 u103 103),(R Z7690 u44 44),Z1120⟩,⟨Z1971,(R Z5450 u56 56),Z1971,Z1971⟩,⟨Z2802,(R (R Z5775 u56 56) u100 100),Z2802,Z2802⟩⟩,⟨⟨Z256,Z4188,(R (R Z6975 u44 44) u88 88),Z256⟩,⟨Z1332,(R Z5083 u20 20),Z1332,Z1332⟩,⟨Z2203,(R Z5532 u100 100),Z2203,Z2203⟩,⟨(R u124 Z3034 124),Z5966,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z504,Z4379,(R Z7241 u44 44),Z504⟩,⟨(R u93 Z1487 93),Z5158,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2365 109),(R Z5612 u100 100),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3352,(R Z6186 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z883,Z4494,(R Z7489 u88 88),Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5365 u20 20) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),Z5691,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3594,(R Z6482 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R Z6821 u88 88),(R u1 Z44 1)⟩,⟨Z1158,(R Z4658 u56 56),Z7739,Z1158⟩,⟨Z2030,(R (R Z5469 u56 56) u100 100),Z2030,Z2030⟩,⟨(R Z2838 u103 103),(R Z5798 u56 56),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4290 u20 20),Z7059,(R u72 Z287 72)⟩,⟨Z1364,Z5101,Z1364,Z1364⟩,⟨Z2241,(R Z5551 u103 103),Z2241,Z2241⟩,⟨(R u124 (R u116 Z3093 116) 124),Z6010,(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4415,(R Z7274 u44 44),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1503 29),Z5177,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z5631 u103 103),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3437,(R Z6248 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z936,(R Z4523 u103 103),Z7514,Z936⟩,⟨(R Z1762 u100 100),(R Z5385 u20 20),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2614 113),(R Z5712 u100 100),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3645,(R Z6542 u44 44),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4139,Z6853,(R u1 Z91 1)⟩,⟨Z1200,Z4688,(R Z7777 u44 44),Z1200⟩,⟨(R u45 Z2096 45),(R Z5490 u56 56),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2964,(R (R Z5824 u56 56) u103 103),Z2964,Z2964⟩⟩,⟨⟨(R u72 Z332 72),Z4320,(R Z7138 u44 44),(R u72 Z332 72)⟩,⟨Z1407,Z5120,Z1407,Z1407⟩,⟨(R u109 Z2316 109),Z5572,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3206 u128 128),Z6062,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4439 u103 103),(R Z7332 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),(R Z5321 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2497 49),Z5654,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3493,Z6358,Z3493,Z3493⟩⟩,⟨⟨Z1017,Z4550,(R Z7550 u44 44),Z1017⟩,⟨Z1825,(R (R Z5408 u20 20) u56 56),Z1825,Z1825⟩,⟨(R u113 Z2708 113),(R Z5731 u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3710,Z6584,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4162,Z6903,(R u65 Z129 65)⟩,⟨(R u93 Z1299 93),(R Z4718 u56 56),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2164,(R Z5513 u103 103),Z2164,Z2164⟩,⟨Z2989,(R Z5853 u56 56),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z441 65),Z4350,Z7204,(R u65 Z441 65)⟩,⟨(R u124 Z1446 124),Z5139,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2333 45),(R Z5594 u56 56),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R (R Z3289 u56 56) u60 60) 64),Z6126,(R u64 (R (R Z3289 u56 56) u60 60) 64),(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4468,(R Z7355 u44 44),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5342 u20 20) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),(R Z5672 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3547,(R Z6422 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4592 u103 103),(R Z7639 u88 88),(R u93 Z1082 93)⟩,⟨Z1943,Z5432,Z1943,Z1943⟩,⟨Z2771,(R (R Z5753 u100 100) u103 103),Z2771,Z2771⟩,⟨Z3756,(R Z6638 u44 44),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,Z6683,(R u1 Z8 1)⟩,⟨Z1098,Z4600,(R Z7652 u88 88),Z1098⟩,⟨Z1953,Z5437,Z1953,Z1953⟩,⟨Z2776,(R (R Z5761 u100 100) u103 103),Z2776,Z2776⟩⟩,⟨⟨(R u72 Z173 72),Z4170,Z6927,(R u72 Z173 72)⟩,⟨Z1311,Z4732,Z1311,Z1311⟩,⟨Z2178,Z5520,Z2178,Z2178⟩,⟨Z3018,(R Z5864 u56 56),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z460 12),Z4362,Z7210,(R u12 Z460 12)⟩,⟨(R u124 Z1457 124),(R Z5144 u56 56),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2338 45),(R Z5600 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3320,Z6140,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4475 u100 100),Z7362,(R u80 (R u72 Z818 72) 80)⟩,⟨(R u64 Z1624 64),(R (R Z5348 u20 20) u56 56),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2529 49),Z5678,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3564,(R Z6451 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3850,Z6769,(R u65 Z32 65)⟩,⟨(R Z1143 u88 88),(R Z4632 u103 103),(R Z7705 u44 44),(R Z1143 u88 88)⟩,⟨Z1976,(R Z5456 u103 103),Z1976,Z1976⟩,⟨Z2815,(R (R Z5784 u56 56) u100 100),Z2815,Z2815⟩⟩,⟨⟨(R Z268 u8 8),(R Z4258 u20 20),Z7004,(R Z268 u8 8)⟩,⟨Z1348,Z5089,Z1348,Z1348⟩,⟨Z2219,Z5537,Z2219,Z2219⟩,⟨Z3043,(R Z5984 u88 88),Z3043,Z3043⟩⟩,⟨⟨Z510,(R Z4390 u103 103),(R Z7250 u44 44),Z510⟩,⟨(R u93 Z1492 93),Z5164,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2385 45),Z5618,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3373,Z6202,Z3373,Z3373⟩⟩,⟨⟨Z920,Z4506,(R Z7494 u44 44),Z920⟩,⟨Z1729,(R Z5371 u20 20),Z1729,Z1729⟩,⟨(R u49 Z2587 49),Z5697,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3615,Z6500,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,Z6831,(R u65 Z65 65)⟩,⟨Z1172,Z4668,Z7746,Z1172⟩,⟨(R (R Z2053 u8 8) u56 56),Z5475,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u116 Z2878 116),Z5806,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z292,(R (R Z4298 u20 20) u56 56),Z7085,Z292⟩,⟨Z1374,Z5108,Z1374,Z1374⟩,⟨(R (R Z2290 u76 76) u100 100),Z5557,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6020,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z564 u79 79),Z4423,(R Z7308 u88 88),(R Z564 u79 79)⟩,⟨(R u29 Z1508 29),Z5186,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2468 80),Z5638,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3456,Z6260,Z3456,Z3456⟩⟩,⟨⟨Z967,Z4530,Z7531,Z967⟩,⟨Z1782,(R (R Z5392 u20 20) u103 103),Z1782,Z1782⟩,⟨(R u116 Z2661 116),Z5718,(R u116 Z2661 116),(R u116 Z2661 116)⟩,⟨Z3672,Z6554,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4146,Z6860,(R u1 Z102 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4695 u56 56),(R Z7799 u44 44),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u109 Z2128 109),Z5498,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2973 124),(R (R Z5833 u56 56) u103 103),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4330 u100 100),Z7175,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1412,Z5127,Z1412,Z1412⟩,⟨(R u109 Z2321 109),Z5579,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3216 64),Z6086,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4447,(R Z7338 u88 88),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5329 u20 20),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2508 113),(R Z5659 u56 56),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3501,Z6382,Z3501,Z3501⟩⟩,⟨⟨(R u116 Z1025 116),(R (R Z4560 u100 100) u103 103),Z7578,(R u116 Z1025 116)⟩,⟨(R u109 Z1905 109),(R Z5417 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z5737,Z2731,Z2731⟩,⟨Z3718,Z6594,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R Z6724 u44 44),(R u65 Z20 65)⟩,⟨Z1107,(R Z4608 u56 56),(R Z7662 u88 88),Z1107⟩,⟨Z1962,Z5442,Z1962,Z1962⟩,⟨Z2781,(R (R Z5767 u100 100) u103 103),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z206 1),(R Z4176 u56 56),Z6950,(R u1 Z206 1)⟩,⟨Z1322,(R Z5076 u20 20),Z1322,Z1322⟩,⟨Z2183,(R Z5524 u103 103),Z2183,Z2183⟩,⟨(R u124 Z3026 124),Z5875,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u12 Z475 12),Z4367,(R Z7230 u88 88),(R u12 Z475 12)⟩,⟨(R u29 Z1474 29),(R (R Z5149 u100 100) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),(R Z5604 u56 56),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3327,Z6156,Z3327,Z3327⟩⟩,⟨⟨Z830,(R Z4482 u103 103),Z7367,Z830⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5354 u20 20),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z5682 u103 103),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3574,(R Z6458 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3857,Z6798,(R u1 Z37 1)⟩,⟨(R Z1147 u88 88),(R Z4644 u103 103),(R Z7714 u44 44),(R Z1147 u88 88)⟩,⟨Z1987,(R Z5460 u56 56),Z1987,Z1987⟩,⟨Z2822,(R Z5790 u103 103),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z275 72),(R Z4266 u20 20),Z7027,(R u72 Z275 72)⟩,⟨Z1355,Z5093,Z1355,Z1355⟩,⟨Z2232,(R (R Z5543 u100 100) u103 103),Z2232,Z2232⟩,⟨(R u124 (R u116 Z3080 116) 124),Z5992,(R u124 (R u116 Z3080 116) 124),(R u124 (R u116 Z3080 116) 124)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4398,Z7260,(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1496 93),(R (R Z5168 u56 56) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z5623,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3384,Z6218,Z3384,Z3384⟩⟩,⟨⟨Z926,Z4511,(R Z7504 u88 88),Z926⟩,⟨Z1736,(R (R Z5375 u20 20) u100 100),Z1736,Z1736⟩,⟨(R u49 Z2591 49),(R Z5703 u56 56),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3632,Z6518,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4126 u20 20),(R Z6841 u44 44),(R u65 Z69 65)⟩,⟨Z1193,Z4675,(R Z7752 u44 44),Z1193⟩,⟨(R u72 Z2071 72),Z5480,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2921 113),(R Z5813 u56 56),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4310 u20 20),Z7092,(R u15 Z314 15)⟩,⟨Z1384,Z5113,Z1384,Z1384⟩,⟨(R u45 Z2300 45),(R (R Z5562 u56 56) u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6034,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z579 12),Z4428,Z7312,(R u12 Z579 12)⟩,⟨(R u93 Z1528 93),(R Z5313 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2479 80),(R Z5643 u56 56),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3463,(R Z6267 u44 44),Z3463,Z3463⟩⟩,⟨⟨Z979,Z4535,(R Z7539 u44 44),Z979⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5398 u20 20),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u124 (R u116 Z2669 116) 124),Z5723,(R u124 (R u116 Z2669 116) 124),(R u124 (R u116 Z2669 116) 124)⟩,⟨Z3684,Z6562,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4152 u100 100),(R Z6866 u44 44),(R u65 Z116 65)⟩,⟨(R u29 Z1255 29),Z4704,Z7810,(R u29 Z1255 29)⟩,⟨Z2156,(R Z5504 u56 56),Z2156,Z2156⟩,⟨Z2979,Z5841,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4336,Z7179,(R u80 (R u72 Z394 72) 80)⟩,⟨(R u12 Z1419 12),Z5131,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2325 109),Z5586,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3260 u128 128),Z6106,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4455 u56 56),Z7344,(R u80 Z709 80)⟩,⟨(R u29 Z1566 29),(R Z5333 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),(R (R Z5664 u100 100) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3528,Z6408,Z3528,Z3528⟩⟩,⟨⟨(R u116 Z1035 116),(R Z4568 u100 100),(R Z7605 u44 44),(R u116 Z1035 116)⟩,⟨Z1924,Z5422,Z1924,Z1924⟩,⟨(R Z2757 u56 56),Z5742,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3724,(R Z6604 u44 44),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,Z6753,(R u65 Z24 65)⟩,⟨Z1116,Z4619,(R Z7680 u88 88),Z1116⟩,⟨Z1968,(R Z5446 u103 103),Z1968,Z1968⟩,⟨Z2785,(R Z5772 u100 100),Z2785,Z2785⟩⟩,⟨⟨Z244,Z4185,(R Z6971 u88 88),Z244⟩,⟨Z1329,(R (R Z5080 u20 20) u103 103),Z1329,Z1329⟩,⟨Z2187,(R Z5528 u56 56),Z2187,Z2187⟩,⟨(R u124 Z3031 124),Z5958,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z495,Z4374,Z7238,Z495⟩,⟨(R u93 Z1484 93),(R Z5155 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),(R (R Z5609 u100 100) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3337,Z6178,Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4487,(R Z7380 u44 44),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5359 u20 20) u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),Z5687,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3585,(R Z6474 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,Z6813,(R u1 Z41 1)⟩,⟨Z1153,Z4651,(R Z7734 u44 44),Z1153⟩,⟨Z1999,(R (R Z5465 u100 100) u103 103),Z1999,Z1999⟩,⟨Z2835,(R Z5795 u103 103),Z2835,Z2835⟩⟩,⟨⟨(R u72 Z284 72),(R Z4272 u20 20),Z7054,(R u72 Z284 72)⟩,⟨Z1359,Z5097,Z1359,Z1359⟩,⟨Z2238,(R (R Z5547 u56 56) u100 100),Z2238,Z2238⟩,⟨(R u124 (R u116 Z3087 116) 124),Z6000,(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4406 u56 56),Z7268,(R u15 Z524 15)⟩,⟨Z1500,Z5173,Z1500,Z1500⟩,⟨(R u109 Z2409 109),(R Z5627 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3432,Z6242,Z3432,Z3432⟩⟩,⟨⟨Z932,Z4519,(R Z7510 u88 88),Z932⟩,⟨(R Z1759 u100 100),(R (R Z5380 u20 20) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R (R Z5709 u100 100) u103 103),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3641,Z6536,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z4135,Z6848,Z88⟩,⟨(R Z1197 u88 88),(R Z4680 u56 56),Z7772,(R Z1197 u88 88)⟩,⟨Z2083,(R Z5487 u103 103),Z2083,Z2083⟩,⟨Z2942,(R Z5821 u103 103),Z2942,Z2942⟩⟩,⟨⟨(R u15 Z320 15),Z4316,(R (R Z7111 u44 44) u88 88),(R u15 Z320 15)⟩,⟨Z1400,(R Z5117 u100 100),Z1400,Z1400⟩,⟨(R u109 Z2313 109),(R Z5568 u56 56),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3173 64),Z6050,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4435,Z7322,(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1532 93),(R Z5318 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2492 49),(R Z5649 u56 56),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3488,Z6286,Z3488,Z3488⟩⟩,⟨⟨Z985,Z4546,Z7544,Z985⟩,⟨(R Z1817 u103 103),(R (R Z5404 u20 20) u56 56),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2682 49),(R Z5727 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3696,(R Z6574 u44 44),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4158 u103 103),Z6887,(R u65 Z126 65)⟩,⟨(R u93 Z1287 93),(R Z4714 u56 56),Z7846,(R u93 Z1287 93)⟩,⟨(R Z2160 u44 44),Z5510,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u124 Z2986 124),(R Z5848 u56 56),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4343,Z7185,(R u1 Z408 1)⟩,⟨Z1441,Z5136,Z1441,Z1441⟩,⟨(R u45 Z2330 45),(R Z5590 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3268 64),Z6120,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z722,Z4464,Z7350,Z722⟩,⟨(R u93 Z1580 93),(R Z5339 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),(R (R Z5668 u56 56) u100 100),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3542,Z6416,Z3542,Z3542⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4587 u100 100),(R Z7635 u88 88),(R u93 Z1070 93)⟩,⟨Z1937,(R Z5427 u56 56),Z1937,Z1937⟩,⟨Z2764,(R Z5748 u56 56),Z2764,Z2764⟩,⟨Z3738,Z6618,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R Z6757 u44 44),(R u65 Z28 65)⟩,⟨Z1128,(R Z4626 u103 103),Z7695,Z1128⟩,⟨Z1972,Z5452,Z1972,Z1972⟩,⟨Z2805,(R Z5777 u100 100),Z2805,Z2805⟩⟩,⟨⟨Z264,(R Z4254 u20 20),(R Z6979 u88 88),Z264⟩,⟨Z1333,(R (R Z5084 u20 20) u56 56),Z1333,Z1333⟩,⟨Z2209,Z5533,Z2209,Z2209⟩,⟨(R u124 Z3035 124),Z5974,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4380,Z7243,(R Z506 u76 76)⟩,⟨(R u93 Z1488 93),Z5159,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2381,(R (R Z5613 u56 56) u100 100),Z2381,Z2381⟩,⟨Z3353,Z6190,Z3353,Z3353⟩⟩,⟨⟨(R Z904 u20 20),Z4495,Z7490,(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5366 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),Z5692,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3595,(R Z6486 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R (R Z6822 u44 44) u88 88),(R u1 Z45 1)⟩,⟨Z1160,(R Z4659 u56 56),(R Z7741 u44 44),Z1160⟩,⟨Z2031,(R Z5471 u100 100),Z2031,Z2031⟩,⟨(R Z2839 u103 103),Z5800,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4292 u20 20),Z7064,(R u72 Z288 72)⟩,⟨Z1366,Z5103,Z1366,Z1366⟩,⟨Z2269,Z5552,Z2269,Z2269⟩,⟨(R u124 Z3094 124),Z6012,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4416,(R Z7275 u44 44),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1504 29),(R Z5179 u56 56),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,Z5632,Z2435,Z2435⟩,⟨Z3451,Z6250,Z3451,Z3451⟩⟩,⟨⟨(R Z957 u20 20),(R Z4524 u103 103),(R Z7515 u44 44),(R Z957 u20 20)⟩,⟨Z1763,(R (R Z5386 u20 20) u56 56),Z1763,Z1763⟩,⟨(R u113 Z2615 113),(R (R Z5713 u56 56) u100 100),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3649,(R Z6543 u44 44),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4140,Z6854,(R u1 Z92 1)⟩,⟨Z1203,Z4690,(R Z7778 u44 44),Z1203⟩,⟨(R u109 Z2110 109),Z5492,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2965,(R Z5826 u103 103),Z2965,Z2965⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4322,(R Z7145 u44 44),(R (R Z352 u79 79) u103 103)⟩,⟨Z1408,Z5121,Z1408,Z1408⟩,⟨(R u109 Z2317 109),(R Z5573 u56 56),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3207 u128 128),Z6066,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4440 u103 103),(R Z7333 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),(R Z5322 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2502 49),(R Z5655 u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3495,Z6362,Z3495,Z3495⟩⟩,⟨⟨Z1018,Z4551,Z7559,Z1018⟩,⟨Z1831,(R Z5410 u20 20),Z1831,Z1831⟩,⟨(R u113 Z2713 113),Z5732,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3712,Z6586,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4163,(R Z6905 u88 88),(R u65 Z130 65)⟩,⟨Z1304,(R Z4719 u56 56),Z1304,Z1304⟩,⟨Z2170,Z5515,Z2170,Z2170⟩,⟨Z2990,Z5856,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z446 65),Z4351,Z7205,(R u65 Z446 65)⟩,⟨(R u124 Z1448 124),(R Z5140 u103 103),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2334 45),Z5596,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R (R Z3290 u56 56) u60 60) 64),Z6130,(R u64 (R (R Z3290 u56 56) u60 60) 64),(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4470,Z7357,(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1592 93),(R (R Z5344 u20 20) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),Z5673,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3548,Z6430,Z3548,Z3548⟩⟩,⟨⟨(R u93 Z1083 93),Z4594,(R Z7641 u88 88),(R u93 Z1083 93)⟩,⟨Z1945,(R Z5433 u100 100),Z1945,Z1945⟩,⟨Z2772,(R Z5754 u100 100),Z2772,Z2772⟩,⟨Z3758,(R Z6642 u44 44),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3765,Z6684,(R u1 Z11 1)⟩,⟨Z1099,Z4603,(R (R Z7653 u44 44) u88 88),Z1099⟩,⟨Z1956,Z5438,Z1956,Z1956⟩,⟨Z2777,(R (R Z5762 u100 100) u103 103),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z179 72),Z4171,Z6946,(R u72 Z179 72)⟩,⟨Z1315,(R Z5073 u20 20),Z1315,Z1315⟩,⟨Z2179,Z5521,Z2179,Z2179⟩,⟨(R Z3020 u60 60),(R Z5865 u56 56),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z466,Z4363,(R Z7220 u44 44),Z466⟩,⟨(R Z1460 u76 76),Z5146,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2339 45),Z5601,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3321,(R Z6142 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z819 80),(R Z4476 u100 100),(R Z7363 u44 44),(R u80 Z819 80)⟩,⟨(R Z1627 u16 16),(R Z5350 u20 20),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2530 49),Z5679,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3566,(R Z6452 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,Z6770,(R u65 Z34 65)⟩,⟨(R Z1144 u88 88),(R (R Z4635 u56 56) u103 103),Z7708,(R Z1144 u88 88)⟩,⟨Z1978,Z5457,Z1978,Z1978⟩,⟨Z2817,(R (R Z5785 u56 56) u100 100),Z2817,Z2817⟩⟩,⟨⟨(R Z269 u8 8),(R Z4260 u20 20),(R Z7009 u44 44),(R Z269 u8 8)⟩,⟨Z1352,Z5090,Z1352,Z1352⟩,⟨Z2223,(R Z5538 u56 56),Z2223,Z2223⟩,⟨Z3044,Z5986,Z3044,Z3044⟩⟩,⟨⟨(R Z511 u76 76),(R Z4392 u103 103),Z7255,(R Z511 u76 76)⟩,⟨(R u93 Z1493 93),(R Z5165 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5619,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3375,Z6204,Z3375,Z3375⟩⟩,⟨⟨Z921,Z4507,(R Z7501 u88 88),Z921⟩,⟨Z1730,(R Z5372 u20 20),Z1730,Z1730⟩,⟨(R u49 Z2588 49),(R Z5698 u56 56),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3616,Z6502,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3890,(R Z6832 u44 44),(R u65 Z66 65)⟩,⟨Z1174,Z4670,(R Z7749 u44 44),Z1174⟩,⟨(R (R Z2054 u8 8) u56 56),Z5476,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z5807 u56 56),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z293,(R (R Z4300 u20 20) u56 56),Z7086,Z293⟩,⟨Z1380,Z5109,Z1380,Z1380⟩,⟨(R u45 Z2297 45),Z5558,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6022,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u12 Z567 12),Z4424,Z7309,(R u12 Z567 12)⟩,⟨(R u29 Z1509 29),(R Z5188 u56 56),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2470 80),(R Z5639 u56 56),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3458,Z6262,Z3458,Z3458⟩⟩,⟨⟨Z968,Z4531,(R Z7532 u44 44),Z968⟩,⟨Z1788,(R (R (R Z5393 u20 20) u56 56) u103 103),Z1788,Z1788⟩,⟨(R u124 (R u116 Z2663 116) 124),Z5719,(R u124 (R u116 Z2663 116) 124),(R u124 (R u116 Z2663 116) 124)⟩,⟨Z3675,Z6556,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4147,Z6861,(R u1 Z103 1)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z4696 u56 56),(R Z7800 u44 44),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2133,(R Z5499 u56 56),Z2133,Z2133⟩,⟨(R u124 Z2975 124),(R (R Z5834 u56 56) u103 103),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4332 u100 100),(R Z7176 u88 88),(R u72 Z386 72)⟩,⟨Z1413,(R Z5128 u100 100),Z1413,Z1413⟩,⟨(R u109 Z2322 109),Z5580,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3237,Z6090,Z3237,Z3237⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4450,(R Z7339 u88 88),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z5330 u20 20) u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),Z5661,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3503,Z6386,Z3503,Z3503⟩⟩,⟨⟨Z1029,(R Z4564 u100 100),Z7588,Z1029⟩,⟨(R u109 Z1906 109),Z5418,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z5738,Z2734,Z2734⟩,⟨Z3719,Z6596,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,Z6726,(R u65 Z21 65)⟩,⟨Z1108,Z4614,(R (R Z7668 u44 44) u88 88),Z1108⟩,⟨Z1963,Z5443,Z1963,Z1963⟩,⟨Z2782,(R Z5768 u100 100),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z221 65),Z4182,Z6951,(R u65 Z221 65)⟩,⟨Z1323,(R Z5077 u20 20),Z1323,Z1323⟩,⟨Z2184,Z5525,Z2184,Z2184⟩,⟨(R u124 Z3028 124),Z5935,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z478,Z4368,(R (R Z7231 u44 44) u88 88),Z478⟩,⟨(R u29 Z1476 29),(R Z5150 u100 100),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2359 109),Z5606,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3328,Z6158,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4483 u103 103),Z7368,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5355 u20 20) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R (R Z5683 u56 56) u103 103),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3575,(R Z6460 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R Z6799 u44 44),(R u1 Z38 1)⟩,⟨Z1148,(R Z4647 u103 103),(R Z7715 u44 44),Z1148⟩,⟨Z1990,Z5462,Z1990,Z1990⟩,⟨Z2828,(R Z5791 u103 103),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z276 72),(R Z4268 u20 20),Z7029,(R u72 Z276 72)⟩,⟨Z1356,(R Z5094 u103 103),Z1356,Z1356⟩,⟨Z2235,(R Z5544 u100 100),Z2235,Z2235⟩,⟨(R u124 Z3081 124),Z5994,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4402,Z7261,(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1497 93),(R Z5170 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2396 45),Z5624,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3385,Z6220,Z3385,Z3385⟩⟩,⟨⟨Z927,(R Z4514 u100 100),(R (R Z7505 u44 44) u88 88),Z927⟩,⟨Z1737,(R (R Z5376 u20 20) u100 100),Z1737,Z1737⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z5704 u56 56),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3633,Z6520,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4128 u20 20),Z6843,(R u65 Z70 65)⟩,⟨Z1194,Z4676,Z7761,Z1194⟩,⟨(R u72 Z2072 72),(R Z5483 u103 103),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u113 Z2927 113),Z5816,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4312 u20 20),Z7093,(R u15 Z315 15)⟩,⟨Z1385,Z5114,Z1385,Z1385⟩,⟨(R u45 Z2304 45),(R Z5564 u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6035,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4430 u100 100),(R Z7313 u44 44),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1529 93),(R Z5314 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2482 u128 128),Z5645,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3464,(R Z6268 u44 44),Z3464,Z3464⟩⟩,⟨⟨Z980,(R Z4538 u56 56),Z7541,Z980⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5399 u20 20) u56 56),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u124 (R u116 Z2672 116) 124),Z5724,(R u124 (R u116 Z2672 116) 124),(R u124 (R u116 Z2672 116) 124)⟩,⟨Z3689,Z6564,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4154,(R Z6867 u44 44),(R u65 Z117 65)⟩,⟨(R u29 Z1261 29),Z4706,(R Z7824 u44 44),(R u29 Z1261 29)⟩,⟨(R Z2157 u44 44),(R Z5505 u56 56),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z2983 124),Z5842,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4338 u103 103),Z7180,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u12 Z1425 12),Z5132,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2326 109),Z5587,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3261 u128 128),Z6108,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4456 u56 56),Z7345,(R u80 Z711 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5334 u20 20),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2513 113),(R Z5665 u100 100),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,Z6410,Z3531,Z3531⟩⟩,⟨⟨(R Z1036 u88 88),(R (R Z4576 u56 56) u100 100),Z7607,(R Z1036 u88 88)⟩,⟨Z1925,(R Z5423 u103 103),Z1925,Z1925⟩,⟨(R Z2760 u56 56),(R Z5743 u56 56),(R Z2760 u56 56),(R Z2760 u56 56)⟩,⟨Z3733,Z6610,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3818,Z6754,(R u65 Z25 65)⟩,⟨Z1117,Z4620,Z7688,Z1117⟩,⟨Z1969,Z5448,Z1969,Z1969⟩,⟨Z2786,(R Z5773 u100 100),Z2786,Z2786⟩⟩,⟨⟨Z247,Z4186,(R Z6973 u88 88),Z247⟩,⟨Z1330,(R Z5081 u20 20),Z1330,Z1330⟩,⟨Z2188,Z5530,Z2188,Z2188⟩,⟨(R u124 Z3032 124),Z5960,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z502,Z4375,Z7239,Z502⟩,⟨(R u93 Z1485 93),(R Z5156 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),(R Z5610 u100 100),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3339,Z6182,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4490,(R Z7381 u44 44),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5363 u20 20) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),Z5688,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3589,(R Z6478 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R Z6819 u88 88),(R u1 Z42 1)⟩,⟨Z1154,Z4654,Z7736,Z1154⟩,⟨Z2001,(R Z5466 u100 100),Z2001,Z2001⟩,⟨(R Z2836 u103 103),Z5796,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4276 u20 20) u100 100),Z7055,(R u72 Z285 72)⟩,⟨Z1360,(R Z5098 u56 56),Z1360,Z1360⟩,⟨Z2239,(R Z5549 u100 100),Z2239,Z2239⟩,⟨(R u124 Z3088 124),(R Z6002 u44 44),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4407 u56 56),Z7269,(R u15 Z531 15)⟩,⟨(R u29 Z1501 29),(R Z5174 u56 56),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),(R (R Z5628 u56 56) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3433,Z6244,Z3433,Z3433⟩⟩,⟨⟨Z933,Z4520,Z7512,Z933⟩,⟨(R Z1760 u100 100),(R (R Z5381 u20 20) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2612 113),(R Z5710 u100 100),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3642,Z6538,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4136,(R Z6849 u44 44),(R u1 Z89 1)⟩,⟨(R Z1198 u88 88),Z4686,Z7773,(R Z1198 u88 88)⟩,⟨(R u45 Z2084 45),Z5488,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,(R Z5822 u103 103),Z2946,Z2946⟩⟩,⟨⟨(R Z323 u8 8),Z4318,(R Z7121 u44 44),(R Z323 u8 8)⟩,⟨Z1401,Z5118,Z1401,Z1401⟩,⟨(R u109 Z2314 109),Z5570,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3183,(R Z6054 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4436,(R Z7325 u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1533 93),(R (R Z5319 u20 20) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2494 49),Z5652,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3489,Z6350,Z3489,Z3489⟩⟩,⟨⟨Z986,Z4547,(R Z7547 u44 44),Z986⟩,⟨Z1819,(R Z5406 u20 20),Z1819,Z1819⟩,⟨(R u49 Z2687 49),(R (R Z5728 u56 56) u103 103),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3707,(R Z6576 u44 44),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4159 u103 103),Z6896,(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),(R Z4715 u56 56),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2161,(R Z5511 u100 100),Z2161,Z2161⟩,⟨(R u124 Z2987 124),(R Z5849 u56 56),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4344,Z7202,(R u65 Z434 65)⟩,⟨(R u124 Z1443 124),Z5137,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2331 45),Z5591,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3274 64),(R Z6122 u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u15 Z741 15),Z4466,Z7353,(R u15 Z741 15)⟩,⟨(R u93 Z1581 93),(R Z5340 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),(R Z5670 u100 100),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3545,Z6418,Z3545,Z3545⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4588 u100 100),(R (R Z7636 u44 44) u88 88),(R u93 Z1076 93)⟩,⟨Z1940,Z5429,Z1940,Z1940⟩,⟨Z2768,(R Z5749 u56 56),Z2768,Z2768⟩,⟨Z3739,Z6622,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3842,Z6759,(R u65 Z29 65)⟩,⟨Z1139,(R Z4627 u103 103),Z7697,Z1139⟩,⟨Z1973,Z5453,Z1973,Z1973⟩,⟨Z2807,(R Z5778 u100 100),Z2807,Z2807⟩⟩,⟨⟨Z265,(R Z4255 u20 20),Z6987,Z265⟩,⟨Z1335,(R Z5086 u20 20),Z1335,Z1335⟩,⟨(R Z2211 u44 44),(R Z5534 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3037,Z5978,Z3037,Z3037⟩⟩,⟨⟨(R Z507 u76 76),(R Z4384 u100 100),Z7245,(R Z507 u76 76)⟩,⟨(R u93 Z1489 93),Z5160,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,(R Z5615 u100 100),Z2382,Z2382⟩,⟨Z3357,Z6194,Z3357,Z3357⟩⟩,⟨⟨(R Z906 u20 20),(R Z4498 u56 56),Z7491,(R Z906 u20 20)⟩,⟨Z1712,(R Z5367 u20 20),Z1712,Z1712⟩,⟨(R u113 Z2558 113),Z5693,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3596,Z6494,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R Z6824 u88 88),(R u65 Z62 65)⟩,⟨Z1167,(R Z4660 u56 56),Z7743,Z1167⟩,⟨Z2032,(R Z5472 u100 100),Z2032,Z2032⟩,⟨(R u116 Z2867 116),Z5801,(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4294 u20 20),Z7082,(R u72 Z289 72)⟩,⟨Z1368,Z5104,Z1368,Z1368⟩,⟨(R u124 Z2271 124),Z5553,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 (R u116 Z3098 116) 124),Z6014,(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4418,Z7284,(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1505 29),Z5181,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u64 Z2443 64),Z5633,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3452,Z6251,Z3452,Z3452⟩⟩,⟨⟨(R Z959 u20 20),Z4526,Z7517,(R Z959 u20 20)⟩,⟨Z1765,(R Z5388 u20 20),Z1765,Z1765⟩,⟨(R u113 Z2616 113),(R Z5715 u100 100),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3651,(R Z6544 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4142,(R Z6856 u44 44),(R u1 Z99 1)⟩,⟨(R (R Z1222 u8 8) u20 20),Z4691,(R Z7779 u44 44),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u109 Z2115 109),Z5494,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2967 u60 60),(R Z5827 u103 103),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u72 Z380 72),Z4326,Z7147,(R u72 Z380 72)⟩,⟨Z1409,Z5122,Z1409,Z1409⟩,⟨(R u109 Z2318 109),Z5575,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3208 u128 128),Z6070,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z671,Z4442,(R Z7334 u88 88),Z671⟩,⟨Z1553,(R (R Z5323 u20 20) u56 56),Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z5656,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3496,Z6366,Z3496,Z3496⟩⟩,⟨⟨(R u116 Z1019 116),Z4552,(R Z7567 u88 88),(R u116 Z1019 116)⟩,⟨Z1871,(R Z5411 u20 20),Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z5733,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3713,Z6588,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z139,Z4164,(R Z6910 u44 44),Z139⟩,⟨Z1307,(R Z4720 u56 56),Z1307,Z1307⟩,⟨Z2171,Z5516,Z2171,Z2171⟩,⟨Z2991,(R Z5858 u56 56),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z447 65),(R Z4354 u56 56),Z7206,(R u65 Z447 65)⟩,⟨Z1450,Z5141,Z1450,Z1450⟩,⟨(R u45 Z2335 45),Z5597,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3317,Z6134,Z3317,Z3317⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4471,Z7358,(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1594 93),(R Z5345 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,Z5674,Z2522,Z2522⟩,⟨Z3550,Z6434,Z3550,Z3550⟩⟩,⟨⟨Z1091,Z4595,(R Z7643 u88 88),Z1091⟩,⟨Z1946,Z5434,Z1946,Z1946⟩,⟨Z2773,(R (R Z5757 u56 56) u100 100),Z2773,Z2773⟩,⟨Z3759,Z6674,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3773,Z6690,(R u1 Z18 1)⟩,⟨Z1101,(R Z4606 u56 56),(R Z7655 u88 88),Z1101⟩,⟨Z1957,(R Z5439 u56 56),Z1957,Z1957⟩,⟨Z2778,(R (R (R Z5764 u56 56) u100 100) u103 103),Z2778,Z2778⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4174 u56 56),(R Z6947 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1316,(R Z5074 u20 20),Z1316,Z1316⟩,⟨Z2180,(R Z5522 u100 100),Z2180,Z2180⟩,⟨(R Z3021 u60 60),Z5868,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u12 Z471 12),Z4364,(R Z7228 u88 88),(R u12 Z471 12)⟩,⟨(R u29 Z1468 29),Z5147,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2356 109),Z5602,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3325,Z6150,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4478,Z7365,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u80 Z1638 80),(R Z5351 u20 20),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2531 49),(R Z5680 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3569,(R Z6454 u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3855,Z6771,Z35⟩,⟨(R Z1145 u88 88),(R (R Z4636 u56 56) u103 103),Z7709,(R Z1145 u88 88)⟩,⟨Z1983,Z5458,Z1983,Z1983⟩,⟨Z2818,(R Z5788 u100 100),Z2818,Z2818⟩⟩,⟨⟨(R Z270 u8 8),(R Z4262 u20 20),Z7011,(R Z270 u8 8)⟩,⟨Z1353,Z5091,Z1353,Z1353⟩,⟨Z2224,Z5540,Z2224,Z2224⟩,⟨Z3045,Z5988,Z3045,Z3045⟩⟩,⟨⟨Z512,Z4394,Z7257,Z512⟩,⟨(R u93 Z1494 93),(R Z5166 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2393 45),Z5620,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3378,(R Z6206 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z922,Z4508,(R Z7502 u88 88),Z922⟩,⟨Z1734,(R (R Z5373 u20 20) u100 100),Z1734,Z1734⟩,⟨(R u49 Z2589 49),Z5700,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3619,(R Z6506 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3892,Z6835,(R u65 Z67 65)⟩,⟨Z1187,Z4671,(R Z7750 u44 44),Z1187⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5477 u56 56),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2893,Z5810,Z2893,Z2893⟩⟩,⟨⟨Z298,(R Z4306 u20 20),(R Z7088 u44 44),Z298⟩,⟨Z1381,Z5110,Z1381,Z1381⟩,⟨(R u45 Z2298 45),(R Z5560 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6024,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z568 12),Z4426,Z7310,(R u12 Z568 12)⟩,⟨(R u29 Z1510 29),(R Z5189 u56 56),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2474 80),Z5641,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3460,Z6264,Z3460,Z3460⟩⟩,⟨⟨Z969,Z4532,Z7534,Z969⟩,⟨Z1789,(R (R Z5395 u20 20) u103 103),Z1789,Z1789⟩,⟨(R u124 (R u116 Z2665 116) 124),Z5720,(R u124 (R u116 Z2665 116) 124),(R u124 (R u116 Z2665 116) 124)⟩,⟨Z3680,Z6558,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4148,(R Z6864 u44 44),(R u1 Z104 1)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z4702,(R Z7801 u44 44),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2136,Z5501,Z2136,Z2136⟩,⟨(R u124 Z2976 124),(R Z5837 u103 103),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4333,Z7177,(R u80 (R u72 Z388 72) 80)⟩,⟨Z1414,Z5129,Z1414,Z1414⟩,⟨(R u109 Z2323 109),(R Z5582 u56 56),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3258 u128 128),Z6094,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z696 u13 13),Z4451,(R Z7341 u88 88),(R Z696 u13 13)⟩,⟨(R u29 Z1564 29),(R Z5331 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z5662,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3505,(R Z6402 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u116 Z1030 116),(R Z4565 u100 100),(R Z7590 u44 44),(R u116 Z1030 116)⟩,⟨(R u109 Z1917 109),Z5419,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2754,(R Z5739 u56 56),Z2754,Z2754⟩,⟨Z3721,(R Z6602 u44 44),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,Z6748,(R u65 Z22 65)⟩,⟨Z1111,Z4616,(R (R Z7669 u44 44) u88 88),Z1111⟩,⟨Z1966,(R Z5444 u100 100),Z1966,Z1966⟩,⟨Z2783,(R Z5769 u100 100),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z226 65),Z4183,(R Z6952 u44 44),(R u65 Z226 65)⟩,⟨Z1327,(R (R Z5078 u20 20) u100 100),Z1327,Z1327⟩,⟨Z2185,Z5526,Z2185,Z2185⟩,⟨(R u124 Z3029 124),Z5954,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z491,Z4370,(R Z7234 u88 88),Z491⟩,⟨(R u29 Z1477 29),(R Z5152 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),Z5607,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3333,Z6171,Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4484 u103 103),(R Z7370 u44 44),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5357 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z5685 u103 103),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3578,(R Z6462 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,Z6801,(R u1 Z39 1)⟩,⟨Z1149,(R Z4648 u103 103),Z7725,Z1149⟩,⟨Z1996,Z5463,Z1996,Z1996⟩,⟨Z2831,(R (R Z5792 u56 56) u103 103),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z277 72),(R Z4270 u20 20),Z7039,(R u72 Z277 72)⟩,⟨Z1357,Z5095,Z1357,Z1357⟩,⟨Z2236,(R Z5545 u100 100),Z2236,Z2236⟩,⟨(R u124 Z3082 124),Z5996,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4403,(R Z7265 u44 44),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1498 93),(R Z5171 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R Z5625 u103 103),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3388,Z6222,Z3388,Z3388⟩⟩,⟨⟨Z930,(R Z4515 u100 100),(R Z7507 u88 88),Z930⟩,⟨Z1755,(R (R Z5377 u20 20) u100 100),Z1755,Z1755⟩,⟨(R u116 (R u113 Z2603 113) 116),Z5707,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3635,Z6522,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4130,Z6845,(R u65 Z71 65)⟩,⟨(R Z1195 u88 88),(R Z4678 u56 56),(R Z7769 u44 44),(R Z1195 u88 88)⟩,⟨(R u72 Z2076 72),(R (R Z5484 u56 56) u103 103),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u113 Z2934 113),(R Z5818 u103 103),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u15 Z317 15),Z4313,(R Z7100 u44 44),(R u15 Z317 15)⟩,⟨Z1394,Z5115,Z1394,Z1394⟩,⟨(R u45 Z2306 45),(R Z5565 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3158,Z6038,Z3158,Z3158⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4432 u100 100),Z7315,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1530 93),(R Z5316 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),Z5646,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3465,Z6274,Z3465,Z3465⟩⟩,⟨⟨Z983,(R Z4539 u56 56),Z7542,Z983⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5401 u20 20),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u116 (R Z2677 u100 100) 116),(R Z5725 u103 103),(R u116 (R Z2677 u100 100) 116),(R u116 (R Z2677 u100 100) 116)⟩,⟨Z3690,Z6570,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4155,Z6874,(R u65 Z118 65)⟩,⟨(R u93 Z1281 93),Z4707,(R Z7825 u44 44),(R u93 Z1281 93)⟩,⟨(R Z2158 u44 44),Z5508,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z2984 124),(R Z5843 u56 56),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4340 u103 103),(R Z7181 u44 44),(R (R u72 Z402 72) u88 88)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5133,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2328 109),(R Z5588 u100 100),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,Z6114,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z712 80),Z4462,(R Z7346 u44 44),(R u80 Z712 80)⟩,⟨(R u29 Z1568 29),(R Z5335 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),(R Z5666 u100 100),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3536,Z6412,Z3536,Z3536⟩⟩,⟨⟨Z1042,(R Z4583 u100 100),(R Z7614 u44 44),Z1042⟩,⟨Z1931,Z5425,Z1931,Z1931⟩,⟨Z2762,Z5745,Z2762,Z2762⟩,⟨Z3735,Z6614,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3821,Z6755,(R u65 Z26 65)⟩,⟨Z1119,(R Z4623 u103 103),Z7689,Z1119⟩,⟨Z1970,Z5449,Z1970,Z1970⟩,⟨Z2787,(R Z5774 u100 100),Z2787,Z2787⟩⟩,⟨⟨Z255,Z4187,(R Z6974 u88 88),Z255⟩,⟨Z1331,(R Z5082 u20 20),Z1331,Z1331⟩,⟨Z2189,Z5531,Z2189,Z2189⟩,⟨(R u124 Z3033 124),Z5962,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z503,Z4378,Z7240,Z503⟩,⟨(R u93 Z1486 93),(R Z5157 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),(R Z5611 u100 100),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3351,Z6184,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4491,Z7390,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5364 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),(R Z5689 u56 56),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3591,(R Z6480 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R Z6820 u88 88),(R u1 Z43 1)⟩,⟨Z1155,Z4655,Z7738,Z1155⟩,⟨Z2003,(R Z5467 u100 100),Z2003,Z2003⟩,⟨(R Z2837 u103 103),Z5797,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4282 u20 20) u103 103),(R Z7056 u88 88),(R u72 Z286 72)⟩,⟨Z1363,Z5100,Z1363,Z1363⟩,⟨Z2240,(R Z5550 u100 100),Z2240,Z2240⟩,⟨(R u124 (R u116 Z3092 116) 124),(R Z6004 u44 44),(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩,⟨⟨Z558,Z4414,(R Z7273 u44 44),Z558⟩,⟨(R u29 Z1502 29),Z5176,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),(R Z5630 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3434,(R Z6246 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z934,(R Z4521 u103 103),Z7513,Z934⟩,⟨(R Z1761 u100 100),(R (R Z5382 u20 20) u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2613 113),(R Z5711 u100 100),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3644,Z6540,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4138,Z6851,(R u1 Z90 1)⟩,⟨(R Z1199 u88 88),Z4687,Z7774,(R Z1199 u88 88)⟩,⟨(R u45 Z2090 45),Z5489,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2953,(R Z5823 u103 103),Z2953,Z2953⟩⟩,⟨⟨(R u72 Z329 72),Z4319,(R Z7130 u44 44),(R u72 Z329 72)⟩,⟨Z1406,(R Z5119 u103 103),Z1406,Z1406⟩,⟨(R u109 Z2315 109),Z5571,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3205 u128 128),Z6058,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4438 u103 103),Z7328,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),(R Z5320 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2495 49),(R Z5653 u100 100),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3491,(R Z6354 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z988,Z4548,(R Z7549 u44 44),Z988⟩,⟨Z1822,(R Z5407 u20 20),Z1822,Z1822⟩,⟨Z2705,(R Z5730 u103 103),Z2705,Z2705⟩,⟨Z3708,Z6582,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4160 u103 103),Z6901,(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),(R Z4716 u56 56),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2162 u44 44),Z5512,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z2988 124),Z5852,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4346,(R Z7203 u88 88),(R u65 Z440 65)⟩,⟨Z1444,(R Z5138 u100 100),Z1444,Z1444⟩,⟨(R u45 Z2332 45),Z5593,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3280 64),(R Z6124 u88 88),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4467,Z7354,(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1583 93),(R Z5341 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2518 113),(R Z5671 u100 100),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3546,Z6420,Z3546,Z3546⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4590 u103 103),(R Z7638 u88 88),(R u93 Z1077 93)⟩,⟨Z1942,Z5431,Z1942,Z1942⟩,⟨Z2769,Z5752,Z2769,Z2769⟩,⟨Z3741,(R Z6634 u44 44),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3843,Z6760,(R u65 Z30 65)⟩,⟨Z1140,(R Z4628 u103 103),(R Z7698 u44 44),Z1140⟩,⟨Z1974,(R Z5454 u100 100),Z1974,Z1974⟩,⟨(R Z2809 u56 56),(R Z5781 u100 100),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z266,(R Z4256 u20 20),(R Z6994 u44 44),Z266⟩,⟨Z1344,(R Z5087 u20 20),Z1344,Z1344⟩,⟨(R Z2212 u44 44),Z5535,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3038,Z5980,Z3038,Z3038⟩⟩,⟨⟨(R Z508 u76 76),Z4386,Z7248,(R Z508 u76 76)⟩,⟨(R u93 Z1490 93),(R Z5161 u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),(R Z5616 u100 100),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3359,Z6198,Z3359,Z3359⟩⟩,⟨⟨(R Z907 u20 20),(R Z4499 u56 56),Z7492,(R Z907 u20 20)⟩,⟨Z1723,(R Z5368 u20 20),Z1723,Z1723⟩,⟨Z2575,(R Z5694 u56 56),Z2575,Z2575⟩,⟨Z3613,Z6496,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,Z6829,(R u65 Z63 65)⟩,⟨Z1169,Z4666,Z7744,Z1169⟩,⟨Z2035,(R Z5473 u103 103),Z2035,Z2035⟩,⟨Z2869,(R Z5803 u56 56),Z2869,Z2869⟩⟩,⟨⟨Z290,(R Z4295 u20 20),(R Z7083 u88 88),Z290⟩,⟨Z1369,(R Z5105 u100 100),Z1369,Z1369⟩,⟨(R u124 Z2274 124),Z5554,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6016,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),Z4419,Z7285,(R Z562 u76 76)⟩,⟨(R u29 Z1506 29),Z5182,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u64 Z2449 64),(R Z5634 u56 56),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3454,Z6254,Z3454,Z3454⟩⟩,⟨⟨(R Z960 u20 20),Z4527,Z7523,(R Z960 u20 20)⟩,⟨Z1770,(R Z5389 u20 20),Z1770,Z1770⟩,⟨(R u113 Z2617 113),(R Z5716 u100 100),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3661,Z6550,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4143,Z6858,(R u1 Z100 1)⟩,⟨(R (R Z1223 u20 20) u56 56),Z4692,Z7789,(R (R Z1223 u20 20) u56 56)⟩,⟨(R u109 Z2116 109),(R Z5495 u56 56),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2968 u60 60),(R (R Z5828 u56 56) u103 103),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4327,(R Z7154 u44 44),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1410,(R Z5123 u56 56),Z1410,Z1410⟩,⟨(R u109 Z2319 109),Z5576,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,(R Z6074 u44 44),Z3209,Z3209⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4443,(R Z7335 u88 88),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),(R Z5327 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z5657,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,Z6368,Z3498,Z3498⟩⟩,⟨⟨Z1023,(R Z4556 u100 100),(R (R Z7571 u44 44) u88 88),Z1023⟩,⟨(R u45 Z1873 45),(R (R Z5413 u20 20) u56 56),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2719 113),(R Z5734 u56 56),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3715,Z6590,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,Z4166,Z6912,Z141⟩,⟨Z1309,Z4730,Z1309,Z1309⟩,⟨Z2176,(R Z5517 u56 56),Z2176,Z2176⟩,⟨Z2997,(R Z5859 u56 56),Z2997,Z2997⟩⟩,⟨⟨Z455,(R Z4355 u56 56),Z7207,Z455⟩,⟨(R u124 Z1452 124),Z5142,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2336 45),(R Z5598 u100 100),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3318,Z6136,Z3318,Z3318⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4472,Z7359,(R u15 (R Z750 u13 13) 15)⟩,⟨Z1606,(R Z5346 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2527 49),Z5675,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3551,Z6436,Z3551,Z3551⟩⟩,⟨⟨Z1095,Z4596,(R Z7644 u88 88),Z1095⟩,⟨Z1948,(R Z5435 u103 103),Z1948,Z1948⟩,⟨Z2774,(R Z5759 u100 100),Z2774,Z2774⟩,⟨Z3760,Z6678,Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39385 ok39385)
