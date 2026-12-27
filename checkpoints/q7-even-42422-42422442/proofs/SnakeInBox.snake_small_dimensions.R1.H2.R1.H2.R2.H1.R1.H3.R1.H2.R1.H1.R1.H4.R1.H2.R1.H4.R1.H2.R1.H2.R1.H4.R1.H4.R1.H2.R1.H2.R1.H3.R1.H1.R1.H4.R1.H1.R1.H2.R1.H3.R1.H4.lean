import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s40329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 1108019659154571380) (lf 57349)) (node (lf 15771984011) (lf 8264898036627138740254) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614601) (lf 9371810776238875213870) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789388457) (lf 138554572243028) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 110512261111941) (lf 3359067) (lf 882806691430170636) (lf 110512261111941)) (node (lf 101716973740181) (lf 8265105202209998159902) (lf 101716973740181) (lf 101716973740181)) (node (lf 1513254010252525640) (lf 9150503893848021368884) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1080995317913796782) (lf 137998104920076) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013723795) (lf 86867056287774) (lf 8560226080294565445652) (lf 12013723795)) (node (lf 1548459) (lf 8265060171711282511912) (lf 1548459) (lf 1548459)) (node (lf 12765696389844770111562) (lf 900825483825446976) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 113039213253971785714155574) (lf 1098963531162615828) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 15101075615) (lf 1008916280780783688) (lf 129754720993328) (lf 15101075615)) (node (lf 1597507) (lf 900814488709169196) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 1080987069293789256) (lf 1925349) (lf 1925349)) (node (lf 9408965512754617893054) (lf 127555698122856) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597587) (lf 3506479) (lf 7674584199774221926408) (lf 1597587)) (node (lf 103915460010125) (lf 8264925058224903012382) (lf 103915460010125) (lf 103915460010125)) (node (lf 99740291179273090748661770) (lf 131953072914478) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 9298276029010826690656) (lf 16040960235) (lf 16040960235))) (node (node (lf 3020005381) (lf 3211625) (lf 828744804337893390) (lf 3020005381)) (node (lf 9002857885867424759956) (lf 7084324435803647606824) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 9150548929844295155764) (lf 16309182611) (lf 16309182611)) (node (lf 7986913395) (lf 1130537656284774412) (lf 7986913395) (lf 7986913395))) (node (node (lf 12080816260) (lf 107213658685480) (lf 891813891356016662) (lf 12080816260)) (node (lf 4362575917) (lf 8265105207707556298792) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 963875879145553984) (lf 6510321749) (lf 6510321749)) (node (lf 135805189939383) (lf 1062934734277804054) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125906229469349) (lf 123151745400899) (lf 1071984262045827120) (lf 125906229469349)) (node (lf 125907840344261) (lf 94563637772332) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 1008918473160163404) (lf 7315693637) (lf 7315693637)) (node (lf 16980385985) (lf 1062957274601717828) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 8560181037701221892104) (lf 11074084997)) (node (lf 11142328850567594852366) (lf 8264961087021922041886) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 112713566560397) (lf 9371954891426951331886) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639757) (lf 1130484879457419272) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43432789794823) (lf 3228021) (lf 936849887092932622) (lf 43432789794823)) (node (lf 135802505339063) (lf 9371729708147047514152) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426781003799) (lf 900819986669961270) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528305913909) (lf 936833944174329870) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118208171532423) (lf 864786790262095907) (lf 1044925280483147812) (lf 118208171532423)) (node (lf 4362592303) (lf 783720898397323308) (lf 4362592303) (lf 4362592303)) (node (lf 6510338127) (lf 9371909865326282195008) (lf 6510338127) (lf 6510338127)) (node (lf 16712130745) (lf 1044925283906158628) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282355847) (lf 136347495596099) (lf 1099005864776204392) (lf 12282355847)) (node (lf 98531217821732469624815622) (lf 1080987067414741036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 9372062994310682837068) (lf 1892455) (lf 1892455)) (node (lf 3260675) (lf 1098987171132375110) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3342663) (lf 828744804203675660) (lf 9597689991)) (node (lf 3691421747) (lf 918821191039942686) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806791) (lf 8265006135112823734324) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298226494919463764140) (lf 1062934733338279944) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171597) (lf 3539325) (lf 8560027921910960783380) (lf 1171597)) (node (lf 106115288703145) (lf 8265006128515753967656) (lf 106115288703145) (lf 106115288703145)) (node (lf 712789) (lf 1008906378532257846) (lf 712789) (lf 712789)) (node (lf 1135041812513980596) (lf 137998641790996) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 156134677839884) (lf 963875879145439267) (lf 8707755005684329529380) (lf 156134677839884)) (node (lf 12819226783) (lf 7896026213243641315372) (lf 12819226783) (lf 12819226783)) (node (lf 15101321425) (lf 9371864833728054919240) (lf 15101321425) (lf 15101321425)) (node (lf 2072701) (lf 138002668585008) (lf 2072701) (lf 2072701))) (node (node (lf 12416524425) (lf 1144037459110920259) (lf 9076861042636729712710) (lf 12416524425)) (node (lf 4899528713) (lf 9371756733043346669614) (lf 4899528713) (lf 4899528713)) (node (lf 1892551) (lf 136355548954702) (lf 1892551) (lf 1892551)) (node (lf 3244301) (lf 1071984265065775208) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286727) (lf 3490079) (lf 828739306377019400) (lf 286727)) (node (lf 24741897609229) (lf 6420241643651337650206) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 1080973873409228846) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 1144052852273938516) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1006739467) (lf 3318163) (lf 7674737324360576057356) (lf 1006739467)) (node (lf 103916265447589) (lf 9371909846634584522782) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178579145) (lf 963869282075787316) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107241) (lf 1130511268005314572) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 172051) (lf 131954482855966) (lf 9076861015148939018260) (lf 172051)) (node (lf 1564843) (lf 9371864816135868874792) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 1080973874617188416) (lf 2056413) (lf 2056413)) (node (lf 140204444672231) (lf 738675561106538518) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 352291) (lf 112163272900684) (lf 936856480001851440) (lf 352291)) (node (lf 680003) (lf 1080973873275011116) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1117024662405972040) (lf 1990887) (lf 1990887)) (node (lf 17114833089) (lf 130854233006190) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 1409359877) (lf 3326257) (lf 936823494652854280) (lf 1409359877)) (node (lf 1062952877763674276) (lf 7527082316872943042590) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1053954476615417994) (lf 963865983540953134) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943787) (lf 1144050660901109880) (lf 16040943787) (lf 16040943787))) (node (node (lf 11610988683) (lf 3178861) (lf 7231862345302922264590) (lf 11610988683)) (node (lf 1499191) (lf 774711500521963560) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 9298167918430513791028) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 698140415144149006) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080563207) (lf 878297596391964716) (lf 1107986673470193686) (lf 2080563207)) (node (lf 499765) (lf 9371909852132142661672) (lf 499765) (lf 499765)) (node (lf 6241820749) (lf 1135012667535769664) (lf 6241820749) (lf 6241820749)) (node (lf 9150697582724241866934) (lf 1098963531296833558) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 125906229436549) (lf 136347495546947) (lf 1044942878038360132) (lf 125906229436549)) (node (lf 1026932878649893058) (lf 1116987273641574444) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6778560549) (lf 1144026463994544204) (lf 6778560549) (lf 6778560549)) (node (lf 16175079617) (lf 1098986071620747332) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 9002947931467330224136) (lf 13221601413)) (node (lf 16040583343) (lf 7379562407478526738462) (lf 16040583343) (lf 16040583343)) (node (lf 130306155323533) (lf 9298276001523035996206) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823917) (lf 85221278351368) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961593105863866925062) (lf 3211639) (lf 7674737325460087685134) (lf 9961593105863866925062)) (node (lf 12282388631) (lf 7896017203845363302440) (lf 12282388631) (lf 12282388631)) (node (lf 135804116164759) (lf 9371846809433940754486) (lf 135804116164759) (lf 135804116164759)) (node (lf 112434528969722038816768052) (lf 1062934733740933134) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 963857191810515078) (lf 1008913530592428078) (lf 891813892295540772) (lf 963857191810515078)) (node (lf 4228309023) (lf 9150368781461153497132) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 9371954901322555981888) (lf 8523604055) (lf 8523604055)) (node (lf 136905641238713) (lf 1071946881670430756) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 126456052433064) (lf 139646433132579) (lf 1108019661100728436) (lf 126456052433064)) (node (lf 1035937878814244998) (lf 1117024660526923820) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 16106815566) (lf 7986864231) (lf 7986864231)) (node (lf 3350935) (lf 1044949473161969744) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3359055) (lf 738667307924226060) (lf 10134610055)) (node (lf 16308936883) (lf 9298077834343338311710) (lf 16308936883) (lf 16308936883)) (node (lf 43435743043599) (lf 9371810779537410097204) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438324271) (lf 1098963530357309448) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1712271) (lf 3441023) (lf 882786895388868628) (lf 1712271)) (node (lf 1116998273120780468) (lf 7527172394363048755240) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510256201) (lf 8265105215404137693238) (lf 6510256201) (lf 6510256201)) (node (lf 69827109511271) (lf 882790749048438804) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1302559) (lf 1116998268757762112) (lf 8560226089090658467876) (lf 1302559)) (node (lf 1581121) (lf 9297978762848117375020) (lf 1581121) (lf 1581121)) (node (lf 1843421) (lf 1144024264971239496) (lf 1843421) (lf 1843421)) (node (lf 16980549869) (lf 138004547862576) (lf 16980549869) (lf 16980549869))) (node (node (lf 128105521160357) (lf 1135043458626453624) (lf 9076843033735778336848) (lf 128105521160357)) (node (lf 44535120437257) (lf 819750795330633774) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 1144050653250650190) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3211535) (lf 1108013062084804712) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 828743704423596040) (lf 1138821)) (node (lf 59926672416805) (lf 7895981169550786134046) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560226109437932765320) (lf 8265060175009817395246) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579048063176) (lf 1117024663345496150) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476770955) (lf 3514795) (lf 8707800028486463782924) (lf 11476770955)) (node (lf 134702591025317) (lf 9371954882630858309662) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206729) (lf 1144013269854961716) (lf 15101206729) (lf 15101206729)) (node (lf 132507192074449) (lf 1130517865075179532) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 696341) (lf 774711499381112872) (lf 7305649325995941199894) (lf 696341)) (node (lf 1466523) (lf 1116985074618318888) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 918839882334961728) (lf 2056415) (lf 2056415)) (node (lf 136905775440055) (lf 138001058545686) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 88253503491431971867082756) (lf 1008918479804039244) (lf 1062958370958917680) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 918828887218683948) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 9372081006510169096264) (lf 1990851) (lf 1990851)) (node (lf 17114734817) (lf 135252279517302) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 936849886690279432) (lf 2483134469)) (node (lf 1433647) (lf 1080962877219045406) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1135002771931168814) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478797) (lf 90170356359204) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13758472325) (lf 3342701) (lf 8707601871202370748430) (lf 13758472325)) (node (lf 11437512784544503578646) (lf 9297933724652820332584) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7852433429) (lf 9372062981116543303732) (lf 7852433429) (lf 7852433429)) (node (lf 16577880243) (lf 85221681004558) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650327059) (lf 918828887084204067) (lf 8560226081394077073430) (lf 30238650327059)) (node (lf 1024061) (lf 9371954888128416448552) (lf 1024061) (lf 1024061)) (node (lf 761933) (lf 131954280923200) (lf 761933) (lf 761933)) (node (lf 66528440393833) (lf 138001058660388) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1026919682362613892) (lf 139651063988302) (lf 1071965575314260038) (lf 1026919682362613892)) (node (lf 1026932878448541828) (lf 1008900880974118956) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241445) (lf 1080987069562224716) (lf 15638241445) (lf 15638241445)) (node (lf 1144052859925168320) (lf 936857584546742342) (lf 1144052859925168320) (lf 1144052859925168320)))) (node (node (node (lf 7231862348606289805445) (lf 3260741) (lf 7674485122781442850828) (lf 7231862348606289805445)) (node (lf 35737416622125) (lf 8265006123018195828766) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132676) (lf 7379517383576880857140) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 882790748243132424) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745222795) (lf 3187075) (lf 9076861011850404134926) (lf 11745222795)) (node (lf 16577454263) (lf 9297969753449839362088) (lf 16577454263) (lf 16577454263)) (node (lf 1108007568553951430) (lf 9298077847537477845046) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028069) (lf 1098963530759962638) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1543675913) (lf 1008905279020367907) (lf 1071957877390688292) (lf 1543675913)) (node (lf 8523341855) (lf 7379508371979579588652) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 9298276011418640646208) (lf 8523603999) (lf 8523603999)) (node (lf 1024123) (lf 1107975678689460260) (lf 1024123) (lf 1024123))) (node (node (lf 1384489) (lf 1117010363385823267) (lf 9002947964452679057476) (lf 1384489)) (node (lf 44535120453701) (lf 9372062976718496792620) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 1008923970718318670) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 1071971070926241872) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 7674584201973245181964) (lf 13355901063)) (node (lf 1089971177462849682) (lf 131951999172638) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 100949364644900102929465414) (lf 1080973873811882036) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735787) (lf 698136016963354636) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1712265) (lf 13086916643) (lf 891813891221798932) (lf 1712265)) (node (lf 499763) (lf 8265042157312772997160) (lf 499763) (lf 499763)) (node (lf 991317) (lf 9150593966940080570422) (lf 991317) (lf 991317)) (node (lf 69826975260727) (lf 936833944576983060) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1288081174635470862) (lf 1144019866924638272) (lf 8781695104366632828964) (lf 1288081174635470862)) (node (lf 1441187619047702576) (lf 864785692092792876) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942181) (lf 1117002666804412488) (lf 942181) (lf 942181)) (node (lf 9335178535360133824700) (lf 138005084799024) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1400875) (lf 6346436652957855711262) (lf 9076870070726705397868) (lf 1400875)) (node (lf 7047094345) (lf 9150404811357684154414) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803303) (lf 1117010363385823316) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408153) (lf 1099008061853302892) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 7305586267904576503816) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 9297933719155262193694) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 9371864819434403758126) (lf 1663051) (lf 1663051)) (node (lf 9150666052579047833768) (lf 9372062999808240975958) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7453250302387237781643) (lf 3260771) (lf 6051198666989325418510) (lf 7453250302387237781643)) (node (lf 134702859460757) (lf 9298275992726942973982) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 1116991671688134708) (lf 5839167571) (lf 5839167571)) (node (lf 16175177937) (lf 1130533258238197772) (lf 16175177937) (lf 16175177937))) (node (node (lf 10000416900) (lf 900812289282998307) (lf 101165136478230) (lf 10000416900)) (node (lf 2056347) (lf 1008898681950863400) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 9150503900445091135552) (lf 1728667) (lf 1728667)) (node (lf 135805995245751) (lf 1130512368188047382) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517413531813) (lf 1144026468625399884) (lf 1062963868517138480) (lf 99517413531813)) (node (lf 97926090784102505085681668) (lf 1080976072298299436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 1117004865827618892) (lf 7852597349) (lf 7852597349)) (node (lf 16980582625) (lf 936856485035114564) (lf 16980582625) (lf 16980582625)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 7305793433487435923464) (lf 4630814725)) (node (lf 11142328850567662002218) (lf 7379517371482252951582) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 100344827885064449117683724) (lf 9298122879135705120814) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429788191944845590572) (lf 1130480481410842632) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1171471) (lf 3309935) (lf 101164599607310) (lf 1171471)) (node (lf 12416639155) (lf 7895990182247599030312) (lf 12416639155) (lf 12416639155)) (node (lf 7986667591) (lf 7896071254737473241142) (lf 7986667591) (lf 7986667591)) (node (lf 68727597867123) (lf 882790748645785614) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 100615985488019) (lf 1008900880973791267) (lf 101166076002340) (lf 100615985488019)) (node (lf 16980091061) (lf 9298275998224501112872) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 8265105220901695832128) (lf 16980353229) (lf 16980353229)) (node (lf 16712130805) (lf 891802894427799588) (lf 16712130805) (lf 16712130805))) (node (node (lf 15503581353) (lf 16106815523) (lf 1071971072872398928) (lf 15503581353)) (node (lf 56630151012359) (lf 1144008871808499756) (lf 56630151012359) (lf 56630151012359)) (node (lf 16443547845) (lf 1117024662674407500) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 1062958374113345606) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 828743704692031500) (lf 4764803079)) (node (lf 1369129474381430828) (lf 8265042151815214858270) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8707854107422429315212) (lf 9371765743541136310324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167116) (lf 936833943771676680) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938911371) (lf 3416479) (lf 828752501322055700) (lf 96217938911371)) (node (lf 101717107974313) (lf 7379562412976084877352) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108007568553853078) (lf 131953609785398) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1135043461982863588) (lf 698140415546802196) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 153933104447496) (lf 900827140743299136) (lf 8781532974780047196196) (lf 153933104447496)) (node (lf 17114341567) (lf 1080962878158569516) (lf 17114341567) (lf 17114341567)) (node (lf 14967038111) (lf 918844280784126024) (lf 14967038111) (lf 14967038111)) (node (lf 2072827) (lf 107762541953072) (lf 2072827) (lf 2072827))) (node (node (lf 57727649128457) (lf 1117015860944044099) (lf 8781587036667273412678) (lf 57727649128457)) (node (lf 5436416071) (lf 7896017207143898185774) (lf 5436416071) (lf 5436416071)) (node (lf 16040911047) (lf 131956428505166) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 1107999867945271376) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11342520455) (lf 3293523) (lf 9076536751577721241612) (lf 11342520455)) (node (lf 11363464594523139899412) (lf 131951999221790) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 44535523156041) (lf 918833285265195060) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773485231) (lf 698140415009931276) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5570207763) (lf 900806791724818462) (lf 1071957876316946452) (lf 5570207763)) (node (lf 417835) (lf 9371846801737359360040) (lf 417835) (lf 417835)) (node (lf 12691900407449786155080) (lf 9298276005921082507318) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 113039213253971786519593046) (lf 1062934734143586324) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 14966579351) (lf 109964249645128) (lf 107764488110128) (lf 14966579351)) (node (lf 12953559225) (lf 9150449846254446313516) (lf 12953559225) (lf 12953559225)) (node (lf 843811) (lf 1080981571735568456) (lf 843811) (lf 843811)) (node (lf 14093884496544365527102) (lf 108864000450630) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11611234443) (lf 7379454321087469649950) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614661) (lf 8265006131814288850990) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915945) (lf 1117015860944044116) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440925) (lf 1099009161364930670) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 90117) (lf 3408159) (lf 1130538762775740532) (lf 90117)) (node (lf 1053937981860438154) (lf 1080956280149180446) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128106595147913) (lf 900815588623450158) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 139654083887188) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13490266249) (lf 3391835) (lf 936849886958714892) (lf 13490266249)) (node (lf 99517816152213) (lf 1080981568916996126) (lf 99517816152213) (lf 99517816152213)) (node (lf 1513262256791076936) (lf 9298077846437966217268) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1144046262788374702) (lf 101165472776204) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14161207443) (lf 107212987596830) (lf 8707800032884510294036) (lf 14161207443)) (node (lf 1548443) (lf 1080976072029863976) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 900825484228100160) (lf 1827037) (lf 1827037)) (node (lf 140204444672243) (lf 1130537656821645332) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1843393) (lf 131954817695811) (lf 134152767569968) (lf 1843393)) (node (lf 565315) (lf 900814489111822380) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 9150593976835685220424) (lf 1990885) (lf 1990885)) (node (lf 17114833145) (lf 138004280049768) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 873778601320824964) (lf 3211569) (lf 101164196954120) (lf 873778601320824964)) (node (lf 130304812884133) (lf 1080959578684112926) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 1116988373153202222) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 9372063005305799114848) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167489029) (lf 3228009) (lf 7674521152677973508110) (lf 5167489029)) (node (lf 9002839869819446395028) (lf 7379472340983537303592) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1089988771729391762) (lf 9298122882434240004148) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852679251) (lf 1107970729880502284) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237015) (lf 131954482937896) (lf 936849887629803542) (lf 1237015)) (node (lf 532541) (lf 1080981569588084776) (lf 532541) (lf 532541)) (node (lf 6510321741) (lf 1008911876090347584) (lf 6510321741) (lf 6510321741)) (node (lf 9372063017957968363734) (lf 1130533258909286422) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 99517413499013) (lf 123158389325902) (lf 1108015258624950320) (lf 99517413499013)) (node (lf 112713432342661) (lf 963864884029276204) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 131955086229580) (lf 7315693605) (lf 7315693605)) (node (lf 16712081633) (lf 1130533261996294212) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 8781541966586139164680) (lf 13221568645)) (node (lf 11745452175) (lf 1080963976730689566) (lf 11745452175) (lf 11745452175)) (node (lf 130306155323589) (lf 1117024660661141550) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 698140414741495816) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43433863667727) (lf 3277173) (lf 1071957875914293262) (lf 43433863667727)) (node (lf 12416639127) (lf 7084360464600666636328) (lf 12416639127) (lf 12416639127)) (node (lf 65426780905495) (lf 8265042165009354391606) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329300533) (lf 1130517865209397262) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 118209782210711) (lf 900815587817930787) (lf 1098968476816900132) (lf 118209782210711)) (node (lf 4362592287) (lf 7895990184446622285868) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 1080987068756918336) (lf 8523620447) (lf 8523620447)) (node (lf 136905775456441) (lf 1130531060825522212) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15503646895) (lf 136352529055828) (lf 1108013064030961768) (lf 15503646895)) (node (lf 127008023060679) (lf 9150593961442522431532) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 9372081008709192351820) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 1130537660177088582) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3293515) (lf 7305586270103599759372) (lf 10134560903)) (node (lf 92487031301390908245950482) (lf 8265060166213724373022) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523106831) (lf 1080969475765305396) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298240007367613317292) (lf 1130533257969762312) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14026924173) (lf 3359103) (lf 9002749779680795328532) (lf 14026924173)) (node (lf 136902151184565) (lf 1080969474959999016) (lf 136902151184565) (lf 136902151184565)) (node (lf 794711) (lf 131953609834550) (lf 794711) (lf 794711)) (node (lf 1135043461982748852) (lf 101165472841748) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 156136825323532) (lf 1008911876090257472) (lf 8781541981979301953572) (lf 156136825323532)) (node (lf 17114325167) (lf 8264961094718503436332) (lf 17114325167) (lf 17114325167)) (node (lf 15101321425) (lf 109956800561224) (lf 15101321425) (lf 15101321425)) (node (lf 14020088513050675216444) (lf 127553751547952) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15637881001) (lf 1144037463741677664) (lf 8707908152260916215888) (lf 15637881001)) (node (lf 57729259986953) (lf 7379517380278345973806) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 138554572243022) (lf 1908841) (lf 1908841)) (node (lf 3293453) (lf 1130534363923857512) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548871) (lf 3522847) (lf 7674476113383164837896) (lf 548871)) (node (lf 59926403964941) (lf 7084324430306089467934) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035209) (lf 9371846805035894243374) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803241) (lf 1080987070233313366) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5033271307) (lf 3375457) (lf 8707754992490189996044) (lf 5033271307)) (node (lf 103916265447573) (lf 1080987066475216926) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027432137) (lf 1008905279020580916) (lf 14027432137) (lf 14027432137)) (node (lf 16175194349) (lf 891797947766325260) (lf 16175194349) (lf 16175194349))) (node (node (lf 5704425491) (lf 1116979577060089886) (lf 738672805482364950) (lf 5704425491)) (node (lf 1564827) (lf 963862685006020648) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 9150485886046581620800) (lf 1810587) (lf 1810587)) (node (lf 140204444672215) (lf 85222217875478) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 417827) (lf 112155823800355) (lf 1044942872669356080) (lf 417827)) (node (lf 1614019) (lf 9150485875051465343020) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1135039060915486792) (lf 1892547) (lf 1892547)) (node (lf 17114800369) (lf 138004682702958) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 2483101701) (lf 3277107) (lf 1044909887320358920) (lf 2483101701)) (node (lf 1062944631225090188) (lf 810734799982854174) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 1008901980485746734) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 1144052859924365436) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758472331) (lf 3195245) (lf 7305649321597894688782) (lf 13758472331)) (node (lf 65424633258007) (lf 7895981175048344272936) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241820741) (lf 9371954894725486215220) (lf 6241820741) (lf 6241820741)) (node (lf 16443662547) (lf 1130485979371716622) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691241495) (lf 878300894926897196) (lf 7674728322658879438870) (lf 3691241495)) (node (lf 8389107765) (lf 1080987067146305576) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 1144019866924728384) (lf 8389369941) (lf 8389369941)) (node (lf 9372063017957162926262) (lf 90170355744804) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 810742502202318980) (lf 136352529055822) (lf 1062957276547874884) (lf 810742502202318980)) (node (lf 918844288368394372) (lf 1135001672419491884) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906709733) (lf 8265105227498765598796) (lf 15906709733) (lf 15906709733)) (node (lf 1144052860462170336) (lf 1130537660042870852) (lf 1144052860462170336) (lf 1144052860462170336)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 9076734907762302648328) (lf 11074183301)) (node (lf 16040452239) (lf 7527136360068471586846) (lf 16040452239) (lf 16040452239)) (node (lf 130306960629957) (lf 9372062977818008420398) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 137997836484616) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961593105864873598986) (lf 3252619) (lf 8560181040999756775438) (lf 9961593105864873598986)) (node (lf 16577388723) (lf 8264952085320225423400) (lf 16577388723) (lf 16577388723)) (node (lf 135804653068487) (lf 8265060179407863906358) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104933028083) (lf 1130533258372415502) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 963870386419851410) (lf 131954482987054) (lf 936849888569327652) (lf 963870386419851410)) (node (lf 8523341879) (lf 9297942734051098345516) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 1117024661869101120) (lf 6376054815) (lf 6376054815)) (node (lf 16712016057) (lf 1130534359360454692) (lf 16712016057) (lf 16712016057))) (node (node (lf 126455515512966) (lf 139646433132611) (lf 7674737355146901635140) (lf 126455515512966)) (node (lf 8486466154191170060422) (lf 1135039059036438572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 136347495596110) (lf 7449927751) (lf 7449927751)) (node (lf 3457285) (lf 1130531063778312272) (lf 3457285) (lf 3457285)))) (node (node (node (lf 1171591) (lf 3457359) (lf 828752500785184780) (lf 1171591)) (node (lf 12282388627) (lf 86867056377886) (lf 12282388627) (lf 12282388627)) (node (lf 61028197556239) (lf 7527172400960118521908) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438291535) (lf 1130537656016338952) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155209) (lf 3473791) (lf 936830091722620948) (lf 1155209)) (node (lf 1116998273120780456) (lf 900812289685913640) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8120967253) (lf 1080981570527608886) (lf 8120967253) (lf 8120967253)) (node (lf 69827109511255) (lf 1130511268542185492) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1288063580368977934) (lf 1116999922857476160) (lf 8781587017975575740452) (lf 1288063580368977934)) (node (lf 1441187619047702576) (lf 9371765739143089799212) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843409) (lf 963880277192114248) (lf 1843409) (lf 1843409)) (node (lf 16980549821) (lf 130852286480432) (lf 16980549821) (lf 16980549821))) (node (node (lf 128104447385737) (lf 1144050657881211000) (lf 9003074071839315427408) (lf 128104447385737)) (node (lf 7047028805) (lf 7896026214343152943150) (lf 7047028805) (lf 7047028805)) (node (lf 108807751456828358694338600) (lf 1144052852273938510) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244303) (lf 1130538761970434152) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 7305577260705321746440) (lf 1204357)) (node (lf 33538393350157) (lf 8264916051025648255006) (lf 33538393350157) (lf 33538393350157)) (node (lf 1044945627757707400) (lf 1080976072432517166) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9150666052579048063144) (lf 1135039061855010902) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624254603) (lf 3539297) (lf 9002947933666353479692) (lf 13624254603)) (node (lf 134702591025301) (lf 1117024659587399710) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174948553) (lf 963869282075836468) (lf 16174948553) (lf 16174948553)) (node (lf 16175194321) (lf 1044920335097200652) (lf 16175194321) (lf 16175194321))) (node (node (lf 5704687637) (lf 878296496611885096) (lf 7674584207470803320854) (lf 5704687637)) (node (lf 2056371) (lf 1134999473396236328) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 918839882737614912) (lf 1826971) (lf 1826971)) (node (lf 136905775308983) (lf 882790749182656534) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 88255274378863047984037892) (lf 131955087138892) (lf 1071965570347876400) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 918828887621337132) (lf 1613893) (lf 1613893)) (node (lf 1089999768121016514) (lf 112155823816780) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17114734785) (lf 138005219573878) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 1044936277747367944) (lf 4630618117)) (node (lf 61026184060943) (lf 9150395795362336374814) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 1144009971320127534) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478765) (lf 108862054031430) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13758734477) (lf 3162479) (lf 8781388847497343172622) (lf 13758734477)) (node (lf 1396180759362289686) (lf 7084333443002902364200) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 64327135043605) (lf 9372080995515052818484) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 137998239137806) (lf 16309182643) (lf 16309182643))) (node (node (lf 47830836371475) (lf 918841537910636588) (lf 8707800033984021921814) (lf 47830836371475)) (node (lf 12953559221) (lf 1117024660258488360) (lf 12953559221) (lf 12953559221)) (node (lf 1024093) (lf 1116998268757901376) (lf 1024093) (lf 1024093)) (node (lf 8121147509) (lf 882795697320525860) (lf 8121147509) (lf 8121147509))) (node (node (lf 1026919682631049348) (lf 117653516222499) (lf 1107994372333289542) (lf 1026919682631049348)) (node (lf 1630279) (lf 131952938745900) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 9150593979034708475980) (lf 16443613413) (lf 16443613413)) (node (lf 1144050660901912768) (lf 1130517868967493702) (lf 1144050660901912768) (lf 1144050660901912768)))) (node (node (node (lf 1105927) (lf 3293509) (lf 5534689831825006821388) (lf 1105927)) (node (lf 35737416622121) (lf 1080969474288910366) (lf 35737416622121) (lf 35737416622121)) (node (lf 8117504253868195217548) (lf 7896026217641687826484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 1130511267736879112) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671480967) (lf 3219847) (lf 828744804740546580) (lf 10671480967)) (node (lf 16577388695) (lf 9371756729744811786280) (lf 16577388695) (lf 16577388695)) (node (lf 999917328870719638) (lf 9371864823832450269238) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104933028021) (lf 1130537656418992142) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 188437) (lf 1008913530995081268) (lf 7305793448880598712356) (lf 188437)) (node (lf 12953575607) (lf 7527082324569524437036) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 9372062987713613070400) (lf 15101321431) (lf 15101321431)) (node (lf 1040507) (lf 1130538757407031332) (lf 1040507) (lf 1040507))) (node (node (lf 26940786647049) (lf 1135024766928781398) (lf 9076861041537218084932) (lf 26940786647049)) (node (lf 4899528773) (lf 9372080991117006307372) (lf 4899528773) (lf 4899528773)) (node (lf 15638257863) (lf 131955757334606) (lf 15638257863) (lf 15638257863)) (node (lf 3178761) (lf 1130534362313244752) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1630343) (lf 3293521) (lf 8560027917512914272268) (lf 1630343)) (node (lf 1482805) (lf 1116979577060179998) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465358) (lf 9150485879449511854132) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090799) (lf 1130481581190922252) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 114358739894408) (lf 16107724835) (lf 936849887495585812) (lf 114358739894408)) (node (lf 499755) (lf 1080973873006575656) (lf 499755) (lf 499755)) (node (lf 794697) (lf 9298167919530025418806) (lf 794697) (lf 794697)) (node (lf 69826975162455) (lf 1130517865612050452) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10551960982613777367054) (lf 918844288233209928) (lf 9076843009546522525732) (lf 10551960982613777367054)) (node (lf 175926223028272) (lf 7896071249239915102252) (lf 175926223028272) (lf 175926223028272)) (node (lf 827427) (lf 1135017065582329928) (lf 827427) (lf 827427)) (node (lf 2089087) (lf 138005219033136) (lf 2089087) (lf 2089087))) (node (node (lf 3154485291) (lf 6420223629252828135454) (lf 9076897092324469669996) (lf 3154485291)) (node (lf 5436416009) (lf 9371765740242601426990) (lf 5436416009) (lf 5436416009)) (node (lf 132506789404873) (lf 1135024762163740756) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424537) (lf 1130537662727225452) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 7674521149379438624776) (lf 1597575)) (node (lf 90673421238059478307651596) (lf 7084333437505344225310) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302231115) (lf 95663149400110) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052578913616040) (lf 1117024664016584800) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1155085) (lf 3309923) (lf 828743704826249230) (lf 1155085)) (node (lf 134702322458773) (lf 9372062969021915398174) (lf 134702322458773) (lf 134702322458773)) (node (lf 102158438002440724053245970) (lf 1144013269855010868) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175145169) (lf 1071941932861472780) (lf 16175145169) (lf 16175145169))) (node (node (lf 12080816274) (lf 900827139132686376) (lf 891795194289455126) (lf 12080816274)) (node (lf 9224227824150015983770) (lf 131952670310440) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 9298077853035035983936) (lf 2056395) (lf 2056395)) (node (lf 140204310323415) (lf 936833944711200790) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 95119098552453) (lf 5637783619) (lf 1071971067906097200) (lf 95119098552453)) (node (lf 97926681079912863791333380) (lf 9150503889449974857772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1135019264605536332) (lf 7047258181) (lf 7047258181)) (node (lf 16980582593) (lf 1130517868833275972) (lf 16980582593) (lf 16980582593)))) (node (node (node (lf 78582687194285503361908741) (lf 3391803) (lf 7674728314962298044424) (lf 78582687194285503361908741)) (node (lf 11142328842871013457934) (lf 7527091324072197799966) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 100344827939109294114947084) (lf 1080987067548958766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429720636300764741676) (lf 698136016694919176) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 25840603750411) (lf 3482023) (lf 936826793187737614) (lf 25840603750411)) (node (lf 135802102669491) (lf 8264925063722461151272) (lf 135802102669491) (lf 135802102669491)) (node (lf 5839052823) (lf 8265006136212335362102) (lf 5839052823) (lf 5839052823)) (node (lf 68727329415221) (lf 1130511268139532302) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118208171532435) (lf 1008913530458210348) (lf 882795691481890852) (lf 118208171532435)) (node (lf 16980091053) (lf 9372080988917983051816) (lf 16980091053) (lf 16980091053)) (node (lf 138553499295948) (lf 1080981571198697536) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905775554793) (lf 1130512369127571492) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282306695) (lf 16106815555) (lf 1098992670636671056) (lf 12282306695)) (node (lf 98531217821735768226848834) (lf 8265105209906579554348) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443547813) (lf 1135039061183922252) (lf 16443547813) (lf 16443547813)) (node (lf 3195139) (lf 1130533262130511942) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543626759) (lf 3227975) (lf 7231790286609372577804) (lf 1543626759)) (node (lf 1369129474381430824) (lf 1080973872335487006) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8707854109071898083468) (lf 7379562419573154644020) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167084) (lf 1130517864806744072) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96217938911367) (lf 3441021) (lf 7231862348601457147924) (lf 96217938911367)) (node (lf 136901614297269) (lf 864783492666884136) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076798001593970114710) (lf 1116992771199713334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040563618513076) (lf 738675560972320788) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1302683) (lf 107215269249088) (lf 9076680879959936892964) (lf 1302683)) (node (lf 12819292335) (lf 9297969755648862617644) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 8265060189303468556360) (lf 17114587295) (lf 17114587295)) (node (lf 2089211) (lf 138001863180336) (lf 2089211) (lf 2089211))) (node (node (lf 12416524453) (lf 1117015865977405536) (lf 9002947965552190685254) (lf 12416524453)) (node (lf 57729796874311) (lf 8264952088618760306734) (lf 57729796874311) (lf 57729796874311)) (node (lf 1958119) (lf 1117015860944044110) (lf 1958119) (lf 1958119)) (node (lf 3326217) (lf 1130538760359821392) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13490004103) (lf 3342675) (lf 101164465389580) (lf 13490004103)) (node (lf 11363716799950764785684) (lf 1116979577060229150) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 53331750412365) (lf 918833285667848244) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452463) (lf 738675560435449868) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10134659219) (lf 900827138461597726) (lf 8560172037099036901396) (lf 10134659219)) (node (lf 11585104751533025017898) (lf 918826688195428392) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 778333) (lf 9372062982216054931510) (lf 778333) (lf 778333)) (node (lf 113039213253971786519593014) (lf 1130533258775068692) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 8191210140077751713934) (lf 109956800512035) (lf 108863999754288) (lf 8191210140077751713934)) (node (lf 12953559225) (lf 9298023798844391161900) (lf 12953559225) (lf 12953559225)) (node (lf 942115) (lf 9150548940839411433544) (lf 942115) (lf 942115)) (node (lf 115457101795695841518534718) (lf 138001998348358) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15772000427) (lf 7527028273677414498334) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 1080969475362652206) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 1135030259721961556) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473693) (lf 1130537662861443182) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 286725) (lf 3440927) (lf 5460866824533992112136) (lf 286725)) (node (lf 1417261) (lf 9297915704756752678942) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 7896107279136445759534) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899561) (lf 1135043453861691476) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 900812293645844612) (lf 3473755) (lf 1062950676525318156) (lf 900812293645844612)) (node (lf 134702322573477) (lf 9150548917749667250206) (lf 134702322573477) (lf 134702322573477)) (node (lf 1513262256791060552) (lf 9371864822732938641460) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1144046262788341934) (lf 138001058463756) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7748434236364146507923) (lf 1008893184392585246) (lf 8781587009179482718228) (lf 7748434236364146507923)) (node (lf 2056381) (lf 9150503887250951602216) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 7896107289032050409536) (lf 1810643) (lf 1810643)) (node (lf 136905775538391) (lf 1107970730417373204) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 15033958558) (lf 131954818703432) (lf 135252279214128) (lf 15033958558)) (node (lf 581699) (lf 7896107278036934131756) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 9298167929425630068808) (lf 1876163) (lf 1876163)) (node (lf 17114833137) (lf 129754721378412) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 1089541) (lf 3244337) (lf 882780298319101960) (lf 1089541)) (node (lf 130303739076749) (lf 9371729702649489375262) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 1135002771931119662) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 9372081019704308629600) (lf 15906726059) (lf 15906726059))) (node (node (lf 5167751181) (lf 3309929) (lf 738668407435853838) (lf 5167751181)) (node (lf 9002857884217955877012) (lf 7527046293573482151976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933445) (lf 1080987067951611956) (lf 5704933445) (lf 5704933445)) (node (lf 7986896979) (lf 1130538755796418572) (lf 7986896979) (lf 7986896979))) (node (node (lf 2080563219) (lf 1116999921246863400) (lf 1044936278686892054) (lf 2080563219)) (node (lf 8389140541) (lf 9150548923247225389096) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 131954280874048) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957968363702) (lf 1071941933532561430) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 125906229502117) (lf 16107724878) (lf 891820490707484740) (lf 125906229502117)) (node (lf 125907571875973) (lf 1008900880974069804) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564549) (lf 1117004865827668044) (lf 7852564549) (lf 7852564549)) (node (lf 16712081601) (lf 1071964473856475204) (lf 16712081601) (lf 16712081601)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 8560226073697495678984) (lf 10000375941)) (node (lf 16040452267) (lf 9297978755151535980574) (lf 16040452267) (lf 16040452267)) (node (lf 114912724033677) (lf 1135039059170656302) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 738675560167014408) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961448981879698046982) (lf 3309941) (lf 7674728318260832927758) (lf 9961448981879698046982)) (node (lf 16577405111) (lf 7379508369780556333096) (lf 16577405111) (lf 16577405111)) (node (lf 135804116164807) (lf 1080973873946099766) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329169461) (lf 1044920335231418382) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145159) (lf 107214061289518) (lf 1107975676205858852) (lf 118209782145159)) (node (lf 8523358271) (lf 8264925065921484406828) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 9150593972437638709312) (lf 6510338079) (lf 6510338079)) (node (lf 16712114409) (lf 1062939682415673380) (lf 16712114409) (lf 16712114409))) (node (node (lf 15503581319) (lf 138546787287107) (lf 1099008063799459948) (lf 15503581319)) (node (lf 118210990497927) (lf 9298167914032467279916) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 117653516222542) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 1107994370387132486) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 3457357) (lf 7674521151578461880332) (lf 1122439)) (node (lf 12282405043) (lf 1080976071358775326) (lf 12282405043) (lf 12282405043)) (node (lf 52232238784527) (lf 9150449850652492824628) (lf 52232238784527) (lf 52232238784527)) (node (lf 1957999) (lf 1071941932593037320) (lf 1957999) (lf 1957999))) (node (node (lf 1171593) (lf 3383707) (lf 9076536755975767752724) (lf 1171593)) (node (lf 136901614280873) (lf 9298023796645367906344) (lf 136901614280873) (lf 136901614280873)) (node (lf 712777) (lf 1116992771199762486) (lf 712777) (lf 712777)) (node (lf 2023543) (lf 101165002874900) (lf 2023543) (lf 2023543))) (node (node (lf 156136825651220) (lf 1008913531800387648) (lf 9002902910864219226148) (lf 156136825651220)) (node (lf 17114325151) (lf 1080963977670213676) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 963880277192065096) (lf 1843423) (lf 1843423)) (node (lf 14020088513050138345532) (lf 138004279394352) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15637749897) (lf 136355549569144) (lf 8781695128555888640080) (lf 15637749897)) (node (lf 5436416069) (lf 7527091332868290822190) (lf 5436416069) (lf 5436416069)) (node (lf 13282196222757368004680) (lf 139654083887182) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326221) (lf 1099005862830047336) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 7674485120582419595272) (lf 77978150488493595035746308)) (node (lf 33538393350181) (lf 7527046288075924013086) (lf 33538393350181) (lf 33538393350181)) (node (lf 1044949476249747652) (lf 918829986730311726) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132506789159081) (lf 9150593984532266614870) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5033287691) (lf 3408225) (lf 9076689873965052117004) (lf 5033287691)) (node (lf 134702859493557) (lf 9150593953745941037086) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101206733) (lf 131953475567668) (lf 15101206733) (lf 15101206733)) (node (lf 132507192107217) (lf 1130512367516958732) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 172037) (lf 1134993975838007326) (lf 828752501456273430) (lf 172037)) (node (lf 2056383) (lf 1008898681950814248) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 9298059838636526469184) (lf 1827027) (lf 1827027)) (node (lf 140204444672183) (lf 137998776008726) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1351717) (lf 112163272949836) (lf 936857579513495600) (lf 1351717)) (node (lf 1630403) (lf 9298059827641410191404) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1144046260170244168) (lf 1990891) (lf 1990891)) (node (lf 17114800353) (lf 134152767889524) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 4630585349) (lf 3309875) (lf 882806691161735176) (lf 4630585349)) (node (lf 1062952877763674252) (lf 7896017198347805163550) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551710733) (lf 131953072963630) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 9372081032898448162936) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835723) (lf 3244397) (lf 7674584203072756809742) (lf 112711552835723)) (node (lf 1396149973036711958) (lf 8264916056523206393896) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 7852433477) (lf 1117024661063794740) (lf 7852433477) (lf 7852433477)) (node (lf 16443662515) (lf 738675560569667598) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838725143) (lf 900814488306475052) (lf 8560172038198548529174) (lf 5838725143)) (node (lf 499757) (lf 9150593959243499175976) (lf 499757) (lf 499757)) (node (lf 761941) (lf 963875879145603136) (lf 761941) (lf 761941)) (node (lf 9372058511608756486326) (lf 137999715532836) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1026919682631073957) (lf 138551552344142) (lf 936857586492899398) (lf 1026919682631073957)) (node (lf 8412634141899923931268) (lf 1144008871808450604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 1080981572004003916) (lf 16443580645) (lf 16443580645)) (node (lf 1144052860462170304) (lf 1107993270875504708) (lf 1144052860462170304) (lf 1144052860462170304)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 9076861008551869251592) (lf 13221666949)) (node (lf 1071961176664260750) (lf 864777995511398430) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121509793800333) (lf 9372080992216517935150) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091565) (lf 101165472743432) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961593105864873598982) (lf 3277175) (lf 8560226076996030562318) (lf 9961593105864873598982)) (node (lf 135801968418967) (lf 1080962877890134056) (lf 135801968418967) (lf 135801968418967)) (node (lf 122609976533143) (lf 1080976072969388086) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641320629) (lf 1071941932995690510) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 963870385950048390) (lf 900827139937992756) (lf 1044936279626416164) (lf 963870385950048390)) (node (lf 4228243487) (lf 9371729710346070769708) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 1135039060378615872) (lf 8523604047) (lf 8523604047)) (node (lf 1121531563521933496) (lf 1098968479434702884) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 126456052383878) (lf 139651063988308) (lf 8560181070686570725444) (lf 126456052383878)) (node (lf 1035945575395639430) (lf 1144046258291195948) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 138546787287118) (lf 7986798663) (lf 7986798663)) (node (lf 3482023) (lf 1062963871671484496) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 3178833) (lf 7231862344203410636812) (lf 13355835527)) (node (lf 16308953267) (lf 963857187447881758) (lf 16308953267) (lf 16308953267)) (node (lf 52232104501263) (lf 900818887158333492) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826438094895) (lf 1107970729612066824) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14026907785) (lf 3506559) (lf 1062930883168043028) (lf 14026907785)) (node (lf 1116998273120764072) (lf 900812290088566824) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 794709) (lf 9150548930943806783542) (lf 794709) (lf 794709)) (node (lf 69827109511223) (lf 891797948303196180) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1288081172555022350) (lf 1135012667535679552) (lf 9002947946860493013028) (lf 1288081172555022350)) (node (lf 1441187619047702576) (lf 7527136367765052981292) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843877) (lf 1008916274136907848) (lf 843877) (lf 843877)) (node (lf 16980484317) (lf 138004682096688) (lf 16980484317) (lf 16980484317))) (node (node (lf 128105521160329) (lf 1144052852273938499) (lf 9076861048134287851600) (lf 128105521160329)) (node (lf 4899512329) (lf 8264961095818015064110) (lf 4899512329) (lf 4899512329)) (node (lf 13282196222757367775272) (lf 1008923970718318676) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3260687) (lf 1071986464089030764) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 7674512142180183867400) (lf 1597573)) (node (lf 59926672416781) (lf 1080958479172468766) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044949476249747592) (lf 9150503890549486485550) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8855486620552901755048) (lf 1144046261109768278) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476787339) (lf 3162467) (lf 9076734909961325903884) (lf 11476787339)) (node (lf 103915996881045) (lf 1135039058096914462) (lf 103915996881045) (lf 103915996881045)) (node (lf 16175079633) (lf 1008905279020630068) (lf 16175079633) (lf 16175079633)) (node (lf 16175177961) (lf 1130531059214909452) (lf 16175177961) (lf 16175177961))) (node (node (lf 5704687637) (lf 783718697226534947) (lf 8560027923010472411158) (lf 5704687637)) (node (lf 1400987) (lf 1144006672785195048) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 8265060184905422045248) (lf 1728715) (lf 1728715)) (node (lf 140204310421719) (lf 1130511268676403222) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88255274414891845003001860) (lf 1117004865827602467) (lf 1107994367903711280) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 7896125292435443646508) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1008918473160114252) (lf 1876069) (lf 1876069)) (node (lf 17114603713) (lf 891820488761327684) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 1062950676256882696) (lf 2483200005)) (node (lf 61026049810447) (lf 9297969747952281223198) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551661581) (lf 1080981569990737966) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792429645) (lf 129752774959212) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 112711552835717) (lf 3244399) (lf 9002749776382260445198) (lf 112711552835717)) (node (lf 1396180759832092694) (lf 7379481348182792060968) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 1761367) (lf 7379562420672666271798) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 101165472792590) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447049751) (lf 107213927071788) (lf 9076734915458884042774) (lf 47832447049751)) (node (lf 12953559213) (lf 1135039058768003112) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 1135012667535818816) (lf 15101305037) (lf 15101305037)) (node (lf 8121147497) (lf 1130511269615927332) (lf 8121147497) (lf 8121147497))) (node (node (lf 12282355881) (lf 123151745450051) (lf 1044949475108126800) (lf 12282355881)) (node (lf 47834058006599) (lf 1116987273641623596) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676933) (lf 9298167931624653324364) (lf 15906676933) (lf 15906676933)) (node (lf 1135043461647171776) (lf 1044943975603830854) (lf 1135043461647171776) (lf 1135043461647171776)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 6051198665889813790732) (lf 1006706695)) (node (lf 35737416605737) (lf 9150449838557864919070) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707800064226900869260) (lf 8264961099116549947444) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 891797947497889800) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745222791) (lf 3375485) (lf 7674521155976508391444) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 8264961092519480180776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 963870381587415094) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641205941) (lf 1107970730014720014) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 188425) (lf 1144013269854871604) (lf 7674728330355460833316) (lf 188425)) (node (lf 12953575599) (lf 810742496564248620) (lf 12953575599) (lf 12953575599)) (node (lf 17114603743) (lf 9372081002112122585152) (lf 17114603743) (lf 17114603743)) (node (lf 1007731) (lf 12349300784) (lf 1007731) (lf 1007731))) (node (node (lf 57727649128485) (lf 131956428505155) (lf 8560226107782356140102) (lf 57727649128485)) (node (lf 57729259987013) (lf 7527082325669036064814) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908967) (lf 1117010363385823310) (lf 1908967) (lf 1908967)) (node (lf 3211529) (lf 1098992668690514000) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3342673) (lf 8781388846397831544844) (lf 1122313)) (node (lf 64324987412517) (lf 1144001175227056158) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644899552838074382) (lf 9298059832039456702516) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192058031) (lf 698139315498287116) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1204243) (lf 878296495940796446) (lf 1044936278552674324) (lf 1204243)) (node (lf 516147) (lf 9150485872852442087464) (lf 516147) (lf 516147)) (node (lf 991329) (lf 9371954895824997842998) (lf 991329) (lf 991329)) (node (lf 69826975162423) (lf 1044920335634071572) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10671546511) (lf 109956397858851) (lf 9076861023945032040484) (lf 10671546511)) (node (lf 175926223011888) (lf 8265006130714777223212) (lf 175926223011888) (lf 175926223011888)) (node (lf 876647) (lf 1144024264971288648) (lf 876647) (lf 876647)) (node (lf 14093884496544902529118) (lf 107764488822852) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 90068884478223274941366282) (lf 6641584558137745408030) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 7527136368864564609070) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 1144031961552699476) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375389) (lf 1108015261108060268) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204363) (lf 3359023) (lf 738665108900970504) (lf 1204363)) (node (lf 95119232770189) (lf 783713202218582046) (lf 95119232770189) (lf 95119232770189)) (node (lf 7181295691) (lf 963865983540903982) (lf 7181295691) (lf 7181295691)) (node (lf 7449976939) (lf 1135039062526099552) (lf 7449976939) (lf 7449976939))) (node (node (lf 3020005387) (lf 3342691) (lf 7674512145478718750734) (lf 3020005387)) (node (lf 6936804533563976614036) (lf 9372080983420424912926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 8265105214304626065460) (lf 16309215443) (lf 16309215443)) (node (lf 1085498367919587536) (lf 1130534357749841932) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 98966046916740) (lf 918841537642201128) (lf 936831191234248726) (lf 98966046916740)) (node (lf 1548349) (lf 1116985074618368040) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 9371864829330008408128) (lf 1663131) (lf 1663131)) (node (lf 140204310323383) (lf 1130517865746268182) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 125905692598437) (lf 13086916686) (lf 1098992666072973360) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 9298077842039919706156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1144026463994495052) (lf 7047258149) (lf 7047258149)) (node (lf 16980517089) (lf 1044942876092203076) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 8560172030501967134728) (lf 9463472261)) (node (lf 91277957943850287122169870) (lf 819741999237611550) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114897932) (lf 9150593962542034059310) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873101) (lf 1130481580922486792) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43432789794827) (lf 3178869) (lf 1071934784022118414) (lf 43432789794827)) (node (lf 12819308727) (lf 1080959579355201576) (lf 12819308727) (lf 12819308727)) (node (lf 7986667543) (lf 1080969475899523126) (lf 7986667543) (lf 7986667543)) (node (lf 68727597867093) (lf 891797947900542990) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782145171) (lf 131954482970668) (lf 891802890870849572) (lf 118209782145171)) (node (lf 1135012671898681516) (lf 7379481350381815316524) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1826911) (lf 9150548936441364922432) (lf 1826911) (lf 1826911)) (node (lf 136905775554745) (lf 936838892849070116) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15503646889) (lf 16107724884) (lf 1107999869891428432) (lf 15503646889)) (node (lf 98530627489893313900199942) (lf 1080981569856520236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369543845) (lf 1144046260438679628) (lf 15369543845) (lf 15369543845)) (node (lf 3219847) (lf 1071965573368102982) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 3260743) (lf 7674512144379207122956) (lf 4764852231)) (node (lf 1369129474381414440) (lf 9150485867354883948574) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 61028331806795) (lf 864790090139303988) (lf 61028331806795) (lf 61028331806795)) (node (lf 8855504637150434525356) (lf 1044920334828765192) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 783713206178758790) (lf 3473789) (lf 7305649324896429572116) (lf 783713206178758790)) (node (lf 136902151184567) (lf 864783493069537320) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510272597) (lf 1135007169977630774) (lf 6510272597) (lf 6510272597)) (node (lf 1135043461982863540) (lf 1130493676355878932) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1269907) (lf 105558753960000) (lf 7674737337554715590692) (lf 1269907)) (node (lf 12819292319) (lf 7527091331768779194412) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 1080976074177347656) (lf 1843297) (lf 1843297)) (node (lf 2056435) (lf 108862053597232) (lf 2056435) (lf 2056435))) (node (node (lf 11342749833) (lf 1135030259721961539) (lf 9076734941847163109446) (lf 11342749833)) (node (lf 44535120453641) (lf 1080962878292787246) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 1135030259721961550) (lf 16577781959) (lf 16577781959)) (node (lf 3178765) (lf 1062977065811017832) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11342520453) (lf 3211609) (lf 891789696731316236) (lf 11342520453)) (node (lf 11363716799950764670996) (lf 1134993975838146590) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 53331750412361) (lf 8265060178308352278580) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788374758) (lf 1130493675819008012) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12013707411) (lf 107212987547678) (lf 8707745989688981749780) (lf 12013707411)) (node (lf 1564861) (lf 918826688598081576) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 9372080996614564446262) (lf 761931) (lf 761931)) (node (lf 113039213253971786519461942) (lf 1071941933398343700) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1581215) (lf 109964249694280) (lf 114361557975088) (lf 1581215)) (node (lf 1581245) (lf 9371810775139363586092) (lf 1581245) (lf 1581245)) (node (lf 106994141370981130044981282) (lf 9298122893429356281928) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17114783983) (lf 114361558589520) (lf 17114783983) (lf 17114783983))) (node (node (lf 11745452171) (lf 756691604051656734) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 9150449847353957941294) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803301) (lf 1144037459110920276) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490077) (lf 1108016360619688046) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90119) (lf 3473695) (lf 5534653800828964536328) (lf 90119)) (node (lf 26941055131685) (lf 9371702681051725103134) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 8265042160611307880494) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108474212521) (lf 1144050653250650196) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1138699) (lf 3539291) (lf 7674728317161321299980) (lf 1138699)) (node (lf 134702322573461) (lf 9298122870339612098590) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556937) (lf 98961684283444) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144045712696983726) (lf 882790748511567884) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220629) (lf 1008913529518686238) (lf 9002947938064399990804) (lf 1220629)) (node (lf 1564851) (lf 9298077839840896450600) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 8265042170506912530496) (lf 1810635) (lf 1810635)) (node (lf 136905775538359) (lf 1130538756333289492) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 303139) (lf 1135017070347386952) (lf 891820483057057840) (lf 303139)) (node (lf 614467) (lf 8265042159511796252716) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 9371954905720602493000) (lf 1925351) (lf 1925351)) (node (lf 17114833121) (lf 138004548485228) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 872488965) (lf 3309873) (lf 891787497708060680) (lf 872488965)) (node (lf 846771849111306380) (lf 6715425577628246376478) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772246155) (lf 1144009971320078382) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 1135043461646352504) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797121270128132100) (lf 3342697) (lf 828752500919402510) (lf 9887797121270128132100)) (node (lf 9002857885867424645268) (lf 774711500119310376) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 9150593965840568942644) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896947) (lf 698139315632504846) (lf 7986896947) (lf 7986896947))) (node (node (lf 3691175955) (lf 783720896249823267) (lf 1062950677196406806) (lf 3691175955)) (node (lf 4094074925) (lf 9298122875837170237480) (lf 4094074925) (lf 4094074925)) (node (lf 794717) (lf 1116998268757852224) (lf 794717) (lf 794717)) (node (lf 9372063017957968232630) (lf 1130534358420930582) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 125905692565637) (lf 136347495546915) (lf 936856486981271620) (lf 125905692565637)) (node (lf 125907840311429) (lf 131952938696748) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564517) (lf 1135019264605585484) (lf 7852564517) (lf 7852564517)) (node (lf 16711950529) (lf 1130534361507938372) (lf 16711950529) (lf 16711950529)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 8781587002582412951560) (lf 11074117765)) (node (lf 12819226767) (lf 9371765731446508404766) (lf 12819226767) (lf 12819226767)) (node (lf 130306960662733) (lf 1144046258425413678) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057823949) (lf 1130493675550572552) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961593097067773902854) (lf 3162487) (lf 8560172033800502018062) (lf 9961593097067773902854)) (node (lf 135802102669463) (lf 810740297540993064) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 9150485880549023481910) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434676557187077582389332) (lf 1130531059349127182) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 819742003734659206) (lf 95663149137955) (lf 882806693040783396) (lf 819742003734659206)) (node (lf 4228309039) (lf 1080959579623637036) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 9298167925027583557696) (lf 6376054863) (lf 6376054863)) (node (lf 16712114361) (lf 1130533259848810532) (lf 16712114361) (lf 16712114361))) (node (node (lf 100067236446342) (lf 138551552344148) (lf 1108015263054217324) (lf 100067236446342)) (node (lf 963880284776317062) (lf 9371954890327439704108) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274567) (lf 123151745450062) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 1130538759688732742) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355786375) (lf 3490125) (lf 9076473701182937939980) (lf 13355786375)) (node (lf 12148170899) (lf 9150503881753393463326) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806735) (lf 9298023803242437673012) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438324303) (lf 1130534357481406472) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14026924169) (lf 3408255) (lf 101165002260500) (lf 14026924169)) (node (lf 864792845495992488) (lf 9371810772940340330536) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 991319) (lf 1144014369366638646) (lf 991319) (lf 991319)) (node (lf 69827109511283) (lf 138001058529300) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 156136825651212) (lf 131954280783936) (lf 9076689887159191650340) (lf 156136825651212)) (node (lf 9371810785588483047582) (lf 9150404810258172526636) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101305041) (lf 131954817744968) (lf 15101305041) (lf 15101305041)) (node (lf 114852565098911132447113276) (lf 129752774836272) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 101716168319113) (lf 138554572824700) (lf 9003056057440805912656) (lf 101716168319113)) (node (lf 57729796874309) (lf 819750794927980590) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757368004648) (lf 1135043453861691470) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162383) (lf 1130537662458789992) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 8559928836122088685576) (lf 1106053)) (node (lf 26941055082509) (lf 774706002963824670) (lf 26941055082509) (lf 26941055082509)) (node (lf 936859236700815496) (lf 918829987132964910) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136904835670185) (lf 9371954913417183887446) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9597722763) (lf 3490145) (lf 8560226075896518934540) (lf 9597722763)) (node (lf 101716973625493) (lf 9298167906335885885470) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948557) (lf 1116991671688085556) (lf 16174948557) (lf 16174948557)) (node (lf 16175194345) (lf 936833944040112140) (lf 16175194345) (lf 16175194345))) (node (node (lf 434197) (lf 1144001175226966046) (lf 7231862349700968775702) (lf 434197)) (node (lf 1466539) (lf 131952670261288) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 9371846814931498893376) (lf 1827019) (lf 1827019)) (node (lf 136905775440087) (lf 101165472858134) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 29140078370853) (lf 963882483530252364) (lf 1044943972181000240) (lf 29140078370853)) (node (lf 1663171) (lf 9371846803936382615596) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 9372062992111659581512) (lf 1925315) (lf 1925315)) (node (lf 17114800321) (lf 138005085356148) (lf 17114800321) (lf 17114800321)))) (node (node (node (lf 1409392645) (lf 3391797) (lf 891813890416492552) (lf 1409392645)) (node (lf 1062952877763625100) (lf 8264952079822667284510) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162629) (lf 1116988373153251374) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 85221278965768) (lf 1941613) (lf 1941613))) (node (node (lf 11610988677) (lf 3309933) (lf 8560027918612425900046) (lf 11610988677)) (node (lf 1396180759832092722) (lf 1080958479843557416) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 5704818709) (lf 1135039059573309492) (lf 5704818709) (lf 5704818709)) (node (lf 16577880275) (lf 1130493675953225742) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838921751) (lf 900827139401121836) (lf 7674737329858134196246) (lf 5838921751)) (node (lf 8389107757) (lf 9298167911833444024360) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 1008911876090396736) (lf 8389369933) (lf 8389369933)) (node (lf 2039929) (lf 101166076878884) (lf 2039929) (lf 2039929))) (node (node (lf 1026915284316102788) (lf 139646433083459) (lf 1044943977549987910) (lf 1026915284316102788)) (node (lf 1026930679425286276) (lf 963864884029325356) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241477) (lf 9150548943038434689100) (lf 15638241477) (lf 15638241477)) (node (lf 1144052860462039232) (lf 1130538759554515012) (lf 1144052860462039232) (lf 1144052860462039232)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 6051171644292049518604) (lf 13221798021)) (node (lf 26941189365801) (lf 7896071241543333707806) (lf 26941189365801) (lf 26941189365801)) (node (lf 130305886822541) (lf 7084369478396991160372) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 138001058430984) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671480971) (lf 3449251) (lf 9002947934765865107470) (lf 10671480971)) (node (lf 12819292311) (lf 9150395800859894513704) (lf 12819292311) (lf 12819292311)) (node (lf 135804116066455) (lf 9150503894947532996662) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 1130534357884059662) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870386419851398) (lf 963869282075574307) (lf 1062950678135930916) (lf 963870386419851398)) (node (lf 8523341871) (lf 7084360466799689891884) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 1144046259633373248) (lf 6375989279) (lf 6375989279)) (node (lf 2056315) (lf 1130537657895387172) (lf 2056315) (lf 2056315))) (node (node (lf 126456052433030) (lf 131955758227542) (lf 8560226106682844512324) (lf 126456052433030)) (node (lf 1646665) (lf 9298276000423524368428) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 139646433132622) (lf 16040927463) (lf 16040927463)) (node (lf 3514795) (lf 1130533262801600592) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 3211601) (lf 7305649320498383061004) (lf 1237127)) (node (lf 16308920467) (lf 1008893184392675358) (lf 16308920467) (lf 16308920467)) (node (lf 61028197523471) (lf 8265042163909842763828) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503516619794991923246) (lf 1130538755527983112) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1712269) (lf 3539327) (lf 882806691967041556) (lf 1712269)) (node (lf 516157) (lf 7896107275837910876200) (lf 516157) (lf 516157)) (node (lf 696393) (lf 1080987068085829686) (lf 696393) (lf 696393)) (node (lf 66528440148023) (lf 1130512368053829652) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1288081174635470870) (lf 1135014321366990912) (lf 9076734923155465437220) (lf 1288081174635470870)) (node (lf 175926223028284) (lf 864785691690139692) (lf 175926223028284) (lf 175926223028284)) (node (lf 876645) (lf 131954817794120) (lf 876645) (lf 876645)) (node (lf 16980484285) (lf 134150821412912) (lf 16980484285) (lf 16980484285))) (node (node (lf 1044936279962452104) (lf 1144052856904466556) (lf 9076861061328427384936) (lf 1044936279962452104)) (node (lf 57729259970569) (lf 1080963977804431406) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757233557544) (lf 131955757334612) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3227927) (lf 1130534364192292972) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 828744803935240200) (lf 1138823)) (node (lf 59926403915789) (lf 9150359766565317345310) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249731208) (lf 9298077843139431333934) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9150634525732254580904) (lf 9298276023513268551766) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624500363) (lf 3195235) (lf 9076861010750892507148) (lf 13624500363)) (node (lf 134702859460773) (lf 1144046257351671838) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 131953475616820) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 1062934733606715404) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 98966046916740) (lf 819747494782369827) (lf 8781388851895389683734) (lf 98966046916740)) (node (lf 2056363) (lf 963862685006069800) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 1080976073640476736) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 891797948437413910) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88255274414894044026257412) (lf 1117004870861127756) (lf 1044949469739221040) (lf 88255274414894044026257412)) (node (lf 97926681115943860034904130) (lf 8265060173910305767468) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 131955086180428) (lf 7315726437) (lf 7315726437)) (node (lf 16980582641) (lf 1130512371275055172) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 4630683653) (lf 3506487) (lf 1071957875511640072) (lf 4630683653)) (node (lf 11142112670088899674126) (lf 7084369466302363254814) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 100344827939109294114947140) (lf 9150548926545760272430) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 698134917183275016) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891447050372) (lf 3285391) (lf 9076536752677232869390) (lf 918828891447050372)) (node (lf 11437512784544503578646) (lf 7527055300772736909352) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839151175) (lf 864791189650931766) (lf 5839151175) (lf 5839151175)) (node (lf 2007157) (lf 138001058480142) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546408279781031942) (lf 963877534184423468) (lf 9076861016248450646038) (lf 84023517546408279781031942)) (node (lf 12685058221) (lf 1144046258022760488) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 1144019866924777536) (lf 16980386013) (lf 16980386013)) (node (lf 8121131113) (lf 891802896575283236) (lf 8121131113) (lf 8121131113))) (node (node (lf 11745435783) (lf 123158389325908) (lf 1062963873617641552) (lf 11745435783)) (node (lf 47834057990151) (lf 1135001672419541036) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676901) (lf 9371954907919625748556) (lf 15906676901) (lf 15906676901)) (node (lf 3162371) (lf 1130531063107223622) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 666609713886167052) (lf 1543577607)) (node (lf 1369121227842879528) (lf 900806792530427934) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8707854109071898132620) (lf 1080963978207084596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 1130512367248523272) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745353871) (lf 3391869) (lf 738671705970737172) (lf 11745353871)) (node (lf 106115288719541) (lf 1080963977401778216) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108003719927611542) (lf 1008906378532208694) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664461493) (lf 1130538755930636302) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 172041) (lf 1144014369366499382) (lf 8560172045895129923620) (lf 172041)) (node (lf 12953575583) (lf 8264952087519248678956) (lf 12953575583) (lf 12953575583)) (node (lf 17114587351) (lf 918844280381472840) (lf 17114587351) (lf 17114587351)) (node (lf 1007723) (lf 16845832240) (lf 1007723) (lf 1007723))) (node (node (lf 57727112224777) (lf 131956429316192) (lf 8707800060372300988486) (lf 57727112224777)) (node (lf 40136939708425) (lf 810743596075876398) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 1135024762163740750) (lf 16577847527) (lf 16577847527)) (node (lf 3227913) (lf 1130537660848177232) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205152082650513412) (lf 3162451) (lf 9002749775282748817420) (lf 9740205152082650513412)) (node (lf 64324987297813) (lf 1008893184392724510) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 9371846808334429126708) (lf 1712209) (lf 1712209)) (node (lf 140203907735727) (lf 1130484879725854732) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1543675923) (lf 864777994370547742) (lf 1062950677062189076) (lf 1543675923)) (node (lf 516139) (lf 9298059825442386935848) (lf 516139) (lf 516139)) (node (lf 991305) (lf 1135039059707527222) (lf 991305) (lf 991305)) (node (lf 69826975031351) (lf 1130531059751780372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12819095703) (lf 109956397858883) (lf 9076870031144286797860) (lf 12819095703)) (node (lf 1581247) (lf 1080969475228434476) (lf 1581247) (lf 1581247)) (node (lf 942183) (lf 8265105225299742343240) (lf 942183) (lf 942183)) (node (lf 14093884496544902398014) (lf 138001864130628) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11745468587) (lf 7084306415907579953182) (lf 11745468587) (lf 11745468587)) (node (lf 7047028745) (lf 864786791604420654) (lf 7047028745) (lf 7047028745)) (node (lf 136904835915977) (lf 131956428505172) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391773) (lf 1130538762238869612) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597579) (lf 3457327) (lf 828752500516749320) (lf 1597579)) (node (lf 130303739125925) (lf 7895990176750040891422) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302214667) (lf 1008901980485697582) (lf 5302214667) (lf 5302214667)) (node (lf 7449960523) (lf 1144046261780856928) (lf 7449960523) (lf 7449960523))) (node (node (lf 5167489035) (lf 3178857) (lf 6051207674188580175886) (lf 5167489035)) (node (lf 9002857885867424759972) (lf 6420241649148895789096) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 1080981570393391156) (lf 14430134419) (lf 14430134419)) (node (lf 1990771) (lf 1098963530625744908) (lf 1990771) (lf 1990771))) (node (node (lf 98966046916740) (lf 107213658636328) (lf 1107967979624464406) (lf 98966046916740)) (node (lf 4362575925) (lf 1134999473396285480) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 105558754050112) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310192311) (lf 1044920335768289302) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99517145063557) (lf 117660831105102) (lf 1107999865461932080) (lf 99517145063557)) (node (lf 97926681115943859833552900) (lf 9371864818334892130348) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 963882476215369804) (lf 7852630117) (lf 7852630117)) (node (lf 16980517057) (lf 1130531062973005892) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 7674737322161552801800) (lf 10000343173)) (node (lf 11142328850567662002190) (lf 7896026205547059920926) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 130305886871749) (lf 9298167915131978907694) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873069) (lf 698139315229851656) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 25840603750407) (lf 3195253) (lf 891813890819145742) (lf 25840603750407)) (node (lf 105015777091735) (lf 9297942731852075089960) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426781003847) (lf 9150449851752004452406) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867061) (lf 1130512367651176462) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 100615985488007) (lf 1116999921515298860) (lf 936838887815643172) (lf 100615985488007)) (node (lf 4362592311) (lf 7527055302971760164908) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 9298122889031309770816) (lf 6510338135) (lf 6510338135)) (node (lf 16712130793) (lf 1130517866685792292) (lf 16712130793) (lf 16712130793))) (node (node (lf 15503532167) (lf 136347495596067) (lf 1062977067757174888) (lf 15503532167)) (node (lf 98531217785703672605851654) (lf 9150548925446248644652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041038983332) (lf 9298276018015710412876) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227907) (lf 1130534361642156102) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 6051207673089068548108) (lf 4764917767)) (node (lf 1466419) (lf 9371846796239801221150) (lf 1466419) (lf 1466419)) (node (lf 44535523139599) (lf 7896071253637961613364) (lf 44535523139599) (lf 44535523139599)) (node (lf 9298240007368015970476) (lf 1130531058946473992) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9597722761) (lf 3506557) (lf 7674584206371291693076) (lf 9597722761)) (node (lf 136901614297257) (lf 7896071247040891846696) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120885333) (lf 1144014369366589494) (lf 8120885333) (lf 8120885333)) (node (lf 1117027414004498612) (lf 85222083657748) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1269899) (lf 107215269298240) (lf 8560181053094384680996) (lf 1269899)) (node (lf 17114325175) (lf 819749695819005996) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348688) (lf 9150503904843137646664) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056427) (lf 138001997414448) (lf 2056427) (lf 2056427))) (node (node (lf 15637749925) (lf 1135030264486920288) (lf 8781695123058330501190) (lf 15637749925)) (node (lf 7047028807) (lf 9150395804158429397038) (lf 7047028807) (lf 7047028807)) (node (lf 2023655) (lf 1144037459110920270) (lf 2023655) (lf 2023655)) (node (lf 3195149) (lf 1130533264412213352) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13490004101) (lf 3277145) (lf 936825693676109836) (lf 13490004101)) (node (lf 101716973740197) (lf 1144001175227105310) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 1080976072835170356) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017710) (lf 85221546786828) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14161191059) (lf 86867056025630) (lf 7674737328758622568468) (lf 14161191059)) (node (lf 1548467) (lf 7896125290236420390952) (lf 1548467) (lf 1548467)) (node (lf 1007709) (lf 7527172407557188288576) (lf 1007709) (lf 1007709)) (node (lf 113038991888536552793096246) (lf 1130534358286712852) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1843359) (lf 963880277192015907) (lf 127555697705008) (lf 1843359)) (node (lf 1581241) (lf 7527172396562072010796) (lf 1581241) (lf 1581241)) (node (lf 1892581) (lf 9371909869724328706120) (lf 1892581) (lf 1892581)) (node (lf 17114718431) (lf 138002669437008) (lf 17114718431) (lf 17114718431))) (node (node (lf 15772016811) (lf 756691604454309918) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 9298023799943902789678) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388489) (lf 136355548954708) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522845) (lf 1130538762373087342) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p40329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cf499243af87160eba9c2c3bf270703249c0d31d10b54dfe28a850f09a14df6309859303fe19cc126537b81ca42b29b6c38b00924db29bcc28b05d94dde14982eca6eb0b1c175428185160a0418d53738c3a18ea9b8c29302354dbe2c58022a6db113c1d6536b889a110428f44c5898a147a9b4c7030b254d9e02c934285a30b2c168831aa6cb01dc0aa8157004a452c88990df05264c1a44bc8d3112e15f2429c5ab03a24d423e2c7c510a54d8e45e936191a2231a9afc5d307f616bc30b535d85261b7a9adc74b22954d66310865ca6af0b140e65355870600b41ce53538c421a029a8c6950c254d3e35487690db14d362d783aea5c31fdc401470183fe0c6a37ed2e1109915de38085770df94d2e01692d0a68f4d1c8b452a18baa4a829a4c23101b94d1e2ea914b254205548895345808a4ae29a1c3850b9a12e41e05341801e006408c533f82ae437a99ec39d2677493442c533985260472999c85f2666179299bc50f08a14cd699885eaa66722244525331a586227a997c65b0b1a1b62968c3830b4a12b41ce44d9871a0ff496844d789ae143426c532d80e649a2995c6a90b72164a994c4af07391a161c58684a64f00ac0139070a64b173426183c0a5eb011400e809125ea0c6a991c8890fb14c860318084a63f16b43a48616a63b232c3f5531b8026003c0a35319801e0522153c06d07910a8e15382ff05454c5e3a9854306a21ddc925d20302dd319e039924a969f10142d786108dc7053c633832f169d053e192831f06422d6a0a5c14f0032052a36ec0470355198e37185830db9197e33185810cbd206e45d881aa62b171c2f553138b7a06ca988c0fb02914c2e98591b4a61f20f4453530d8b6a48da0c9c1870062085c0c9530b8e6e46ea984c6a925f14c1e07d811ca60b1d6c3ac87ae8e571aa436f47278e4e162439553038bbe073a980c35524bd4bfe1c5853507614bf615892fb91d220d64678834a5f3175c3be8724a5ef1c9439182d309a522fe46988bea5eb0a0408b52f383f2008a96dc05925b50efe1c283bea3931cdc8e448c3916e230a978c26506354bbe1818315044d4bb60268118a5d7176c2c952e983c24b9e2ed92e580ca072a971c077101f203c970c8d30fa94b7e451882591962092439c88910e54b76961886ca5b70e141df92d980ee215c46887d2a5af1cc47ed52d587ea0f6c72b52d3822a1af478152d180860eba967c5930eba1abc28f52cd8b9e184a965c34106d94b261a0836ea58f0c8c1b7439b87060e6a962c38507754b0e4688856a583142c28e8452a57f061c0c946ab8eba1aaa95ec3830b360f9c1cd46ab8d56147a95dc59b07d617aa95cc0fb02314ade1a4812b02dd4ad61a680c302e14a661a09298a5670cbc31b876489fb157c1b8843d911e22444224439887213f421e52b18962059208dc11b00260482957c0410b760a440f381b0a55b01341d547bd801a1ef43dd43cd80e20f32955c55f0ef24aa6471888a8fe7233c3f943cd871a133c2ee83cca54f0d8c3c052a58b5e0ea2951c5b103be1852950c2c303c6073294fc59d03254a762d68612a53709b418d5299864a0dc294bd1b50e6a46f294ac01d02914a4e19c833b03654a4607d814c8f031d6c3c0528f8716013c011528d87f649f2462c1f7044d22ce46888b28f8b1f14462528b9d9e3b3428f5289a5062282943c5bd009e0eb2942c88910a54a0e469880ea50309cc174527f87fe49f62e99278a4f703f418d481580960a6c08e47c98f92205204cc15f013121fe45b887e878f0e341e35279871a0f22934c38d24d149de0cd8022a4eb07342ea85e1082549ce2998527178949862a2854f174920069308800a4e31994126520d8f9a201a435d20d10d549be310867ca4db0dfc88c526b8eb6073c2ed85df0f0149a62f083c8a4cf177c0e652658202051a931c0fb028d4986472888aa4bf07dc126525d871a0f3292dc38d0bc20f3292cc5e1039d495e29a848708a549560fb864d0459494e42787e191961f82928d2510f0e1e446dd52519b621e146da486991ca21a2456c8cb1159493e29a8452a49b234c426524b8bc20732005c00b0002168431d839b249322b4465884ea48f1fdc44647cd8f9a21aa40cc8d91031491646b888ca487214c4448812a4830cd4912523f8c1e105a43ec84d11a621f291ec831119e1fe291dc84d11a6228291cc6bf06561d8a91bc6210cb548d641888cf11b548ce2bf87248c3713c46b746198c3215fc30d52318b12163433e522f8afe160433e522d86e6237a915c09b0c5e4892914c5d70e49489e47188d4a4430ca4910522583ee08b2911c7590676195c3b848478ea2211a910c7510a661afc3b1521f912a0dba90ec8410fef23643fb521b912a0db290cc199066e089a417c8d9105d485e1c783910a3d485603883c8a4270994908c1f7066e0c6a907c53302c9225646b8840908f14cc3b146858b720eba341c6830b0e1a123e8c7d1108d1ee63dc88950af9483645d88ea903f22ec40f481d91ca2072905c0fb0045235e46c88d6a41320fc903c8e5100148160b8920391da2026448880891c723944715201813608b28ffc33704511ff61b887cf91c6239441f43758a82151453943738f9e1ff2177c37505de0dca8fec527064605928fdc545068605ba8fcc42308a147de6dc847b1bc147d631683150a3d) (ReplayFast.packedGroup 6 0x1dde3a987768eeb1d4c3ba487b8ea248e23b1c7510ec50ef61c283bc8ecb1d443b247798ea61de242bc3eb277d212639c88569017212440547ff90921ffa433c891111d20f644888668f8f20f43e34829907a20a23f2c83d0fc91f6e41e87da8f9722243e54421911210823e1c8890f85217e444885e8fc722243f1403b917600ea432c8bb10c920c646788309057236441542fb91b20bea416c8e5105920ce47288328f8322dc3e04879916e2332438c8cb10e11f7e46987de902f234440b47b791a21eda2bec89d0af921de44d857c90c722642be4501910e140241dc8850a0120b644085009057220c280449b90f6126a40bc87709351f2e43c849a8843218c21042fb90760bea131c82d04c51f06415826283eb205c0fa403b8f9600ea006c7c100191efe3df800c8f6f1edc00647c38f8600323e3c7c700194a8e3b485b3265d4a8602e938ca50f0f849b342a7871a0a9a0c9c5a30325499e2a792b4a4b30e2c956522387164a928b7c5d5254504160ae81048d6b1d7435a4429871e10a21d5c38b07550ec61c583b08c5b1d7c31643cb871a0f2a251c391094505ee0ad817a8ee31d643b848478662211a1d6c38b07590ea61c583a8a2db01bc933515d80de4a828aac07324b1452e1c59286a15b14e49114f3d888a0eb209bc13722ba3cf402e90aca227052c06b81c68777171c1c29335077504de3f38137050e452a838c5e120e1437e9cd884aa15b4f04856507180c649e2463c0cf004521361f593ba8fdf15bc337428783c24ec2117c287063504de09b914a845708ac180822e8fd71c4c3a641378fce444c09b805b26f504de3f381e100ca444c79e815321be4e541e783fd026d1eee1fe92788af7166c2f443c987d64ca209bc3c922aa166c1c18f3d0fce452c0f08c670552444c9e6916f097a1cd42e280eb20e2039401990ad011204dc09285e51142227c46988d10f76231c006857b0dfd04de88987e71e7a019c8a581e102a6437c0759071007e03948568089006617840e5823118ce0aa49e6916f097a03143f487eb11a6232c42687ef25a204dc8b680f526714f5602183fd01094f4e0339278a79f022406453bf806e4ca29b6c5d924f13cf679e87e70792452c39a93cd22dd4d1e3108658a4274cec1df417782ee051a8b5c5b526d93cfe1ad92129e7b0f248ae87e700ca3cf41e783d522aa010c04281e122953cf61e4915d0b8e4d1c86f914b277e217c44488a51e7a4f3c1e44f3d8fce07849e6803f1e7e3cf49bc93c522d64ae4889516ba2d645748b784b90fce048c26b80e5215a11bc6ea53c583c2019497485db048a09249e2537986f64de29e5c0fb27954f46139811ca68f1f9c1e4915d0b8e452c0f093bf10be2224452934706fe0bac9e7c74722da16642f253bf8fce4f348b781e100ca0f248ae85c7070a0f0499284b522260b0c0e681c70bb64efc8b553cd80ca07849ab47278efa1c9a9e5c2d302994f2601f92b8a78f109422b53c5839a4f0e15c831aa78303943f350218bae40829a3c2c3268d4efe118814b02d2035c856938d08de216c98e80cca77b155c95353bb806e4aec91d9328a4cf0b4c93353b9a66217a29dac41724f14eae37f85710bc94d96118814b02d203329a7c2c5267f177c0e441218516048239ec73d27554ca61c1859b26514c9e90e836aa5eb0e149da513f8d56147c08184a28fcf1f9c89f439d87060e72810c77d0e45229e03782d32605215e2d9934e8fcf452c810933f096a215c8ae838d07920fdc0ec8f3f1e7a01cc0aa9113099e0b0c8b792590b8a1cd4118815721be03ec931816902ee05d485680550fce01dc012932700464bd414593068fcf0f243ed87d3107a234445387e7257603148aa8087009a008a42bc3c907ee07641c285c700b20f0442f88571112234445287d3276e4d948b653b78b321cdc98a533fa042452c99f8155222601bc1619290a76b12ec1e053b3858a319a9d8c2c318cd4ebe036925ca75b166c2e185e8a7571aa49aec5b926b94d5e2ef9356a75318843be867ca74f013495c534d82fe052a99ec07324b54c3e31087690cb148563ed930f0bd145a698787da879345a49a685d3071a4cf41e7921507924082262c4cb09891f663ec82571112209a9d2c5d3273b0e349ce5215a2d24d342e9838d267a0f3c0aa921522250f2603383c8a73b0f3c1e452ab8a864aaa9a6d39d269a019481053a38c3a19ba9a6d39d001e006c8ae933d079e45a41eb934d22a922ae46988aaa7430794042539f8b4a12cc364539da2ba4cf41e7916922960f841e9902122aa07b40218084a73723443f348b5919622d29ccc2150b4210d49b9539781ba08c412b5395807e02129c9c175029120e6472883905f54e463028592a67b4cf4032933d204201bc889800f0032054408c90dea71f16ac31086890cb94e362e5846f077d4e2e06192daa7131634340534782a6444a99ed347204245a499e935b871a174c20183c8a67b45a49ad933ca70f1c4c26b533da2ba4d1c810916922964cf49509112a67b07b499e840922aa054c86f80eb20e200cc07290ad0112017c1c28f3f1e7a17540e681cb058a0af415c823122de4c9442c885b11a6232c42687eb25a203248b6846f052645ac176824506f20c6a99ec05f03da0e140428025008600fc8aa90df0baa073430b931f058a16548b6916f0966)) (q (ReplayFast.packedGroup 6 0x1742e383bf2586227c42e887910b64c7403293ff11a6451483485e5011215c406486ff04620aa40e350df811210c486f5403806610c495ac48110de21b492692c3256945462b79406a22b1fb402e813708c601942f783cf22a2450404180eb20e602249d591710bb6072c0e6823101924c7442d83bd268612ec8b982d322294eae02e92a104664e0a8a8c7ed0bde017409b846300ca0f3c2e383bf10b64c748a885db010603ac0e58231019202248355151826e118c02e85ef079e171c1df885b10e2120c27a805d0b8e0efc961889f10b622d42f2856f2272501c8a8515f84ca0a728a4c5df03951fb603285ef026e45240f0807f280a3cdc79d915f081a1fb499a85db278a0734161911102a6048486e47ed81d641bc04493cd22ce1cd489e81370bde0f3c3f691630466500c240842b086648e48b047eda79a459c39a85c503c201942ed92e9039a08c415482c32222016c8ab80c90fda4e6c43c889f27554526a029148a79f443c836805b279d504e122831aa82307fc2c9540fa8061202066d23b0bd9032e066800701954cd692d9334a81b12f437f540b8daa0ec29b2c2c326ca071aa04c05d25420ef425d9116a1c34b0c8705333a6660efaa03c2330cdd5016032925aa807170c43688711166228c337856f0bc90dee1bd82eca80318a40488202a7ff1cd489c93cd22894ff642b93fba47617929f7c4f527dd4fe609287bca7ef10ac1d853f5919e444a9f9c5a1011200cc10a93f1814e494c1cd53ef89c638429f6d113249a22842cd85e4a7d715740c253e9a45e4b329f3c5cf0b561a2430953e58b56184a9f1c42f25794f862d685d10e76184a9efc59726654f5e14993b78e8e0bb297bc5970bc948e62da83b0a427176492e510d905a1fd2871c0830bdd1c9e3a08726a1c3227c2bd497f8d521ce481049758a6a114248cc621110d17be09b89750bde01941e38919213e42ac8708085008600f401f90a9209e438c4bf90aea1c7017c9db84c3216e4d5c85350e183c2429a48cc065078e17bc4ba8137123207942ea808503960094021803d007e08c485890e108c6054c86e50e1826e25d42f78065078e24640f28085004a010c01e85d5039608c4858803f12fe438286fc0c921be0e624bfc5d503ca25fc886931f0976054c6b584ad21c544360a990d8a1c3016c8a9906f21ba452404493d7263e03248b287e909661694926839ea1634444887905f08c60174044843125ee032248cc065078e17bc4ba8137221a016c8588085004a010c01e803f1232118c4bf921302a64382909c5c7077e216442d924d10e2120c2cd84ed073925fe0a990da9233016c8af915320de43741c191130862022407b884b109e4e6c3db87e112fe2464053812d018a093c89e50b1826e25d42f7910d00b601941e381d103c24524231807d01d645342e383bf2162216c27a9238a22700cc889510d80ca0f1c8868085008600f4909510d83c244329eed31d10b612ec1de53db8b4a0e729ecc0c9273621b424053cb890217a421593ca8f7f1efc06453d7885610c48a988cd808616bc1d645ef826e17bc0218065078e02140f288cca79716541d653c1a66217b25f3cc1d026a2f9a9dfc26b02094eee2b6839a8f7f4c743df53b78066171c889938da6760f02909d05f222a444488785c708c60174019921322254dee23184bb1ac9455e25d84bd22cd233e438884e8bdf233c03383cb22ad17b62f7856d0bd94d9e25d905ea673227c2f2533588ce118c8b152dd80ce0f1a952c55b02f5451e2128098a1673cdc79d851e92eb04dc03192a500260094021803d12ea42cc0a4816925ba451c994932fa2ba429a995c97710b54ca6231805d22da17540e58231019a1fa498e924d10b60efc2b685cd22b641e4992c43107354bde3f4931d249a216c95ac39b0ada0efa8a3d2dd254a004c031814902d242cc4ba83cb007e00f40218025026e42ac837915321ba0224218913d0baa072c11884af0732212c427939b0fc2032c0538467042a458c8b085ab0d121852859c06312ea0f2c9528043119e04da4bad2a50026018c09b92b5029a25d416190a708c645224bac137254a010c01e90b3004a25d4857904f215210c4889884f12ef21c4240497580c64a94009814d256a04dc021803d216600fc012897512ee0b0c8a4906b228e43648a6805d0112444c08487b7109542ce03190b2a5bb01f495252b580c60f1a959d23b0af542ce1e390b322be0f9c8a9515787e20f948ab52a580c64e84031808500c60f1c09b81d1254a03ac0f090a7229a452423190b109ce3592958c83f06dd4ab62bd859b006e2284926839ca54b018c1e388cd026d4a7e2e383bea47321c424151f58e62179a89fc5c7077e4b74241511388624af2859c3db07a2455a858c5c70bda227c45192c310e20efc240805d0856413c2188433215242c479ec5b50759239646c90ab08ce458a46cc46308c242ca469c4b9228923462ed81ca919f0f941ec9152919b0fc41ec915e8797174c1e548cb8a4e4ac245dd217227d22de2ef92f6913b01bc889489b80c249e244cc75f23e922461c58f3c911f01bc9e5488987be4eda443c38b265522161c293249107061c94f48818ea24aca3b3c7510ecd065e0c381968323061c0c84195830e06521cbc383072d0e661c18398873f0e0c1cf43c1870a0f023bdc7530ef5) (q (ReplayFast.packedGroup 6 0x41348d181d3238e45d48ae804b22a7454c89b516787fe0a9a8b2c3bb02ae41328b1c3bb209a05448e3828f2211456e1dd904d03b2468a8acc5e10395455e1dd904d22ae45d40e991a2a1330eec82683cf07ba0f5c84c5157a38e07441dd904d234607648f785b122ba06c489b828f22a70544884509f8512427a88bc3db0bd144469dc83bea1c70e6c858d23b0bd141c6018820f257d417e2dd81b088b709941ad82d48777471c83883bb22ea116c147828720bd116e85891ef20e2444420091ed07fa474c8718067077645d40208ff71fea06ac10291170d3a15c486891c7278a088422d9096a2a3095c96f85eca22f471c8388067077645d48718041036215fc88883fd23a616ec8f984ad080206ac87291ed1fee3fd463381cb05720af40fb831b0442425c2188da2a22b140c26a5111a0e2019c87183bb22ea443e0208084a21b0cdc91250e581661152871c3bb22ea079c8e35071877645d40ee9071077645d486fc041216b019404250b1877645d47fb8ff5215f07ac020806520e942a62d881aea0e342bc8f09071010601ec1dd917500823fdc7fa847720ea1032838c083079e0eec8ba804123463fdc7fa85bd080e06c40d791ed066e0394868846301d6425c04491c727564f148f848c9a50622842f443bb81ca42bc8d190b5226e42a486890b1119241c48f083d908c6437c20483baa1bf468c8548063008602140f283bb89c613d48f7859d077541c61fe90709193018c464805d23c217843dd48c980c6437c871846308ce23248f050e3a1be018c87191ef24fa47841ec81e515d5438e1f8913f23c20a1c8e350b581d642d286fc3cf07fa10248f091ef216f118c89f50b581e242c40c691a3212e08ac10790b523da42dc0338043238e43760f08084a16f048c8f084d709760f645c250b5a346425c107818d0456048c85883fd0812020c8f084d723de12ec0ea8aaaa163474c01c85a92346039407880eb21a247b484b83e5041e10c404493f0a15f03c48f650ab895e0e72854c1d523de429e8ae91c6a13f08840d55099a3da474c2d78890a0f312ec1ec83c0a0ef16a495f92430739417e82f9136a0eb17542d89073839a072c0d88f3f035d41b62de81b0a0bf054c8845055861208b2827c5bd035d3ce6033935a91a701040d548c9a6da47c2463c06724f9141e01c93d10329116e01980890862444c92980a688ab1154283845a90a3193c34e47ed8b8e0f6c1df885b258621c444f93ca8bdf092c2ed81ce8aef03ec46393108ae3092c46844aba566444a241c35d05a91196396837b89421ac4082421384e6046a090c05f25e9032e06585ef079e04dca0290ab0426427c02f84bb08ca4f3485b85cd110a216c9618871113e048446c80eb209e500c24190a909ea10246ea837b215d04867578ead278a054c0909098894b05a40c244658196429a109c0cb265e084a22fc6a125a21bfc43c88508427032c871916d216e501485581370bde12e42e68065079e42bc39a821311b24b146ea92c3113e429c1bdc5e50e8e166485a42138bb6073416190a6819715c42f7840908060f3c09b82130196117c03281e50baa072c11880eb08c6119402e84a526ce417c73d8e7d077a216442d924d263a03240a9800320aa4b4483b906b0e920a4c1bd93c4894b01742318089006603249ee90b088cb01743f693cf27020ef222fc0cb042604dc2b881e500ca03ac2ea81cb046217bc20483cf08c6117c02e940910b2216c926931d10e20324001808925a24d9c83b906b0e92375427a84828197084c09b857103ca019407585d5039608c42f78409079e45748b6805d08c61194252931102d2032c994931d0066216c9a19078894b41ac02e8463011200cc06490df263a12bc42d934321c9119602e906d22b602249c1934288bf01748ac906d254202249c142138ae2079403280eb0baa073415481cb0bde102420183cf026e3ce48a9906f011210c401988d308be119499a8245227a4fcc8b086890c424f9c33e872f0ee61c348b390732222455c0a98577119249343ef8399014e12ac2528213221a0592839c5ab03ca0194075906f1e763cdc2ea81cb039a0d6c164831b20e600fc83a48d38812100c8a981e500ca03ac8378033026e10c404485d5039608c41e788d3048a44f49f991610d1218849f390dd2222016c86f84ad0e8a459286ec5ab03ca0194075840320de10248a98f3b1e6e17540e581cd06b60f3c09b82c9063601fc839907581f6045c3b78f3f0cb541ce019843121ba12bc1cc884f0fc21dbc05382050cb5234e0f2806501d641bc09b8431011217540e5823122c6234c888805b27b1234e0f280eb20de00cc218916d22ce172489e848110de21b492688b322a20e6a3f6c4bb221d15c62f783cf026e1fb4231805d222a4f34075857122e641cc2e68089077e216c98e80c904624ba48b88233228115c609b87ed08c601742f783cf0b8e0efc42d931d222a01940f093650ae1048601f81208ae304dc231805d079e171c1df885b263a078407593cd11a615c488b80892756032483a823125d1445e39a9078a0eb1cd48bb457180ba171c1df92c3113e217443c885b116a4c749e681e100ca17942b78571280e41d42ed92e9039a08c415480c9011241e49b386fea0eb01741df885d10f2216c98e917720ea445c25c80890dfe031e09580c691a7) (ReplayFast.packedGroup 6 0x114026909723a650141f7881326464f2a3b5c04b0b760a6c0d84561843a021c2ed8ff71fea006407e81cb039a092412282d506360a4c1bc93b6843b0eec82691a303b2087486880870bb601547fb8ff5213e4784039939d2132474c01680770faa4934941929124ba0f24968910923e6205407d80ff01fa13543bf85610d060924122831b0ed60df43d848158b360eec82681d9102a45d4a028507008a425a948c3bb2132021c2ed909f23c201cc2f193b4a133427c8f0821d0776413486891a300aa021c2ed8073273a0eec82681d9252201dc99188a50bda1cbc3ea92831fea1cdc8e391f303b645d4a029097213201242dc935d0762110422686ab0efe48c2948c3bb2812413284fc3bb209a0f8c2e390d100aa50543e992c3024244dc03783c1096a471c1619291213108761dd904d21a2015410e81d1213e4f448f091f125654f469e893f7280e425c02480870bb601cc9ce81d1282a4c8c45285ed0e6e47cca0cc5b90761505e266925ca7a3021c2ed8073273a4fdc0e883bb209a3fdc7fa93d1074250543ea9323250622942f6872f0e6e471c8f981db22ea00ac2ce819504e6198c36f87850ed6163435686870492504aa0ac1d10776413403b940980564acaa03c0870bb601cc9ce81d123460eec826802700ee1f5494192b3280b167483853ff8b7a013c1d853f783a20eec82691d307de00b403b9323114a15ec2e391e10bc64fda959d2b322e94fde04386930776105c9e8c07326da021a84fd09f010d087686891a3010e087484fc68f23dd08761dd904d03b2021c2ed80551fee3fd48e3821d0392319c0e68249048a478400c800f00de47c489b917527a20c6c13f82710b0606c210ed1c7077641340ec80870bb601547fb8ff505860af415c9137043a08c412281c10636427c01293f722ea011c027804b212e474c884808907060fbc2cd80f700ee1f5499187bd114a15e42f453f7804a0eec82681d90b3a47c48f09279079e4fda84fd1c7077641340ec805527a2478493c83cf213e45d4015859d27ef01dc3ea87d726464a0c41288a5032a096c2f6827306d24fc639782eca7bb21041b7509f8776413484f8289212e06ac9e582050fb14f664128256a7a30eec826805523e245d484f93d1212d47c62e383e323e10876161913705720af404385db0776413402a81cb002e003c03991e107c6171c10e917523e300ac2ce9334843b3fdc7fa91f127a2425c84f821ca7a3171c1dd904d07c64f2c9c1c7d3258604828f8c1ab035e0a242c091ed84060c6a448c58d0b021b7a043d1f122ae021c8f78891212e47b49c1917523464f3e2ce85c3119241c29e5c02700aa01da9c1d383264622948f691f1010e47bc2e191570af617a48e985950b32013c8f991c70522076c0d853b983b64ec29c1d381226e0eec826938300a601548688175077641340ab9109238e0b0c9315383a3da0eec8268891212e009c8ab8076a7030eec0aa904ca6cf013c1d75365804e170c99ad21500ed47b604391ef22e70eec1fb904c9123021c8f783bb209a22441e783f507de47b48e98049088a0eaa888c42b073522468b991570776413407090d100aa01dc07090d1222247848f8808723de170c8ab87d3264622cc45291a30af617a48e9856f0b2a501c448846723d94ace0ed91c6843b087418d489187f222428b9c025077641340159175005244240aa9137238e03ec8adc28f022d44468f8808723de170c8ab83bb209a01648ad83bf25b6216c012802b005a21c48ba91d3222216f48f693f70901456e237846121a2038c8f6511187764134015802d22ea474c2de8445076142660ab91089077170c23091108a5316bc2028890810f021c1dd904d2132478441d83dd0a5120ee41d91d323e242648f085cb0776413404391571fee3fd403592b322ea45cc015915b23d94ace0279074a2e716bc2028891212e468c8ba822b041e2a8c0f191c6a14f013434248918092224241dd1f1213247842e583bb209a021c8ab802d25b61184294c0e923d912661ce839b0a52126421d8865107542661dd904d2132015c8539136a13342648b9527d8b4e41c284cc08722ce47b403683bb209a49f484c802d251a474a93ec3bb07e6413284cc08722ce47b403691570776413403b87d5249a49f484c9096a4fb49f4025804d22ea4c948e9527d9fee3fd493e83fb23a64c948ba907583be41d284cc0e1010f468c8ab91f10776413486880550466471c9b2933525864e6c2ea81e326ce03240438089212e42648f0807318ce072c15e824d03ee4e0402280b7085603bc8f692b300ee120443887d6a703471c1dd904d22ba454a9b3c46708de47b48f0807324fd4cd68e39365077641348d1805522ae1f4c3ee8077266a425c0449173266a425c1e783bb209a4d9c1f691d2a6cf4d942d7804d26b60eb48ba842b041e029a99ac3cf077641348b29109008a4d9c8e983f30b5e4cd29b3c3bb209a0fa407791eca6cb0eec8268025005600a48ba910926b707a42d89343851e06c299ac89123d9426684c92a0a65f16b43a28610a65316a41cd51678ba6459a992c5a926494bd62e5802722b54ba6211862ca5bf099416a50998776413484c83d70092474a959c3bb209a0f3c1f491d30092494e2d783aea2ef174c1fd931ea2e7459488451718b96456e23092daa2af455c8ad91ef0776)))) (q (q (ReplayFast.packedGroup 6 0x24a6074824c91eb52f41818315045a0574185815f29a65344a5c893311ea0934011838b299252e41c58e971e8a3e840518431125e3f347ee80e7297e074c73048f5a97205740af94d911ea3d1401880230b1624bc0e58fdd03a252fa47ac92902be056c06e815d02be008c1c588f4a9b324a40af815b1d36535e11980dd1ce152e6a6b94b91d2d534628e815d0a16057ca6854d7841e08547a254d582be056c06e54d386060c54116851d02ba142c0af8f6729a639faa5ec303062a08b428e815d0a16057ca5e8f671cfe5304a69d4d329a3534422c54d39e56085c0ae815f126610d47ac94d18716008aa60ce7f1ece0c0c18a822d0a3a0574285815f251e533401184591eb207441c684350b4200cc7ae94d112e60e6c04188551c921f6ca6054d187aa0f5c7b181eb1c9153360ae815f2999533e041860d082153360d794cb8b0a008aa64c0e92989531e1a1836e926705740af893300455316a628433085e3a1aa62ce8f086a3e6247ac15b126a24cc47a80c31d7210d473854bd86060c54116851d02ba142c0af80230716161422c94bd1d2e53147a281af03b63e12a62c38b1f4200cc2c285db041e24cc2188fcd125e3f7434894bf03a2074c30a840b1cc152fe1c58fa10b52083c019838d1f72244c0f28e6107ae52fa497c38d1f720e2c7d083d503aa220c49789131026020c9918e612983016403b54bd8a1614741c58459071a52ec10885a3126652f47438e8b0072530474985c707aa530e0ea88c911055306285851d071611641088933297a3a1c21794c11d1d52f61c58435086652f47cc54c18d2224f2a5fc05922ad52f61088693127952ee2c2838d071652ec10a8933086a10cc7cc8f331f2a06bc0ee81df1ca23e741f1892f092624f2a5dce7b035e076c741492982ba057c4948022a973084473d54b782be05749478e870082012c71b8e7507de4ab42598e9f0b763a0c0ed94b2a96b1784039877ea9670a440d654b1836e06e492e54af814a059aa39c63d0c8e164aa03c47b0a4602940b3940728e552b6292921f0ec952ae19f82ad06de52a641a8842a94f1d7c313851ea94b149c91a54a389120e8c20b54a182760504011549f8a861d4c293882aa93b0a6ca44549b83fa0932a4cc38b071e1142a39c52328e5525e36786d70b2552562c4857f0dbd524e20b840f0ba64972a0dc34b28355246923855ea91f17cca46c3c30819522e28a850f09a90d5e1ab83650f654d66346935884370c84128821aa91316ec0d9421b83e6086aa43c64b08a1521635f86c11ae5520e24f8104a90301ac0e3547f86a215443bc547d864e063c13e547b8b6e06baa1dc107287551e61038278a4e30b0c0379262904302e4938423d904208f2a3bc06f038d51d62db81ac90432024410541b8a86506a440c52f110121ae362886aa8e7106c21d54718aaa1e02a37c6490c7e164aa24c549289151b61a28776a8d72384a12546986561b143b15463815e518aa33c1f706c60932a32c1990539518e0548022a8c30994150545f8a1e115aa2ec5b5075d486e90d8762a8b71544a0e545986da22543b254578a2a115a21bc83d086d4bee97d8776a8ab106c21b486b865621ac3b15453906a2012a28c67706c6513e035824ca89b238c3bc544b91ae1d8aa24c6eb0eed511e2a780c302e5511611385b70361510e19885330c5e1d92a20c199287a50fe3b48228a87b066414f543b8d6e0a82239c41b08e550e60358022a86f193ca1ac0b3045950ce1498662a8634834239520586a248143bb542f8cda1de291ac10f02c921ae91a827a8c571de44358472812f08b404b862b085150b6152942b861e08a2a14c52b0d7a1d8aa13c54d2839509635e88468c37186c6c4942389de37faa10c3550499507e37b8776a83b0d2ca0dc6ed0eed505606b824ca81348bc2e78614a7b74f6c0ac540790ca1fea41ec83d11bd4fde214851ea7b71fdc3f8461b89ee186a9e8c04b03554ede09186e505a94e4e0528a14968f2d1c3368bcca71316c40d65367974e02946cb535d961e030c55e520b80e20f1a8f7c5a920e147862d891a3808206ba8bac5ad26cd427e034920a810f427c0435157a5c641c2884d323114a17b284bc06b0bdd41360349392810f021c8849174877700ac9719404810f0eec826808723c201649ae91ee810f087404380e1212d44de2f7824b02860372043d1ef010e176410e806d273a0eec826802b031a4e248ab91a3280a07bc40985ef26460b0c03b8057226d4e26043857104394e062ce85e8a6cf173c34787450c254d768ab91f0a38f01b49b651658d221852884d1652212471c9adc28f02354ace25993daa52312cc956457180d615c28f9c2730329084e9418212a3a716249c4517380520fb48555163808e06ba8a9c5bd26cd087610e91ef213f471c8ae909ea1a3012c9ad509fa70244da109c2130329141e2d48506a133011c0794ff783be06c23bfc5bd009e41ca2b0c1cb1e7e073210ec21d010e176c3bf83bb209a15848a9481580de0b0c0e64561843a021c2ed85610eff01bc0e682c3238d15868b983bb209a434402a91a3226e158408d91f30b320eec82681d904e63fdc3ea9283102a06543bf4815877620548264ff78776413403b881580561dfe8b191748ac3158414991c68ac343448d1821d0ed645d43bf856102391dfe1dd904d03b2) (q (ReplayFast.packedGroup 6 0x574181831102be4a3c02585b127124bac0458eb51eea0a8421a86cd27e60f3c30b408b862214649ab8e2e801723d400a8303062a08b428e85130a160c4428c88990016074412c81d303b2129c0458f491fc202fc7c444a78622146473d8e931d0602fe2d885d526ae45da045c50b0a3a23d4289851911320c5418580bf0016074412c81d303b2129c22c824d004a0054181822d042a1a7c59f808b086a53148b38f9481171754289851901163ccc7ba8f9527724d5c3f1c4d524b5022e10a815b141a16849cc88af11621f8c9428829073e0e6c04583cf24f238ca59fcf9d086a2e64074869c8d3f1a7c7ce85a1273210d41eb8931915e4a141cd469f8b960e1410a861d0baa2cfc7978f750b6216849cc84350b2622a4498869f0f712cfe2ea83110a3245749ab8b3f0b6245de2c98e2fa9661ad259fc5130766146426d8f331e123d4421a84c31729129e027936484b3002c0e88315061602fc126850b0a26147428c889911ea0054181822d06222cfca738e37042a09641c994c103aa397472685d50b5e45749ab85931c8639b435a931f22ee101472a84d31cb2130c2308ba284b3539c71b82151c5e0c0c18a822d11ea0c2c05f824d167e009428e850b02b6116472885a1273210d445788b1141a1f8c9428829073e022e29680b90462029c12c8b9101160d0c191854f02e2200c3fb882b094e0592a73c315061602fca6fc0e50499536e259827716a92cfe0728e6480170c5405f823111ea0c0c116800b004a2cfca6f8e370086010474394b91cf61684a6d54df842a095c41188ab25064e640c994c1a982013c0218e44a98339440208f32967f14742858e9b1cca08540218459167e3e92005c0bf046223d4012800b297253042d194dba57e53669ec881080170c5418580bf049a23d4181822d0a3a0574285815f251e1164025815f02ba4a3c118802502b6002ca6c94df29b6085412b882311564e64a72cee902a23c4c7ba94e385864c6aa6dce8707ae536aa6fc15f02ba4a3c03b87d50fae49344128257042a53767438e750b4245caa6cce9b1f4a085421a8aa503b63e22005c15f02ba4a3ca6c805700b2057c0ae928f02b65374005814729be53861618f78a9bf015c00593b929bd002e30e8e7900163c4aa6fc61d1d063dd4005c215086a002aa6ec05700b23ef479293b91f11536602c83cf29b65364a648fbca9b70f3ca648e8aa9b3085412b882311564e647ca94c98bc20a9aa60d4b91cf63d2412b882311564e647999365809a3b6c766c15d02b60544488cf2f1e1209761618146817f4d94488825d168e39141818315045a23d405f94b9004a3b34a6081cf2992535e0f18f2ea993009472294c103de3d041618f0900ae532403b83ef02a23ccca69c04d1db553262e185970a3a144c28585190fae4c8c41288a5297617a475683cf07c60a9c85954c18b8217842ea8f371e8201642cb83e326693b360af815b153e08cc06e8eac968f39140e881d9039617547a0425d922209740e881d303aa072c2ea8e5c8c7303a471d425d9d9a0c0c18a822d11ea4d9405f861d2972168c0c98811115a18ec2198825297618e412e842b2972057c0ad8b4701ba3b025a3c303062a08b45a3836902b612540c24b4786d21d84289830b26ce2d1c3c0926b0e1a15ac3da4ecd92220c0c18a822d11ea4d9405f94b91cf638dc0e98ecd1cf6168c01281d3257e4a0c45094c11d26078c74154c18b860fdc2f454bd9cea054473c4ecd86060c54116815f02b6535c54f491186060c5411688f526ca02fca5c89111cf63b340e881d5296e3a4a766c5a30086187401292bf102222b4412863b298a039ca5d8e709223142c28e88f5008611641818315045a4d9405f861d2972244476685a3032620444568825273218eca6294bb01ce3ae2a5dc23304ad3b360218f33167f10d403e8aa49223010c0e8891129823cca488c1d1008607544888435296e3e72488c1d1297902fea5c851d0a163a6c7a494c9017e399402184591f4a10d455281d5297502fea6481871d36009428e850b02b6074c0c98911153e27c440888130fc202fc77e804d08b23e9421a8aa4817f3a6c59f80e91d9a022405f81090f852cfe74d851d0a162cfaa64c5a31d3607440c9881110261f8494294c90086013473281571df92cfe22b8fd108661474289850b0a32057c0ad8b3f141a029c05d80dd2515532674d80250a3a142c0ad84591f4a10d459f8a0d07360e7ca648e65007e044477e54c98a3a144c285851907ae0fa41f780a71f7a3f447f080bb22ce4a2a9b2c8f506060c54116851d02ba142c0af928f0082012c22c93651f4a3a6c7328efd086a0854a64819f29a3043c5a954c9954a0764a5dcfe1296f17540e553658a1614740af815d251e116447a804106060c5411694bb26ca38dc0e585c10baa3a4c0ec94b6a6cb08549b294c1886a52f659f85130616072c2ef8781173e19b45c853659ca2072c2f085d51f2a3e7402c83e30b2e07649b254bb80960104012819f297652f40af815d251e52fe0ed8f74a97b085421a85a127322d4c457928507360e7c08a8e3f03be0fbc77a54bb83a2077c74985c3296d23d61818315045a14740ae850b02be52f447a818d251e5334a60802308b252ec1c68e971fda3e847dc85cb006607440ee81df1cc23f741eb805922d301dc497d1690af5) (ReplayFast.packedGroup 6 0x4ea4800530f8b6621249878ffca7e718849754fc59f8a21247e0425d84ba3d529bec0f1081909760ae815b04ba3c2c9be91c727e53dbe2da8f6ea6fb3c2c9be803f27e7054c76f537da6fa3c2a9d2c5c50e6a17aa9bec1551c914dbe22183a8a6cb166c2ce8f59009e3caa997c1a3044d496e0e881d71eaa4d0c79551c782ba04627b7c443075939fe1f384aa941b10241d748f582ba057c9b7489b8916185231cc5870cc1064e3b4865e81cf1f242be400b91ea002c0738f5900863924026819281cf002c73f8f6711ea039c10b8f2b0082012c724819382ae3b7a073c50b0a3a0e4c22c800b1cfe3d9c21a88f506060c5411680e700963d540c98edf052253420c9cedf141a3dba073c50b0a3a0e4c22c800b1cfe3d9c21a85a111ea0c0c18a822d01ce01447aa811b05262e4c2568f6e81cf3cac012803f1dbe043c0cb8813250a04441cf400b91ea0c0c18a822d0a3a142c0058e97032611647d086391cc20104a5c889b00fe3ee48e38ec901ce3f3421883d116fd471e0788fb91f9a0f442318b809137002c47a86391cc2226c03f936c9137002c47a86391cc201047a294b903263e8474b80251fda226c8f791c71022209492d8fdd07ce3f34a5d80e71d91496e00588f50c7239840208f4503263e8474b889b004a4e948e3489b862a0c2c0e881d51fba17540e58403113609328e3d1ef10264a14992916781e23f32719c4af255918e600588f503263e840128e970c723d1405fc04b017d18e60e991ef10264c8c7198fdd0c723ee402c83d700ed38ce0e991ef10264c8c1f793cb279e3b244148fec8c73074c8f78813250a4c8c9d293cb264a3b248b38fcc879302fc73041938086398402680bf82ae3be2005c8f506060c54116800b017e064c03f850b0086147422c83c90086085407894c516fe13bc5c9419386060c5411688f5001602fc1e4802503264db472a8639086a530472885a3009a38fc92d9283114238cc72e81d50b8e0f7c2f44639817e002c47a8303062a08b41e491c703264db472a8215004a4cbca608e51009a38fc92d88110fc218e499ac089014d4cbe28e850b07260f4c22c8b7e832723d400580bf06060c5411683c9238e14742858193072610d422c932e83270f3ca608e510b4610141fc8e5d1caa07542e388c903254cbe1e788f5001602fc1818315045a0f248e3821501d238ec34f932ea38f08541818315045a147428584571cb210cc5cc80f3238e4cbc1c9868f082d4cbe728804d094e38fa8e3cb7f238e0f6472a525b8b4608540c9819703a2075413b8e4d0bb6397498f8e68894f04445c943c9804a14742858e370086010401f84591d0e52e473d8e7507923a4c253925b298a39d474384af1725496e2e7840b265d129e73a8e7b1d0e0c0c1888e9f054a536a1e4c1d51106204c94283c8817f002c47a8025017e129c74585d926ca3a4c2cb81d926fa52e473d933524b64a0c93c88a1079e0fe42f68e8709e241da9bec04b02ae39d29b2c00b017e129c74588f50a3a0574285815f24fe115c99a928f00963a1ca628e75095e1a3c6d15335817e01d447a8025297239ec2d181d327e6496a253c0bf001623d40128829266a3a4c2e784a707c2009402c80770faa493494193651cf6168c92d536582ba057c947804b29b9129e74988f5002a0c0c18a822d061607440e98e7b094e3a0c0e581cd0b6206b42c682db26f9496ea5c92bf1cf502fe00588f5004a0c0c18a822d017e496ca5f9365266a53564148ec4a66b01642cb81d907c6171c99a536580b20e14012808929aa535c7ce804f009a3d0477a818703a6064c9b2880ca9af0f5c34f54d58b2e07641f185c7242b48549e554bf804a52fc10a8fb503b2535441182570462535c0268eed02a2176c0e794e11e2d535e28e850b08b23e5421a83ef1732124c5bf54d58b2e14740ae85130a1614640af924d2506064c859928f1f2a10d41f7839aa97f147428585d924f20f3c1fc8459297e03a4a6a54bf842a1a7ca5f8f9d0462076412b93cb2646209aa6ac2151d7210d42498b98a97f1a7c02a8f9d0b2e07640e59157297e3cca9f9c811104a095c11894d501e5496e03a800b1c5f057c0ad825901e52d560888eec817f085400588f5004a0c0c18a822d0a3a142c18880bf031a061c2d181d320e22034717925b08ae2d541c2805922ae0f5c1ee8f991faa01341528ef104ee2d4c04f936582121eda5aace2f00ea00949b283cf01e6471c5aa536583a6168c8388813264620443f0821522ae4f2c00380a7086653147608fb107f6471a92dc0bf03a6168c83888132646002c47a802502be056c93f925b22ae4f2c02c82591d79496e71783e116ab0c0c10a8315045a3f040c6830306220fb47ca804d054a3bb413b84b116a938be0e985a320e220443f085cf042a009471780a7000e455c1e7925b265f1a44997525b879e01d407991c722ef0f841f98fb09c5f074c2d18025086638bc71983cf080a0fec8ab80591f6138ce21592229c5f10d42d185cf298a1a4499781d3079e0ffc8ab80591f292cfe36281151e0128362598b929053057c0ad82598496037205fc0bf03be535a05fc00b0b9e23d400a8303062a08b40ae830b02be15c40e581cd04b24a3c2d89389017e1634339937d22de0b6c1e78eb51eea1a7e21a93f284b33cbc8ae81551e1102fe2b885cf002a))) (q (ReplayFast.packedGroup 6 0x78c3a143cb8116144c28c928d1f1a078c9d8935709aa524c1e54f8d80161a54741808b1efa022c28e850b251a114c2f08f7508624dbc6dc87451b4612b47c6536f801616ac12e831506061cbc30981df044e2e641078f2e8e8716ac18885190c424f9c2c987490e861ad2992c1511e49204e365873f0d69064e92193248117204412e81931d263974045936f071a05740af85e1004601340258f9d1e82074c8f78813264650149ce93caa6df20440c98e5d1253055c77a408b9022064c045831506163ed4494936ea98b538c78f536f9022064c72e808b26de3f82a02c0e91d894dbe12e8e9302be056c1f08e9f01ba3b120c9c5d501d20c54045830b049a072c18a83030326077c113527f804e00b4743419381160c5418589290326002c24586970b5649fc0ae851306160c4428c815b0baa072c0f181cf0c221cfca024c07980e4db62768c028327002c9b686970b5605740af865d0b1e161c01181930e96184c30881e900a24dbc170811aa6df056c24881848327002c34b865f0b5639a4181831103260a7c005936d02be057434b85ab0cba163c9b78022a97f3d2479b85cb25b552760e98f2e8327002c34b8192a6df046c028536d8b56110c20283a8a5b3078c7264e6986060c442ea81df0c264e24a6681cd0da6012c16d82a0823f1d2c309408b80161884346811f1cd2022a938c02b004e39ea8f8c7830cf939a62d593590cb6173c33e848b0f06184271fc1d323dd022e005811f1da2204412e8e931cba3e74013808b1c7e3d048f78813264639a49e594d49cd30f3c1eb936d1f6938fe72e91f11c7e0154a6a4e3f8b6e4d6421586210d1a196c0458ed11f3a01dc3ea924d073616943b48fe4967f012ca4e408b8c4207440e98f411f02176c2db94cd011600542c9411f8016204418a8303044e38fc08f8e93167e07447c085db102a055478f4b3f8d1a47c40138e690b6e1a3431083110a323fa44a68fb5071a17649b685930d6a1da42458658929b016496c928691371a349a9411f80160c0c18a822723e2226c4a685190b9e0c0c18a8227001616dc346862106221d1435a85930cfa00543a285cf00160c0c18a82270b6e1a343108783023e19624a6c5cf0b6e1a34310815b0c22122c32c867d0f0e1e240c2489b8b9e002c3468303062a089c2db873f03be184a08fc11f2432226a08fc15d0362047c307897d130e2cfc4a647038e0619f271fc81100161a341818315044e16dc0af815d251e394472e85cf24fe49c4011804b0336068c71f8613095e4dbc72a85130a3239b426884b9021e324a938d27f24e1501626893cf82920b52938ce550b9e16dc34685130a3249c4309936f1cda273e26884b9139d4dbe3a18e4ca4e307a472651f182be057494783cf26da212472a83d31ca121261f683e11f292046005831502ba0c0c0af8849102247c4938928f044e3b42938c3cf26da0fdc72a83d51ca1204640891f190920fdc1f88e58902321241fb8810957b47c47ca4811957a21241e7825d001638dc7328e45041e0754a028811104a52ec71d94c91caa0f5472891f18b6a4dba55ec849079e0974005831502ba0c2c0af928f23e2399472883d51caa532471d824d04662af40e89158957b057c0ae838d0046012c71f8699157947c60af815d251e0f3c12e800b03b20fbc1f18f95071a008ca64869900963ba47d283150616093475c8233157b2af40cf810f17b93b462da8ed0a2d33e547948f329e27054478951378b1a1982884c02d22d1400673d8e8b1e5301648f84e9f811211bc9d54e698bae4ea2497c1d5280924461d1802290930974005831502ba0c0c0af892f109238dc72885b5251e089c72281d5280a4f3c9418e651142188448887371cd21da4345865a9223057c0ae928f1c8a07542f6484984ba076442489111d0e17b401381d9114222949419323280a01dc799815500b23dd478993b91f29244612e81d902ba057c94789111cf6167401585ed11424a0c0ca827302aa055c73c8e75009a4c1a488ce9f02be057494789109da3110c9ac491182ba056c0aa89109d3f0764a02928324e1212612e81d9001605740af87370e6a3ca4947900110923a7c7c68f4d07764f3c02a8ff91da20b142f7500183b23a8c7a883bb279e01547fe88291da93f1616381469e533ea44248fac925f097400591090e6e1cd479481d9125d3ca673488491cd924be005825d221224bc794924d114215ec12e800b221224bc794924d11424eb439a87370b82171c00594bf1f8a1a2c89b492f8e6a1cdc3ea9323249a22949d694bf125e17043459000a97f3ff44248ff8a003166c800530f80b20f02884d4bf03b24424a5f81d9019a3ca2938c8a10bd944de289851902be497493884d51ffa3a8c89b93cb1da949c61e693a902aa3c92794c1d9005a0e4c42b92d11e523a0c9e591131d6a03a47be4f2980ee01640aa815d02be49c40ed8f291dda01449874f2982b63ca2938c15b00ee055402c94c51e5349c408d82931e51531677693b11db153060ae804b023152fe2cd8e371c9a00cca5f81d103aa3914a60885725a238fc3b58e68a9834d5c73685c527f552fea5f85c10b8a39b41629357039e076c1188e45041e4542a5fc0330b3605742f5884d114238fc926928325a247bc7348e450526012c08f530f871a008a800c02d26960e6c215930f1ff2) (q (ReplayFast.packedGroup 6 0x22147ec457383a604dc7be90d122ba3bc40a88f1a8323002c310825d1022022c1e582590d12173c340824b01e5042e3a1881302160974408808b0796096400587ef0322064c2188e8b0ae617ba0c9cf9508c2118c7d28eb90c421a242e7824b0d010646085874310261fbc23c825d011610ac40883cb04b2002c28e831502ba0c0c289850b0a32057c1c5928f044e4e3c2f7886121663ef40e9820f0326208c94181910046043c0268eec90c31474289850b0a32057c0ad805908c2118c7a4928b03a6083c06e807704621f622f7c5ef1d15204e0ae815f24e24a3c93f47ef8e860f2c3f78e8b07ba0974045881104b2204c2e58e2f1d35204e96d81d31cf63a0c868915d29791fbe3a1810b08560974408808b0796096400584310fde3e541ee8861271e3e9497a81d310263cca430c25d1022022c1e58259021610c43f78743062a0c0c11388139eea43448ae8f128fdf0974045810b085620441e5825900160c540ae830302be4a3c113869526cd1d0e085842b04ba204404583cb04b2002c18a815d0606057c71b8e550862394494782271c8a4e3c1078e6508c21a545d3410b80160974408808b0796096428e815d0a16057c0858e371026391494784531ca21d0c3f7400787a200cc240940310de001c3ef80a68e874e3c2e7868902ba057c4c9802303361d0c72647ef9caa0f44019815f02b6399423085cb1d3e2cfc71d886f10da037492688b304621fbc1cd481384ba042c71b83cb1caa2044045825900160c5418185130a32063410782271026074472685d522ba4d5c72184db1cda130c49b874317461184732481382160c0c18a818d044e38dc12e820f07963954408808b04b2204c732846125b22a9a409c303062a0634113825d0016204404583cb04b216ac430410b81160f2c8bb810a8327057c0ad94bb04ae4d2475e410b84ba022c0058811079609640ae815f02163a2c02c819303a639ec947892924fe3a1c34492b50bdf118474d419380b205740af81931cf64a3c93f8e8700ee1f543eb924d10e20e6c59f856d1d364b6c2b9c463105239c20c9c059001616ac18a8303031a00ac11380770faa1f5c926887126523a1c59f8e9b0c421a249c785730cb5042e12e881101160f2c12c800b0a3a0c54181850b004e204c0c681d30326089c08584531f2a4e3c97a8fa48217022c085825d1026074c1818315031a089c48883cb168e24cc079804d1726129c2f78eec968f0e2c0ae815f00460c0c18a818d044e097404583cb009a0e8c5c180f316aa17be0e9802702be056c02c92f500ee1f54941819101ba045477e81b50bdd24460ae815f154a244c55189112581204e085825d011620441e582590016147418a815d0606144c285851902be204c11390b3168e0744a4e915d26ae3c2426d8f51098624dc5ca8ecd0046534c9604b478b564bd47a488618c421a249c7865b0ae64b02409c25d011620441e58259168e1474045850b02be057494784530216009c12e88110796096402c881310b2218492687df0fb64cd403b81d118d611847fc8399022253047e04ff99f4a15c475c4fc192e615c47534c6b82be0574947840f1aad204e045810b04ba20441e582590016077c40990d100b2057c0ae928f22ba24a43448f13280611846354f139e263ba2635d32512e524a6207916e902701640af815d251e009c7ba881310de24a442787e1266a3ad42b88f89167f1184240492982be05749478f7502b60e6c2b6930f298212d4771814902a23c3a409d24d0fbe0e6c99a856d1d6a0efc2b884611f11042e013825d0116002c40883cb04b216ac28e815d0a16057c102820f12521f543e987d7249a4b0c4388813251e114c9c78b3f03a207a47bc805902152cfe0af815d251e53340258b3f090211847bc8f951dda52cc9598fc0967f3e944b98f89256652cc7fc48138a3a144c285851921663cbc02c81e322ba4d5c78488851ea115ce1c585cf02ba0c4428c815f25d6008c1d188130c21042e97a8385249a0814013851d02ba142c0af928f08a64e3c7d2839b0ae616947fc8b3f1dfa0274085492984ba022c40883cb04b224a402c80571e2e45747bc492984ba083c013808b10220f2c12c807712523cdc5a3cf7922ba434478b81511dd924a612e820f011620441e58259001605740af8385168e120443692c3077e17042e5892907164a3c7a48f8d1e5d2d1e1c2825d041e05740af846108c624a49478f49168e092c756492984ba083c102881101160f2c12c800b0a3a142c229938f1f4a24a44b9cf491f12434477e4929804e027408881090732212c4c587b684b314740ae850b02be056c7498e5d1f923ed41ee892904b2083c7a0928f08a610444b9802300963bd40a894c51f01042e92687bd02160e6212cce931cba3f247da892907ba14740ae850b02be09647a0928f08a610445bf89730046012c0d18ef5021e31aa12cc92900b20f74013815f02b6074c97a80771fc21f543ef933504b23b12494c05907ba009c0ae815f02b610c47ce928f1e82074c107807722ae1f5c2b6882525b6118c9cb8ec4879720441e58e5d26de057c0ae838d00460134494536f84ba204404583cb1f923974749815f02ba0e3401180251f3a064c7a0804b1dea4a340af815d071a008c0128e931f92064c7a093b91f014a360a88f1e83270fa40c98e3e9f1b) (ReplayFast.packedGroup 6 0x26c03a80f2967f45742ea85130a3201cc59f4b6180de0b0c0e34b558aa205c25a3c8cf07352d0e02594cc955314cc19887649423499c499d20906dd24a67b183e31eb9244643088f588ce118c7de48c980e64562459c5330ec9226e9ab84d490c31474289850b0a323b0494584611d79208e1ed90b690231544a2d9203256d1f768008e928cbb055479045ef87ba4bd212ec08b04ba01ac71d425d811609740398e54894f110c11643b593e2030c553425d817203cc045806f1c8612ec28985190766134c71b8e49062a0c0c0ad825d046208cc73283b5045a398410a8a1101862e8a1dac5db11350976045806f1c86144c28c83b309a609740e083b5094d12ae2d58614894f12ec71b8e49062a0c0c0ad822d1cc208545b0812b14210ed618a80b90616093404581b700de38dc7248053001e129c1da820f28f639121daced11ca20f4c72184bb0a2614641d984d3170a0ed49c78412894f0c5405c830b049a1a34310808b038a06dc0378e43097638dc029800f00360c0c1888519040a089c2db92eb03620ed432c949727521ad21dac42b0886394401983d3266a1f743f092c3109e4eec1e0425d811601bc72184bb0a2614641d984d304ba39942378c1c84bb022c0378e430976144c28c83b309a6097472e83df180a124c61a425d8bb6144c28c83b3011601bc2698e430976307472184bb0a2614641d984d31c6e39241da825d18090ed61d98e371c920c5418185130a320f7c1e983b51cba394434885cf0d062d3c9a9822d1cc208545a183cb8e16134212ec4050d2239449a9869f1cc106460ae802924e2456c73a410b807216a425591ee81170204078808a8103022c005851d0a161d0c22981910102042c7e481e50cb9042e045874301023e640c885db00160574289851902be0f2c0e6810b0b6e01040d88023071a3ec47be9357102a4abc14782db1fb23c6c26d8fd51de2130c39884b31be1042e040825d0796022c3a18f990a3a142c22983150606089c408813703aa042c552807f15460e5455443cb811602040f08f7c8103022c3a1825d02ba057c2f783cb03a207940ee8081094e3e747a08fb5086200cc10785a9257e0f44255d2430735129e28e85130a16146443084a7222612ac42a85c70f9224bc85944a79f2a3ccc2e3892f0b3a23221e5c08b0e86129c41183cb10c30f6c1f38f948797208c25381910bb6072c11885ef0cca022c3a183cb1f2a3fe42e3805d0112118c9c243cb82be05741e58023032217bc28e850b01161d0c229800b08621a2c4c943cb90460974253800b0a3a142c045874308a6064432e85710bde0c541818041044e0f2c2189113109e215443887c9090224bc75684631e6d208e04581910bb605740af838d1266008a1e5c041079624a403f8aa2894f002c28e850b01161d0c22981910cba15c412e85ef062a0574181815f1f3a10c4411838d0046010401f82271e823bd410784a690473b143a18f9d02ba057c7da83d108c626244598d568cbb176c31088228bdf06442ed800b0c421474285808b0e86114c2f7865d1d26208e2d5868927ce47c432c465d84ba06442f785711ce2176c0e6808b0e863a1c005815d02be056c1f3865d0b6e01040d88023071a3a2c231805d227e15740c282d71d0519763a18e8707ce39c40ae815f1cf6075432e8023071a3a2c231891e8cbb39ec0ea87431d0e00fc73a8e8326ae3a8c2e28e328bdf022c0f08e828323022c0c881e11d0609740458743104606440f081dd1efa0c0c18a82270a3a142c22985ef11ea19741e587ef07ce218232ec51d0116142c3a1845303220c0c18a81dd044e07847be800b00fa197247acfb51e823f847ce8461041e10c45c845ef82ba057c040c38d0bc2008c04092788323208c045825d02ba057c48885ef1d1e3f240c8838d22b2008c1188041026e0754409d4d9125d064641185ef1f923f4404587431f323a3c12e8fb107aa3a7c0c845ef81160c5418585ef008223d440945ef84ba022c41189110a3a142c3a1845300160c5418182270cba17bc2f0893380fe49e22f7c51d0a16114c2f78b91154e24a42188e7b03aa3a4a494cf9d03aa3cca2f7c5ef125210c403f8b7f07a20f9c7da49299f2a11847d2465d82ba057c01189330b0a163c330865d126a11ec3ce893a922308144948911102124a602094cc92231d0c1e5891107ce3a4c1078f4092231d0c1e5815d0a2614640af89110fde0e342f08023004a00fc494820f1e5e4ec459fd357126f135492e49299cf63a4c74d8e750b5207542e192ad275a22849418913822a0652488c743079605740af83b310c239ec74985ef03aa247c57588b380fe008a430c20f08623d047a493f5167d208e0458315061607942ea8813a9be072a408ce8f041e04da1e5c3cb1d0d001e21880068fdf1474289850b0a323a2c10790b28e8705740af838b0086008a2b9c4631d590f2e1078f3284b30104011419181ca3b02085c15d02be244c011408b8116042c72c83cb04ba3a3c4088259062a0c0c0c882270ae6078c7be4573826e083c7d885730a2614647be915d26ae136c78d8fd909862aaa0c8c25d011620441e58259021639647d888130ae617540c88fd10b9601640ae815f251e077c7cc81cd07ae01dc3e992c3261e12d43a187ef22da048478d47ef82ba0c2c188815b279d1d0e8ae93571e36))))) (q (q (q (ReplayFast.packedGroup 6 0xed693892ef0f8a19740ad885312520eec1f087ef1d7a0ed454f43bb8cba1f14938885312521474289807501e64bbc04580530a16146403b87d32586250c3ee83bb154e42ca3eeca9f156a1244245832d1576501c55b43bba4e224a4977808b00a6056c3ee83bb041e0ed47624aa79d5a4a847a44943a4e22a9ca5f820f0fb924a64948f5d1d623d8c7b585c311f311bc96d485380ea1f14079927125de022c029865d001618843468ed110a624a47b18f5900ee166c3ea924d07361a04215857f26b1214e03a87c501e6002c346865d25de056c3ee8aaf1406083c9ae8eac8f8b01cc045419180ee4f2c0c8473b8886452a348c68d01e5197600583c983a20f24348873b0b6e04c4045800f0a5206c4147806f0cba07649468ef48cbb0f2434881d10e7604c4045806f0cb91cee39d8f6303ae3caa39dc1d903a63d02348c3c90102074412e8e491cba04c40ea8e448cbb0f240e88f0b1ec6075c79585b70262022c007925b02a23b7a294cf8103b23d521e4c1d10a5204c4040825d0cba1a441e4465d8cba17440e8846c8cbb1974348c1d10a5204c4037808a8cbb17540e8846d03a216ac29481310116003c0d8801b062a0c2c188851905aa214c03581c9049a18842c986cd0d6904c602381308a5302040e885d50a5211b4726452983a214a4795949d0baa11b62d5846c8a5317542d581d103a63d54236c74b26a1102e18a830b269e513c9ab4407889e02da1e4c1551e1d09663e2939e843b176c9a941318b6e08940d7412785da1da415240bf82ba057ca65408180ca03c40758080801708747e68127017e3d140058e6108163f7409881d51ecd04c6093821d1f9a002c73084011f72102c7ee85c702623e8405f8f450b520f3c0ae815b04b2212c92692c3114204849d28f211fea018c7e28f8484b3049c0058e6102623e8405f8f450b5200e41e7815d21563be4109c03f0231002e0988fa1017e3d142d48039024e0f3c10987d5249a1f4c9619283043a3f34249800b1f7201d4209934b250e3fc47fa85ad0e76174435486130dbe07448f9421380163ee402c81311f4202fc7a28039024e0f3c03b81d31ecd002e0988fa1017e3d1401c8127079e08747e683ff1fba075c005807702ae3be405f8f45043a3f3409383ff1fba075c0988fa10b5200e410987d48017055c77c838d00a61c9c022800a817f096402080bf1cc1096612c8fdd079243447c243c9824e09647ee821d1f9a102c1e44259a98208747e6812704b239842038ff10e6e04c47d084ad08023ee42e3859b079e0574181831102be056c77c80372156213442581d1258604847908063004616144e181b105420b6c0a3440784b239849578f8484b305740af82591f720e3401180710cb9096671785c702623e842cd8127079e096490a809b1745096610e8fcd1d2e09640718ec884b304c47d08127079e087471a8059005a01dc96d87d50fa611b4234924d25861264987413182623be40268529026308747e68127080e055c7304127824e2e1412c8f2100c601c40984259843a3f3407882588a53471c77c41319f720f8473041278d223e845c28053001e08747e683150606056c2948e6d1cc201ac039806f1d923ee4790838501de3d9c1168e97004e4f2c04487d50fa64b0c4a181bb026223e451c81270f79250e551904f297104c61c28053037606dc09887bd0af24e2c4a14131826204cc5f180c3077914a610e8fcd180a38bc2948fdc9c5f07647b345298d223e845c2800f043a3f3429481d1062a0c0c7b3822d03a642a47a24691970a3d9c032806f1cc23c8434881d903a63f747178f448d232e140328e61005a3d9c0358ec900e63ee47438053001e08747e683150606057c03b87d50fa6493494192c325423fb4747856d0b8e0e6c7ee842b0d2245bc7a28229257e02dca5c4e8f970a01cc7dc8e8700ca3984016805300ee1f4c961806f02423c82743ce6d07da3982736c21d22cd30160788e60970b08747e68b3f81de022a10ec21d170a03ac74b421d9cc20fcc7c28b851d2e2cfc024838b043a3ee4393c15d02be01cc011421d843a3d140158f6703a63014764805500ee1f4c961846325b64a841de85cd1fda12d47fa82c50e4d2cfe6028ec9043a3d145c28e9708ee147418a83030a16057c7d0845100722cfc7dc846307a208a47b380b71cda003c73081d31f0a4b6c2e385cd1fba3fd40f19356967f08747a28fa10b5200e423b850b0a3a11446028ec9170a3a5c0af8e6d1cc20fa402a8b3f00ee38dc3ea8205249a02dc02291731df139b618a830302be00f411480b6967f074410e8f4503ae3f7459f8f849c6f16a401c8c6ba5c64afa3ecc7d900ed09660aa8e60843b05740af821d18d639840328259251e0e347d083d11f7131ae10e815d02be0f741f48fb91f4201cc947421d843a01ac032807300de3b247908f6718d63984717cf8521a2054477c4c6b9cc23f740ec8fb91fba171c730846325b600a49a08ef8843b2e1474b804708ee05740af928f00460e347dc8c051d92118c4bc821d03ba077c208421d82be05745c28e97008e008c1c684771f723b24231928f01d63e149ab821d18d645742084c6b871a3ee4289851909b63c84261899e980b2e140708e96970b026c5c28ba39d922e56035808a84b305740af8258970b2e14730809b00ca002a5c2c0b908ee) (ReplayFast.packedGroup 6 0x22c2d585cf003618842c98689062214641da93e70e061ad436686cb1fee4bbc32d47038b56173c00d86210b261a2438143b58b9e1a2431083b5011515e602c865d00ee1f5404583850e7604cc28e85130a1614645ca806f0fc615b42bc85cb1d364a2c792915701121ef407b89728fc7016403b87d325864b6c1e087e309763c923f1c46f09763aa2202c4051edd1f1621587c48e7704cc0058f550baa078c236440b801e0094099865d062a0c2c20585d50e761f8c407824d0396078c7bc8f891d6a172c47c48298faa1f4c94192c3077e15b42e592bf1e91203e00787ef81c2022a3f1c00f01160124424473b82661754007808b002a002c2d586210d124bac39d87dda7521f6239dc659016a196a205c1570815096e28c800f0ba60054005851304b5102e099800f0116002c02285d3002a144c28c8ee304b7078c8ae8f8d08161f8a099c25b07ee096c099800b079e45ac7ce83e901de3f22395c0470045096e12d813302b61cec1c687270e563e0402b94c48e57096c099872b1f3a1cec1c68727008e3d042d480451dea01cc016865d00ee1f54926928310a60e7239dc72b1f3a00b432e800b02be3ed402c873b1e82089402380b70856112403b8fc90faa49341cd80e10ada3b143abc46325b51cee02c872b1f3a1cec0228ef50b520164016865d00ee1f5492690aa8e771cac7ce85a9005a19740af80771c6e1f54102924d222202da395c00b093316d402487dc84b71264099865d0e761d5c0078049008a011c3f7872b1052203c2cd88f5275a15ec2f68f491dfa17143978ffd1f120b14981823110ae213c42a88250f92096c0ca8369250123d6007815b11422294926928326460e7403b805710a63b64a718ee290a7244c766480f82b65392395c049008e01141c6865d00161cac7998ee91d72167402a80770faa4c8c94188a5032a17a413b85c50b863ea47d6880f1f491cae02380450cba1cac0ad8855249a1f6c45080770af6015402b85c51d523b54169931a8e57166c32e839d0e56228427885ec8e57166c1ce865d25061cac452932300ee015475689131d4d1cae941859b073a1974005857b0bda171439788531db63c140ca82730d823c042d9872a90a719742bd85c5275a4a0c2cd839d071a002c95989131e923d447a6880f8c421aa42d992ea8fdf04cc39d87570092011c022865d1e563d649b28edf01c23ac402a80770faa4934941891307391d5e24c8755871a1c9a39dc499071a00943934499826619740058499004a00b401580290e76113c8b48ee90b6e08940d9828f1ee91cee0af80b7044a203a24cc7570eaa197400587ef00b201dc3ea924d093210ac1dd873a8933197402c80770faa4a0c926800b0136057c05b8205044a220c24c880fa4723cca3f7c65d0016057c7d8844901c602dc75e8205044a015479b8077101e220a3abc7550cba1d5c3ea807700b21f7e02a80e11d791d5e04d865d00161474289850b0a32057c92692830fbe1d5c95e842b016e08141128883093242ca3efc00b0b6a1f7622783b08eaf197400591691f2a06342e392db01c2118c3484755808e0114024809b0cba056c3aa87d500ee016402b8f1729c63de23aac65d22d24a0c926865d0b360e7424c8eed12263cda24cc59b0706197402c85c700ee4b6c3e99323258622941e084990eaa1d5c71881870f711f1610280b68933151c2e3859b222e0e6c20d84988e7711242278f988d23057c75c8ead089e06fe11280b68323113c2084133811601ac3e2808b00a601d432e800b026606447da8f5d1d7a3a2c044873b27961f4c9cd81bf019208c41198fbd0bb61a449a947d9862214643b486b4837f3af47ae865d1d16002c39d93cb0faa1f7c01380890b6e022c007801b00ea0c4428c81bf0c42176c97580f30d1a1f7239dc3f50e763ec20dfce8b1d7a002c7de88f51f6206fc39dc3cf07de1cec7ca41bf8466002c2db865d27961f5c4128257040a06bc0ed8f78832304cc0458053001e19740df83e30b8e01bc0c8802700ee4b6c3ea87d30fbe4b0c3ec81211d511f66045806f001616dc007801b06221464044846308de1f6478d8f250c42176c34692eb0fbb1a0433e81b7036206bc10280a708561964a4b877d0d691f662e381208323171c1f1865d1ce239e49c181911d0515ce21583bb8b360e6a0dfc08b037e01bc78f41bf80163d8c7628e9301160f8474f8fe100a6197401380770fa64b0c09988851fd2176c0df82310c421df4345867e837f002c00783e11d3e3f842ed862100a6197401380770fa64e6c04485b7019206fc23182051f9206bc34683b5836e1a020dfc0270cba1f62099c7c50116014c32e800b02b64bbc93883bb00ee1f543e9928325860ed41c281bf0462070403781b70ae63d8c7a08e931d8a3c7c0c39157041e02243de856d13e204cc1e04573870a022c029865d24e201dc3e9939b2586171c1e085731d5a39ec7848089018a04cc09a89170f6d15ce32e8f28876b3ed47ae87ef11063cda0dfc08b076a06fc029865d24e2002c3e283bb00ee1f4c96187dd0b8e4b6c2b98f29154d15ce03a865d00161884340868d1e5215cc3f347dd811606fc03780530cba49c400587c5077601dc3e992c30faa4a0c7b18f411d263b1478f91ef22ae3a7c4428f9d0b4e3f847f489191fc90eee1f083cf1f6a0fd41f78abd1f61)) (q (ReplayFast.packedGroup 6 0x12244284f638d6e1d8a7aec6a10e6209627acc7d710053d5603781ca9ea314ec28f4f4d89c237e27a4c6d905413d16924863a9e83153c95b4f37a41205aa799c34312661d5a797d20902e13ca619b830f0506089a792c8a724d601ac2bc4f21a12e49ac037817a9e370e847544f17861e0c0418a8ee89e270c3c180829e81b303640114443882a110c2094f0f99d204b45204f0984d21ad212cc25912513c1614f82a1009606ba49dc93b0b253c064eb85929dfb1c2c9de4ef984ce008a745d21104d2164a11ed267069a08f238ec71d1d153bd6754800f0086497420a4ef1884610941014eed8092105a774d41106353b8e1a1833f14813b7e02390a89d9b0d047664edb80d64d5a76cc06b03993b5690e82ee9da323e41524ecd867e2fb2764c26906353b161c5838d08193b0618d81fb0b253a6e19b8e9a9d7b01bc9354eb9834a08aa75ac933256d3ac600e814c9d5b1abc2c94ea9882e1034033925c9d4f01940e34ea3834608aa74dc2291d2f09fc18d48bd917a1b22749c55b06ca1e02747c67b0b253a2e38b85929d0f07ec9744e838fa20dba73dc34302e139e633c92e89ceb0d7418d4e71826a39b62a5816e9cd30cdc0cc872b0549399628a84509cc306840f74e5d83ee47fa724c1c30b25391638387110b25120e13284829c8706640f74e3f866e069471dc1f7045138de33986750b2538d61e894029c631d4c955440b87aa102a202c3f7080908760ee821c9c5f0c94a56494d87c2253241dc3db107530162e3911697cf170c97b491188ee24425f1c55124092e8e1949234972b0cdca1e4b8580be41e255ec1d71e512aee01c90768f970e243e548178712205a24dc3890935098e0c582628f83062c3e041f5831207d2210c38708411f9e19687e68fbb15443ee47d386961f4a348c3310d212ade01c9328954f16eca5949738a5651a24a1c3ed269524a601b92b292331764a0b488580be221248bc46f0b9608cc9d149158e6a4722489c5b904b923e6027904e91eb07ac8f048cd88122332463c073078d214e027931290530d4490388e30aa21f740b786e5101f048c26a47e78a6252ba3f1c531264e52ba3efc53106de4874a5747dd86a21dda3ebc3310a661fdc46b81652876211a3eac52b02220cc40b247d38a92507a3e2c30905fa08a23abc54b025a05ba39dd2a90eed1cae18782ff033208a2393c24d011e50e2384c33728560a7a381c33705ca0664a15943c8d970c94a1446918a66059a32ec70926d115e61b292a48adb10fc225851e8a0f076c9ab44498b664fca205c5c7005a166c205931509e2139c9c6839c881700b4450889f249a4b0c1ce82b589c24c3a159c2b505ea0aca202c59b26961cdc9fd43b5a506141a12ec04d0761096e20488c6843b01942ef877e832705740af872a8267176433e408180d20372014c02901020ed40998e55071a1c9c12d8e4c82670ed40408029032639640998e3b1c92097432e800b02ba144c28c815f02b60ecc23184051ca20e2c024916b004601bc72184d3097629b4585860d037606dc10e8be6880b39641ec83b30726103c96c8aea876b020401481931cb204cc71d825d0cba002c72e83f1076a395420a846300ba171c8b583bf21c239421dac0290102064c1c6872704ba003c024841724d1064e0408192843b08c4119821d1cc904ce014808102650c2e1858fb107ca3e52185c3d307b23e620dfc0b30cb1064e01480ef04b904ce070825c818b00e42d492be8053002c099840b005215e4424840522ed014e2378fb08053102c3aa800b0266102c0c9840500523e54224808b00d6144c014850b0a3a146400581330816064c2028f9508923a2c39d81bf0cba022c02980770faa4a0c71f90b30fa64e6c1c1831506163af41da80891f7a093411980c503be01bc48a93f91e2d112632e800b02be112407180b71d7a089402a86911e6d064e014873b081604cc32e800b032615e42b68f3700561c0c7de87570d963e523abc65d001605740af838b089e008c05b805300d6081403b8ebd0fae08cc9ec47038af200a40058133032615b479b85d5081616ac32e86210d121b2c7ca838b089e164c38186588d971f7c348c02b00ee1f54926815f1c6e1f149944579871a102c3934193811601d403580f2805304cc0c98027005215e49388e7521a23a0a2bcc00b0266102c0c981bf005600b4001873b0b5615e409b8f330716113c070869108c64eac7a485d50c421a2433e86590d96164a2bcc00b0ada04ca0dfc02b005a057c202927f1e6611240df419380b2102c099865d0016057c2bc81930eae101422480e3016e081411280770fa64b0c5538e371d724a847d24757832615e402c83b3081604cc32e800b0ada038403b87d325862a9c3ab886112224a847e8475780b2197403b87d5249a002c0af92db1052172c10280b70856113c9948fa48adb077c09841938af2002c09985ab0c421a240c986590166196a0c9c1330b9e002c34486210af2016420585ab00ea19740af87030fb201dc3ea924d0d0208c407092eb0fba02dc734842b0892064c994839b1d5a1f9c2b6875683270e2c02c865d00ee1f4c961800b07663e640c992db077a25e448f85cd096a183c8108fac8fbb016432e80770fae209439d820504ad1f6600d85928e07173c34487dc8d971df43ec4579801604cc2058579076b) (q (ReplayFast.packedGroup 6 0x1f9ca7ed21d256553ee1a2834315211fe608a87f928210b360ad82cd02f553e62ee84d2a9ef489c91054f591f251d436e8454a99b046c86c48b386621fdc46b86911166026ca6653db8d824f6a9aed2270ec93c3e9ae8f0ea9e716ec36d54ef80de073a166c2cd0635068617281a0859b0b34a7754f1836200642c182709d5b485c756851ea9df0404358c6b104e1514e0959452a9db01bc932511786b6445aa75cb2b031e2f023f9c7f302dd53a61928764a9cf127428f54e58e0a127426852cf8bba4b3a7f8cfe90dda201441a8ff0a9c70d241a88cf49fe309847f8476786561d9a947c351251e512210cc81905f609d410c54e1900e207c11b53699c3a4da45e04ed59daa2e8aa6fcfd929520acaa6ec261067e3f64a5482aea9b70cec18d54d98b721b7aa6bc2270c4253562db8658a7b70ca49ed9410a9a74b845d154d18e1a1e02a66c62f045509f6087827ca997063412f93f58652043c9fa8ba2a99348ac42046b38d66127c138536f94020bde1aa833505ed4d461a8936ea5fb0d149a844a189421ad23bdc34b0ef61bdc09792fca9570984a5554c58eba09bc18d54bfa40e238c41054bd863e52b23bdc5490ef552e6a08922d12e552ce91a8ba2a95f1aec44b513fa27e387a9edc11527b544fe89f8c3aa89f04bca2754ad868a0dbaa4ec83f11c65122a35c33f068a33d2a34c20b1071517e35487249f830d7c7e0545b8ba6164a92dc35d24b5514e1a4883305591fe63fa87f9107220c4a3c541fa83e505aa27c34b0dee4bf43e954398b6e50e2a26c26b063550f62d881b0a877075c8bf5439808206c288bd20711c63e74187882085ef07dc91588e71006208211fc10f222d08ee11f82f7047550be2d8822aa85718bc22a541f8ffe238491054178a662e8aa08c3290a5a04540b2486b8a660454435540790823f62915c3310a661fdc46b922a90430d4441042b184c2239c474882f106a09ec0a982b0a80b1fd45d14e71869239c2915c69124561d92a01c6e528d94fe6027906ca7eb1fe44188278a7cf16b436d53dba47a09ea9ecc847279f14cc46f837317454f2e1168229277b011c82f53bb83aa074c81953b780964ae29d5c047008a0a72674d3ab19d233d29d5d3ab1c461bbc70753ab8dda1bdc706528da51a20fa9d4c32104313a3e33c8e8ea747176c33e52498fea238c9248776a73f0ce49548770a73b4ae499453978542012c14f538d8aa20d440b74b5586a22d529c5c04308a94e16994804105393fb67ce883e907b3fb46b684f11b0510e621c883d11014e0e2c48612a6df0dbc9048fe8a6d318dc6d85367878610529b2c5b10b5a0a8a9aec12f02562a029acc5b30cb54d467d08778a697155c3c0507ba30244e410b907aa693514c156533983ae408a994c29d255a06ba992cff91fd14c4e2db865a8ef71bdc3bd4e498daa1b3472447018ebe1c028f7c5870cb50aae47191ef0ea60d2490388e316aa0aac05c883903e20932981c13f0272008a97ac06f25dd0aae1a585510fba0aac0b751c7a38e1fd2764c75d1d914bbe12692e38bb6073296dc4f11bd94b6635c87b8a59b1aa491986d8a583127c28f52bf842e44e295ec7cf25670c841b84ff786ba3fda4c8c9910045458e956916305393bc677884569f3b15441a8920711c63e72956c29d0b760a82955c071029939d61328e749edf3dbc40145e79142179a954c29f0b6e3c123f9c8050fe60562952c5390c961dc2947c8ed10121d5a946c8e30fb94a2e2db9236a4970d3c92552818ab205ea93fc70d05a949e644a88469feb09947fa5271885e2ada934c11122b1496e2ac814302f5492e7d28ba48ce30dcc476463d8ce218f2924c54d1a4545a62e79168a46b48741b752058a5a4812315c54d0c55485645688a2a41f14b4191920582220592142c30f050a08a274dc759066e3a6c114850b05221dc28f9c3b127fe012411351f18baa184a8f7c66528fd4786198920ea393127438286cd1e1139361a88551249651fa674ccf10dd633a2294c5291c99471e2a6944c9f1b0cc42998f8ca2ef018c0a35173a59a184c8b4c5d10f01459e3fb8690a2b70c3c11351598662483c3ff946aa2af202447687dc826b152c1a887d3026a492a89fc66d1bb1445e19893db241d0a0e141831aa223237c870c3730fa942de031814ca15720d4159507980ca452283bc24d0bb6413e03281cca0430f3c2f55001807e0a8a7fec10705493fe6901947e9d170d8c7454e3f8c9238fa7fbc7131feb050c16a4ff182560ac27f6c4f709de37e27f4c551256d3f9629784330ec93f8637886f50f724ce27eed33f22aa071c03784d69f7309947be8f3f0eba3ee27ecc33f06dd3f560fd82289e43156c1b28f209f9b099c07d829c9f930c3c1524fc5864a1d8a7e0c71f0f013ef6326872a9f733cfc3af8e488c7b18f49744fb5833208aa7d6c67b254d3a2e33d86791d15068636a81a105453c96327822a85e70bcc11b4f219e4a3c847494fa98ed20a8a7d2c54d285d3e8674188ee9f3b1f749db816e904351fc4108b549f2b10d48d34f8d8eca48b43484f89813618bc8864f858a06517a7c0c75f03f60c6a7bec337034a1b5414f4f798c5e1adc3844f7584be20e27b7c8d70ec93dae0ae82672421206e29983311036059206dc6030daa1d3206cc0db01b1206e91688468437086c40d87fa9ecf) (ReplayFast.packedGroup 6 0x1d643ad837f0ad61ec2999cecb1f4601742cd9332939f012c9a140e981d2124caee85f70eba1d7c2d88593139e577c4de84ad0e7e3ebaaefc73f0e8a400a4e7c3b30a22145c37289ceabbb03a4249875b0922576e3ac87aaa5b34b6442555d58a2e14441d984d11fe63e8caea8086abb31d743ac86d8abaf3fec3b58efea2cb3bec3b58ff281d303a48b24d8d9ace19b46c6516581de03342d89165061a0c5c12683052bae08b4854800f296d575e34b916eaba30c5c18295d0abab12b439984b91be1574e2fb8592ab631d7c3ac86970cb10f5ead883dd07ae3e6aad8ce5b07a2394a8b2c5cf22c9443e88795b1079e454cad652d5819a146c2848453026211421f1d2d51cb60f8c7d955d181da08b2887c065079e443aae1d5c307ca0f4c7d955c39f2e0f647cd55b1879e56c4a2d95c2ab9f033418b8305035606c42db822ca8b70334a2d55b1ab623e4c1fb8f9f2b9b16f4aaa55b58ed656d2adcc72f0e623ddcadc8faaab973ffc3988ffaab8756c41e795c2a21f033488755b187d656c2ae4c0cd010956c60668f9307da397c1e7945b80ce443a7c9c5b128b5033606683cf265a5722066cf9303b63decaaa85bb2b9656c40ed81df03a23e0c0168f8f0e6e033496855cbab96076c7bb55cb9f26076cae353b588ee178403993b4ab933e4c0ed8f7aab8f16f47bd95558ebe1d741c69554ab63076c0ee8e4eaaf71a4c33e4f9383b607747c98e4ea7831494abd43bb8ebe1d649898659044a10ac71c8033077500163188005112d44262ed875f0eb6118c343824b1c793e4e0ef8f9303b63e0a7c9d1092b3e177c1f181db03a23e4cad893c0a2130f8c2e3805903b607448848f76ab8b1d743ad85df0e454f069e09286ab87454c72943d587aa24a2adcc75d0eb256e295dc7372575570639b8faaab7f166c1f79354a3eb3f0c3988fc68bd347d41fa85e8a3eb1d7c28d83190a2214247d98fd7259e47d47ed55bd8eba1d64a79c2910e8e53caaddc2910dc156e614894f2ab6f17647db55b582ae3bdaa2dc75f0eba0e34a2d55b38ebe146c18c85110a123ebc7cb838d259d56c63ac872f0e6254347c755af886a0e6a099c75f0eb604caad6d5ad1ca60f847cb55ad87a60fb472b55ab87be3deaad4c3eb07e23e6aad3c7351f255696ad283db07ce3e5aad2cfb307aa3e6aad1c0e51d7d56860728eb6ab3f1d7c3ae838b0b7a164aacec59f095a10bc1cb559b9fde4eb47d155998b3616647d54b47885e16845a38484ab2f0f4421785a1077e00041cd4e8b8eb63a2a465c7f711ae232c4235595806a169c0cb53bd85224ef2ac9c33724223e04340559180c64e52ac7c42308ad28360218a0c926310d40198931273156368d683d3234d562e01c8196ab134c9c8fe4fa19f4251b2a87c5432a1e51b2a75d4eb1949561e5d986371b45561687b81572069560e81a918103a6453aac0c0eb08a91cee2a1873aaaff02cc115542b911a1fdc46b86911552026ca1552e1a3c24b840b7557d84c2513aabdc543064a55e61a295778abe3a0c44955758da6554aab9c5f7081955c632092e8aadf0c7c1b7518b80d652da8c3d18b07de0f8c8c3440b80b2102a411c05d10452dee1918b7aa6131ce49844e7983fe39e27d2c34f1f49529619494a4894309bc250491980e22462181c315005218bc181822caadb00ac09b5441866e510222fc73308bd4ad61e892b48aef01a42bb556586465592a62c15d298935ae27184f309da35aa5f9c34506820cfc5f9553d871a54f2ab5c32f0ec555a600e8118aacf0cb40b341a9835216fa5bdc32d16f5559691a8166aac7150c2a2853f151155863fb87d4aabf48b4440555d86861d5aaadc06f262155663fb869101360cdc116830f0fad48063eb8691061e4802963c343258d555e446855e900320042af55558bc2164a8d7d16d09a1463e100862ca05740ac0ec83ef22f1462e8c583d7231d40ae8d483d7235d4096815902507aa409aaa9c3390ee1543ea8788ec8e771cec2af55518a8651b2aa7c30705fa0a7aaa6c543068a13f2aa5c0ff023155261a28e30aa8f551c7ab4b7b86622dea73ac15b1ce91f7e19687deaa8f393c0ec8f82aa8b0c8c0b355438b6e1982aa0d15308a954fe2768d58aa7b1784a3950918422083c848553ba2960ea492c85b9054554e62d685b1053d4bee09184d2856f4bec15b553789da138c696553589da138c6f9553386a60d548aa4285866e0a123f1c32d04aa1f8aa98c339292e1dc289bc583226d54be3a382a4aa5b4eac05b552b8162008aa94c5b7234518e62bf863895632afc1288ab0aa4f16d434e552585460a8419b81ae9d830cdc7605523893a1c5426a4f959f2a46daa90cd190fce2de2a8fc7f70fcd54761af8780a85b0cdca164a0b807e0a924f9c9f31415546e192836e900320040b74f2f86863cba74bc2891d2d54662dc86d8aa2f0c3c18082a4aa2b13d427684f31ae1544e29285231a35544677c831aaa1f219c2af550d8b1215fc36c4a1b89ea286a90dc3252435286e2768a7a941727dc50d824f14151b2e3658325243d542e2af880102e1542627a84ed1a65282629285230a42369a4f9ca0913e609444f84a0984a6095450452ad85421aa47a4d2ad1e91541e271950589ea13b46f85503a046055c873550189c613d469e4eb1802e3ac2410c8e3240e07dc1ad8820a9ff)))) (q (q (ReplayFast.packedGroup 6 0x3c9c7ff84c31b5915be07492d508c222d46cb80e925aa01841d9856f08c222d488789171246359c20884311d3225e42bf80cd062e0c3403281cb1313037c126497980c210c407492d512463a640668f87139e4ef45778ff309663722491c75f0eb2535245ac0e925aa01841d9856f08c2443c066875f0eba1d6445a81310b6e1984491946f12f2262420884311d0a273c9578aef1d4212cc4ce492380c21184066813101d24b543af87590b6e19841028b05072e443c49184311d0207647428e39139e4abc02085df15de3a840d88ea5124b09cc7ae492380c21184066813101d24b543af87590b6e19841028b050b36443c492839b249a248a582c0071d2924962db80cd026200dc0198e77139e3a12491c461221e21bc24048b581d24b54030869d0adf11842e5910f019a1d7c18b875d061a1d6c2d885d50b261f644bc89b1131210bc4d286090d2a26ac0e58231049a15bc96284b50dd65714043456f935610bc3ae875910b2216c92688b50cde15bc49186d91fe5248e21784311d321d644d6910f0d7a4d5406f8e62922f10bc6cb406181d24b543af875900c23e7c2d8891729e63e8a48bc0e91f362c147d38461160a3e9c2e580e9122e01847cf85b11f364b54887875f0eba2484491843311723a2442f83bf00b22492582c91715fb03342b8492581be394a491c0611f3e16c407492d5221e03343af875d124217543af875d0eb2164c3ec89ad134a18c43478fa70b9619bc11894b69243365c6ab89890be6164a48bc0611f3e16c40748f9b221e3aec231892110b6245c7ad492180ba1d7c3ae875b077e0ef495085c10b9a12d47d392eb1f5e19f44bc86090e45245e3af875b116a245c7d3891d8b9e1a3c33e406181d23e6c1cb910f0b8e018475d891b10be22947ad910f019a07647bb8e53255e01949ab95991f5e56e42f24061923a171c1cb910f019a3d6c0ec8f771ca6018495793572b323ebcadc85e5113e4b0c9628885096a3c5444ec2c3113924760748f9b019a11842318fa70ae23aea48dc05d08c64a7a1cbc0e9072e4b541d9910f019a1d7c3ac891b1f4604c42db86591d123d6c48e892108221a2c7d38e9f01ca3aea48ec68b12463e6a48dc0e9072e4b5488780cd0ebe1d743ac862f123a249448d8af715d22bcc31b8aa30d3a4bac88780cd0eb216ec0d286c71f55249648e80e90766103248ec39701d2443c06685b1123a3e6c3af875d1236164c2e789239f4e1184575491d8b6203343af875d123a033407483970b62248439791f092433e6c3af875d0be6164c3478fa708c2247a48ec91d1246574c599491d8c1217cc4928592872f03a496a910f019a1d7c3ae839715fa16c4490842f15d224742c985f31605248657e85b1160a03a488780cd12421d743ac86d90e923dfa490c75f0eba3f5c72084b31242164c2f98b1a95fb0e5c582803701d24b5488780cd1c6616ec57e85c71e064a447eb4f03a7c648ecada4afd9f963f9c21784b315f938ce582910f1c660e5c2d08b05006e03a496a83b3221e03343af875d1f9610bc574891d073610444278041115a06bc102937325d63f8a1cbcb0501d24b54887875f0eb20e5c7e785b70cb21a547e58e338b8e38ca1cbcb0501d20ecc88780cd0ebe1d7478185bb27f612bc5768921072d3c0e58280e90766443c0668f030bc610342578aec9e072c1407492d50766443c06695bf2b5e12cc5768921081a3c0c066875f0eba1d6409885b71d2a164c2f98658ab7f0334218811115f956d62e3857aab5f03347f981311d4155ce3af875929e71a5432c4e41895a2bb2582cb051c824d6c0748f7e9dd700ccad74b059c823bac5824f038b6203343af875d1fe63c0c783c5d50b253c0e25689209dd710c4217935b1d0a03340988f869d8b03ac74c4b0581d24b540668afd019a03a496a891d221e2ba41d9875f0eba144428b840d0b62164c2fb85d1160a134426f8afe9c8303a496a83b3221e03347798aef15d23b9c57e840f095a4abc7814aef819a10bc2188efb026239da1cbd5730b250ad63048ec481d3443c066875d060a1d6418983972b6a171c07485bb0ed64fec39786e105220ad4205884d1c824e1457787391e0d2bbe1d985110a2e1b9425c84d129e62bba15ac0e9019a1dac77580f1056953ce3af87590926122c32c95d0856b055c72940e9ab6a171c1cb80e90766443cacc95bf2b8217ac44f92c329e603c415a8e52ab7f56d41cb840b2b7e12b40788e6aab7f0e5c07483b329e7443c06694f2ab6b0e5c07483b3221e03347cf95b51fce12b4a7955b581d23e7c1cb83b3221e03343b58ef7095e53ce57680f108250e5e07480cd01e20e5c72f95b529e603a41cb8f9f01e2397c1d98413221e3f9c25689431ae2212c96192871fd61d047c154f381d20e5c39793fb1fce1ccc7c188bf1fd50e5e1d9875d0a221d6c28b83970e5e1cdc39a93fb116e400a9fdc5bb2bb10e5e07883971ca607647ad439781d203c43ae87592a8e53cc07480f10b8e551c2cd910f019a4fec2db89cf2b7e39ac1cb8e40ab7f07640ab8ee0a7f703a407883b30826171caa38385221e4fec73581d91ee14fee2568d71080a1d040028e6e958b398c0ec8f68917f1d743ad85df058a1c92363caf715da1b145624397a7f624a2002c59b0d421cc42f288a1249a22fcadf839d072e1b1c0028e62a687) (q (ReplayFast.packedGroup 6 0x104c25686931add215e0018f7a804b1a5c1c680610ebe1d7401285c10b2616ec436924d10ad21b62f180752a8e443c45085ed0e6e3e3a012c5e300ea551c0128597221e42c442bc94310ad038e071886d1ead215e0668f771f1e215c3b58ee690db1a5c0018f5e81db493439b88a117cd038e03080ed01c61006020806708025722071c06101da038c7bb8697819a144428b85e118ce01cc9dc82c5126d038e03080ed004a165c317910f019a24c434b80e31c724ef473583830b86443c06684ad000a4ecc73740e3a21e165c49886650c5e03340ec93ad11424934071910f019a0c5c182822d154e3a844948e77051e4f4234bc061004a443c2cb89310d2e3a12398c23111911a5e03080ed0cca0334071c317061a038c346c24d119103b601285970006443c7cb89311d1a03b49d688a1249a3dec88780cd277a3f0c494935b1ddd03b60018025221e165c7cb89311d1a07640768e56804b000c88780cd004a3e5c7dd85b70d2e3edc3468e57008206c41398f7b279a4abc1478fc71f863d74777468d8d2e3edc7af910f0ebe1d6c0ec8731275a3efc34693a28e63166c06681311d1a00cc88788a1114a4934991839d00ee015c78c8111276e3bba34bc5b72b621a5c245916e804b3e4c01286eb872e3f7a2bbc0f11cbd00963af875b004a15d62ec957a8ae74b4491d92ba804b0094aaa85b7265a100456243bb81e2392a012c3d507761d7c3ac80251fde4c4c2478008804b443c9d688a1249a00942b9802d0066398c0768e988ae700942cd910f019a0e742b981af035616ec7f989291df60a3c7c345738096044477d4025a21e0334a3d8009004a15ca1eac3971f450eee88783bb072e566a1ddc8a1249a443c06683bb1fde04c474e803310ae4b44aeb43bb914249342cd910f019a170c1ea8af3080215d42db8923077610ac016839a8aeb03347318857080a45921eac5c3071a1d7c18b851b0eba0c6418285110a120f542ee92cf28de16ec1168ff301da101473143d5871a033418b875d060a144418685171192178463380732aaa51bc0d3925d045a1c9c09e84d4872f16dcaaa40619efe000c7d98f931f9601847eb87371f36166c88780cd18ce4ee415482c51e3a3f6c074c6a10b8a179444f9361281901863ae87590b7656ec7bf40098ebe1d64aa14003a21e0334074839700c2000c2ba8fcb0b8e166c3758fd70aee00243988e910dba3dfc1478ef307aa49344508f6103b2396c2f293cd25ad1cc607492d5072e018400185751f961bac7eb857700123f3c2e38385221e033439893d1051e3dfa398c59b1dd649344509285086a3f5c3ac8ef309662e4c4c58da70c6621dc35c85e48aef443c06681310b6e3d840ec8e5b1efe01049e689cf2b9e3f6c4928ef28013081403080e9000615d47e5859b221e3f3c4368fd30c3a002474884351e8a3baa004c00301d23f3c2ba8fcb10da3f4c30e839700c21bac7eb859b0b8e0e1488780471ec21a740ec8e5b1efe4f347ed86a10e622f9c450889f249a225c9618929001223cc1e0888525423bcc25a8f1d0aee3b0a436c00301d20e5c03085751f961bac7eb859b0b8e443c0668f6103b2396c7bf93cd0bb63f6c40a87311e3a179499888848dd73d840ec8e5b255e3dfa2bac0e925aa16c4ab985b10ebe1d7478380cd002a42a400180e91f9e001c7e9861d0b9601842d08385221e0c5c1828759045a3dfc868874b277a3bcc7eb84b31252271c47892d91385001e347875f0b9e1d6c33e40038ebe1d6c003891d00c20334001842f086215d47ef81311d2915d6003856f0d16001c030800315fa171c2178397221e2b1448b84631f0e4ccc9e692af010e1cc47f940038006001c2b7c75f0eb64e8a001c007221e03342b7800302623a543758afd1ce5000e0038061072e443c06689791fbe3d9445a85a100ba118c24092b510de21b400188ab249a4b0c9cd9597019215d4127863a92f3001c1cb910f15fa1bac48bc5c7221e03347658eb30bb6076471e8eb7279a4abc40a8ed71da63aac39893df11091bae231932b123515be00380610ade130c06685711d6515be37580610986026c003839701d24b5488780cd0ade1cbc45a81d92226213c4388481090a157498285710bb6442475b904f00820b5cae748b58ae23b1a2b7c09b062e0c1411683b30ade3f7c10a840d16fd1bae34580068adf171c9f644c380ba118c71a400780c20e5c07492d5221e03343af87590ade22d43758fef026216dc3308e9d040a3db4218800708c63b3c2618e670d2a3f8c2e3859b222649347c588a1255e4f34ae585e489870ecc3ae85110a2e07647f18f8b22ba175476d84db1e4e51bc7ff84c3131d1bae2b780e900c24b5488785a1085e245c733802d0736212c92692c311421bac7c590d122ba3bfc0a88f268dd7399c1d9875b1fc610442e392f71ac24c3c7c5872f0dd622fc7ff491780c210bc31788b50ade03a496a869d221e1d7c18b875d060a16c447a892108c6245c76748b58ade0ecc074806125aa443c3af875d0a221d6c28b89231fde10bc45a8fe30b62264c6de8d5d0b2617442fb8fff1b721bac2688dac916b01842b780e925aa248c7f7842f0766443c06685e31b2e357423184111d9e010445a857f035e0c5c182891781be08b245ac5e301d20ecc88792d51aba104406685110a2e3e2c40a93cd09b6) (ReplayFast.packedGroup 6 0x1adc083881a8d2f0e3c1c5949908a618bc04d8f8c8d1b12b4257881a8ce30e341c583f307c2472a1cfc4b3073d17a601e8eec87370fd42cd802d07361bf402a45758b8a0fac2cd873527f9136615e93c2894f1884312824c888b0444563440180ca4e5202ac05507ea01da1eac059005631aa1cbd27506b652da18cc5930fb200548394133a30e4092085c431021504c60ea917c81db16740ea8c04819b00e41ce4005809e000c3aa94b4800700140768f7f0262001407680cd00064fe4acf85bd11f20a444e78fd71de64ffc25881330bb621447b083050eb237fc17182db163638046988ce304a60cc47ec94c9185904ce00280ed019a000c9fc82911fae16f44e78ef30962454c098959f0be617dc6ff4131800a03b4001959f019a4fe47bf82911fae1cdc3998fdb0ba23f2a08fc70f09a103b6066800311f24ffc2228317060a129a074c1211e2100ce198921f1551001600285e30066033400188f9040a567c2de838b221e1d7c3ae85110eb6145c26c915327fe4bac2ef8f6709a203a458d8b37161e2c8c03080ed0cda137c8a840e98a22000c2de803309b2145cacf85df09a2033447c9153000a178c9ff875f07161d749758f6701d2047c6f781311f164abc4e78ffb09623bfa098c0030b7a00cc26c80e908c2119cad1411f8a22145c26880ed08c2119c7bd8fc71d7e12f444e8f1881d3144400185bd0066136428b959f0bbe134406688f922a600142f193ff0ebe0e2c3ae92eb1ece374c07480ed9f7e12e47ff40e9800a000c2de803309b24ffcacf85df0ebe0e2c3ae92eb0a22145c26880cd11f2454c2f18f671ba601846e4842b27f2443c074823109be503a074cea71842094c1198d2505ae5682030cf5f09723dca002c0330006567c06685bd07160184002840901d24abc4e78fe71dee12c47db875f0eba144428b92eb0bbe3f8c7f584d108c212e46e240e98066000c00284091f05018600183fd28b500ce001803300c25734001959f0baa3eda030c0e9019a000c2de8061139e4fe4148803308ee567c2e088f9040a0e2c3af875d01da3f0c77785991ebe07642f488a325d620947df8257297605441188ebf1e320b0ca4040edab9a000a074c003006616f4aaa8e5680c300ccae3800280670ecc23b80032b3e175420a9152804b23e4059914a801319c47d24005a2a6000e0018f93000a01d49da80248007001403a802508ee4b54001910f019a3e5c0048fb7082200cc7dd81311d1a3d7c21881d915d100ce0018f9700123edc0128477000a01d420892d5221e03342178ae903b23d7a004c00500063e5c016802508ee4b5488785b100123eec2d0842f0736213c4568033040a4dcc0308fbe806716c4066875f0eba42a400a8f06800b009423b92d50006443c3af83170eba0c1400285b11f263e5c72b88f500123eec116842f00c23efc49080df006501863af875d0b9e164c34789928013009423b92d50d2a248a002c003000a002472b403388ce3afa004c003019a443c7cb8fb700123eec7af803301d63a32019c59b12621a7c7df85711d7d00260018f970b36009423b92d5221e033409880091d1a081401984312226213c92687e111424cd475f85711f7e170c2f28f7b2b7a4f348fa4005800a018407483971cc503a61cb8ec501d2047c1cb875d0ebe0e347f785d90b2616ec7f984ad004a11dc96a84310eba1d7c1c685d90b2616ec7f9806701d9047e1c6875f0eba3e8c7d385b70bb2164a074c3d5221e170c012859b01d21794450924d22260e5c76240e9871a009423b92d50eba1cbc9fd87370e6a3fcc801892300121774a3740618dd60016887800500c203a47cf80e51d8e03ac7b2869f1d2903a608f8fa70eba1d7c1c685d90b2616ecae08fab0b2e019c88780cd18ce0aa47bb93b926ae3c540748fae823f55542dd910f019a047c7b88ffb0ae23b4c34f80eb1d41047e012842f08ee4b5403384ad01db55542dd80cd18ce178492e80ed0e6e1fac6d240ed819a144428b93b91135038eace8737249a228497b4061800a0e34012847725aa443c066875f0eba397c7338e530bb210bc2c985bb1cd61cdc03092f711424934ace40619cbe1714737807326ae551c20b8ae8800b0184725802500c2394c21783831cbe170c2cb86650c5e0e3423b92d5221e033418b830d0eb20c4c28b873112621a746098e39160636ec18c80472a8e01b49dc93570e4e56f40828e6f1cd60a3c00286c518fd018601286650c5e11dc96a910f019a038c2cb80610d3a04cc498831901be047c2dd80ed1d410c663328317061a1a32099c665062e0c3409980df0d1904ce3178317060a08b47448433042a2e62030c02508ee4b54aaa85bb00c103b6076959c80c3199431784771eb61a747b8842f00c1047e02080cd035e08142cb80250006443c08f95b31d1256e42198be7242a4dca08fc041019a06bc1028511071a14243af851b06324b3c2e18597004a443c2179373115e22ac94288a122264bdc39a8ea481c700943178f9f085e3e7c332802508ee4b5434e95550b763f9c030c4ad1b4500960128061000603340718fb70b62215c2ea869b023d038e7c980250d2e3e0a012c0610006038c0128f971f4e1a4c099402581c60184012875f0eb621b420085751ccd21b600180f11cad009607185e300c2000c8878075004a3efc42b95bd1f86))) (q (ReplayFast.packedGroup 6 0xc94799486f866621ba45ac6d3115f0ce415048ad84ca0d7c93f48ab863e5274a5648a3a9ee1f7244ed21d02c921be13282d70541205e1928fd889230c8c96443b985ca06641514391822226da1c7c1e103990e361c6818309220c643ce83b912dd0e362488791092222742488817068a21bc304838d072203e4191838f135a27a42a6836f107e238ca3694490dca1fac4e9438f8f3a12421c5c38f0716521a44ec0f90f3a27ba0f5c1eb0361124644e879910de162c2c2838d0716184430984910106103a44ec3190772279a437c38d0716205c9be8412902f0c644c283b90f3a261a3f5c55309a11bae2a984d28c2f464489e821720f90c6618c83cf071a0e2c3f5886f07b21bac40b86172b1921be37587eb06320f3c1c6838b102e469430bc58b0b0a185a3f5c319079e006c00a83d307ca1bac3f580848c2f07b43a58616909303e44ef4817871a0e2c40b91cd07e2472a40bc3df07b2473a400c21101891bae07883188ce30f841fb83ed2399158e2ab851e89670f4c1ef903c863313bc18c84f3136d0c661c5838d2b5a12cc2b183d307c2394418c456787d641022b1c4b307160e34ad685631caa0c622b1c4b307160e34ad6884906330e3c1c88562861715141a4880081f303e418c838d0716159c451856b0615159e1c6838b0ad6570a2b1c5670ac6147a18cc0f9071a0e2c18c867109661bac3f583e507e247340f691a48fd712cc1c6838b23960fac8ea81ed23591bae07c84b307160f641e983df239e07b48d344b389660e341c586ea8f6f18bc1db47318ab20612338c0f9079e006c00a8085063203e41c6838b0ce21bae34b903907b240ea34bc3e507a640fa338c31901f212ce1f6867086330c6425989b68d1b0cdc0cc8fc9243114fe39891e089d3099419b9464896f557c3f344b389e603e222cc8171179111e0c4818b05f50c6607c84e90d1a52e423b87610b1e162c2c28021003600542c8801f12a603bc0458319132214ec4d1841b085a18bc31b893b045644340018949242e111c3fa87d4888f481c47192671f4a241c2ad89e2885b14cc21b8aa88633163c2c585850b22123c78040f981f20c641dc868d136d0ee637588ab01f20cc4346898d077221040c1817f12be531c48143b7a2222aa21c0c33304ca0b5c3eb43198fd614cc1c083b706321bac1c5888d0fee235c3488aa9013618bc1e5c48b08a90ede07c83b7111a0ee63fb88d70d2210d455443b78fd614cc1c0c55f0a8223ec29e838086331fac29983b711ea157c29e8318876f03e444684b313190c661c683910abe14fc2a1898f0796266207cc0f907720c643f58533076e0e042af956111190ee63f585330a7a0edc2af888d0fee1f5407cc6eb01f2124c4de43b781f21fac47988b50dd503e618c87eb11e61bac2c7858b0b0a0e342c8838b01f210343048f0081f31fac1c583190a6603e434b8503070250ac2af4381871a0e4429f85410a86267c1e589b081f30e343f5838b23963e647cd88f30a661d843a883810a76485c29e855f111622343fb88d723c21a444238aa9005e167c437809f0c6210b441680f90d4612dc25487cb09362674478887707721f1a18cc7eb11e60cc429988af06321a443fb87ff111a23842af8541135650a44ce43198136111c3f588f3115e1d842c2859107160c641db84590db222b44ce44598fd623cc457844701360c641db838b066214cc2a0855f111a235c554942911390ede299838b132e26ac22a85410c5e157c9228aa88633026c22387eb11e622bc37585330ea2161400a80a3014a027c1db89e5135624fc22c85410836157c445888d105a1fdc46b88b323c2211c0d884a90d4609cc18c43b78fd623cc27a88ae8633235c554862f108e1fdc8f087eb0716111c47988af0dd614cc3a8845911fa0c6448f893523125564886837f128a094c4ad4319871a0e2c8e58f991f36163c2c58585070216442a0882d076e0c6409b43b781f2061caca880d0f6e0edc40b48fd8b0a00540d888b3125511661c6838b299d111e3f588f3115e1bac2998761088e23f404d849309161ed422c80a5127a269419a8541244a157c4a5888b240e499c0be890888b31d8429d845891fb1fac47988af0a661a443fb888d0abe150447dc4f51355111e3f585330ec2163c2c2862f0d322aa432c87ab11be111c3ad88670abe14f42a28541242e056c47e4459871e0e2c22c88f5932e13ac4c648f38ad60e2c7cd8f99114522be3f586eb115e22d62c7858b0b0a16442498f00915f276c3b085850b220e2c4db86d9115b1af48e848ab890e22ba3f5c7eb0dd52276317845513191fae23b838d0716103445586090fd6227442083310f221ea44569269139a52b44af48ad93d652b44b547eb88ee0e2c1c6840d115618243f589db24d226da455c7eb08ee0e2c1c6840f115622b4457c5350d2d22b6010801502321d842c78585071619644c989bd0fb2044487e80eb0866416a455c58f0b1616142c88f00913b11dc1c5889c914715942b49216913b1fdc46b88250d222aa404d862f08aa21be3ea898c90db1cfc309485789da13d44e1482586621fdc46b8fe50d211fae276847707160e3420684f5138618244de46eb8dd626043f0c4ed12f91f66218842f1f191cc69168aa889671fdc46b91e10966211a375c97d0662060c0bf895911f60d0c91a87d48d3f) (q (ReplayFast.packedGroup 6 0x197c3458113005a07641cd85c322e239fc9968e8c8737000c7a5810b1d39044e0898e66819b021c07183e70ebe1d6c06681131cce1a2c9d141138006391c0ea80390ebe1d642e193ad120e22842159283018a081433085b30ae639aa066c08701c60f9c2cd80030a3614442848517005a076406681130d163d2c9d69171114242cc926955526aa16cc488411381c20f9c3ac8d8b00063abc3ec839a819b0f9c3af875b157a03349d1932d1ace3efc23380e11d7d033600a8abd03b200b41f3859b0d160e7c9d688a1114a49349419323019a065402a80770226015c9968ebf1e323bbc0478045213d0e7e9968fbe81c7000c79a80e3041e3a241cf80eb1ca50e7e001839f1e69038e0018f3501c6394c1cfcabd1019038e18b83050006038c11380e7802a00f4189851703c210040329321020a518a071c0031e6a07540718e532b52078455140e380063cd41fa802b1712220c34592831f4e22842e19380810f037c00183170a360c1428487590eb608a422880871e6a3e7c7d181870b4608440ea80e30b7e1d1c1cf8b8d171e2dfc4968aa3171618c40f08e53117e00ac7d788830b8a1b9c073439fab523e7a071cf9f2b5200540018f351f46084418b830504521d7c3ae8b8925d61a72043c5090a36114406f8003010e168422f85bf07ae0f4407181371fae23f401c81d511064a0c39b85e681c70f4400183e7073e038c7a743d1802a000c18b830504521d7c3ae8f431f9608442178b7f17320f4434e95b70b250f5e00a875f0eba0f5a22fc0df010e142428d845100060c5c18282290e8e15ec22f85c52b52172c2178b7f042222fc7a945cb917e3f6a2bdc003062e0c1411480df1e863f2c108842f07ca2dfa22fc5090a3611440018317060a08a422f83e72b4a0fbc09b8e5b03aa019c2bd84351d2200f486e457b91fa0784552445f8b42000c1cf8137085e2dfc10a8e7d08be07640758e4688bf000c3ac90e3006e50cc76e439f8b4200e410894c2810f000c3ac8fcf1e8e3f7c01c85a903aa0f9c1cf8747010e15ec4509283032a09cc33140878b8a22fc043439f802a3f7c001875f0eba16fc7f9839f07af17042c9439f80063d1c01c857281bf0054001875f062e146c3ae83050a121d2c2ea81e322ba22fc2c9861908da4c7c2ca85af0d1e1a6c11484510b963b64154839f07ae200406f8fef1e8e3fcc0438f230b9212f422f40df8006037c09b8f4f1ea610bc3998d5e81bf08445518b7f03a610bc21a8e5b01be3a42400c0031f5e3cd47d18fab04221ccc5c543d780d6142428d845110023e6c7d183d701be23642198e8887af0f5c406d32d1f2d200600a875d0ebe164c2ca88bf07ca3f3c7eb8fdb0d423f4c0018137030e0e0c30e85c90f7222a4406939910023a440e980df1cb52366001939501be23641088937842a39f246cc00306260c14152875917262e745cd92d316a50e7e0018f611e5a3db47b48f5b1ee23dcc0c380390c3a10bc1c185c90d4221dc9429271073e0fa477084011c95172e00a85d503c611b43a586190d36142428d875d0ebe164c2d784510d1e4cb42e58f611eda3d7c4cc8f691eb611842178d568b9700542ea81e30e96186418b868f061a09340e482a9296e019434d932d22ba14440bd846d0eba1d7c2c985af263e22fc18b830d049a1d6cae18937134623640e98e571cd639bc2e584b91ca6117e01c845e91b3570c28b85090006146c28890b3026e244446c8d62934727e457c8ab5127a2baa49bc003062e0c141148f4b126e399c7e9899d07e62a8a4cfcd8d1811018628b851109a201847b08f6d07b211846b2499d80063d2c1088fee93333d6c1e88f608e471d743ad85d10e45265e2d986d893271d743ac85ad0db126462bf8722931f04440b1498d802a08b4114808f24ed262e00a835b04ca3cfc7b5815f06064eac0e08022930f0d649a54985861e0c0414e4981809e23e4886906c90270754107881292fb0054055952a92f340bc81983db20611116087844492b354dc4ac496f802a16dc9f9496b802a064c045496580264c624afc47f08f6359a4adc0d703092566697895389c234e24a5c4ed1771252634980f2928b041c8fe493d9f4a480c933438d907e531a18cc43d12750ad606b836124bd005649e838d002a0c641c68015056a24f242bc46f21390ad615a8856927b0e3449e494386c2505249fc32106dd24f600a84ed137924ee19194ac926f3db40e98e66926b196411542b784c20ada3f0c35312690c6624983190fc124d616b92de92630d443ab492b86fe45fa492c32d2409248e10b820f2331248612184d8923f0384126491180063cd42568f4e91fb000c09b82111ec1218618b88fc80a7244443080531fa124761a29564856b0c6415a87e0922f035c92d4909869638c2483c59b007207548714903a6ba51fa47ec003045123ee196821502cd23d644987d111e70c8c7ec4849863e3f622c8c8030b171fdca52439186c6162a1c5d51f111904c623d855e81f304c48da4021a48e529200fc26127e9006e0019072802b0e4407c896506460054010801f0036275c424838b132214c40b287f710820dbc42489d7068a1e144f1458f831e095489c438b891e14e41c5423d83e6030c11e458b8cee09322c2c64d1c7503e62c7858b0b0a164407c89df0f3e3c02478c31f1e6522ae1a288aa917b) (ReplayFast.packedGroup 6 0x6f47bd8121198e12e41a582b683af00047c3800306260c14000829f000e16740a780e9018a075c7bd80ed0b8e4c54026889f258604849838f1083af000c189830500020a7c003814f018a178c639874d0dca075c4308b5083af1d6c0628c77042231c43d187a518de316c2a18345257a51b2074c0c5000e000499680551eee053c7bd80e9022707547ab40e98b8e16742059315109a393c450889f1dce044c96180e8829f1d74288875b0a2e1cbc45b95a6822703ec01f83b4818b0004003932d2b55018647787d11fb101560018f30800f015400387590eba0004089810b0ebe0184062814f0b5e3d5c10387591f1e075c36342079c9e000c0e98f30818b005406240618eb200043ad814f00c218043d681830f5501863ac875d0226042c0a785af0b561864347869b265a01820ebcf7707da393a030c003062e0c14114875d0a221d6c28b95ad116e01847bd80032baa3cc43ac821116a22e2ca428f8e829f00543af875d1e0d044e001830506260a7c3a2899280c301847af410b8e8a4f9a076c0031e623e3c13b8ee681bf16ac06f40cd800603347968e81042e3da2003c055062e0c3407685d503ca3d540728007049903b6288851701da1cfc391932d09a503b6000830d06260b54073c5d503ca413a06fc6950cb503162fc939080ab3e0c000c0df000201542bb8f6501da3fac9968fb700063d0c0e9802b1299015602a800108ee000c07680f102164cb40738e471cde395c0c3859d0b8a0e1408980c50e5e1d1c98a8e6b1142227c35084b925864d8444b86ff0df20f04962834b00ba199c20e862a82270f7c72b40e7a65a0fdc07381130002000c18b83050eb21d6c1bf93430ad6031434c82df05ca08a40a78d911992343c63b8325025e52aa0a7c1d7068a053c1b7883f11c61f4c2718cc283af316cabe8cb48227000407684770a221d643ad851709a235fc6be837f0ad634149e08d7681cf1d6c02a800101e2042c99680e707ee2be43ac8af708ee0dfc2b58af127822b62073c10b00060c5c1828e5726861a6411480e707be2a8a085c00303aa0764723405580020eec076808700aa075c7b983f7274a227c9619287265a3d7a076c741117d03161bf856b2609021e0018f2c80ab000c2ce8f2c8003000406f80871eca00543ae875f25d616542ed810b1ec20fc428885171d66015406288151ebe3c34269937a80ab0fc40018f2d03a20784725802b00aa4c8c45285ed274a1cbc45f8f72810f037c000808700063d947b08f2d1eda03b47af846102262bac0eb8e4b279a0182089c0031e5a16740e881e11076016472540ed80063cb40c38f6d1eca170c2ce8f61010e1d64aaa80c503a207849c08e4b11424a0c076802b032a3d6c2dc85b51ee23da434e861d1b16260ca5740ed80063cb42ce803921c610bc7b485b3080a3dc2062c073118e144428b93b11135021e9968f651ec20f6c7af4001810e0004021945d0189038e2999564818b021c00080430a36142407584570755000604380c501be000c99680e3040e000409b8f431e8e391c79d83f51712165c0ec8c050d3a227c961891b022500063ad820d07c607542ce8b8f01da228444f92832586220c000802b1cb6395c41d929f2212399a076c1d501da3ecc2e3938081db075407685ed27021cbc37488bf1f8d08367e58fdf1cbe3edc2d181d307ba0f52103c0e3018a1d7c3ac85b522d6196c330868b040e08347e58e5f1d2a3edc7f181d30bdd083600a82070eba1d6c1f181d5171e2a8c5c094730b8206e49c08b3d114219b4941892f1d39081e001820c81c70314001875f0eb2038c2da916b0cb61a2c103820d826e3d0c7238f3b1cfa3d2c0ec85ee840f083c74a8e39157a3a32071c00301c6039c1038f471fbe2af47dd420781ce0334024800304223d0c79d81d90b2e016441d87ed133a118c089ceaf02171d7c3ad85db04961a1a073c0031c8e084473140e391fa3f3a066c003019a24dc7a340cd8422083c74c40c580060c5c182822722d62182043c0df000603147a18fcb1f3e16a40438205019a397c1f481d307aa4cb47db40cd862e0c1400180eb044d021e06f80c51f3e3f2c1f280df018a021c07180031e86074c72f81d108023bdc7cf8317061a12bc5c1820f049e033474a8c030d162622071c0df018a3e7c1c180031e8616a401c8fcb010e1d7c3ae875902163f8c06680e30cc210ac55b884b109e215443887c9032a09cc0898fe7095a039a089c7470db5039e00a827300063d0c0c3875f0eba1d643ad86e11ae635d42c98fe70d7617043dc86670901038e06f80031e8616a401c874f0eb21d6c2d986471fce4b44256885515762bb46ac8d731aea1f24103820d1102065446a8275290a20e46b8834b05be3302066c75f0eb24d647f384ad1add031604380030ebe1d6406281371f3600e40ea810b1fa6170c06695a9120e10ac33085b30ae63f5a066c003026e07547cd8039062e0c14102822711064a0c45093ad07de039c72d40c5810e038c06680c502171a2c2b740c587ce000c0628f4b03aa03ac1cd40c58006031408581d108024f3476e85751ea5042e1f3810b12220784576410b8eba1d643a38996818b170c1f3875f0eb207540858907270210ac4509283018a081433085b301d600e42b98ea0819b021c07183e700060c5c28d83050a121d640668453044e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19944e181b5139a280c200857905aa05ec372853d166a22cc4738775166d273657189cd160e2b4429883430a312736571834316062b34297851881f303e409b49c786b61d743ad925f0ebe07ac4308649245d170e1ad82ff04d609b412785c293870d6c0fb81c10eb20cec4e1824f02ba51324e1c33b0eb20d6c0fb83032536170a38ec3370e3926f6a6389b7864620fc42092070fee47ec4d8c15302c9248e491907e935b195c856876b045526ae18f94dc8af7000c2bd498f8a5a263a259c3e109650876001821c934b000c83a462b8ab218aa0dfc363037d268e0229306915b0b6c456499d8b52562a1edc30907b516c600190ae822716c40894861860a21824ccc6451d0d1fe6145811a865b0cb43fc4219864e08624cbc6ed1fc1264e18f94aa93170d247f843d785b60f5a3bfd59f0efd26260018e9687b70c5c1ed49838aae4a9c36385ee92f309b435a496fa22e20fa49bc5250a422c7a499c33b0cae50d2496c0b31e4924ae3ac94da92370d8c18d480186462002488c3450065241e1918f3291fb153c37f48d98a625592463c5432921161619d8584917f4c9c0b348b786465622454c5250b951aee191853102c915f636186bb0af9227e19294c6913b151437f486b8d1608aa3a7c74f05ea21aa44dc545256d225e2928fc4912b0cfc2cb4883a4f20dba42ac5252435213e86b9057042e43b241dd28d127520368a79181041e42123e7cfa50f9e4b2a400c8b3280d1fb619f85188f93098443547b9868a1d3e23c89728a330ca4a59447991c21f44ab743118a8a15442a78dde844b3cbc17741bf8cee1e020c9c15d02be008a035c1bf06aa0ccc118820503ee3dac3a7806b02b61464188851306064eac14e82a107a206640c9898b22ea019403993090a523e440c180b301de01bc26d82250f92138c5808ad51e1e2c3423c86ef1e16454478f422595fe2c2c590847b0f9101ae03580b3037e0d5419981f7044a47fc0d28ec900d63dac02383d107360f8c33287b91e7e05f43f6880108f629946de9325199920066f28cd9264a29c23f6c1bf00d60d547b5874f01d603bc127806f0f93448c879815120610896035835503ee0ccc764874f044a0a8c2d980e10f770eec12647b980d61d3c3dd87b9044a3ea23dcc3550f761e843cd87b900d606fc90881f71ed647fc3958285034a011c8f890ad076203ac077824f00e6104441e47bb8f7201ac1aa81bf2422097c79f8f6b03ee1eec8ff872b034a011c1e8866507c61f248f887a70e7e05f4127807300de135c70f8f0f1c9a2a04a278a408f9307dc3dd91ff034a01ac0df83551ed60ccc3e480b301d603bc127807323e610423e4c1f70f7647fc03581bf06aa4844395802500d603840be835503ee06fc79f921100d61eec39591ff034a3dac02383d107c6060c977806500e603bc3f687c916624dbc59747ed9b0a361c17b8a588f9340ac4bc47bb80d602cc3a7806b044a0a8c2d987b906aa196407084a68f7301ac1aa81f706663b2471f839b01c24c02035c1bf1e7e0d5490881f70666486411381a300d6102c06892ee80d70ccc0fb83551d92170403593008e9f07dc0df833306aa1d3c794830306351d3e0df804506aa3dac08c46978ce21a5c394c4b320711c9e393892b267244e2393d3bb229a076480f445181b209320dfc3550666060c0be84510626000c14f875f062e1d743ac86d90f4a1d1439c872710c206fc11347278626000c14e8107053e1d7c18b875926b21c9c06693ab268a03ac070811925be07bc00c92ee8e4f1adc3ac8723903614265e284ed176d11461898003053a041c14f8001062e146c28487590eb616e4a9c86d50b661eac430849308a21a743918665019a1ca49398727297e0d443fa91e117562f145ce847b1c611ca65e98bb924d22f42393ca17143245645074723aa5a4eacab4471d84ca262c3ae800310c20ed414f46ff926605ba37cc1dd209d1b861a0825129fd1b6e3fb920e8d8f07fcab84663a412499a32ec251259518ae24f813b09a917be38d871503ad17b60bf85eb99de13b467145e7868a51243e7893a8b970c94a2c45c183ee17022e1c1f724be1706912896f044d16fe191889d1275168e1a285a1863e14cca59459b863e531a2cbc323246a48122cad15d050e10322c9c2c31d4d15ee10f82230635029e10a80a68aef23e4a948454878f01b41e345758c4217640eb456f864a50a444a881689031aa439c872888bf012424c83b10b721dc200ac0151d81112600a95308817005477c4405802a5442200c01526050fd600a8e4887df005474740d9802a03621f1c0151d150f7600a8ee887b7005478b43d7802a3ee21eac0150e390f4600a87268783005432e4193802a064a1ddc01527e50ed600a8448873f0054a37439b802a38da1c2c0151c890e0e00a94a0861b0054a3942b7802a525a127c01528c5083600a92f283d7005497541d7802a164a011c0150045053e03387ba822701040f540e99ed23d842198e8080ab517434e400780860eaa000c055000e000400181131e6103168a482d5038d0156996800100aa00043ae80e9018a16e43ac800306260c14853829d0dc104864718fa4818b0054003859d0002053c07480c50bc6000c3af875d060a14443ad83130a2e0a7c0eb85b50b2617042ef85eb09a21d3444f8d7b15ea363c63992c30a92) (ReplayFast.packedGroup 6 0x38fc8868ec910c202d41cd8f6b08a12c2e1a4812b160b04449704b03867e2faa3bac66b0eea17342384aff9c860b647904afd9ed63cfc0a64af98682146257bcbbf096e36ba57ac4f51ba92bcea528c9e95e30cfc51f4aef84ca1f5a4e0c2d713812bb65d18c5295d730dc43d8bd895d3556c3f0421b8c6e086a572c41b24ce030c336943095c706644594acd8592276608089d893c319b497e49dd868a0c847d282510ff92766037814c93ab0b8c03549cb88f619b4aa449c1866609944ddc7d7071901861928061283926d60fb835b1e7e3b2443081c3073d268629987f511aa23ec554490b85fa3e721c6c80311ce1f749c686e502461f821c3c38713820e32480c5dd12150e1e4d083871202272a4d0c78b120226ea4b4c7f5111623543488fe50abd258e38f87e092bb2b342694387871a0e1c4e043898e261f821c3c38d09da26ec3d2838d12ba0e341c48387293e25a2485d25d079a01b42bc470f8e1e1c140eb490189da0e361c689d513c226d44d0838d1202258c19189d513c21d4c1c483870a5a242a482c2d700d524061c689b5071a14b448087f509e227643ea879b13b924061c689d513c22404482471786be1c5c3c04adf8686559256cc49d1e112b5613093da95a3194c3b849d5871a2b444ea4ad38e3e06fa4eac38d13b21e2c1c689d495a313c44da490582fa2412480c389070e1d4c48049ed8ab20e0c0bd49c583f607e49fb447988f253a24aec4ed12b9270627684f5138110f621e8816935f03bc3b4869c934315344d049a98cae48924cdc3650e3e3fd24b8c475241a05c2067c0d3019e008a4b6d47f08ce2d5221bc437110125568b48610921f14c428c490da6c61b22485c82d0fea4812480c551105923de191932717451b6e36d92c6871b242c47b838d02fe243c1a2890092170e340bf8787121a25543c6890a9203165c4804969908224ea36dc6db1081259e1328ff692ab49a448048f783060e340bf88f6871b259c4aa838d0f0e25c24b3c38d0f0e0d0c4aa8597139525561c6879d0f4225544b349578fa224ea4aac38d0f3a0d442cb89ba871b0e344aa818312d925561c6895713da0d444aa4957871a1e544b6834312ab165c4e2438d871a26bc1c6875107120e1c2998331105a20ac3fa883f11aa200c8f0920517461d8c95b86b712aa531c4ae4955820e054c9c6895510de255a1c6c75107120e1c3c68533066225a41c6854f133649a44d449698f1a1e544b4926912b90e36416838c935f153c2a889ae92e3060c4b84acf86664bc2566c5dd029d2b2e06c817a959313d46934ac79bfa3894a5c8caa958b0b0c162948a915f0994457497fa61625fc94b4ac3a46a058255ec64103ad2aee29b8770924742444914ab797262d4ca5c8b9c956b19b47184aa7913a4c82552c4bd09724482551c1fd0131297e0bf8a5e9503448425c9128940f1a84399940c93fb1ad4282851508ae4ffa4fcc1dd21bd06560ea819493eb15ec0d749ef809e0a4211ec66d047927ae0a9911893d3154c92e49e78e163a4a4f2c10f21cd22c61b888b310811f963f288b08cc7198c94c421b814a086c3f349e386c224aa0cec19d1c75276e63391ae93af14e43b849d38346102a00dc065008216ec00d47bf859e0b2418d405b80b602243df49cf8406136249bc26b290524a603989a491fb16f44e748f18e0e09b416a45018a5e106c28044398c6e10e2148c29120bd2276009800f02992216442933b12511c7616182b90209170e34987b089bb05741278302863b150c97e416786b607dc0e089c724be1c742e189c3036a059c181831b066a0c740bf925b113a23f447884dd0b462b842718ade91fb2cc42718b2891e32b945688b2f16760d1447e489d863a496c0bf835b03ee497c38e89c3036a0e4459a889d09bb2b2c56484dd158d2276a5c8b190b37138c591431d86b607dc0e085c3138e059c181831b066a497c38e89c3036a0c745728ac329722b7218ec59b06b607042e1925f0e3a270c0da88f1063a2b4444e89d691fb24dc28c489d83ee270c0da839116690c761a1835b03ee07042e189c702ce0c0c18d831d24be1c740da89d30a66227409182d50e1a1464567489d868622744ed878d11fa2c424edc34311fa2c3244ec3431139274e1ad81c10b86278c299834306b6497c38e81b50a322b4a478c35b24be1c740da89f513862814a5c89fe8b370d6c92f871d138606d42cd88f1140a507c4fa48f186b607dc0e085c3138e059c181831b063a497c38e89c3036a23c44ed89d315a6278e7ce89df907e24ea4edcad113af2cec7f694bc91e30d0c1ad81f70382170c4e3816706060c6c18e925f0e3a270c0da839113ae2b44589854f0dfe048c16a871f11e22c9a4ebcacd13a70d0c35f8882939b4fe422a459b86b607dc0e085c3138e059c181831b066a497c38e89c3036a2b94a0f8ac282cf07dc0da835b1386497c33281c1138e026c05985c3049e057418d831d066a27341c8816704421c74299869111661fd44738841111a275c4e9859b1611275e4eb854d222e150c4fe817f1619275e58a854f0a82281c0bf8b308b37274c5738ad3162a04c4598817f0b36281a4e9c35b222e1dd43bc86e5068a0b5409c89f682cf2b945838b3b162614c40b38345238d27361ad81f70382170c4e3824f02ba0c6c19a8221015e02a4059925f0e3a)) (q (ReplayFast.packedGroup 6 0x2d2c49381092a92543ca4f877529d2199c35287cb1d75098e13186e1092313b45d0426386820c8c2918541139613f4128894a83eb11cc2918491184e148c2a0813111261f4444688d70fee222c20d8205096a0c8c8fe9545241e2e8c0838109013e2c443a894e91f8a205c41686310d461f2c0fa8263107224ec5f98be10286496c49b80d317fd2c4649d8c4c892312441a08523064614645888d7d1d06157c2a18c9112ce2364019809b0c5e3ed47ee4d7d9bd6150cabb4b11868213d428c8de9191e379c5f3854304a6157c5888ae31119309619b8b2896832d0425b8c24999b2ea425b8de688e711cc6668c1b89da306a666cc0306464b2442087f7241e1e2c6e444738a461504098888b10d211cc44987d1111a1fdc2488ec0981b33344a08ee91afa30342a085270abe224c3e88d8c9afb0d042938eed0a4e15042af888b111a238c3fb8fa51afa47f2774c523199a25047748d7f1dd93bbe2768c869ddb3bb42a185971b9d3bb61919576984f309c775c5430632157a774c523199a25042a08131111a224c3fb87d11dd2124629185410262224c3e884909dd324ec9078c32999b33343c28ee8984713d46114ee98f063b9e27a8de09d07224c1918e82999b33343c187851dc313d46dc4ec191e6483c5f44ccd92821e0c2a0852302621e1444687f709ea483c6ff494192822ad25ffc8d7155218bc459824f066e068c6664ab589da347a4a0d5091d822ad42a09513096a2fd44a08bff08361d445fd878b180204c4276888b111a238c434882d0fee235c3ba91e1108e2aa408486a30b3e18c4431c7cb10c52ad6a848ec1156a3b762768d12956b1cbca8984b509da3b6c55a84598ea2106c2a08131111622343fb88d71552211c8f08ba3105a18d4351810908b12ad655a8d549db71e2c7194ed99a4e3b5e69492691a3d3b4e68d8d1924d2344a767cb7b0fce48145b84ecb86ca02bc05480e113d911ce2ac8fc124b619942394ec58aba1ed2760cec11d8a3b1e3cb84f51a313b1668b8ec19d823b143cb8bfa9d8b3b043cb8d251d821e0c2a085230262222c4718ec49d833b0427a8bfc9d833b0427a8d271aa6148c55a4ec59a4a3e946a74ec18f0a3b02761c11118b93b0627a8d4a9d7f04446984ab5869e2ad232ec3210cb918fe31f822a9d7718d44314eb7849e08b2239c0b908e52f9e2928be69d6713d46cc4eafa3921b540eb4eab884e463a752c74109ad3a863a084d49d3f53c49774b2991ae2ca274ec8c9269e0b0c26b4e9980860ec2594d44316513a5e1d1841085771c6439082ba9d2b3a1c30944738a8211ca748c20d044d3a3e27a84ed1b492fc695b8bf084e3004c0cd82708edb1db432193f69d1b01a49324e459312089a15dc2bb1c89158e3ad85629d1713b46724b1d89ea13b458e4e898b5650ba743c3c30ba2135a742c503266d3a0618781050419357e9a98d5e9cff155c7e04e7d893a15b273bc583246539ce0fc80989abf357c3404e6f861e07ec16a8e6b8e32075a4bcc49d12f1134e45384d2971f06645c74517845a392432c42cd859a145c2684e67827a24da4bcc71912f12636106898c94f729ec43d8a7c9ccb135c24e92f88d630c6c28b86b109a9398e2828503023d397e20684151caf010ca0c4e5583ee0cd4a2292409ca7472463948cb9196200a728c4ed1add393e0ae927a9c97066478992189c9308b42db82268d67531432245178a2e1acc18d4e478a4a148c60b4e459f02075a720c8c90baa3d549c34e3da2aa1cfc2ea94ef09ad2f7e5ef8115185d38ee1fb83eb207538e627a8d529b5f0cc46d74e378186357271acd310faa3532719c4ed1a6136be46588e6916b1b4c6d788b49bab103402184149b5f4e5c95c4dad8aae190c32983e30bde4a9a6c8c5051cc905160a2813d015918f60fd863c8bbb17742e884149b1f13d46e04a47868a0cfc5234d8d927630626bfc3450682309a6bec1111b5135ee29c84489acf0fbc4c14ad38aae2b4a4f1c1f713c535962768a5698d705749604ad1893a1912368c33b0da22b42056cc6b015a008a6b0c415081e16bc1d84d5f83f608b248dc75b03ee246a6aec5452a1535663c0892b0bb607dc3404d5787c60f42687c4ed185d34160a2813d004518fe31f86490bde1a2c7494ccd841a08b2663c25305dd09c613885890399259e16d89668cab141488a46458caa19140eb4c6b98d6008a64fc6d3215931fe39c874105410a0e001828298ef05041c1820d013131ce2fb860303ad2b2e1b08aca98e3127426a4c6b841a451a62dc49d0d69302600e849f27ed301627a84ed1c0d300e27a84ed1b952f9e192954c97b319dc77e4baba94a32825c7c985287e0a8a5c6c4f515092e2e2768df4971313b46f74b83803a03f48f64b81aa0e4b6c7064b7f8b2e2eba3fec7fd1f4922fe19188be96a7040c9554b518ca6190c0eb48e9a15623a259ec3a308a92c0e1a08b02962b151458a47bd8f7a218a59bc5250abe49144404b298fee480258ac54114d901461d1805096270b6c3d64b0f8a9a4bf2586c59f11871b2446187c295e31d7494d4a89868a0d0c544499790f21f0a1c3c34315e1016e1c3805a8afb0e1c2be4877870e265a006c38700191f1e1c387c690c70e1c43b47c3870e218a3dec3870f851d9e1c387bc8a57153c58544518a561b143b340b586c2056c327833703ee) (q (ReplayFast.packedGroup 6 0x4adc539879f19f929ce4d88905196526c64e180e117a924de0988c0286eb24dc1ba8169096e26c450a89b10f1e29cc2a18a9694e70cd4915888d136204c453849b1866212dc3c783550a8a26c45e68969297e0aac1878b65142f0b747ce49698662148c4b449b18a8a1e3c19a922b05ee22340988de4934f04ac1a48afa926f1e941bac169126e13d44d88523066a0dd48fb89a70abd26c625b8bc8926f1e4c27a876102d229cc49b8ccd0a86148c23d8131166e222c4468a17240e1fdc19889b1271929ce1ba8335134e04c46f482f714e5269e915888c8d8731ac01144eb8c6e38aa0fac10f02464b820b4c6c309d605a40fa89a70f1e36f24d3c16909d63b82361c4eb02d2304c0b484eb03ea1b0c0be8a648d8713ac0b4893d1b2d13ae0b481f50d861e9427546c383ea1e9436181f502d2257e3c98d8e8d8707d40be81f502d21e94588893d1d6505a60b4847b0d8630840fa86c302d21e944af49978786398a4afc47b18451b0e0b4847b03ea1b0c4cb878f1bca265c361816908f62fd40fa8de302fa257c23d8a71104a1e3c341834f0a86200c7f4817102de336409181551815265e3618c1502d11b0e0fa8bf502d21b0c3d281f48d8711ec36184f51bcd1b0e36184f508f61e4c6f446c382fa13d423d8b49069e150c23d882511ce200c3bb8779271a4adc66d89a70dca1724334812302a61f8440d8c8f0d861a844cb8a06953313d454c4bdd89ea13b45da426d89da13d4617416982d209b40fa817d133f13b453c416982d2267c29185450abe2234445920704da2f7495b8bee97bb07d43c787f706a60b745f894a517b92fc61328f9d188d05a6136816909ea30324cfc5230a8a157c445920704da267c0fa834d24ce35740b7812317e21e3c34192b702aa3364605c2dd1816020c8118233206d302e464938697e3148c2a2855f1116481c9338c0284db07d43d281f5133e09b40be8a1a969313d4539426d8f4a302c136879309ea312a136cc0b0a4615142af888b11c6481c9c687dd02461b9426b826d0a8a13d45f8426d911622343fb87e706a6238c3ee86e5240e4e34091849306fa0dfc464860d04da4a5c5a44c0b8a4615142af888b240e499c3d28c02944713d46f4499f933e07d4a8a8c270f4a05f4511499f83ea545461387a50f1e267c2798c0a933f148c2a2855f1116238c4cf947e984f07d4a8a878f0f4a310c0be8c269887148c1a68d5d0186310c2798d688c93192475c439f86fe2ca2136c2d5061e09ac13681bd03760e7c75b4c838bb63d5263cc07d01e531d62798d6498a313cc9b64c4d89e63942621c34f1c62267e279899e984f13cc52d41a7849e2d44116822b03f608340d381d689a7134c2684c1989da380a5fac1f50f3607d45fa879f1829305e15b8f08982b11ec7734bf583ea1e6c5fa4c0d8a4630325fac1f50f3e148c5fa84f5181b0dd42af888b240e2a4c6f0926718852ffe2a0813097eb05f40fa4be789e654fa5f2ce411c7909c600782708a031d4428049f58b6e27d24dbc527136d04c629181308e4f0dfc39342959d3a3f72141c295050506562ce8194959f0d4c567401b83ba006a5f0c2c929d9291e1a18a4697ab0cec92a49298eaa24a22c9c1e10b25220e19188828dff0d0c37f457387d615ca5cec33b0c9a1dc2588c4f514cd2b8eab78c75102e3142512c341068a0d0c51249e186820d0c51145ed867e17b24dec66525f918fe23d852309ea379c19289bc83eb07d45718b110c7e2e7419184ed181e13b42a089e11b512e763c58b9189da368a275cc1509d6303a5a0c32325f92c4674781f5962207d45718b4108f62e443c58d7f06462e7441293dc973b1e2c6bf8b998b2e37325c8cc211bc62df6191882506824f72588cb4103ea2b8c23d879716212d3628c8c90968307d423d8c02962330841a085971b912c1e5838d1108fa33fa583c47f08f6340257dc10f25c12b8e0fa8ae315f62c1c3c58b1117ea346c6888d1d1f4a36bc6894b1188f62ad2583c1f515f62c1c7694b098472119c11b4b0788f63b6257dcb071d8e2bea583c1f515f611ec3cb8ac895f707d4571cd170c6b11ec6924631908e1a8404fc6911552028c04f86310c6a1ef2504c19905ca3de2131c34104c5250619b88b312822ca20fac1f527d5272e1a68e3692830664175493797a212dc6e0492796fa12dc68e47cbaa261dd42a1855f111a1fdc2768ecf1a251dd62768d368e07099c05781188d47044445b4473867e1f7a0facc0d128207d423986a31832305c72383450a86157c27a8893182a1f44ab7881717aa259c5f246a386821a8c6ce8d9b17ce150c292825304a2157c27a8afb172222344498d9911ae1f44a748fc52ade18bc35b870318f11a8e2a086a30eea157c2928b9d13ba370a3bac88b1126238c3e88fa50cba2e7a351c5410682149c2af888b111a224c47187d11f4a331cab78dc316122b8c642447383ea11cc2768c0e88e707d4606894108e61a8c759878b1b2d1a8e2a087750a4a0c9427a86a28eeb15041a08b9d0642094450484fc8d470d0427e825117321e2c5cd447383ea30344a084730a8218fe2768d9288e7149c1a0855f11261f44663956f2a363b2c6418b07033218fc6dd426384a218dc45441f59282303425a847303ea098c5a085230a8204c444688d70fee222c43488e308361f9c8fe920f169a) (ReplayFast.packedGroup 6 0xc663fb8bab1a7a385c16b8c24813f328c4a7809e859b20fc4d092b285572b4c3da4271867e0d0c51d416986863ad2010c169055609c4166802101ae496c2f685971b4509c6166802104e2345a166c169059a2f6401082710556035c92d83191a3a334c19f85971b510c662938edd06460d142a1836101ae0c642af847725fa5594332809b293603cc4f6807f17cd0dd62f6836e859b008474742aba7d609c61388021172109c63d2802112be05f43cf827102d200841c0852706aa2c441c58375059a09cc23882ab1b7e204466842ab89ea0cbc4ca8ccf124a0aac09588d5262e2aa4ab586f50de2167c31988c288e32e6c4088b5c859b149c166438b89ea0bdc6df43818f3e0e04199826505ae13d46df89bb14cd0e065888527059a0dd63fa920711c62d54a3f84671d650b3627a82cc84e31e9413842cd97463202138c17d004205a43c98d8f0a86149c2af888b240e09c458892b709ea333a138c5430f3e149c2af888d0fee222c138888d11160b5c88b838114d109c62938ba316b628a2010c27100420dd40b4855d01ae11fc92d817d08f61d6c2918cd90c6a0c8c19f8fd90a321f7c4208c8d174e209450b8de284e3132401083750a4605a406b925b0ac609c43c182cd06460e2c19f8fd9108a219c2af85410fbe2e9a1c5cb6515c6150459b8cf6859b035c2bc81410246496c1b081f71d964bbc90c82cd132623cc291884510ce157c2a08c8c859b33642a08131111a1fdca528c5684e3158c1ba8169099209c416684f507163782166c0d724b613d45d48b670a8223d4098427186ea00840b480d70af2050409d817d24b613243ad836102b615740fb8ecb28ce4bbc33292190f6a0cec495822704e231dc20c8c0324b615640ad85410262222c434847107660b322b1c37502fa1f2c2b18ac9071715041c581308f970dd40be8edb0041158e010837502d21324291856309ea05f43ad836102b62de40fb8ecb142e0cec4958c652996089a2b1c17d1d891326010837502d2157423fc559037e19dc3c2836102b6035c4a18579293607fc26484290a76158a21ec4971059067e0cf81ee80430dd40b480d724b61f2c23f80210bda1f7c2768bb280430d8406b9281028204ec92d852303ee497c12792ef0cca4864463843d0041231e2ed928102760504463402181ae496c0fb8361250204ec0a0824f25de4864091802088ff1f2c1ba817d0c6a0dd43e5817d1a9e05a41ba87cb08fe148c2a1855f111a1fdc3f3817d16ed11fe1b080d72502050409d817d24b607dc92f824f25de199490c890908ee11fc07980831a11242692d852312121dd2463c33b2462069a3e5c37502d20d8406b9281028204ec091817d24b6231c50c87cb127e11ec5838c1517592c1e1a287df0b2e2e82571c4b719b924fe3e5816906ea035c92d817d06c24a04091813b0282231c50c893f15c611cc2768ce695c72dac44a8bb8927f048c2918543068a157c445888d112620cc3fb87d1160e24fc5714b07868a0ab417894ac95c7483c5af47cb82d20dd406b925b02fa0d849408123027605044638a190f9611ec3cb837502fa2dbc25b8d288f9705a41ba80d724b605f41b09281024604ec0a088c714321e5c3e54a1981ae0d8429181f70f2e497c12792ef0cca486450c8021087b150c1a295490ef211dc23f88ef01e61f440418ae28043148c010833f13262d346598541087a04c2010ccdf18b215040108130943307dc90c85231432242423b8b0717df020c0794a198a4628646958bd3911a2ffa484c5431212157c0108c4e918f0dd40b4836101ae4a040a0813b24b62fd460588c717a611ec5f78c0d182b11cc66f4c0d868a1f7a5e9c52317a6303427a8cfb014a304e19f9564981b0c8429185432af12f4e77584f517a1231e0b4837506c2035c940813b02822fd4605817d0a462f4c27a8e39118e5482605c24f17a92fd61ba8bf182fa15743d74bd388f62b225b4ca150c6e2a525adc37f222d2d261ad92f095370d1454d4a7381a20354011437586ea4faa22dc2db08b5288e41087f4936f0c8c4db94c694331fdc6aa8ba324560cdc6344a1786760d8c0fb8f6b142e142c01483030c5e02bc8ff877107a2069436783ee942f0d8c0fb8dad221a47fc05781a51aad18fe2a285230262157c31f8ac893ab13b427a8e0486eb28641ba8169144627543cd8a9493ab1e3c4ea879b1c5527563cd854506aa275490394bf256e0c3c50b8cf693ab148c3fa8ba30fce32bc4ea8bca94471e9450cca19144613d45494a2394320dd40b48a23144e1e2427a8e28944f13d47134a238a8a0d542918a231116223490388e3297e1fdc95b938d0fba07dc5d187e702461b945ac87e116c9288e2a281311dcd28660b4879306ea288c50c879f153928662a18a2714e622343fb87e70f3e2862539c1311691289e2a183550a4607dc49b888b111a238c3fb8ba314e6289c0358a990c9a3a6a513ca27283628ca539c9b1120a28d2511c1690f260dd42a28a7316b6288c44687f716d1288e0988a2296d31f9c3cf8bd296b705a41ba879314e615145f8920716b64adc5b4813109ea336a5b4c88d0fee1f9c3cf8b6897e315143fa888b0fce04c45f7c4f517512d6e0b4879314e6151488b82d7126e148c44687f717461f9c3cf8b5a94e715141aa852303ee24dc44594bf111a1fdc5d1888b240e)))) (q (q (ReplayFast.packedGroup 6 0x54e48f842b185621dda320cad51a5d062e0c58d38822b1b0408a9411247a51f20b0c1611c3e0d14320416182c233bc19f86418b2e37da0b0c6410f06386c0b08a29151505865e0816104aa2cac0da864082c30d0c3708db10c821e0c5e0832106d620fc90387571c16082438f81611949190661d8bc10cba210427fc7f7124a37da13dc48b17dd09e60c78a0082c30d0c1b5883f240e21041ad8369021e23dc0b084fb04be05bc09182d5036a0bb210cd5750f65082610486410ca2359c2f786cf15b1082629c95531cf235ec36b867b1305058641787f702ca058413c827b09fe085c10482188fc719446bd46e197820c843f387f710821b847ec8cee8dc31b845e087831c3e0d143f387f710821f8c32e8b2b036a30ea370c6e119de0cfc50c4a1f96c60cfc50f4a17978e0d1450f46e1942e0da45e08e1b15161b84514c0d724b6139c7054a1f8b2e2ec250cc7df1781285e1b484a4860f0c1c504c30f04d21eea4b7c96f06dd27463b492a8917f14c445f49cb9516142e61d893d1bb10f4619d81f7045248941b1875b1ed606941e8867b0cf20f8c2858448936b0d7ca6849958fee1aea4b4c35f25be320c3c047ef8676270c07080d50fde489457881c316a1137e2f78ad88317137c69741898312062c41c46e198761b846a1400d8f82003221ec5510ea610f44144961a992227a4afc3371369253e9cb954a928b1b340f5469f83324864725869f130924de0fd82b692130f543c0423d84a208f244bc5312a89224e2b591b4911b0a149e5488b83ee06dc12494c5049d21a619d86530b5a1dc2412d1cf07da41120cec33b0ca60672394c6710e511fee20b85d3081d1f6600780dc8c7f043c0888c7a8afb1c3474985db04ca056c1af875b2b2500ee010803b09c615f22f6c1fd004515f62768d9e873f0b6c5774235825e04b451b4131942a0954501403b826208d4010803b09c60e7c3f387f7111a1e1449b439f8f0a2ef211ac235026200ec01084e30f160e7a11ac131004208d2291c55b01ae06fc2bc81b522d911ee19d847a88b327642bc4131804200ec09884e30f061e1422c447b84ca3e043fd445989ea3842098c45900760084271813087170d04ab741318eb60e2c3c5863f02b60d9409880d70af201bc57e8825111a24da098cdd30a8204c444688930fee235c3e885ed1c26148c44b94e915e62824591438b86d215743da838b0a461cec2be847b1bae2df460e473b8cee0ad22bec57d0a822bd22bec55f111a224c3e8857d2a3613d470b457d91ae0d045818c3915d623d4459438b86d215f41c5863f936e2a0a2becbff0c7e29b21c5c523111a1fdc2be893f136e0e2a2bec86911261f4440b888d0a461f6448484f5198e15f439d4869936e2a1a3ecc9b7143d1f2e2708d308c630dfc891445988b2008431884e316e621a43f3463182fa138c22c803b00421e4c58a8631111a1fdc3c787e709ea2efa39dc88b111a481c3fb87ca88ff0d1c15644598fb21cec22c802108fe00ec01084e30f0a34842a08131111a34fc3c58940927f1d6c1b18f6b03ee0cdc1c8945101a21374127932f08091166271817d08b124de5ff8dd288b300ec01087930f12116454149098a462fac66a8a3f08f6272a39dc0210e761f64271803b00421e4c0be8b150a4618c4445888d240e1fdc57692b7071511662a284588f971f2c933838a8fb31f6401095368ff7099416c87fa91eb06643ad83371cea07e41af826502b63e040d281a307aa100474985710af11fee5ca81bd056d1f6627187d905ae00ec01087890f2605f447a87fb0a8a2a0a47ac021111a0cdc5948e128e77138c291873b10d31fdc5e98d20904b1fdc579482181c215e23ecc03b00421f64271817d2a021e2c69d47d989c61f6458a87fb82622bd43c78d208fb3148c44687f70e761e3c27a8baa8f972e8c644473b9746317a373c1fd169100ee01d80210cd3138c5c544bf84ca0d740ad892b03f20cdc7c084be8c6b0c3c18082a08c6304c46e945ed998e30d201dc03b0042138c2a1893b108a219c09884ed1b8915f63fb8265066e15f40cc82d9128a0a722bec337164a2c9c16d8b288ac70c7c12a818f27520be413c44c9822234da25fc2db0da63df49cb838508024b7a01dc03b004211c223fc4e31a7511c62718b8888b333ac95b920712d2384a1cfce13096e2ef21c5cba3145902ee03d80f28077008405d803a84eb12fc41640bb8f4a54da01dc0210076540204fcec9073500ee0be803b0aba06142718021013e13d470c409f80421e7c04f84f50175027eab1809f09ea09d204fc3352ac624dc445888d104248ac54c403b80761e5c27180210076027c0be872f0a4634fc27684591a41027e2ae87a5030900ee01d8021013e157418cc79f030900ee010803b013e558c18c4381866e0e7a18cc4f509c609d66768a851c2e4adc90389688077008401d823589ea138c05dcaf71c2d00ee5f8803a813f05f4a80403b8042558c01d84f509c6386201dc03b09c62e3201dc4f5013e0d442718753186e34f44e88e1706321f644b4833111ce200c1c687dd28fe4e340b88ca1175617243348125025202ec11a815502a61fec3ff88391036238413a857d1fca00ec3e3409f8a460d44271855f0e7638c4445888d0dca172490387f711ae4e345d18123024a04a418c86e7013e1f844b086311a7d) (q (ReplayFast.packedGroup 6 0x23d47c08237054a1b5c1ea8d58846f041c0ce80471a860bbc11b8841132a304211bc34105de165c42089951b41067608a801f0332067436982e51e2608da0cec115003e0664090815b067606743268fbd1f6a1f147c0832d056e17d41a3c5db135d0cb63268fb5015e06643e28b9d1cd2140c0ded2b901c205ea0cec1150242007c19681bd068e1ecc2ad83570332056c19d819d1f6a1cac0578f8107720a9415b916901d62bfa1dcd2b9104106763b4819c868f2fe46158ecd0b2d067608a801f03320cec1a383b91a5e368447988d91082026c3fb819c8773165c6a141bd99763b340de432d82b60d7423d4121830a04843cd879f0f1233bc54589831c3d08de90c82e507721c0c5ca41bd8b2e33820ced2190d760c3c7fe4121830a1e7c3c48a8b003e045409082d70f361e7c0ce833b0d82387c1c687f7037a1da411b876b27fe36c4196898f1bed0cb619681111bed0cb687b843521dd08de08a822b013603ac4c78727163106f616b826510de4e5c95c81190fc200648a4419d84ca06f4a208937172904863ac89c31e7e035426e40479a8630ec1298b2a803f007c0be879b003e08dc0238c55194e28bc40887891955011e0238237003e04841aa811503ee1e7c0ce832d04c213fc6d98a8d0a62514ca0244ff93162a2a196cccb148214c4a5f9404846f007c0908355022a07dc3f7419d865a388a090c01f0f3e007c0be89cb1c3e011e3c4801f822a04840fb804718c23454298801f0f2e1e0c6a4819d138632ec130823712860d84332877b09fd08de52894d31fd1067605c80d714a2534c5aa401f98c204540ce85851362063400f8cba833b3514630811503ee08dc65d819d1a920614abe894301ae0d8427fc8c71a710676130811503ee0cec5d193f509ce1fd40c68d3928a6089c7658a50808f045409084ff030a2f542c28047136207dc19d815b1286035c1b089e30ce63a7c445819d03d513fe09086e10f0608dca3584fe8dc31ecc09082370dc20cfc3b6859719291db6090818501ae15e409189928dc304540fb833b18aa332c298890f05ea3b8c9fa815b01ae278c0c684591d96089a11bc11512b6270a04bc51f0eda025a0b0c237170104860b0812117f2318468a87851a92348c29880091745048644a83450dc222ac49d883f0242322a455c3450dc20d14ab7883f11c63e944878d94912b05844558341112a1e1465548ab8f0a310244ac1610f0a243c6db41619a8605841a284fe8dc31b8460844ff9b62243c652416182c21e0c70f41619a86386c6d884ff17b6243c17a816089ff13fc1a0890e8dc3243c5ed44ff992a2f6c0c5c3410b2d05869ed8c2a822b05843cf8785022a285c5ba411582c204540c585390c9655d43cf84ff022a062c29c81610c9655d4370889506420d142cb836f1bf2338441f86ed11c651b42a68dc68dc3058408a83390316192c24785390f3e1d644558d2f11ee1b844a948ab912a058408a8339031614e43259575091e1d6447b86e1115637e42708e0c91ef0c640b048ab868a179c2cb8dec912b05843c2879f1bfa352444a946b0b2d22560b0818b022a0ce43c2864b1bfa123c29c8759112a1b842708e0e912b05843cf87851a9237f4a7d859684830d440f9866d01860902370ce7524b6038406b8ef0831705843cf818b1762062c0b08b750f0a2f1c320c3450b2d062e0b0879703150d4e18892b6831705843cf818a846f139c7a6418b846e05843c28d491a2a35140c58cbb06961bb492487e6831708dc0b081850f0a352468a818b24b6035c69187e700122fe20c5c2370316351211bc353068a190447b832106a60d141b7883f11c608dc376946d0a9a1b82320c18506a60d1444a864101ae496c45588f78fbe36ca455c34506420dbc41f884111c61fdca2487e71b5522564ee83450dc31f7c6ca435382c21e14370835328d60d043fb8c4110820bbc12a81b516611b863c287df1b6d19063ef8c108b1f0344a4d432d99ea2b546fe432798d625f208ac1610f3e0c9c5ba8115143d0c9e08a832718c2315444a8c94864f05843cb8327022a32ec3208d44864f058408a879705d2046c0878ee50b1e0cfc130878521ce0c9c420832d297a37f22c7ccf109e23382193c327105e51e417d43538fce36da11bc7df199504560b0879f02c21e5c08a8161046e1e142c78bc70dc21e5c1a28b57063e0bb41a9896f122e284a2c7c1610f2e058411b87850b1e32ac65381850bce035c92d8c9c8b1f1b841768161046e1e140c280d724b622ac12a858f27a22792455cb2d1662179c590411596ea31843708ae11a8a045469746e1836a08da285c55115c90d4e5ab8bc311562eea11bc1610f2e0d4c11b84ff9a8a13c46974237868a08dc61e8ca71786094447b852d1bf108de1a2832306de20fc471823724962d1211bc345030a08dc2cb8c2a846f0d141b7883f11c6512440e89dd03e609446e8925b017208da1a9c1610f0a35246208bc70cba21043fb920f1bf905863708e1f178205846a184ff0a161b8470f81611a862f046fb82d704ca0d4c0be8a8b124a3e743fa44ff99de05f45458fe909fe200a4c1c8111c35142e0b08d430a161e6c70d450b8a162cac6528bc1022a37da285c1611a8632943708e1f0a1633bc4c5817d1515142e0b08d430dc2387c0be8a8b036a142a370c1610f12350a360c2d704ca) (ReplayFast.packedGroup 6 0x166e12c859b092224f460c464d980624f4602459b8f1e1934340878f0a8a0d340b8859b09ea37fa340c789086919360618c028c93098c0c586490f4a267a324c18b143518f618691f88c572a4c54a926914f117d68aa84d28b370cc446542419f4a23ac40f82408b0b373449e8e088afb24f46a945218a4a148453e455f8cae55fa136c39f0719096613682630f4a09622a0c4ed1439098e9f5818b82fa098c0c584ff89da2fda131c17d04c6062c27ec4ed18b90be648092131d25098e131818b05f112fe2ff8f1a85f30be40be8eda88ff03c49c5447d8cda3492131c18b04c60be40be83d58f2e38ca131c2630316149c2ae803b05f205f43ba834f0cda3e9447388eb11c613b446b881f1a62256469a83310eca18bc1ea8b7103e6268411c42f982fa5422131c18b02fa2ad20c5c263031613b45eb426389ea062c13182f90f160c762768c9685f313b464c428f8b2e325a131c18b1dde098c142c4ed1935098e191831c847702cc32795411259062e27a803b031608ec27184ed185108ee0c5823b04b313b4616423b831608ec3c5826c8477062c11d896704d908ee0c58c1b04c60a14293828f0a82157c11d826d0a822fcc191836f02ae13b441f88e308fa31445f48c33128e30c430492fd2aa2220c717866708ce1184378859f04b221dc863900f07fa432a147cbf31d05098e11d828506d2098a142c7971a1d098e07281750ab215740ab8153202e1ebc750874b093e3144a5180ce84772fcc191923523f9062e27a826304761e0c3c2818b1bfd09e629d88ba847700ec13c828f06d215743da843501660a1411d82f904a6166a17cc341116e04442718dee850b0b9434f423b93ce19942be83410476094c2cb8ce316360664400423b8afa0d0445b9299022220fc671881d106608ec11c80b905f215e4091847e84f30a3c142803b08e2279c13c8c4d13ce1c2c245862b08f615e40a0897d08aa0e8c1c18425228e080422b89970d0111ee24580d3019e25f459e443589da3802147c43500761e2ca838337286e07e4327828f0166192431e83650bde27b431580ce886b1e2c142c341050a15042cb8dca850b0a14601432da4b639fc4cd82d90ae10a16191852706822f7412881f30cba13f441f881d1611098e1318285086a0da42ae87b3193e00ea142c435007619341478797067202cc29c90ad091e50dc7da8f85135a0a1422b83090a2a0cb4a834435886a11ec1a08bcd04a2161223dc3410f2e2f4412886a31c0d10d623d8323097e277421a44bf86822e9c12888b70222372223dc3230f2e0c7460143d5a39202cc19b94370c920c3c0fd81f90e1e075c1ea85d9097d098e01d847b04c613fc60c4585916e044470144bf8ab20cdc116828f061212fa27fc0b3066e0da42ae864f091e50dc7c2828f0c920c3c18481fb03f20f5434385d70bb219a425fc9ed0706136c24f80ce88f700ec131847b06460c74248c4ed1b9111ee05983230a860cdc1b4855d286e192418781fb137a0f56059848f0c9e115449688510f5e17c439f874513fa075a18ec66d0639098e19183d504c62f3421ac31d0cda2e9a131c43513ba098c6f143d586460f544a5831d0cda12421eac3d5086b19741a08251116e0444293883f103a07cc6e78541161213f21eac65d107e238c7d28263086a379a131c26307a910d63cb84ed1b990f561a0865d04a220fc42288551152238c433859f0a4a150c7d295510abe13b435084f30d9225dc46043b9891e02cc32789cd12590d5e7ba8f9c868f0d34a23429b8a661d44166803328d25592148c48f29e909e69a9857f246d08de19e831a8393072471d882483930f941f883f3207901a603492950101071e82283df207d06f627784e51bd9067602683ac82673bd4a0c4121942609e4517411580221f62023c07f00f6008a00fc1150676007c0598657244a011c3c4879f02fa272c70f4047803e14e408a90ad0cae02cc0c28047126608ac18783090242327c14782190536123c7c284570a2a0cb40b04121822a007c85680b30cae08ac2dd80470676489409987970e8e1a0c89f811b024201040ee81b08267045400f893303f602cc32b822b008e0cec91290ad0f66123c87293f9292a454c343860d10a1048687c8157206d011e08a8185003e0cec0598657244a08ac02388f51e41011e08a833b003e02cc8568657244a06143c18785045616eca4a86df1abe1aa4749401f822a0cec3ac801f0242056c02381f712860d844f18ec90b823dac057824f0bb606dc0378b51159622342819552808f04840be8237033a045400f8121097e1b4c19d8347008e4ffc1d886d10ca6140c11483090379011e08a801f033a08dc09084bf0da61e5c0238347052245540e4933f0baa071c753806f02660d5c75284131aee13846b64357a30645e488c90e722f622148c24347801e071a196c15b12560cb40fc8382865b0414067817a851f02bc7514237833a08dc1478fdd02c10a4608c8019038d0a3e090815b003e045419d875904ca0d7473a8f8103f20a3c15b832d03460a4420085df25bd0cb600f812106ba04540ad833b04ca3e0414782b70c9a08ac2ea8346851f1d6419d8e7503f20d74132864d173a141428181bd034610040bd80d31d020a3c06241bd845650b405781bc846f04843d98f2102421ecc2ad835702b6007c08a833b04ca))) (q (ReplayFast.packedGroup 6 0x200c2e48dcb02121bc446b866708ba2aa4423882b0b3e218a0e2c0d50f4a008450d40db81aa1e7c3d289d481ab00842ae818508e203543c78c190042035415b899f06a20e242768bb30042267c8e480db066609b206dc4ed05c60ccc010827304c6338c095889b1c9a4c5c4019207189a199437287d7134249b406d8267038a051a1c4c54517960e2440187f7124a380215bc0d50f36077e01093ea81ab077c01d40bb891602ea028c0d1008e122c07980d500a2008a068c1fd01a2109405580988413035450441c581aa07120efc1df04ca5454a83855d090209cc13182b7041239fc38f87b5036a1f84199837f163a1b04122939d169201fc29442b7aa0e1574240827304c61ecc3d581b50cf1077e0108a1b0a8a2f74a8a95070aba120413982630722020c0ef82090f6a0ccc1bf86810a4e102c30384a706920adc187826907de075ca1092e9017218bc21a8171065e3dba15bd5070aae09cc13183630042286c1ee82b70e2a127440744a789ea3a2a15bc545069205bc7ac843483bf5454041827304c6122ca83855d09021ecc3d5833306aa0dfc29c8567037217e415b86c728be1c943578d7b04d218bc14f802903be132a1c8d5150916541c2ae8b1d094e0d8c10485570f6a1a04368904f07420dfc199848b0722103ca9c85ab078a099c36446d1a2e6413c1c844a789161ecc3d5833306aa0dfc2b384a71d2a0e44633904f0bbe135a15bc5670a7217e40dc86c703ae0adc1348c17129e0a821eec6d907ba3d24a60829e88170ccc1b181911cc206dc0c986d104d2102c1f7858e8da31a041b183dd06361c5412289868d9325f422a46818cf61c6c4c3467984ca159c29c837f06aa0ccc9cf86810d9e19e439083dd03822cfa340c2650ace14e41aa833313a24e7c36786790e420f740eb815d0a3a47e422b92ed22c519e6132835506661f840e181c1027a0f74338c97d0115132e20b8415099615b22fcc1b9091648c4937867d07b6108c8fc8457074602ac0db81930809159e2bf85810fc512ce8fc867c894f4c6c9ce830f1d1a4bd21e0ca1b180a13d42768e4d025633920e2d421038a0f6a1d3c50f0a0602c434041a984ca2d24001829e81bf1ca433884b30acd02d637c80f2804300ec1398263004202d417280df0c1606440cf8d6b0c16123c04194b1082902d606f848f04e6098c06b80b500420d8425383a70bf20b6c3a39077061e0c040d4808526820f0415245f9a16a02c4020803f08fe0a8c4c286470d9a1eea1d3c4a70042037c247827304c6035c05a87a50f160d842ae860900fe01ec0cf83a705b61d1c83b85ed061e0c042fc869d2a520a94083870a8bf309cc13187470cea12fc1ed874109410e9e1398263094e01fc0cf802101be182424780d7016a0d842fc83a70e9a250c83b87110ce612fc1c245f984e6098c01080df094e01fc0cf80b50f2e1adc36a86cd035e0e6c4a18985020e206ca9a44a784e6098c06f80d7091e03cc058819f004235ac06b8609091e03cc058819f08b34cf420a43a7861e0c0478983a7255223e436f44438a0a515a1e0c0eb0aed086638083f483530104505419f81ae0d849408141027627b44be864c832301f40cf414daa723c1206fc02104e6098c2ae80d702fa1b4406f896705b607040a6855b115a26d409c81b50cf209144be83f5228e10040c880f30aee40020c8c48b1ad5053616d82650da21ec419c8539043206d44e840df829a09cc13180d7032215e401087830da20d8436484a70cb64c4c06f844325ea0c3c18082a525724d1401f80f3091631320a6c27304c6064473c80d70af200840d483c10e8a17e4302870303ae47240db814c87830b9406b857908860f0474983ef0d9a1d32221c2e503424f2473041a984e6098c06b81910af21b44010836125ea0c040d4830f0e961d141d3d397273906a6139826306c2035c0c8857900421b440d4889d05f23ac422c92b91ad6122c20a80eb20ee011c2bb83012a5e3f320d4ce790af20d848e48efd028204ec33d83ef0bda3abc1d381a8832315740be87b10a720864328827304c60084369833901ae0d8450486e1267a0644172874b189a09cc13186d102fa122c22180eb0aee0a94083855d0e17138c4ac8b8b0a4e16fa0c8c27304c615740be87b10a721b8499e83610432194406b8a0900420ce4368819113a11c0e39f85f90942075a0c8c0d71ad6122c3078083032209ea370c27304c60d842ae817d0f621d640ad83390a72086432880d714120c6c0fe802123924a041ed813b116a1d2c62680470786110a36fce8502f5027e1b0815b03ee38fc19b809f05691b5e02090988bdb17b497745fb83fe0932283c5fb0c0e075a22cc26508b1008601084b52a0d12063ad95da87231c9c63388f9082100860be803b04e6098c010855d091e1b7c36b87af01ae156c2918391037e15e41878301111e177c0378481054a141c15046d7891e0ce432592a50dae1b3c1cd86c70d3a175415b46df81ae0d84940925b028204ec4be864d01e627b403e8041007e0bac4c292ee8da30d840ad81f7066e0ad40598ec90b811b2625393588d4707dc19b932e80433b1401095048d0303cc021845285f301c417c402184e6098c2ae802104121eca326c1fd228d1926312865a8b37183c0f7426384b2098c324859b0f261e94326438982de4adc091838919ed) (q (ReplayFast.packedGroup 6 0x13060048d86892300246c1447d801231ba23ac009170d0bc62a8834302564d4495b82f12691038e1a280e2802307dca6b9224801f0044007866701b911ae38f852488d31c6c7d644358132011a1e8cd4d07a234d2210c39b07b70f6c12643d18012351c3d184f11aa10d1e476880911d61f342a780c30cda0d1c1e8847487ab16ac9a343758eba1d7c0eb431d85fa415218cc80d0422085483542ab80121b7c6ad408d8a920d143a98533059a12dc90388e3271a2d543ee947f0de61304416808d08d6108214dd15727190a160048b57178a25cc5d842638efa3aac2f7425984b224548e042598d6e1ccc48a91c282430024090418b8a9251b2098c00919d100ee0048dde804311f45fd40098042062c2768009026213d43d28c98801300ec0c5848f001204c49f580d709da09640cf80b101e601fc2798c6c84b313b427181311925063618681d70bfa1a720c5c31d02630a14a5c852709e652940c585430b4604c46b18d03086a0c62098c2850316168c2a194a50ffe238400482ab29720dd42938131031a10d4131817d0f4a0962131c03b2a12098c526418d88d21e9468f418b850a52e4155800906ea00ec0c6855d180a062c4a587a51a6e26dc14d8491122e339a1bac18d0aba541c33485a30f4a256218cc17d18e90aae14285272972529427e85a30a861a940be8a79086a3722142c527026252943fb884109da06347048543297a373469a843502fa29f2131c263033d062e3d280b5030904c6098879b0262149c0c68c050a8605f450d8285180504c609884ff07aa5422098c18d0262149c19494a509ea13b43fb818b108214641558a470f2e0dd2098c03b00121b1c29384e309da062c4db8ed50a421e5c0988917063104c600481b5026114860c68c0480b7238c903875306a22d549c6947f0fba062402d42ab831a33ec4248d5284b3148453d418b831a34da004c54104b2062c155800909ff52f42c588408013002427f42ab80120aaa131c07f0d01002612c817d04c609640c584ed069e149c28c80091a3d15060be82588633063470a426384b205f40c68259031652943fb884107161dd212cc25904c61502004c0092949098e2a2825904c60c6436084ed282e1fd44718fa514d50c662a2825904c61574293855b146a0c64518455b869e14642768a79149a1e7c53e454584b212460c684ed14fd0a1621a8ba284b3124414282590a8a149ca5284351835124614282ab831a13b46194285850a13b449e84910ab613d43d28dca850b098c15582850b22499a142c18d0509156e4db8ab4892324f424844fd831a3062155c18d09da373a0c6c0210556063437c86f70ab6062c0df87850cee1b9427e803b091e138c29180d7056a15e4371812322da1c2c370819e8e17537c62946f78556063437b84f50f1628ca37bc9b709f9149668284d489fb063437c84fc855700840c6831c82db04a4060816c831b0aac3c5803b0a4e52943ff88e10a4a146476a82f527ea063437b84ed155218bc108957f17651bde29285270a320d04a5287f7108221244db84e305561bdc3c18e13152a245c67b46f78f063112292c6f90a4a09cc352452585561be43c18d4c855713d4155878509da37fa104c34304110aae37c855d0e16149427687110e4a1bdc39482ab0fda3392394c72509da149457c8c2e8def1c2c38887250a4a138c4db85190dee0d0419f8c3719da148c9f7472589da1be46994711a83e1c2e37c855d0e1613d429384e30a32385c1a0833f18920aac67c470b8df213d46a84703a9523f6237cc7890f1e008437c879309ea32b237cc6f90f26507ca5c8dfe8df31e3c3c98a268def2a1ca0f8a8489130c3424484568de3018c0a446e78ea61d4471640cb81ca032a370c0b118f11b7e8a580de8da7043c76146d18cae4392363c0b30cae0cec91246c189da28aa05ac0d7091e0ad4059892d0d4606d433a80b48d5f156c4da87b48d4b34c4a5c8c628afb37246168fa51c05126e2be8d2680b7016c05ec46b018202f441687c709821a9424d46a38c9e24b414880b322190f461d992fa860f1d6c1b186671ed60f44539862f0ca60c1c014921085331bdc14c46818c12528a33cc30f111911fe01e847e8477123c11d4161aa0e05820dec4f30379137e2c184de85230ee4148466faa2a20f2223c343088d199e05786a28c3f09645ed426384e6098a160d3ff044d0aee16082ba8bf30c2473744cb866e2e3a253c15d181112060ae8b8288e3248c09b44699b9a372c43d8c8688bb18dc6a644218c3e19bc21088b8888f0d441a68c0085370cfc14d44358fea1fdc1ee9556881709340e183da87bb481c471896c85370c8c130829a83bf077c4e443c196b22ddc4d58b64873f44d425d91dc8723440c10890ea84eb11a413a438987b618b2185d3b122ba104a15bc4291ea10a6647487d284db242c1cf422f8c5e00a42b64209867e291209ac135196d077e3a98446838b319c0e685d50829036e0af86e681ab0a64117406b8eb60d8c7b58337016601ac181891a80d70cdc0fb80b301a21a8c1168e490412008a010c03b0aba09cc131802101aa061419b81f706aa01ac05983031c8903560ef80db01aa1e940e2826d0f260b5c132833313763012136c1c501b6035427684f509c6151429287510f4a008425389bf0f260d24095889b061630141e092e1262e) (ReplayFast.packedGroup 6 0x3540668722835306d40e08265053e2d0c0d44963866609944b18c7f05ae060c0048a2c92c70ccc16b82650542457c14e8183001205f4482835b0fc206d40e081c3265225ac4b28701159e0fd412289870f56006e0c1826505ae070419989050f4a258c14e915f054225ac0da8acf0036458c12180f3092619ba4b1c1830012099416b81c102fa0ccc1ad858f020e4c4468293ab272e012c01f808b0d6e06d415587270d3654e4079837504860352155c81b0e5105360c1800904ca0b5c19989050fc206d451489630f4a28b408384b70a7e206c31786b7053e053434e8493091e03c499682aa945b09949564963830605f4424818312c61e3c4e0852092c7060c00487ab12c6222c273855c9453060c0048937030600240be85430f2613f41c687f7124a22a223ac48b091a11d2467c4312226233c2424a27a0c205548044a219442055c0a990069443414c0aa900493d727ac8734a1f821e007a3e4c7ed108a22dc3e488f49437286c33b834f0a4d286e1a2834109e5286624884c10dda23da50bc1110fdd284e3a9875109f9282e3288abc94131fb445b94b91089280650091a707e246a2500c3eb07ca46d2274c2d909d127de2cb86e293cf044445b49b58012211449d8341136927963c38a2480b7154402d49e38c261fec30c449b94aa126c5fe49e1a246055481849d78c4e115a0e3c1c707e60fc41ec9040838f071c1fb83e123a90dae4f0832306d620fc42092070fee483c53c89d5985a499c6e449d38042353a4e8c9f715662b6c49e8ae692132a948d9435f86be24224e6ca671a321b6c6d249cba7fe0a942da825c939349a41e8472ba35646dc21890848e4b1c9439587290a6616fa4e2c6bb1b4d0a3e1478d3c8cdb37bc2738dfe82e7294c6928d4f069a153c06181730cda3fe2342c5b915750c5618a89c4875751741d5868513ad253e3df94768a2f07e40548099084e145a2c8c591129e060c68b494f9b46253c3208dbc929f368c2c8894f0f1a36e24a7c9c914ca0d0c365894e939305fc2c849c3820e14fa4dec009126d26ee1a28fa085df20fc4d082ee823b127c08e4715864a227c37f871510811e9ea5c879b8f4e209449b879b0ab91e9e3d38d4b0f3235323d3c7a70f42389a486c24f1d111bee350890d0df526de4758845067e26d62cb88a8936300243d849af80121422136c2db04ca20fc1368840935726bc4d58a14935f2ef44d78b772aba200c3fb920f176526be3d38782935705fc3c1499f892a2dda4cdd587176d08661aa833304ca086414f49978afe47ba0a8d12721ee054481a473ba02e055c86944b3a4de12ca275cbcd09d636f238dcb6914c904be096812f14850a76189800305391c5627d944a8d93142435e877488e7150ca0f885486cb219c061891484c720f425b8784837f00240be87b501a7156406981bf1e41034e069873b1e41034e0be878b06ca1564069817b028204ec1e6812308e61b24337800916f61b94131890129be20f2131c71b0e2a0c341d083a304c51b260be878b001226ac3ba84f10ef5098e131802288e71b2434d848f092603c406f899b11ee20b423984748d931c6c38a86c91336265c207840d008e17fc34a82629337266c48b4997801226ac3ba8997133e21024d5c531096e02944228c1311d5267e3fb87e709ee11d24cdc4f1118d1b2618686c881a70d942ac80d701a649aa4cbc5090f0a205c3e34995866e0c6c20289d3015e0bfa49ac01f283e15720d8c1b112690bfe17f915a932702cc22a91532afd262e2a7816e93071a9493386f292e700ec93384f28fc702cc327848f08a90fa61f48972803f1f8c00f817f14610a3e2a5812d1609007e00f8c6306860a3a00fc1830fc50026004801e92ef0024563497380122d1a4b6c00929d5256e00494fa92b30024a71495380124da24a8c00928d5208e0048822929f00249284939801224e24a5c0091689251e0048a209277002461f493780123872495c0091c41248e0048db4923700246ca4917801236ca242c009090913e600484f8922b00245f6490b80123152480c009199523de0048cc291eb002465d48ed801233c2475c00919e523a60048cf4919700246b648c780123682460c00914ed22e60048ce0916f002469748b5801230aa455c0091bf122a60048dfa913700246fe4895801235da447c0091b5522360048d389117002470548858012296243bc00914c5219e0048a4090c70024517485580122a32424c009151521160048d46907b002468a482d8012341a412c0091a8520860048d44901f00244a8480d80122d5a400c00918f91fbe0048c948fdb002463047e3801232923ecc009194d1f4e0048ca88f9b002465547c780122d8a3d9c00914251e5e0048ba48f1300245cb478580122dd23c1c00917811dee0048bb08eeb00245e1476d80122ab2395c00915c11ca60048b2e8e4b0024598471180122c02385c00916551be60048b2c8def00246ee46f380123762371c0091b8d1b860048cd68dbf002469146c180123042352c00918751a060048c1e8cef00245fc4669801230f22c8c0091b61162e0048df68abb002470d455b801229ba2a4c009191515160048dda8a870024547454180123612293c0091a9114960048a908a43002470f44ff801236da27ec0091c4913d60048e2289e7002462044ed80122f1a271c0091b01))))) (q (q (q (ReplayFast.packedGroup 6 0x240c541f59f4a1b7a0c5c9b7031600240be854283531f3440887d88317062c00d800907a223ac0d4892b0f160bc427e41a98316006c00483d111d61cbc3d781a912760cfc1918a110ded06a600481a9063e0c843e9893f135d06a600481690a9e1bda0c5c01b0f261e7c3d284fd11d62044495401b803617ac0d4884902560d240c586f3137a153c57d41a982fa06a20c5c01f03520b74199801b0bd6081c1bf81f50315081e19889bc8317200c0c541f5937a14cc46b87650fee1a4400d85eb06921d443eb825f05f6082c61287828353006c2f58825067e09da0c5c319256d006e0c5801f0036209418f820710920da4168401b840e21240d485210aa2006c352834d031626f400f81f505a1081e103821903531e3c0d4421984321a940c5801f104a0d042d089bc8433062c00f8121104a26f416881230b4214cc0da823f05ea3b549fa81d30e15081e290818b02fa209415589bc8317062c1dc8848831726f42998207104a1d44132827d02b608642ae8ff71116062c35280d707ae1e0c11c83450a4222b438681b50e161bcc17c82550a8e45ec17790b904ea461211cc207104a26f40ad82190aba099413e8ff71116062c35283d70f0614cc13982a913621dcc456870d036a1c2c17c825522f6486c2e58597230a17342cf86fa8317081c412826504fa0d041da82390dca1c340c585208473081c118800904fa120c11c8f550bb61abc3d8423984fa120c09f8139040e20941a089bd001211d43c182cd04a207cc40e82390cca1abc2394475849e1a7a1dac9bd11ce238c1da44738012081c3d843b9840e129210cc00904310ed63eb82cd066e1e0a103c009040d0b760be884885a326f400f82dd10920b4409094170fea481c4c142d1937a007c168882485bb007c0be8825137a505c2d187f70a4221042bc838b01ae1a92155c5a3003d09f615589b104fa2094155c2dd0353157400481a884fb26f4192827d10920aac1b4c1230dfe0c662a786f285570aac00f89bd05a31d3c2c542ab80120da445687b484fb0b0c2bc80d70d4a0d0413bc5970b15086649b92690b1506a610381a9003d081e0be884902420b5c1328333126e1f5c40189828353507c49b418faafa23d20a8c6e30a5a5592090c1830035012e2c18990803705443d2801b02421f640c7801b00961b940be886304321f343ee88e711ae50943f7412182fa05440da818f00360cac0d483b9040e215409086bf2442236c418827c840f08640c7827700961b943ee88e70fee505c0c741a982fa08640c7804b0dca06a443b84ff1146245a0d4c18f0a6605f410c8207035221ec27a82f710a9081e9e7818e835314bc440887b0ee9054610c815102fa063c29082f7109105460da870b0036012c0da820705ba1cfc169871303520024a3a93d10dba234c4f58151144e254c10a81bd08ea53d210cc04b0f261c34103c18f003624d20d4c72701e225b4065418f8012063c0da8728831f002400d87d30096043c0c7800303820b144b581a90a120cd40fb82d083530744102947527124f4436e81ab0352416410a90e6831f006c00487d3021e012c16282070a12063ca66420780960b140e0833503ee089c26e82d101d6081c7ab41ad8a6e0022025c37f003606b400f81ad030600240be804b003608640da835b126e25b44248533282e4fd43fa825f05ea481c16a87570246222c9c689870a4108660c1800926020cd407092250c5e043c29f8936835b06d43d28793035a060c0048219052313f413bd41f09e908660be818300121e940da8793035a11cc88b87f52822505c45441ad830600240be801b0fa6218c3e6853305ee445c40680bf0fea23544d082912ace4afc55441938a121ecc40684ed24c20d4457d410b863241ea076d17f22f6208c85c40d598b612840a4404b83820df4025408b8b222abc31b8b348097060c004801b0096004c04580ed017e042c0da824b029a064c0d489530f4a06b4393803f01aa1424a0f8774835b1b740208948835346048df81d503b2453c02090348327053408580bf0d1e45d49c48953229e47140c782770a7e14220a6c7290eda12dc38840ed8096004c4be808b0306006c12581b5038603b4a7a81ad0522122c2c0866f0f1e19f2076c1b50306006c1b480ed08fe01fc345866f0e5e007c3d3858a81db060c4a480f309161c2c39386190f1e5022045c35b03ee13741278af10b81012e00d804b04d6045c01180d1059206d4045824f1ca9022e0c18009035602fc085808b01aa03b2045c10b02a2022c347895281ab03ac06a410b8d16197a076c50929721dea06ac10f0632213a05fc7d3101a12dc400408b8e4e0544394876d0c6e1c42025c193030600240be866506b6006c16a81b504960914091930706362bc43ad8003138e022c07686b70216012c0758727021e0aaa045c8631c9a1f32025c6b7076a033428493d91019006e482833305ae060c0048963020e02fc3f081b5003609140d486b70ed645d415593c90e4d006e05f81c3038205f44b18ae90fc2060c00482d704ca0ccc1ad858f130e006c68287ab2756012c0458218817f258c0838183001205f448282d3017e053428487b310362704276878f0d921dea05fc1b50382258c083818300120b5c199890506b61df412281a90d6e1dac354873922ea0aac1da87ab0e4e0e6c075803f017e) (q (ReplayFast.packedGroup 6 0xace1a2859712f604a2156c3450b2e35ca143c1cf02fe0d142cb8a5684f70d14138c5971add09860bf81cf9196073c260826100121504138878b003509c644283430d9606fa130c271039e13042718523180e0d043c581bf001209842a0427181b20cfc1564061868a0c942d085970066220c03089bb04e24bf2130c6cb1195073e1a282ac837f12440df81831a1506fe0df8d710db629720dfc17f092104a6192834506de20fc471947f0aa2481c73d86ff1082235c3fb91e11552211c348859f0d7200bc41d8129024a0224374861d0f79064e42b9104830305fc004416f821e285a099c1331d5105463cc800881d3428489091251046448a06cc0d9196a23dc0bf8a390686165c66040d9830623da066cd0b1a0649a46864093850e45740b78417056a024c1ba85b510c216e41d283170a360c143ac831303020b0c03781cd03b6073c0df80cd027605fc1c1894302fa035c08c80990cca062c152809b04321f244bb8951161e0542066c28722ba05bc20b82b501260dd41d085b9074a16d41828313079e0b0c03781cd03b607440e78231037e048c9318147054a007406c88610eb202dc066819281b321843ac8183016e0ba4066872f0f462adc0749151143e3bda049c2c322ba0a1c0b784150566060426384cd082e01bc15a81cd03b6073c0df809301b24c6c9328147003a060c13082e904f603cc84b82470486101419c82dd0ada48e216ec69d0f5909ee9b580b709323972130c183003a076c172826101e64dac05b84990f8a1e8c14d925f18d648bc97f42618f32091c07082430f460c6c19e822b0ada16d432c92ff0c4631aa06cc17f01270b0c8ae828702de10541598181098e133420b806f056a073c04983a326d6098409d838301b21932130c2c3056601bc0e681cf24ca098413d42b382b64c6c3aa429b8852189c2fd4093a2ba0a1c0b78415056a0b0c03781cf012603cc06b8e8d04c3090c1304093801206048ae828702de105426384cd056a0b0c03781cf0bd20a6c1c180931ea10a6e161806f24ca051c00e80b703ee09860c283792a660c6a0b7c28722ba0b7499682b5058601bc0e78287037e05bc13084c102fa20b406b80f30316026c071426182fe05be161806f037e060409182610dca05bc51c829b199105be1598837106a202442182e306924e340b7854f1ad10b8e1bf88f314910ad614381bf03024574161806f26ce17842ef81c704c20dfc0bf88f709820d2c41682ad8b2e232a130c123028e040c268853d0aa6221426088f712b24adc402883505660ab450c826108fa0b8c178882c850f0604161806f03c2164c40a828713b6144428985530ab245dc9329263056a0614004857f03c20d5419982e31ed60c6c8d1950d2a2d0ad61bf82e6850f0b0c03781e125c60a1c0c093cd26fe20542c9915d0a0a040c0a382ef056a05f417342ef858601bc08181470302078440a857f0b260a1c8ae8dd50b2a0e0c06883b0856b021401e80430cce05fc22980090c720abe34e801a837f0604161806f0aae0abc234838f037d0abe2ab806f1e4217d40818146837f06041578557058601bc23481cd05ca06fc15a42dda65a071a0dfc17f037d0ad615782c300de06042ab8469039a0b941b182b50eb6457498d8147003a057408182ef212e090c9538405099e0ce40c281c7082a1e4416e42ef8eb60d8c7b5815d003a06142ab8469039a0b943ad87910f0e03cc05b936b0392105c16eccc51ade34246c4856f1b150ad62ab82c306b20b8475e846910290abe1bf82c305d20a663c5878d0035060699e915d056a1054157829903021e2c6bc84e11add060614c915d056a105415782c302460b746bc8cc51b121bbc1598837106a2024421801b0f0e362c6628d791ce2296c0c088171a110b7614c915d056a105415782c302461e4444a88f7031612443c986ef105a0acc19287028533457415a8415055e0b0c091829905864d3214cc89511ee0a6426042d186c651c215ad15d058601bc0f090b7209e164c0a592e3154e057408182b502fe1034004801b12861a7418b863902f215b2157d15d05860f3c0e381e1154d0aae0dc84208553124c5f7427d8ab6251c7d2852484ef1bb41a5826110660aba138c6a10c3a1bd45864229a82248b422841a580da484a035c48d0cae264a008c011060e24fc6f1801104fa060c333875b06c63dac53981f7060e01ac19b893f0a2e09dc03785791a4a2584538401184fa060c333875b06c63dac53981f7060e01ac19b893f0a2e09dc0e08065036e497c008809b0cf609c42a782a90d221fd49038f8d0c5e08a40d2878d0c260f8c17592b70a522b5a154c30700d624fc6dd8271060e09f40c183d10a9e0d8c0fb86670eb63dac539806b066e24fc28b82770382497c008809b112e1fd490392b719ed09c613e81830cce1d6c1b18f6b14e607dc183806b066e24fc28b827700de15e40e0925f0022026c13883d114d2082446c427184fa060c333875b06c63dac53981f7060e01ac19b893f0a2e09dc03785790382497c008809b0a660aa452582712ac90aa649f827d030601ac19b830706c6199c3ad8f6b14e6497c008809b03ee145c13b806f0af207045298a43067e236213ec93f003509de26e899484eb154437f426382a61bfa11fc263108908e619888b084330c941978784840f0ca419187ec8317) (ReplayFast.packedGroup 6 0xa16529812d1a7509e659184e71665081e2198f94838f0c240fb80c4836f1f2c69d41ab9e7a1a141d6419f8a2a127c7398022831b2de43d08bce82df507c49d4141a1e2426c41190f4827704ec70386c5196104ee35e86bf193504ce53e84b7141d042e323830d06ea539a06fc61701be41bc108908a81bf083c10a916081af39f418640b5a83e152204fc981045500961b080d702fe002400d817d004a496c94080d3028204ec04f848f016a25f40cf80f3036e31e49969591008611fc32387af00364bd4180830f01e6037c8e49385056a108206fc2e702de43cc82c90f121de130c84d409f804a035c1b09281027605040bf925b003604cc04f80cd092618240db80eb049e17a40de93670bda0f34049874d0b3606aca4440bf8f8e12dc480409f81ae05fc00d802506c24a040a083cf265a04cc92d818b0a6604ec069817d0012037c05f809e81bf0f3c2bf85f10cea497c31c869d01e20ea406f409f81ae00941b092810282496c08581cd02fe006c06b80f3004a0d849408141079e4cb4099925b031614cc09d80d302fa0024305818d043208fc4a8836f1082235c3b186b70d26037ca4d824d2296008c1878301009a0a9404f418d81e600242e1925e8217035c0bf801b004a0d8492d818b01a605f400480f1038e31e44f6858f03c207740c6823f0d16042c0fec4ed12721e5c3e3854d00c1071e06b802506c24a040a0925b039906de24982a901e601fc2f6413382fe05f406b802524b6006c06980090f5d02fe04d824f047e2544ab2409f8b4202fa012c17f004a006c2498132804b05f40bf800901ae00942bc809f0f5d06ae36a86cd0841053616d83f50545027e04f874b029a03ac0c7d33d0379053604f874b029a035c01280f3031e0b940e3418f82fe062c1b080d702f614f42bc817d031d0636435925e813f027c0db817f0036182c012933d029a062c1b080d702f614f42bc817d031a091434581fd031e06441038583035606f620a81bc835703ac0418f850355081e30581b90e5a1d320fec17f0036182c06b818b06c205ec288857902fa00240ad86b703fa0c6c35682ab0daa05bc40d41fd8d6e206c083816f03fa0a5c0f7418d8c1606e4286800924be093434e830f03fe06342d984210cc21b3413c811b02090636305869d0c5e0934187925f03721434004818d226e1ad413c89c308c90636305869d0c5e09340ff925f03720aac0c685b70a6608fc789895108f202fa04fc36101ae00940bd850d02fe006c04f85f10bfa1a3c3a2873f0842093418786b4813f05340be817f004a4cf40c5836101ae05ec29e85790036071c07982710092081c9718017050a02dc04f818e850b05341b080d702fe006c0e380f3004a4cf4138820725c6026c0be818b02f614f42bc80b511f21a443ff88e1108e1adc9a082a3031d081e024925f2936101c34e41c782fe062c1b080d7004a05ec286801b0012413c03290770cea0c3c0fb869d0c5e18e413c89c3020906ae06683ad140105360bf801b036a0d8406b802502f607040e1933d03560a1437287410e0e10840a683a7097e033404281c6829b05fc0da836101ae05ec29e857902fa00240ad8207029a0f5c08d414d829a03b48be420782fe06d41b080d702f614f42bc817d0012056c4f5814d24be0f5c332820714124bf44bb414d829a08fc12a8323137613b2142c36101ae05fc00d8025038606ac0e081b502f614f4286857902fa002422d8207141225dc08d816f068a4efc13c872525fa0dbc332884124be1a7440c882f11ae02fc3178563050909e606883a7004506f60e380cc835717f43a588f1084100960bf8025026706f4066402582fe006c13c872f0f161824099802501d61162012c89d257205f40bf801b0012035c1b0823105524bd401281f702de0b9c0d590e721b243d44099058826705fc00d82790c12070c77a817f003609e430482c305a61d340e1840101a204ca13cc17f02c1063e299818f12a2146440787cd00c2242a0c7c7ed111a063c29341fd83721ebc0d084210d9a0774151402586c2035c00d82ad03fa0094180894325ea19cc16d83f505461b5c169813f02b626943a641fd84ca2762012c2ad01ae0d840ad870103fa4bd418b802483fb0b6c1fa9460804b056c1b0831b03fa05e4380801b013e035c44e93290562006c06b836125ea0c5c180889d13b23ac404f920b154e0094247829b0036123c066815b02f209e4152914b2152037a012c0cd01e600941528749038d00960128edf04e10ac624982b1016e03cc85b8103056d0ac624982b101e615dca9742b18c12124c07587471da2105a156c92b104213d41a283250df2006c156809f0eea09541b688410fee483c45542ad9042168c3ec427b8e564204217908284e3104434b80cc84c3037c06641cf872a03320dfc37706fa0c6a06cc34b056103360e780d9037e033406c81cf105a1e7468441bf81b2073c41687a31a1103660c1801b0f4a1e4c3cf81bf09821504a0f847d04c21fdc46b91e1108e041c35b886f01b22044138426180361e7c2a087a5037e507c23e879309820984138c17d11090986408838d01b1073e0e7827b0f2209841a18270850f1fdc42092c684f709ec13083430b2e35d2130c27b04c2297c0e74261839e1e441308a5a84f709ec143879d039d0a1e14382ad039e09ec15987a3037d))) (q (ReplayFast.packedGroup 6 0x1e4398925c80fb25e438c86ab2916109468240058b7a013c99683f9002a00141d885e1029e113c0794005a65a00541fc85e1029e03cc04780030b7a013c4948755265a00140ed801500fa092412285e1029e069c14181b30442393c08b408f800616f402789290eaa4cb40028015036a01f448c808f012a4dac2638b52812b4cb400a83f90bc2053c079408f800616f402789290eaa4cb40028015036a01f4124824507f217840a78073000600940799265028e0c6c00e8221016d01f61fc85e1029e01cc34e801b25fe03cc03e83b100d71104035407d92fa0ec200ac04f265a0fe449480150496023c34e801b14e600542de804f125201cc00281db00061d5499683f9049606d4047869d04864ffc97485e103ae49740128247298a4a4c137849d046210ac1e781d1029e4bfc03c818318d64dac03e948b254e27f493187ad052e1cbc0d982052a06095c8a8882710e6121450f910080fb133c1bd807d0235023e2f093af27fe005412182470006013c3aa85bd0bc20514539807d0366088c359407d84ce0a0ca414015a7fe00140ed8003009e1d5499685e1125216f48aa807d011e025421f8097098a00542ac84830a3e2b440d9401580fa0054002804f03b617840a78119034d025e2f093ae812b000c2de804f12521d5499693ff00fa023c1fc85e1275e45542f080e108863e1422b84d5084639aa047d15507f2178429a844b0a724ebc32a871f0e320b2c38981d7055e18a40df87ae80fb45542f0807d027a4eba03ec04f0eaa455403e82c9114e048c9ff8003265a0fe400281db0bc201cc4948023011e02543df809710a62b3c14b874d04b2049c9e393af028b131c266856c824f02e429a844b0eea19a4410847b03e60d04128885529c205aa04bc08f0af60cd49e3853508f6061203ec247059e455203cc5e100e627a2035c69d003649742a98c6a80c7094c616400f801215ac0074019802600640424041849e3a42007c00902fe01043688173001e03ac0208657088600242b2806b09a21e1c0a890ad01ca24cc23f831d0da216e4abf92af00f2517c2e8817f00fa018c93181ad08ae10643ce86c7028204446168e031b9229e41a3857c80d7003c00480410da20ff4035407d92ba135203cc30f028a0b54a7c85f8808300242b2800f01ca03ac0d6833b0eb207a4020807d00f2020c0cf80cd03560c5490c82270226079c500404183d200242b2800f01d6060c0a8879d035a0cec3ac8097008209741758127157608b472b81f903f6129c02382ac824f05440048183001e025c020825d05d615940bf879d035a0cec3ac86430ca61da42538e9922ee049ca1c82a104d22d441568e872919049e0758227055a01ec1064041801e03ac004818302a21e7419d807f0082010c11582ff024e0ab212ec00f012e399c004856501ca03ac12e806504190976181833b045a089c7248769287222bc15d8989057e135426b8067033d025e004856501d60c0c0d6833b0eb200fc08c954b003a025a0f4c0090f0e060c0a8879d03d200243c38009030605443ce84f1054907a615284e11c2105ce004879d02a2060c00780eb0f0e0cec152817303ee26a4160417380121e741558172834f1cec0cdc15302aa404206ec9e30391003e06e800f267903f6159815302ae406a007c1ad001e072443480090f3a054406e85d30c220ad4309817f0f0e1b4419d87590aa60f140d380fd0336129c2c6864303d22aec265889083371374127814701e6066c539820d06ce486435840fd801206b400781c910d21e740a880dd0ba618441e2861302fe1b4419d811b01fa093c08c819b01e503f60048553035a1d6425380fd0b1a07ec12e41a7801206b42a9800f039221a43ce815101ba174c30883c50c261b443ac81a7094e399c135858d03f6046c12ec1e92881069e00481ad0f3a003c0e4815110d2184c0bf833b049e069c079819b12f21da44c640dd801e103c06680090f3a054427b9422810317842ea827080db1e1c0044015803a006406e400f856a003c00a80f2801f002412e80b9035a05fc0a8833b001e046c00a806d03360a1432b86c7126642b422b93c7010207eca4a888705350a160d683b127fe21a40f74015835a0cec15b400f801206b40bf825d0676003c1d58285002a0ec49ff845f0ca608aa00ac009035a05fc00780b902a2195c36390ad0166115c9e389ad010200542ee829ba9160a6c39d4285835a066472188690abe0ec2036c33b001205fc9fc828504ba02e40a8879d0456089c32b86531e7a07dc0fc80dd010200640368117037a1cec74a829a850b02bc142425d82a206b4004833b056242b43d087710ca605fc16180f304ba0bb41d8819b83360a16462811482e72fec142817284bb06b419d87710ca642b412e90ad035a0cec3b880090f421a34175826513950b0e15881ad067642b422f42b1835a0cec15882b78166117a15ac183001107a619d81e90a0e190c7ea42b186760ac4113893327fd0ace86a815520290ac600480f302fe07dc0fc80dd00da06f43b4822b03d227ba0e4c1c9082e0332156c0cd0c322802155c9e50b2d0056181833b0eb21da4115831d0cf216ec82f86cf002905060a090f2854b34c46f78e030bce37fa14dc0090f3a0a14152812d0f0e0a6c70a920713bd0a96004879d15062a4c2f38787152d0a6e0968b551c29) (q (ReplayFast.packedGroup 6 0xd3c422825129fa483a053c52d1f4a239c46b8fc529d2167c47787d10fee153419189dd23c21a441b8802f095220ac20e841f083618ec3f280a685f30dbc41f88e30b2e0b06160889a82c319743cb40fb8f260614069c17d0f1603ec069816085eb2334a938e9880d72324269401580d60052178c1e1102901de2268326805700ac0e98076819b469c066903084bb0bc481d825d23950bc6066824b207d0b8e30086070c0a186a169c2d316d90b1e527812b19710afe69887151c010a8619287ce811b0a8455c8ac1157e023454f42a1927a198c59d42978aa6319c4ed86ea84f70b6415142078e56081c13d428196e213845b9425b96ee11742c8414586460512121c8b7039e20f20fcc0fb00760d144fb41778c02398207dc2e301f505be79792c681f726d407d878b02de05dc3f6941f104105de07d878b02ee505ca0f87f70cd221041c5417781f61e2c0b7861f0fb20d0436587ee81f7002407d416f803606143c5832d02c103ee14c87b4812b1bb435f832b012902d62a280b50ded032e2b581bc813f118423190c28123027c22a4087873e12f425c912e80b30164866824f2195016611182572191015e334816f0c3d01160b2881b0fea1adc47194030e9900b6016902904ba4632016c24f04de409a013c0cb203a00b43978027048609bc12e80cd228204dc89e913b0ba61a6c5a74027805a032c80e8155221644e401391450e6a0242013c0270196407489c815721ae00b4022914108261cdc1784045819640740aa910b22ba44e2013c0cb203a0554885815721ae03ec89c8027228a133c16392aa804f032c80e8f2b010e015c0ab90d702aa442c89c8071008a41a4013802d09e21cbc39a87332282450c1fd83ff06fe0a4c89d813705da10c40e882a10dfa01da02bc02d0196407402b8059221644f489c915d22821cd412d402d819640740168155221500b689c802d012345748a0404581f601144d1802301220a0415f8176805b032c80e81f9227600b414b82f50ae621348a190d726e244e217ac0cb203a090c0e8830b22710a5e2f180cb203a090c20985c504b70f348a241f9819640740ab93a721ad032e07891390196024c88540cb81960a5c12d81f907fa44f420491410b8e03c409b8b8502a6217c86b88a51226450c16ec5990559032e14b80cb2272096c0fc840922821cdc39a9143228a244c16390d702a6442a14bc2dd04b607e421583fd227a10248a085c701e204dc885829717090b7689c80f101250a5e42d88710555032e12d81f907fa44f420491410b8e010c16e80f1026e032c86b829710b62174438887f05ea0a742589143283210ac15542f584b644e4397837f01060baa065c0cb02350bc639e9142819744e412d81f907fa44f420491410b8e03c409b829322860bc48858b8510be229444481d106fe0bac75280ca85e34e9c0fc429785ba03c409b825b052e118c07290a483f344ec07280eb214a41a4078813704b6130c0fc913d0806450216ec4b50195096e12d913d049e0b7212dc2dd01b2088c89d825b22810bbe0cc91f085c700940c242dd81e204da15fc2bf05010b5693480e285a716443c482d30f222e7a169c3450b2e2e4a166cb77179a2ef42f38bc885972a0425d89088473099419b830303ee199c886835b13ea089a0f1c323158506660f081e3037904ce1b286e081c729e4030c8c1033229fc0308a0f01c60b32030c19914fe23040c18a4d14d6153411c8a7d11fe0b2c0998a1d04aa27fc03081b514790b360c18a4c8597038c507823904a204ca11cc79d118106663c888c081c7003c53e8345059604cc53e895711c22aa431780e301363ed488689ff04a62872099ca7d0266283c2998325068a1d4c47f85a32566486c2e582cd1082167c31988e30fee47843488a6b0212082c2a6883900c21ddc3bc86a70f8219ac3e1413394fa0c941a28133143a1ff4535413394f229f41a281f703320b4c09941998d46298429983450b4622fc2e58f89145504ce53e834514c204cc2d18239033228aa169c0b324320b2e2d08a2a859325e450541f583ea149a161c4ed096e13fa160c8b51f4a1b8a15dc0a50c6e10ea15bd08909764192159c4bd20c5037e238824f01bd08b619b822c856329cc5514077879e01da156c3cf0bc90aae1e78484854b0f3c1ce42a1879e0e6214ec3cf09f10a6e1e783be852f0f3c9624285879e0ef2066c3ed01990a0e1f580cc84ef13dc066426f87e60332131c4e5019909761f080cc84af0f7c066424f87b20332125c3d30199090e1fb80cc84470fc40664221933e1e12069c17f01a508162ab846a835b06b49cf41f987ce233a0f9c02d07d1032e07880ca82db153c0b641e98d120f520f3c58d09bd076e0d68448837f1e7400441b3860a0a720d5c5af141906a62ab8468833b06b4aa9417386a225ba0b5c35b2825053e1ba8eac828b154429982630b7d049e8f08e12822f16bc0ce40d987ca033205bc4ef0199025e3828c70812b036427d80950ec5023e299808f10aa219c292886310f6025613b88d4811f023c27a941f0f99023e2a8808f11da507c485408f934e06a2035c4bb0972447a027c5d110d9005688d84bd2329001602785bd0762000c0278755265a0fe400a85e1029e03cc002915500e624a4059897d089e1134429806b28022b3c047849f24b9023e2f0807326d6) (ReplayFast.packedGroup 6 0x32e87b82070c7d0316126922f03d502fe32d85ab0b661d3205ad0fb02a644b2053d243054902560658008811f1d2c0d340578c320b8c308401b81d60f2a004c01b01a61e940044045864a09d201dd12304464492004c0fb0012011402b852511d213d401d880306a500ee022852512b2034c0c5803b11ae48843e6838109da033c1614057807600240c580d300ae0114433834b0ab62154a1388e7012a218c1c087f70d2201143d980cf014d015e004818b00ae0114047405786a20024069818b00760cc42998057016a031406788e7100602fca3f87dd16aa4e3411883550cca1b9409880b9049a0c3c0ff81330c5e14fc7c68aa901ee00bc46a88df21c2016a099c18b0a660cc4199803b055e039c2ea80f306fe026ca9c869103ae1ffc62d88e11ec5033e299833106661d443fb88d70d222aa404d862f08aa23ec10b820b004e0bec47c825f05c21f5a062c77510221f1a05fc80316aa3fa40228132816b00240c5805701a600ec32780b30fc6110c7c28fb506fe3094473880328fe1f749c686650dca04c4091885126be136a02bc0d3008a015c17b80cf018a24f4408854480af02fc4088917096e1dd2004c045001203ec06981210302034c02b82d7066603ec1328121008a1f5c47380b5071a09f205ac0d300ae099419982d701f61f5c4018121008a25cc292405780ae002407d829100ae03ec022800901a6048405a854310aa05ec91040b5801205f406940578012034c090805701f6011443180b50f9906062a184fd127624f437b417d8242015c05ac93d016905ee913827c82f31b2c0714177a2fa088c8bf417592be070426e40d3830a01160be80d3004a286c0bb8179008a062c198817482f300940fa867682ef01140c5833101a6009450d88e711de1fdc3e891e106de279a0bac0d3004a0be20b4d1551d4e06f2069c0d300350316062886682c316d474c415ba7fe08ac2da9346829f127c37541438bfe1a543478eab029d04fe95182c881e309bc12780d9207103be4aa82e30c31029e3d980a510ed00ee24a848f01de124c23b80fb007605840c580a7027e13fc3c4891b0a9a050c360824102fa03c20a1c8c7004a2c2c43b413f88ee124c077849502c2062c0a1813f004a12540b0818b08ee124c077848f014e03ec0ad84ed0ef61ecc2a68b0a82b7106c24a8161031614bc23b888111ba219415d413f807605f409f41438dc6050c3cb413f892a05840c58477092603bc24780fb02b604fa0b0c03b092a03ec004848f08ee0484022816109fa1bdc491893b0a16150a0b0c48f092a03ec01d8121008a058427f891b10ee24f4360416188ee03bc247849501f600ec0908045027e124c0adc88111aa238c1608143839e029421c413f89da1e243cb87b30a16252a053c6e102b61f1a01dc49501f603bc0a18025014e062c10c803b04421f1c0b087b28077125407d8143004a029c077818b043200ec247849308ee056c0788161027e20f2078c495091e124c23b806101e221da0b0c31102d1056e45c80f1120100ee01d86df0dc24d442ad4143892a03ec004848f01de124c23b8161028601140ad852f02ea18dc44088d511ba238c43282c1039e5154340821b0dbd05d62768797129624f43d94143892a03bc00480fb02c2123c249847702ee050c0fe82208287050c44081cf02e905de27f86c10f1220f448d82510541050e2978637028505d691382c082c313f437b8509108a24ec180823d0a85056e27f86c10f1220f448d823d10ed050e10c876511ba238443287d128aa1a040b086de814f0484053849500121ebc2478121092a0024053802501de124c0a1815b0ef61ecc28484ed04321ee440682db02e5056e24a8493091e00240778025014e04840a184770d26056c0ba80e310ee156c078c1cf01e105d600480250642056c4ad817506de210446b8881036a1c420bac311064200944ad835b0012284c12a889f0dfe3ccc112883f1082048c05c88d7049a220499681f109fe223c752835682b702dc454414388ee088436f883d108a04fe12180f18a5e18dc20d843681df123c24980ef0d3208ac8a580f1265a1a6c13040cf922a19a42798811128d0316370893d11d1029e24a80fa808b006c0be804503021d8450480fb004a286c02281810a661d843a8851912ee1fbc30f80a703f1011607d817d004a286c0c08331008a0b6c17c88b724d22082022c17d004a01140c080c5027e05d407d88c9296e234406780f1055e18bc55488d511be238c1b987d50581033e0a18493091e033a0a1c0f304e2126415740c582fa0114012826506ba4b7c06290792682069a022c1810ec203ec02289670f5d033ea9d8260808b0b6407d81810ec21ebc3058191267a011424980f1091e05dc1d88260808b03ec1ae80cf05b24b7c0c087610f5e4cf4305814303220cc429981bd0e72039404181dd0d3e05ec13d85030a1e14f4083830308a608fc02282c2828703bc09cc0eb0379033e16c81bb03021d8407d815b028604e43d7860b0322033c0bc82d90c16064408c81a1004606cc07780eb12fa0ec40e441b3834213a416c860b03220aa490583af04c203c40d9914713f226120d9c53b0366109c1c286610e9a251415741b3836622ec31a8098860751747c29258830306040be8845115203ec32084fc860326bc0be81811152009449d80fb09fa)))) (q (q (ReplayFast.packedGroup 6 0xe5c48f41ad87f6064430185ad0b5617fc0fc8d910359076601182051cce1eb42b3811a835b10940e8933d00e6319c56280b100460814733826b0f5a06b408d41b383d64d9c1e283750d8506760c181d70c8a563a069c4e101c6152c06986ff064a01620c4c1d7133206ba033c06727a905e60ae867080030dd41d08000804f05e480f802703b245320bcc17920660754811417983a650ea0adc1ed05d903c620780f0823b0474103414f830245f20a2c01f166a08a458d41138b064e0a07fc1bb01fe07746f481b31b96190469340ff81fe06fc0d98ed681ff06fc0ee80ff1bd60d145cc40ff83ba03fc0678a7506861b2c6e740ff819e0c941a2836f107e1d4407f8189025103fe1a2817881b32a242cb40cb9c322a1469e83510b2d006e2d585af003502a627d8ade81030ad40f6929d033a0bb2005c1510152036404086090016033c38d400b81524e3c00580d90e7e020430482990c06183c2e780cf0e8a1d2c0c5818501be044c204807f234603ac06581450a2a03fc0da8682828b529c0eb84a10425032e0c082a30195044e3a580810c1e0604ac190a90ae21b5a06fca0513f612dc4f840d981020a6430481330152199406c80df028a13aa06fc145029e38aa06cc66504b60f4419889270a66240a054c0810c120a64341874b015102be70185971a9d02a60a880810c1203640ad81e90c1e0604054857101e502a60fb80810c1e173c05780a901c2037ca1e811b0f8a023c03892f51a0a497206fc0af0e8a24a438440d982a207a404086090532183c03f80eb0b9e08ac06f811301b219fa0f0c0eb01ca10d20dcc0eb00fe06d6158804682b706042078d61015e056a0d4c467217d05de230846f2181053e1a18032829b40b40ab90ee828b15445a0412f89c2038a095c29d10fa0a9208bc11709720aca08bd0670976423208ac30d0449029e2d480a7133903be1a18a9a81bf08ac886943c81b307ec11640cd819a0b1c1c38597006637ca066c235025a291c062c59701c502de0978ceb02562a0a02cc4e11c01015e0c185d9096501564f9844700662ac41298255169500fe09680b480772a0c2738a92803349f48f340139aa624c452a40078026006402180810302015c02a81810026001c96e808100ae053c00c804301ca016406780b700ca02140f0803f036a052c062803b025e374a01fc01303020064021800700ca02140f092dd010200fc0a740c588ce11bc8d6403f800e00fc00980810302001c96e80e500b208cc0bb40b78032454c0098019008603aca2e8013000e4b740c0822b01be26aa02bc0130032010c12680c5016e060400980eb000e4b7402b822b01be098c13b8bbe818b0064009804328b902de14c922f075d02d619186fe810300640d58012807f098c13b8c36800f004c00c81ab0032004c02180072a960064009804300ca021401f81b5004a001c93181b927a6081a003c0190026010c0328085007e06d40dc81e10e8627e40f58181000e060c068813301ca03ac0118001093e31ac2b6842327a608ac06f80fb0dca221c15183af0b06020412282490efa4be40dd80c48103060434e83c0807f00640098181000e03ac0f58043075e51742bf844327a6134a009c0190302004c079804924a64cb40de402d9ba62a0c69d8bbd186a08f470a401380260f1c00c82a70afe033c1d781150352092c00983c7054e033c00c857f075e04540d4803e802700640c081bd0b5e00b407080cf0266020400983af009a259405a81bf0476077405b8263144234b46fa8baf1be6085448840b5816e098c6f74013837a16bc1d6811700262594121826f049e404c0a99018810300640c081bd0b5e03840679223075e060c08a80810886115c07d82070846174498d888712f2075a040c69501de00fe06781330c36054401f4057a2a6006201fc0b701c6380470181451a6100f687f8153225d00660c08019265a03c200cc08104460364126818100ca27e405b803f016a175402b81e501ce097430a8019296e00f42c0890d029a287c87490db20b6083c5d940b5844202d42f082f1235100fe0c0803f04ba097a040c181010202dc066825fa65a0882066c9f900ca09340c085d503ca097430a84ab003200f448684711765020612681810392020402b874b0199097603293a0848306ec69e82411509095e1e887d515b9051e2508979028d09461e88b79096e3462126c1dd049706ec0df8277016e0182121d04d01f90186067813300c234cc70381451c0909060ee81bf1c32051470b40f181e20972077c1cf053203ba11fce65040d08960eb839b07110886112822304410896112824f01b24732112d1cf04964752110c2570506472a0f7c00503dd033606680d904de40b210dc1eb2a4508667439366829f053c111825723b1053e8ef824f23c900260a78008842f0a5c00442078dd6002203cc079001107f6927800883f325d4004418d831a00220fac893001107c692b800883d7154c00441dd8f2200220e7c555001106ee3d1800883671ea400441a18f2a00220c8c4870011062e2b48008830b159400441838a6a00220c0c56b001105fe168800882fb03ac00485db0a6a0eec4eb81d682f70024682814e826b002424685350aea075c313807708ad04ce0c1800881df0d8c0774131801214d42e784b281f71fac00440d3826a34da067c17f0011) (q (ReplayFast.packedGroup 6 0x43fc2578037011a01fc03d8083231a3ec49e694b701ce17544d28815024211b409b808723ae08440614095800e02343a581810812472c03d80831f663ec49bc90d1026e061c2d493c5279a52dc07385d523b24774090846d0b92056c9bb91d704e6476c30e84ad0d421ccc461408d830246b202ac0eb211100b62d282a4803b23240c0802d003a04e400383a303062d840c080f3278e02ec22b844302d2011c28d8423015a1c7415e822b0ff2120200ec007005a0e8c0c0934f0c5e113c01480f3052a05a4972818500860ae415e85890b0e27d400a801d00aa1d64007876f139d015602a81bb05b6051202ac133019e27443d680ff125a009c02a808c805b0604016849902c203ca016c8c9030204e404a81810d3a164409980cf11924d3c5b0829502d2010c0528117005902560c0869d02664d3c4648007001e025403f92e51d4e03ac2bf858700862c4c0d840bf8d1e239407f409f81fe027c8d681772371027e04f81a9236102b647e93f911f209fc9ff81050159029605280be818716a4053812b04e64fc203cc0ff1ba501ce23380fe80cf001c041860f030207240f781bc80af32fc6998a550a560f42013c1bf0266015c01383d080af015c1a280c480af077454e802785aa06ec0ee813314aa03bc0624023a98e0d0c79b4017830601e499e8c670eaa01f2002c1d1002a044c2c1801701ba00140de401783a20054089875d004e0bb41758269058a019c00b81c102f2008c3d6804302d60a344bc818e804707043ae858d0b121b3c0ed813f0672128499e80db1d2e008a00bc06703a2005408980270eba16342c491d30396015c00b87ad0406076c19c83c909b1019e00a875d00ce474c02b87ad0d9e42b2033ce5d07923cfa02bc1cf0e2d0056003801500ae064407883a3037a16bc03981d1018631cc3af842300ce1d2c0654067830607ac0338c6b17ca01bc06880228197005402b8007032203c40e881bd0b5e030c2fb80cb11f231cc3af80cf0266034c0d381510e8a052c7aa806f059e2b3415181ff02f208da069c1bd0e7e556c3a2811b2682553c96f81c4819702cc0ce40c3802a015c0038191037a03c42d781d100e647c204cd04b097240fa039c0070376005402b8181037a17cc07885af03ca11041d181d100e606fca8c81d7061a060c34781850c5a062444c954b2a2d01ce00a8057037606040de80f10b5e074409982ed0be60794220811502363d540d34043839e547200dc11926c900560678043002a06ec0ee81bf00e604cc00d806189ce018200dc01b1392126a039c073002a01a60dd81bf02660774031c06301b22724065406381c634b46f98df5136604a46f8401d887e007404c84a3062e15b200dca250b2d00560e88073000e015c0c0801b081a0e84021807b02f2018c00a814b0de201a4081813325ce060c06980c30eb6073c28f842306bd030e1b589d2802b074402b804300e6018c83c80151bde374c5418c350a5a0444933834d0186200c40387f7103e0bcc0b24063808601cc0318def1ba62a0c61a811124ce094c4018d3b0fee0ad40934063826606dc270806281a7466c8d09193104642f200dc007003606040d580eb03fa108c63981d123e101ce0e8818100ae01cc0d58007019a006c02780eb26fe07f2066c1bb0be617fc0d64085888e262a039c007026603ac02b8181081a0e846ea81eb0086039403d806500e606ec0a884d30a2a127c221864903c101ce02b81d1030210346ea83a101d607ac072807b00ca23e402180730a2a127caa5844303c20c2431281d70bbe135c2c988d101f226143c094d904b203b40a0849b04a62f7a039c1eb09a501960f5800f033a067c2c3811f01f617bc3d685d710a1010e021813103a203340998007074206ec1cd82eb01ca07b2021c13103a2033406880250266010c02b8073030201940428023074206ec1cd81bf0d3a1b6418685df03860964074814b05960902066c0d1004a04c40e8805700e6060407280070742011c0be81ed019a034c074c49f042d034e0a580b701d1033607281d100ae04c4099800702fa0e840f6904f01a2011c075802503024f3404984d702fe0bac173815103f60bf41848159130218bc06684d701a607a20acc26702a201d4113815883f70344023826702a20744827802500ea497c0acc9970886041405b810702b21fc43fb80d3024d07b61ad840a83d334ec06c8dee82f707ac24f817b294e03ec387922882fb04c41d0818102f9004e1e8801301c634b4699928f1a6d004e4c792690fea34f4903801283670cc419183d08263001c02b8181081a01ce0c081ab015601cc07280e70baa0d6c1ed40ab8b565602039c39b07de04c2033c04f09ad015e00380570742074403980ab03d217840eb842303a2019c0c8818307420e8c99e88c901a206ca05fc9ab0599015e2f0800700e60f2c0e880ab03d2282c32280bf03e2109428a819103a24cf463388c9039207b402b807f040907b673f81210f5902fe0f88423079606440e88ea918ce2b1438980be83d3174c1fd81f10796108c63993e4815701cc00380ab074217840f2c18303ae108c24440ab800e01cca9e83ca80e7001c03980eb0322060c0e485e90742110405581b3267901ce0998072835b060c0eb863d0c2501ce00383fb0ba63ce40598191030607440d681d723f2189431080731192) (ReplayFast.packedGroup 6 0x22005c18121d64404497905c8013001c02f84bb050a060400493cd0032002c83f81d5211d00660c080948017001c02f84bb050a217443c885b263a060400c90cd23d202242e6800a8033001c02f84bb050a217443c885b263a216494181810b8e24bc85d919f0112002e0638a068013217c452885925060604004800b232e22248ce400b925e0062004d08f1112424a001c043007a001c0c08003010640c2001c00900de000c2ea800b008600f401a8007030252dc0e6916d004a006caad90310812469c8de90f3097212bc58b401b807a06049bf813d206206e400340098006002c0218037000e06044f0808300f601fc07394b7019e0104030803f009e002400d8064808306044f080e502cd00fe0038043030227842048083001600dc0308b23009e1cfc2d580ab009601b404580df025a44ca001c0410006001c0c081bd00f6020c6ea800b006e033c09980eb00c2452401f8b23040e002428a81b4807f010c0a78181000e10340de808311f204dc0058547056e083c4f8803f154101060c08007081a06f4041800311f204dc0058043006a45b40758041030246f48be90830972083c5554041800e06040de808322da01ec206800300864e9c07580e511f2002c01a937f01f6127c02381e11546261446884450325000e02180030082001c0c081bd0106002c032c181023611148794041800e06040de807b0106375419b804104ce3f3414f8e5f0166071c1134003800e06040de8083081a002c01e803700aa08740308181000e10346ea85bd019e06f4041803d00aa01ec3bf858900864fe4007800b006e2f849d39525010204cc14c940b0166000c04884431f0a27440358b23140622f459a400381660604003840d1baa16f40678be1037a020c01e805500f61dfc2c493f9066e000c10f89f5129e1efc1238065029502060079518801700f40218055000e06040e8800b010210340de80f927f201ec00185610b1200549ff40818016010c04080870006074401e8055030203c44f093f900de17542b04087807a020402a85b08103002c0e8803d008600dc003806900f6033c07280eb05fe08ac744804f010207dc11382fd0f76497c97791f111e245d406a408183a252da005c133008600dc01e8035030202043b99031001603940bb400b83a2001c0c09031237201fc9179231035e005407c800b27d1020604080371a9e021614c8d4b09e234c2040c043006e06048be8255179a0a645e484f11765010e01b80350302020402180cf0266024c04384d7010a350406c8df4810b153469d832325fa2a0c237816e80c3021c26b8b2280870204003818100c206f4041803d00aa1d6c14c81a105da0bac021808505124f12042c18100c206f401e8055000e020c14c81a105da0bac04080430eb6021419b93c4810b060409b8061037a00dc003840d01060a640d082eb019e020402180eb031601b40d9930d08e2021474c818108ae4dfc1408a1506863ccc5bf40858726001c1d085b905a6106c042825b0e361b6c4cd4085830246648f191eb085a075439b8b388103060403093cd0379018601b800700c21d2c041807b007a01540c093cd01ce024c15c85b10baa52dc26b8087026e4f94090808102b61eb472e875b008605ac9bc808502a644748998211177902160c08391177901860c080f10b5e00dc3a582ee806f00f401a818100c206f403481810d1e411c237900d0302001c0dd860d02660bac0528e5b00aa023407e828b006d01a60c0903080c304cc0dd81dd0302033c013854f00c201a40428123013e19943478e4d12fe02d46a9409f81ca060404f4085804e06fc09981bb03ba0604891812d00c501a603080e50376060403480c3047e027a034c12300c2033c01380e5000e06fc03f80830376077401a8181257201a409e8103020203ec0bb90f3259a39dc72691bb2a4a043c09d8cb280d3001c041806922da03ea034c007008e01fc072808300f603ac0c085150562234404f4061819e009c2a78007010603ac0df807f026606ec0ee803d05d602b4091937500c2341409e80fb26fe125c24e82b10366111c04286ff0fe6200c40583d10992274424d88d70a0250a449e8015181d01860dd80cf037e077403484e100c102b60038083037604cc17580c3017602b2061c00701d6062c0c2807f03ba00f402a81810012081c26b80470a2a127439081e10562050c2448201081a1a1c17a40bb800e06ec041813305d606041628086815b06ec0df813303ba033c03140a583020bb48184095a3ce07548ce4055800e06040af815d008e396201ec03d02aa01d401a8181037a1d2c04a80550c6206641754095807a02360c0809280ab01d40c0911d01fa434409b956d03a625341629134807b01d40c080f1030205548918181274e055c87940379242462a01ac181006a40fc078815502ae44bc9d390fe806b06048d68181006e4754003840d0106463401a81d5007900d60c0803723aa00d48ed8599012a477439a85c5000e1034041918d2042228494180eb211241c401ec137012623f401e4035830200dc8ea809523ba1cd42e28007081a020c8c6803527f204dc0ea859d20422284941892f00a900d60468273030200dc8ea809523ba1cd42e2918d000e4abc149813721fe07542ce803520424a240ca409583024f348d640378302001c20491cb012a))) (q (ReplayFast.packedGroup 6 0x18bc1fe94e5002a007658d83b71669004e003808303d6001431780290306033c0138343002610fc0858589002a165c0198b1e8027001c04180050d2a01fc0c0840d291e005c1864001800a18bc0148007030207249b3800101ad00361728066800b001c00283a30026060c09980cf03020034015852d003a3e1422b93c7088610645298d250a9e138469d802d0fea2494010402d8266033c5299207087a4adc6a782051979008609987f50faa0f44007815109e2063200ec013000a00340158111005a14b404d81630fea238c90380eb000e0e8409980cf0302294c6a789311fd24e3469d8cbd024608641ba947f003a0082016c52d0136058c3ff88e102660a6403683d1036650a46a5402b801a004c0998d30803b07ac22081c100ed0036067802b002604cc0068299003a07a2015c3231e6604ba006c01300320074036801b001a0d0c00f85970b42380200ec013019e0074012c0e30c822a5a00ec1eb0646001c00283a3002604cc0c08343298e02bc2cb883f0aa24d444dd88290dfe338c37284432a96048c00e84d6801b09cc009832302661eb400d8343298e00342cb883f0022481c4ea401b819e18aa006c3230686531c2cb883f108226e47008bb31bfe481c3fb875111061ae40198dc902da1a448f0820b13163d04050809d01ee003417d4019819e19b436d803a800b004c067800703020f2c04d80eb01e20064002923f0036524c9a08071034e0b6401280b7005600ea012c133036d006e0998183030247e400383cb01d61fec00c81db0026001491f87ad0392141c058809b03f21474742807d0436079c09186b7004a006a015c0a90169009609980cf02220afc071401b8266033c40d83d10412078a002c183030247e400383cb01d61fec00c81c901e202c40fc84251b22004c0998005078a394c30981d918cd00160c08007079603ac0e480f1002604cca49934100e2023c00282788033060400383cb01d6072407881330236006400d801d292601c404782ed034d007600383c51cce25f200dc18118ce03c200cc181000e0f2c07581c90162046c0fc851d1d0a060c8fc80130266141c91f801900fa0ba4ac2814d143e43cc0f990108033060499e80f0802706040098007079602c407580f10392183400b80cc8027060c067800703020e8400c869d0cca06140df8027003600741d985d907fa0dd400983c501fe05e409a854f093a147c9b5841901e602e44b84013819e009c00d81bb03ba04cc0c081a501e6026c00981b3120e0dbc06c884122ce37ca00ec019037e033c01381810d3a19940de807501fe153c012801b0376077409980cf003a018a012c181003206f4003818301d64f1c023807b0e860614041869d07420e8c0ee817b00fa03a200ec133025a39b472687f3240e132419192b0803303fc00c80070c1a02cc47c80e10136033c013854f08560fec00182ab10ea1f6c1d085f306ea10240998181030a06fc34780bf0366014c9b5801d00e6030423190430056464a00ec0cf004e006c0b88803240e1fdc41f836f0376077409980cf04ae004c24e80148033033c01380ff0a9e033c0038027037e006c0c0840901e602e400c401b8376077409983510686354c4e48d36803306fc09981b3019e009c0b89207107e00641b783d08033200c0df81330366006446b87f7019e009c0dd81dd026648144238d371a661ccc5f14019a40e20fc067889f004d002e2d58403009e03ea004cf3300c5000e0c0803d001640c40c080930302002c078803d0012402c02480fd003200d4001901b097601e200cd54b040d00260c0800b001200f40348019026e434404680fc803300f4005818101e201a400c9049205200d400180070062083c2d3808d203603f402f84bb050a2164941819704e601e4026811c803300640c0803d001606648184019800603fc0c0800b007a00249f0809900f2135c0469030801700d401e8003001204cc0678055000e0604041807b00fe102407289a5296e175409b82310032006c018800b23a2433c2d4805d011203243f4931d249a216c15284e10509002e0188187000e060400590bb218a083c25680a704e643043a582ec8017001c0c0805d011203243f4931d249a1d9c42d800b01ea0a1425a84bb029244aa00dc18100060024003808301ca175400c807f007a015403d89a5026e03ac2048035210e414401c805d2126002c42592c305360a142e682b722da425200cc74501fe4a72005c4ad005900260038181037a03ac072840d000600d4004800b236a00d40018181000e10340de80e501d60024005917d006a00640018181000e10340de80e501d60024005807b0106171c003818121820174044829b10b64c740648231046623448dc4019806a000c0c08007081a06f407280eb0012420c005c1810016024c832400b8302002c04991308017001c03d80830302002c04990a28017171c003805d01120a6c42d931d019208c4468801c801306040de80eb01ca001c041840d0266000c01a805f0976054c142885f114a002409b800b255e23f488391010e6e16642e382ac8017060401a8003026606f407280eb001204dc003805f09760a1442f88a502a6020c0a081f50ed6171c98582dd23750026003805f09760a1442c9283030200240a781f5125e420a004c153000e017c25d828510b24a0c005808327ae) (q (ReplayFast.packedGroup 5 0x3692005c0090376077400280010266033c0df83d10016354c1288d3301fe126c3ea8a2300ad002e0998009037e0f440ee92691a6e00040028133001206fc1e8941f24d2204476b8d1318ba32dc49e84b717ee05d45b84009801204cc69884e1001204cc04281850012001400081330b22349469d8d4f0a62106c21e87f50fce2ddc0078e34801300240058005068604cc14c80ae8017000400283430b22243c00f800d241e1f9c00588411766003c099801112820052008c009000200141a18591121e007c006920f0fce2ecc44b809b0d76041c19180110472006409980af03d61c7c14a896880230014003818101060b6407980b90336008a006c287000900260028343064648d4004800503d600042c88531241e002c41f843d08363722005d2c70009002600c8005064605441a180010b22243c00f800926a2531c2cb826d19c500260029351068633dc6f182db142205cc62240058012002c06780e3000a14b408885bf05322a5a005c01b000a033c071852d0002003c0048591272624740368a968013033c0134005819e04cc0138a52800304cc067800100162934000813300120f443db800480170004099800907a20014317800b1d7e14fa005c00b000204cc0ee81bb001a35042738d52801b06ec0058001026600241e88351001a0a3c699400d80160004099800907a249a49478d2c8017002c000813300120f44002862f000e2aa446f837311aa481c7c6853f005e1b4c083809b066214cc3ea81091a3e153c93392b717ee016c65b8d371cfe399c0ee801125160142005c001026600241e880050c5e2aa446f8373019e1f5452640098002001409980cf0c96294c005800700120544002864b001e0004099800d1022349465e8b771a6204fc49283c30fea0f74001400d801604cc036800109e234da005c0050c961d84000879a801300143258001026634ec2738001026613840a88d32800300040a8800100da00143258651019e009400c81eb064604cc1a192c70b2e02bc41f855126a22d044148dc902de338c332849d142202e40f68c2c80030014317800103ba0a6400d834300660052000c001000a18bc00483230266033c0f48f3300b2244454b400980020c8c09980cf037600240134001800203ac0054001800a18bc09980cf00021eb4009800d00ce0b7c50f8a470a7e00562cb8e00802700040098015002d00060f580050d2a000200bc0050c5e0072009c00703d6001409980cf0302160c3ae849d045e03c40e483c50d2a1eb402780970e8a051a005c007000a18bc0998181010601fc00987ad004207c428a800b081a007400b80148043001c04181eb000a) (ReplayFast.packedGroup 3 0x500160d0c00481bb03ba000409980cf0006001c37389cd0b2e4b1c29888d91c0a381c4df883f0b7e028c2a88b4110760114084816f017a03fa003c0030016001400782870019000e00481bf0002001400592c7107e481c001938d024a0d0c2cb83230012077442081df02521fdc4e28da7021a14c446c858500b5000e002800b00024b1c42088d70fee0c8c79983430b2e001c00481bb03ba04cc6fa8da9037e1f7c46c890f0d7638245dc809b1fca326c0838033128222cc0018e670c5e068c1e2820d045900360058009037600049078bb50fce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40329 : (runProg 6 (evenMask 217) (s40329,get4 s40329 0) p40329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h56 h64 h72 h76 h80 h83 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s40329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,Z6702,(R u1 Z3 1)⟩,⟨(R u93 Z1088 93),Z5203,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1851,Z5541,Z1851,Z1851⟩,⟨Z2667,(R (R Z5848 u56 56) u106 106),Z2667,Z2667⟩⟩,⟨⟨Z183,Z3733,(R Z6982 u28 28),Z183⟩,⟨Z1336,Z5298,Z1336,Z1336⟩,⟨(R (R Z2053 u8 8) u56 56),Z5622,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z2836 u103 103),(R Z6056 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4227 u106 106),Z7266,(R u65 Z446 65)⟩,⟨(R u93 Z1486 93),Z5385,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5709 u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3024,Z6222,Z3024,Z3024⟩⟩,⟨⟨(R u80 Z813 80),Z4572,(R (R Z7638 u28 28) u88 88),(R u80 Z813 80)⟩,⟨Z1659,(R Z5465 u103 103),Z1659,Z1659⟩,⟨(R u113 Z2507 113),(R Z5779 u56 56),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3263,(R Z6510 u28 28),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3542,Z6798,(R u65 Z32 65)⟩,⟨Z1138,Z5230,Z1138,Z1138⟩,⟨Z1894,(R (R Z5562 u56 56) u103 103),Z1894,Z1894⟩,⟨(R u113 Z2708 113),Z5866,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3794,(R Z7057 u28 28),(R u14 Z264 14)⟩,⟨Z1356,Z5316,Z1356,Z1356⟩,⟨(R u109 Z2128 109),Z5640,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2895 49),Z6092,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4288 u106 106),(R Z7344 u28 28),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1502 29),Z5403,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),(R Z5726 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3045,Z6274,Z3045,Z3045⟩⟩,⟨⟨Z924,(R Z4631 u103 103),(R Z7674 u88 88),Z924⟩,⟨Z1750,(R (R Z5481 u103 103) u106 106),Z1750,Z1750⟩,⟨(R u49 Z2528 49),(R Z5797 u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u128 Z3306 128),Z6550,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,Z6850,(R u65 Z64 65)⟩,⟨(R Z1174 u19 19),Z5253,(R Z1174 u19 19),(R Z1174 u19 19)⟩,⟨Z1957,Z5580,Z1957,Z1957⟩,⟨Z2768,Z5964,Z2768,Z2768⟩⟩,⟨⟨Z318,Z3845,(R Z7120 u28 28),Z318⟩,⟨Z1393,Z5339,Z1393,Z1393⟩,⟨Z2205,(R Z5665 u106 106),Z2205,Z2205⟩,⟨Z2962,Z6138,Z2962,Z2962⟩⟩,⟨⟨Z556,Z4377,(R Z7506 u88 88),Z556⟩,⟨(R u29 Z1555 29),(R Z5423 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2384 45),Z5742,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 Z3085 128),Z6378,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u83 Z979 83),(R Z4663 u106 106),(R Z7720 u28 28),(R u83 Z979 83)⟩,⟨Z1789,(R Z5499 u56 56),Z1789,Z1789⟩,⟨Z2575,Z5815,Z2575,Z2575⟩,⟨Z3323,Z6590,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,(R Z6921 u28 28),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),(R Z5278 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1983,Z5603,Z1983,Z1983⟩,⟨Z2785,Z6010,Z2785,Z2785⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3879,Z7209,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1450,Z5368,Z1450,Z1450⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z5688 u106 106),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R Z2997 u106 106),(R Z6188 u88 88),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4529,Z7534,(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1593 93),Z5448,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u128 Z2469 128),Z5760,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3158,(R Z6464 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u83 Z1023 83),Z4707,Z7789,(R u83 Z1023 83)⟩,⟨(R u44 Z1827 44),Z5520,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 (R u83 Z2617 83) 113),(R (R Z5832 u56 56) u103 103),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3375,Z6658,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3465,(R Z6720 u28 28),(R u1 Z10 1)⟩,⟨Z1101,Z5208,Z1101,Z1101⟩,⟨Z1860,(R Z5547 u56 56),Z1860,Z1860⟩,⟨Z2671,(R Z5852 u106 106),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z195 1),Z3756,Z7001,(R u1 Z195 1)⟩,⟨Z1344,Z5302,Z1344,Z1344⟩,⟨Z2068,(R Z5626 u103 103),Z2068,Z2068⟩,⟨Z2867,Z6064,Z2867,Z2867⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4240 u56 56),Z7285,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1490 93),Z5389,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),(R Z5713 u56 56),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3030,Z6238,Z3030,Z3030⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4592 u103 103),(R Z7644 u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5469 u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),(R Z5783 u56 56),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u128 Z3294 128),(R Z6518 u28 28),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3551,(R Z6821 u88 88),(R u1 Z37 1)⟩,⟨(R Z1143 u88 88),Z5238,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1920 u103 103),(R Z5566 u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2720 113),(R Z5870 u56 56),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3810,Z7085,(R u72 Z276 72)⟩,⟨Z1360,(R Z5320 u106 106),Z1360,Z1360⟩,⟨Z2146,Z5645,Z2146,Z2146⟩,⟨(R u113 Z2921 113),Z6106,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z517 12),Z4316,(R Z7351 u28 28),(R u12 Z517 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5407,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2334 45),(R Z5730 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3049,Z6282,Z3049,Z3049⟩⟩,⟨⟨Z929,(R Z4639 u103 103),(R Z7691 u28 28),Z929⟩,⟨(R Z1759 u106 106),(R Z5485 u103 103),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2532 49),(R Z5801 u106 106),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u128 Z3310 128),Z6558,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z6860,(R u65 Z68 65)⟩,⟨(R u83 Z1192 83),Z5258,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z1966,Z5584,Z1966,Z1966⟩,⟨Z2773,(R Z5982 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R Z323 u8 8),Z3852,Z7137,(R Z323 u8 8)⟩,⟨(R u83 Z1400 83),Z5346,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2231,Z5671,Z2231,Z2231⟩,⟨Z2970,Z6150,Z2970,Z2970⟩⟩,⟨⟨(R Z560 u76 76),Z4404,(R Z7513 u28 28),(R Z560 u76 76)⟩,⟨(R u29 Z1565 29),Z5428,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2394 45),Z5746,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3093,Z6386,Z3093,Z3093⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),(R Z4669 u106 106),(R Z7730 u28 28),(R u83 (R Z984 u81 81) 83)⟩,⟨(R Z1814 u103 103),(R Z5503 u56 56),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),(R (R (R Z5819 u56 56) u103 103) u106 106),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3328,Z6606,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3680,(R Z6947 u88 88),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),Z5283,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1990,Z5607,Z1990,Z1990⟩,⟨Z2802,Z6018,Z2802,Z2802⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3883,(R Z7228 u88 88),(R u80 (R u72 Z388 72) 80)⟩,⟨(R Z1462 u76 76),Z5373,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u44 Z2253 44),Z5693,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3004,Z6194,Z3004,Z3004⟩⟩,⟨⟨Z724,Z4543,Z7540,Z724⟩,⟨Z1606,Z5452,Z1606,Z1606⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5767 u103 103),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3195 128),(R Z6476 u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z1030,Z4724,Z7806,Z1030⟩,⟨Z1831,(R Z5525 u106 106),Z1831,Z1831⟩,⟨(R Z2651 u56 56),(R Z5836 u103 103),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3384,Z6666,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R Z6753 u28 28),(R u65 Z20 65)⟩,⟨Z1108,Z5216,Z1108,Z1108⟩,⟨Z1867,Z5554,Z1867,Z1867⟩,⟨Z2675,(R Z5857 u56 56),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z226 65),Z3763,Z7011,(R u65 Z226 65)⟩,⟨Z1348,Z5306,Z1348,Z1348⟩,⟨(R u72 Z2074 72),(R Z5631 u103 103),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2872,Z6072,Z2872,Z2872⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4255,Z7311,(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1494 93),(R Z5394 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),(R Z5717 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3034,(R Z6252 u28 28),Z3034,Z3034⟩⟩,⟨⟨Z904,Z4604,(R Z7655 u88 88),Z904⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5473 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z5788,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u128 Z3298 128),(R Z6526 u28 28),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R Z6831 u28 28),(R u1 Z41 1)⟩,⟨Z1148,(R Z5243 u56 56),Z1148,Z1148⟩,⟨Z1937,(R Z5570 u106 106),Z1937,Z1937⟩,⟨Z2742,Z5899,Z2742,Z2742⟩⟩,⟨⟨(R u72 Z286 72),Z3817,Z7090,(R u72 Z286 72)⟩,⟨(R Z1383 u28 28),Z5325,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u44 Z2152 44),Z5651,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2934 113),(R Z6122 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z524,Z4333,Z7371,Z524⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5411,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5734 u56 56) u106 106),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3054,(R Z6360 u28 28),Z3054,Z3054⟩⟩,⟨⟨(R Z933 u81 81),(R Z4648 u103 103),(R Z7701 u28 28),(R Z933 u81 81)⟩,⟨(R Z1763 u106 106),(R Z5489 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2552 113),(R Z5807 u56 56),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u128 Z3314 128),Z6570,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨Z87,Z3637,Z6893,Z87⟩,⟨Z1203,Z5263,Z1203,Z1203⟩,⟨Z1971,Z5588,Z1971,Z1971⟩,⟨Z2777,Z5990,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z329 72),Z3866,Z7165,(R u72 Z329 72)⟩,⟨(R u83 Z1404 83),Z5350,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R Z2236 u108 108),Z5678,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2983,Z6158,Z2983,Z2983⟩⟩,⟨⟨(R u12 Z567 12),Z4449,(R Z7518 u28 28),(R u12 Z567 12)⟩,⟨(R u29 Z1569 29),Z5433,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2398 45),Z5750,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6394,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z989,Z4681,Z7745,Z989⟩,⟨Z1819,Z5507,Z1819,Z1819⟩,⟨(R u113 Z2603 113),(R Z5823 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3339,Z6614,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,Z6951,(R u65 Z129 65)⟩,⟨(R Z1304 u81 81),(R (R Z5288 u56 56) u103 103),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1998,(R Z5613 u56 56),Z1998,Z1998⟩,⟨Z2815,Z6030,Z2815,Z2815⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z3946 u106 106),(R Z7239 u28 28),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1469 29),Z5377,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z5699,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3012,Z6202,Z3012,Z3012⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4551,Z7553,(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5457 u106 106),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2492 49),(R Z5771 u106 106),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3209,(R Z6484 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z1042,Z5193,Z7844,Z1042⟩,⟨(R u44 Z1835 44),Z5529,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2659,(R Z5840 u106 106),Z2659,Z2659⟩,⟨Z3433,Z6678,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,Z6770,(R u65 Z25 65)⟩,⟨Z1117,Z5220,Z1117,Z1117⟩,⟨Z1871,Z5558,Z1871,Z1871⟩,⟨Z2679,Z5861,Z2679,Z2679⟩⟩,⟨⟨Z244,Z3771,Z7039,Z244⟩,⟨Z1352,Z5310,Z1352,Z1352⟩,⟨(R u45 Z2084 45),(R Z5635 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 Z2880 128),Z6084,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4273,(R (R Z7332 u28 28) u88 88),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1498 93),(R Z5398 u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),Z5722,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3041,Z6260,Z3041,Z3041⟩⟩,⟨⟨Z920,Z4620,(R Z7662 u88 88),Z920⟩,⟨Z1734,(R Z5477 u56 56),Z1734,Z1734⟩,⟨(R u49 Z2524 49),(R Z5793 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u128 Z3302 128),Z6538,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,Z6839,(R u1 Z45 1)⟩,⟨(R Z1170 u19 19),Z5248,(R Z1170 u19 19),(R Z1170 u19 19)⟩,⟨Z1947,Z5575,Z1947,Z1947⟩,⟨(R Z2756 u56 56),Z5956,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z300,Z3824,(R (R Z7107 u28 28) u88 88),Z300⟩,⟨(R u83 Z1388 83),Z5334,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u44 Z2197 44),Z5657,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2947,Z6130,Z2947,Z2947⟩⟩,⟨⟨Z550,Z4349,(R (R Z7501 u28 28) u88 88),Z550⟩,⟨(R u93 Z1533 93),Z5415,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),Z5738,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3079 128),Z6367,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u83 Z969 83),(R (R Z4657 u56 56) u106 106),(R Z7708 u28 28),(R u83 Z969 83)⟩,⟨Z1784,(R Z5493 u106 106),Z1784,Z1784⟩,⟨(R u113 Z2556 113),(R Z5811 u56 56),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3318,Z6582,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R Z6906 u28 28),(R u1 Z92 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5272,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z1975,Z5597,Z1975,Z1975⟩,⟨Z2781,Z5998,Z2781,Z2781⟩⟩,⟨⟨Z340,Z3875,(R Z7204 u28 28),Z340⟩,⟨Z1441,Z5363,Z1441,Z1441⟩,⟨(R Z2240 u108 108),(R (R Z5683 u56 56) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2993 u106 106),Z6170,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4516,Z7527,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1583 93),(R Z5439 u56 56),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2421 109),(R Z5754 u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6454 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1008,Z4699,Z7772,Z1008⟩,⟨(R u44 Z1823 44),Z5515,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2613 113),(R (R Z5828 u56 56) u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3357,Z6622,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3704,Z6957,(R u72 Z173 72)⟩,⟨(R Z1328 u28 28),(R (R Z5294 u56 56) u106 106),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2031,(R Z5617 u103 103),Z2031,Z2031⟩,⟨Z2828,Z6038,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z415 1),Z4213,(R Z7244 u28 28),(R u1 Z415 1)⟩,⟨(R u29 Z1477 29),Z5381,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2263 44),Z5705,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3020,Z6214,Z3020,Z3020⟩⟩,⟨⟨(R u80 Z757 80),(R Z4560 u103 103),(R (R Z7633 u28 28) u88 88),(R u80 Z757 80)⟩,⟨(R u80 Z1644 80),Z5461,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2498 49),(R Z5775 u56 56),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3235 u64 64),(R Z6498 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),Z5198,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1845,Z5537,Z1845,Z1845⟩,⟨Z2663,(R Z5844 u106 106),Z2663,Z2663⟩,⟨Z3454,Z6690,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,Z6704,(R u1 Z4 1)⟩,⟨(R Z1091 u81 81),(R Z5204 u56 56),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1854,(R Z5544 u106 106),Z1854,Z1854⟩,⟨Z2668,(R (R Z5849 u56 56) u106 106),Z2668,Z2668⟩⟩,⟨⟨(R u72 Z186 72),Z3735,(R Z6984 u28 28),(R u72 Z186 72)⟩,⟨Z1341,(R Z5299 u56 56),Z1341,Z1341⟩,⟨(R (R Z2055 u8 8) u56 56),Z5623,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R Z2837 u103 103),(R Z6058 u28 28),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4228 u106 106),Z7267,(R u65 Z447 65)⟩,⟨(R u93 Z1487 93),(R Z5386 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),(R Z5710 u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3026,Z6224,Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4575 u56 56),(R (R Z7640 u28 28) u88 88),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5466 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),Z5780,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 Z3291 128),(R Z6512 u28 28),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3546,(R (R Z6818 u28 28) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨Z1139,(R Z5231 u56 56),Z1139,Z1139⟩,⟨(R u109 Z1905 109),(R Z5563 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z5867,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3795,Z7060,(R u14 Z265 14)⟩,⟨Z1357,Z5317,Z1357,Z1357⟩,⟨(R Z2133 u106 106),Z5641,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2901 49),Z6094,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z512,(R Z4300 u56 56),(R Z7345 u28 28),Z512⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5404 u56 56),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2331 45),(R Z5727 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3046,Z6276,Z3046,Z3046⟩⟩,⟨⟨Z926,(R Z4632 u103 103),(R Z7680 u88 88),Z926⟩,⟨Z1751,(R Z5482 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2529 49),(R (R Z5798 u56 56) u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u128 Z3307 128),Z6552,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,Z6852,(R u65 Z65 65)⟩,⟨(R u83 Z1186 83),(R Z5254 u56 56),(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z1962,(R Z5581 u56 56),Z1962,Z1962⟩,⟨Z2769,Z5966,Z2769,Z2769⟩⟩,⟨⟨Z320,Z3847,(R Z7124 u28 28),Z320⟩,⟨(R u83 Z1394 83),Z5341,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2209,Z5667,Z2209,Z2209⟩,⟨Z2964,Z6140,Z2964,Z2964⟩⟩,⟨⟨Z557,Z4381,(R Z7509 u88 88),Z557⟩,⟨(R u29 Z1556 29),Z5425,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),(R Z5743 u56 56),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3087,Z6380,Z3087,Z3087⟩⟩,⟨⟨(R u83 Z980 83),(R Z4664 u106 106),(R Z7721 u28 28),(R u83 Z980 83)⟩,⟨Z1799,Z5500,Z1799,Z1799⟩,⟨(R u49 Z2576 49),Z5816,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3325,Z6592,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,Z6923,(R u65 Z116 65)⟩,⟨Z1278,Z5280,Z1278,Z1278⟩,⟨Z1984,(R Z5604 u56 56),Z1984,Z1984⟩,⟨Z2786,Z6012,Z2786,Z2786⟩⟩,⟨⟨(R u72 Z383 72),Z3880,Z7212,(R u72 Z383 72)⟩,⟨Z1452,(R Z5369 u56 56),Z1452,Z1452⟩,⟨(R u44 (R u12 Z2249 12) 44),(R (R Z5689 u56 56) u106 106),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R Z2998 u106 106),(R Z6190 u28 28),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4535,Z7535,(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1594 93),Z5449,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2470 80),(R (R Z5761 u103 103) u106 106),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3181 u64 64),(R Z6470 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u83 Z1024 83),Z4708,Z7803,(R u83 Z1024 83)⟩,⟨Z1828,Z5522,Z1828,Z1828⟩,⟨Z2628,(R (R Z5833 u56 56) u103 103),Z2628,Z2628⟩,⟨Z3378,Z6660,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3467,Z6723,(R u1 Z11 1)⟩,⟨Z1105,Z5211,Z1105,Z1105⟩,⟨Z1863,Z5550,Z1863,Z1863⟩,⟨Z2672,(R Z5853 u56 56),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z201 1),Z3758,Z7004,(R u1 Z201 1)⟩,⟨Z1345,(R Z5303 u56 56),Z1345,Z1345⟩,⟨(R u72 Z2069 72),(R Z5627 u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u128 Z2868 128),Z6066,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u14 Z466 14),Z4243,(R Z7308 u88 88),(R u14 Z466 14)⟩,⟨(R u93 Z1491 93),(R Z5391 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z5714,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3031,(R Z6246 u88 88),Z3031,Z3031⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4593 u106 106),(R Z7646 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5470,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),(R Z5784 u56 56),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 Z3295 128),(R Z6520 u28 28),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3559,(R Z6823 u88 88),(R u1 Z38 1)⟩,⟨(R Z1144 u88 88),(R Z5240 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,(R Z5567 u106 106),Z1924,Z1924⟩,⟨(R u113 Z2726 113),(R Z5871 u56 56),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3811,Z7086,(R u72 Z277 72)⟩,⟨Z1376,Z5321,Z1376,Z1376⟩,⟨(R u44 Z2147 44),Z5646,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2927 113),Z6108,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z518 12),Z4320,Z7354,(R u12 Z518 12)⟩,⟨(R u29 Z1507 29),(R Z5408 u56 56),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),(R Z5731 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3050,(R Z6354 u88 88),Z3050,Z3050⟩⟩,⟨⟨(R Z930 u81 81),(R Z4640 u103 103),(R Z7692 u28 28),(R Z930 u81 81)⟩,⟨(R Z1760 u106 106),(R Z5486 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2549 113),Z5802,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u128 Z3311 128),Z6560,(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,Z6861,(R u65 Z69 65)⟩,⟨(R u83 Z1193 83),Z5259,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z1967,Z5585,Z1967,Z1967⟩,⟨Z2774,(R Z5984 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R Z324 u8 8),Z3854,Z7139,(R Z324 u8 8)⟩,⟨(R u83 Z1401 83),Z5347,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2232,Z5675,Z2232,Z2232⟩,⟨Z2973,Z6152,Z2973,Z2973⟩⟩,⟨⟨(R Z561 u76 76),(R Z4408 u56 56),(R Z7514 u28 28),(R Z561 u76 76)⟩,⟨(R u29 Z1566 29),Z5429,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2395 45),(R Z5747 u56 56),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3096 128),Z6388,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R Z4671 u106 106),Z7733,(R u83 (R Z985 u81 81) 83)⟩,⟨Z1815,(R Z5504 u56 56),Z1815,Z1815⟩,⟨(R u49 Z2587 49),(R (R Z5820 u103 103) u106 106),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3334,Z6608,Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3684,(R Z6948 u28 28),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u93 Z1292 93),(R (R Z5285 u103 103) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1993,Z5608,Z1993,Z1993⟩,⟨Z2804,Z6020,Z2804,Z2804⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3884,(R Z7230 u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1464 u76 76),(R Z5374 u103 103),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u44 Z2254 44),(R Z5694 u56 56),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3005,Z6196,Z3005,Z3005⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4544,Z7542,(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5453,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5768 u106 106),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 Z3197 128),(R Z6478 u88 88),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z1031,Z4728,Z7809,Z1031⟩,⟨(R u44 Z1832 44),Z5526,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2652,(R Z5837 u103 103),Z2652,Z2652⟩,⟨Z3385,Z6668,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z6755,(R u65 Z21 65)⟩,⟨Z1109,Z5217,Z1109,Z1109⟩,⟨(R Z1868 u108 108),(R Z5555 u56 56),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2676,(R Z5858 u56 56),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z227 65),Z3764,Z7013,(R u65 Z227 65)⟩,⟨Z1349,(R Z5307 u56 56),Z1349,Z1349⟩,⟨(R u72 Z2075 72),(R Z5632 u106 106),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u128 Z2874 128),Z6078,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u12 Z475 12),Z4256,Z7312,(R u12 Z475 12)⟩,⟨(R u93 Z1495 93),(R Z5395 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),(R Z5718 u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3035,Z6254,Z3035,Z3035⟩⟩,⟨⟨Z906,(R Z4608 u56 56),(R Z7656 u88 88),Z906⟩,⟨Z1712,(R Z5474 u106 106),Z1712,Z1712⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R Z5789 u103 103) u106 106),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨(R u128 Z3299 128),(R Z6528 u28 28),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R Z6833 u28 28),(R u1 Z42 1)⟩,⟨Z1158,Z5244,Z1158,Z1158⟩,⟨Z1940,(R Z5571 u106 106),Z1940,Z1940⟩,⟨Z2743,Z5919,Z2743,Z2743⟩⟩,⟨⟨(R u72 Z289 72),Z3818,Z7091,(R u72 Z289 72)⟩,⟨(R (R Z1384 u19 19) u28 28),Z5329,(R (R Z1384 u19 19) u28 28),(R (R Z1384 u19 19) u28 28)⟩,⟨Z2156,Z5652,Z2156,Z2156⟩,⟨(R u113 Z2939 113),(R Z6124 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z525,Z4336,Z7372,Z525⟩,⟨(R u93 Z1527 93),(R Z5412 u56 56),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5735 u106 106),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u44 Z3055 44),Z6362,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R Z934 u81 81),(R Z4649 u106 106),(R Z7703 u28 28),(R Z934 u81 81)⟩,⟨Z1765,(R (R Z5490 u56 56) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z5808,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u128 Z3315 128),Z6572,(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z6901,Z88⟩,⟨Z1206,(R Z5264 u56 56),Z1206,Z1206⟩,⟨Z1972,Z5592,Z1972,Z1972⟩,⟨Z2778,Z5992,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z331 72),Z3868,(R Z7177 u28 28),(R u72 Z331 72)⟩,⟨(R u83 Z1406 83),Z5351,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R Z2237 u108 108),Z5679,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2985,Z6160,Z2985,Z2985⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4452,Z7522,(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1580 93),Z5434,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2409 109),Z5751,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6396,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1001,Z4688,Z7761,Z1001⟩,⟨(R u44 Z1820 44),Z5508,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2604 113),(R (R Z5824 u56 56) u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3351,Z6616,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3694,Z6953,(R u83 (R u65 Z130 65) 83)⟩,⟨Z1307,(R Z5289 u103 103),Z1307,Z1307⟩,⟨Z2001,Z5614,Z2001,Z2001⟩,⟨Z2817,Z6032,Z2817,Z2817⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z3958 u56 56),(R Z7240 u28 28),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1470 29),(R Z5378 u56 56),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5700,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3016,Z6204,Z3016,Z3016⟩⟩,⟨⟨(R Z750 u13 13),Z4556,Z7555,(R Z750 u13 13)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5458,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2494 49),(R Z5772 u106 106),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3211,(R Z6488 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u29 Z1044 29),Z5194,Z7846,(R u29 Z1044 29)⟩,⟨(R u44 Z1836 44),Z5531,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2660,(R Z5841 u106 106),Z2660,Z2660⟩,⟨Z3434,Z6680,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,Z6771,(R u65 Z27 65)⟩,⟨Z1119,Z5224,Z1119,Z1119⟩,⟨(R u45 Z1873 45),(R (R Z5559 u103 103) u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2680,(R Z5863 u56 56),Z2680,Z2680⟩⟩,⟨⟨Z247,Z3773,(R Z7042 u28 28),Z247⟩,⟨Z1353,Z5311,Z1353,Z1353⟩,⟨Z2107,(R Z5637 u106 106),Z2107,Z2107⟩,⟨(R u128 Z2883 128),Z6086,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4276,(R Z7334 u88 88),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1499 93),(R (R Z5399 u56 56) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z5723,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3042,Z6262,Z3042,Z3042⟩⟩,⟨⟨Z921,(R (R Z4623 u103 103) u106 106),(R Z7663 u88 88),Z921⟩,⟨Z1735,Z5478,Z1735,Z1735⟩,⟨(R u49 Z2525 49),(R Z5794 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u128 Z3303 128),Z6540,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩⟩,⟨⟨⟨Z61,Z3591,Z6840,Z61⟩,⟨(R Z1171 u19 19),Z5249,(R Z1171 u19 19),(R Z1171 u19 19)⟩,⟨Z1948,(R Z5577 u56 56),Z1948,Z1948⟩,⟨(R Z2757 u56 56),Z5958,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z314,Z3830,(R Z7110 u88 88),Z314⟩,⟨Z1390,Z5335,Z1390,Z1390⟩,⟨(R u44 Z2198 44),Z5658,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2953,Z6132,Z2953,Z2953⟩⟩,⟨⟨Z551,Z4352,(R Z7502 u88 88),Z551⟩,⟨(R u93 Z1535 93),Z5417,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z5739 u56 56),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3080,Z6368,Z3080,Z3080⟩⟩,⟨⟨(R u83 Z970 83),(R (R Z4659 u56 56) u106 106),(R Z7709 u28 28),(R u83 Z970 83)⟩,⟨Z1786,Z5494,Z1786,Z1786⟩,⟨(R u113 Z2557 113),(R Z5812 u56 56),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3319,Z6584,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3645,Z6907,(R u1 Z99 1)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5273 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z1976,Z5598,Z1976,Z1976⟩,⟨Z2782,Z6000,Z2782,Z2782⟩⟩,⟨⟨Z343,Z3876,Z7205,Z343⟩,⟨Z1443,(R Z5365 u103 103),Z1443,Z1443⟩,⟨Z2241,(R Z5684 u103 103),Z2241,Z2241⟩,⟨Z2994,Z6178,Z2994,Z2994⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4524 u103 103),Z7529,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1590 93),Z5441,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2424 109),Z5756,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6456 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u83 Z1017 83),Z4700,Z7773,(R u83 Z1017 83)⟩,⟨Z1824,Z5516,Z1824,Z1824⟩,⟨(R u113 (R u83 Z2614 83) 113),(R Z5829 u103 103),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,⟨Z3359,Z6624,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3706,(R (R Z6971 u28 28) u88 88),(R u72 Z174 72)⟩,⟨(R Z1330 u28 28),(R Z5295 u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2032,(R Z5618 u106 106),Z2032,Z2032⟩,⟨Z2831,Z6046,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z434 65),Z4216,Z7251,(R u65 Z434 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5382 u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2297 45),Z5706,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3021,Z6216,Z3021,Z3021⟩⟩,⟨⟨Z776,(R Z4561 u106 106),(R (R Z7634 u28 28) u88 88),Z776⟩,⟨(R u128 Z1645 128),Z5462,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u49 Z2503 49),Z5776,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3237,(R Z6500 u28 28),Z3237,Z3237⟩⟩,⟨⟨(R u93 Z1077 93),Z5199,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,(R Z5538 u56 56),Z1847,Z1847⟩,⟨Z2664,(R Z5845 u106 106),Z2664,Z2664⟩,⟨Z3455,Z6692,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3463,Z6714,(R u1 Z6 1)⟩,⟨Z1095,Z5206,Z1095,Z1095⟩,⟨Z1856,Z5545,Z1856,Z1856⟩,⟨Z2669,(R Z5850 u106 106),Z2669,Z2669⟩⟩,⟨⟨(R Z191 u76 76),Z3738,(R Z6987 u28 28),(R Z191 u76 76)⟩,⟨Z1342,Z5300,Z1342,Z1342⟩,⟨(R (R Z2056 u8 8) u56 56),Z5624,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z2838 u103 103),(R Z6060 u28 28),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z455,Z4235,Z7268,Z455⟩,⟨(R u93 Z1488 93),Z5387,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z5711,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3028,Z6226,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z4576 u56 56),(R (R Z7641 u28 28) u88 88),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5467,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),Z5781,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 Z3292 128),(R Z6514 u28 28),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨Z35,Z3547,(R Z6819 u88 88),Z35⟩,⟨Z1140,Z5234,Z1140,Z1140⟩,⟨(R u109 Z1906 109),(R Z5564 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),Z5868,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3799,(R Z7083 u88 88),(R u14 Z267 14)⟩,⟨Z1358,Z5318,Z1358,Z1358⟩,⟨(R u44 Z2138 44),(R Z5643 u56 56),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u49 Z2907 49),Z6096,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z513 12),Z4304,(R Z7347 u28 28),(R u12 Z513 12)⟩,⟨(R u29 Z1504 29),Z5405,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),(R (R Z5728 u56 56) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3047,Z6278,Z3047,Z3047⟩⟩,⟨⟨Z927,(R (R Z4636 u56 56) u103 103),(R Z7688 u28 28),Z927⟩,⟨Z1754,(R Z5483 u103 103),Z1754,Z1754⟩,⟨(R u49 Z2530 49),(R Z5799 u106 106),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u128 Z3308 128),Z6554,(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,Z6857,(R u65 Z66 65)⟩,⟨(R u83 Z1187 83),Z5256,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z1963,(R Z5582 u56 56),Z1963,Z1963⟩,⟨Z2770,Z5974,Z2770,Z2770⟩⟩,⟨⟨(R Z321 u8 8),Z3848,Z7129,(R Z321 u8 8)⟩,⟨(R u83 Z1395 83),Z5342,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2229,(R Z5668 u56 56),Z2229,Z2229⟩,⟨Z2965,Z6146,Z2965,Z2965⟩⟩,⟨⟨Z558,(R Z4392 u103 103),(R Z7510 u88 88),Z558⟩,⟨(R u29 Z1557 29),Z5426,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),Z5744,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3089 128),Z6382,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u83 Z981 83),(R Z4667 u106 106),(R Z7724 u28 28),(R u83 Z981 83)⟩,⟨Z1800,Z5501,Z1800,Z1800⟩,⟨(R u49 Z2577 49),(R (R Z5817 u103 103) u106 106),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3326,Z6594,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3675,Z6924,(R u83 (R u65 Z117 65) 83)⟩,⟨(R u93 Z1281 93),(R Z5281 u56 56),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1986,Z5605,Z1986,Z1986⟩,⟨Z2787,Z6014,Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3881,Z7213,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1454,Z5371,Z1454,Z1454⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z5690 u106 106),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2999,(R Z6191 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4536,Z7536,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1595 93),(R Z5450 u56 56),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5762 u103 103),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R Z3182 u64 64),(R Z6472 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u83 Z1025 83),(R Z4712 u56 56),Z7804,(R u83 Z1025 83)⟩,⟨(R u44 Z1829 44),Z5523,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2649 u56 56),(R (R Z5834 u56 56) u103 103),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3380,Z6662,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,Z6740,(R u1 Z18 1)⟩,⟨Z1106,Z5213,Z1106,Z1106⟩,⟨(R Z1865 u108 108),(R Z5551 u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2673,Z5854,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z207 1),Z3759,Z7007,(R u1 Z207 1)⟩,⟨Z1346,Z5304,Z1346,Z1346⟩,⟨(R u72 Z2071 72),(R (R Z5628 u56 56) u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2869,Z6068,Z2869,Z2869⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4247,(R Z7309 u28 28),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1492 93),(R Z5392 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),Z5715,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3032,(R Z6248 u88 88),Z3032,Z3032⟩⟩,⟨⟨Z883,(R Z4596 u106 106),(R Z7652 u88 88),Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5471,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),(R Z5785 u56 56),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u128 Z3296 128),(R Z6522 u28 28),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3560,(R Z6829 u28 28),(R u1 Z39 1)⟩,⟨(R Z1145 u88 88),Z5241,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1934,(R (R Z5568 u56 56) u106 106),Z1934,Z1934⟩,⟨Z2731,Z5872,Z2731,Z2731⟩⟩,⟨⟨Z283,Z3813,Z7087,Z283⟩,⟨(R (R Z1381 u19 19) u28 28),Z5322,(R (R Z1381 u19 19) u28 28),(R (R Z1381 u19 19) u28 28)⟩,⟨(R u44 Z2150 44),(R Z5647 u56 56),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2928 113),Z6114,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z519 12),Z4331,Z7356,(R u12 Z519 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5409,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5732 u106 106),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3051,(R Z6356 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R Z931 u81 81),(R Z4644 u103 103),(R Z7697 u28 28),(R Z931 u81 81)⟩,⟨Z1761,(R Z5487 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2550 113),(R Z5803 u56 56),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u128 Z3312 128),Z6562,(R u128 Z3312 128),(R u128 Z3312 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,Z6876,(R u65 Z70 65)⟩,⟨(R Z1198 u88 88),(R Z5261 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1968,Z5586,Z1968,Z1968⟩,⟨Z2775,(R Z5986 u28 28),Z2775,Z2775⟩⟩,⟨⟨(R Z325 u8 8),Z3855,Z7146,(R Z325 u8 8)⟩,⟨Z1402,(R Z5348 u56 56),Z1402,Z1402⟩,⟨Z2233,(R Z5676 u56 56),Z2233,Z2233⟩,⟨Z2976,Z6154,Z2976,Z2976⟩⟩,⟨⟨(R Z562 u76 76),Z4432,(R Z7516 u28 28),(R Z562 u76 76)⟩,⟨(R u29 Z1567 29),Z5430,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2396 45),(R Z5748 u56 56),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3102 u108 108),Z6390,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u83 (R Z986 u81 81) 83),(R Z4672 u106 106),Z7735,(R u83 (R Z986 u81 81) 83)⟩,⟨(R Z1817 u103 103),(R Z5505 u56 56),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z5821 u103 103) u106 106),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3335,Z6610,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3689,Z6949,(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),(R Z5286 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1995,(R Z5610 u106 106),Z1995,Z1995⟩,⟨Z2807,Z6022,Z2807,Z2807⟩⟩,⟨⟨(R u72 Z392 72),Z3885,(R Z7233 u88 88),(R u72 Z392 72)⟩,⟨(R Z1465 u76 76),(R Z5375 u106 106),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5695,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3006,Z6198,Z3006,Z3006⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4547,Z7543,(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5455,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2490 49),(R Z5769 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3198 128),(R Z6480 u88 88),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z1035,Z4731,Z7810,Z1035⟩,⟨(R u44 Z1833 44),Z5527,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2653 u56 56),(R Z5838 u106 106),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3386,Z6674,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,Z6756,(R u65 Z23 65)⟩,⟨Z1111,(R Z5218 u56 56),Z1111,Z1111⟩,⟨(R Z1869 u108 108),Z5556,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2677,(R Z5859 u56 56),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z232 65),Z3765,Z7014,(R u65 Z232 65)⟩,⟨Z1350,(R Z5308 u56 56),Z1350,Z1350⟩,⟨(R u72 Z2076 72),(R Z5633 u106 106),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u128 Z2877 128),Z6080,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u14 Z478 14),Z4257,Z7314,(R u14 Z478 14)⟩,⟨(R u93 Z1496 93),(R Z5396 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),Z5720,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3037,Z6256,Z3037,Z3037⟩⟩,⟨⟨Z907,Z4609,(R Z7658 u88 88),Z907⟩,⟨Z1723,Z5475,Z1723,Z1723⟩,⟨Z2522,(R Z5791 u103 103),Z2522,Z2522⟩,⟨(R u128 Z3300 128),Z6534,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R Z6834 u28 28),(R u1 Z43 1)⟩,⟨Z1164,Z5245,Z1164,Z1164⟩,⟨Z1943,(R Z5573 u56 56),Z1943,Z1943⟩,⟨Z2751,Z5935,Z2751,Z2751⟩⟩,⟨⟨Z292,Z3821,Z7092,Z292⟩,⟨(R (R Z1385 u19 19) u28 28),Z5330,(R (R Z1385 u19 19) u28 28),(R (R Z1385 u19 19) u28 28)⟩,⟨Z2189,Z5653,Z2189,Z2189⟩,⟨Z2942,(R Z6126 u28 28),Z2942,Z2942⟩⟩,⟨⟨Z531,(R Z4340 u103 103),Z7375,Z531⟩,⟨(R u93 Z1528 93),(R Z5413 u56 56),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),(R Z5736 u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u44 Z3060 44),Z6364,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u83 Z967 83),(R Z4655 u106 106),(R Z7706 u28 28),(R u83 Z967 83)⟩,⟨Z1770,(R Z5491 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2554 113),Z5809,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u128 Z3316 128),Z6578,(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,Z6903,(R u1 Z89 1)⟩,⟨Z1212,Z5265,Z1212,Z1212⟩,⟨Z1973,Z5593,Z1973,Z1973⟩,⟨Z2779,Z5994,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z332 72),Z3873,Z7180,(R u72 Z332 72)⟩,⟨Z1409,Z5358,Z1409,Z1409⟩,⟨(R Z2238 u108 108),(R Z5681 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2987,Z6162,Z2987,Z2987⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4467,Z7523,(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1581 93),(R Z5436 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2411 109),Z5752,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6450 u28 28) u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z1002,(R Z4695 u56 56),Z7770,Z1002⟩,⟨Z1821,Z5512,Z1821,Z1821⟩,⟨(R u113 (R u83 Z2605 83) 113),(R Z5825 u103 103),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3352,Z6618,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3696,Z6955,Z141⟩,⟨Z1316,(R Z5291 u103 103),Z1316,Z1316⟩,⟨Z2003,Z5615,Z2003,Z2003⟩,⟨Z2820,Z6034,Z2820,Z2820⟩⟩,⟨⟨Z406,Z4196,(R Z7242 u28 28),Z406⟩,⟨(R u29 Z1473 29),Z5379,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5701,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3017,Z6210,Z3017,Z3017⟩⟩,⟨⟨(R u80 Z755 80),(R Z4557 u103 103),Z7559,(R u80 Z755 80)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5459,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2495 49),(R Z5773 u106 106),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3232 u64 64),(R Z6494 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1065,Z5195,Z1065,Z1065⟩,⟨Z1837,Z5533,Z1837,Z1837⟩,⟨Z2661,(R Z5842 u106 106),Z2661,Z2661⟩,⟨Z3451,Z6682,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3536,(R Z6794 u88 88),(R u65 Z28 65)⟩,⟨Z1127,(R Z5228 u106 106),Z1127,Z1127⟩,⟨(R u45 Z1885 45),(R Z5560 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2682 49),(R Z5864 u56 56),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3774,Z7045,(R u14 Z255 14)⟩,⟨Z1354,Z5312,Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z5638,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2889 u88 88),Z6088,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4280,(R Z7335 u88 88),(R (R Z509 u76 76) u106 106)⟩,⟨Z1500,(R Z5400 u106 106),Z1500,Z1500⟩,⟨(R u109 Z2326 109),Z5724,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3043,Z6264,Z3043,Z3043⟩⟩,⟨⟨Z922,(R (R Z4624 u103 103) u106 106),(R Z7664 u88 88),Z922⟩,⟨Z1736,Z5479,Z1736,Z1736⟩,⟨(R u49 Z2526 49),(R Z5795 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u128 Z3304 128),Z6546,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,Z6842,(R u65 Z62 65)⟩,⟨Z1172,(R Z5251 u106 106),Z1172,Z1172⟩,⟨Z1950,Z5578,Z1950,Z1950⟩,⟨Z2763,Z5960,Z2763,Z2763⟩⟩,⟨⟨Z315,Z3842,(R Z7114 u88 88),Z315⟩,⟨(R u83 Z1391 83),(R Z5336 u56 56),(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨(R u44 Z2199 44),(R Z5659 u56 56),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2958,Z6134,Z2958,Z2958⟩⟩,⟨⟨Z554,(R Z4356 u56 56),(R Z7503 u88 88),Z554⟩,⟨(R Z1552 u78 78),Z5421,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2382,Z5740,Z2382,Z2382⟩,⟨Z3082,Z6370,Z3082,Z3082⟩⟩,⟨⟨(R u83 Z971 83),(R (R Z4660 u56 56) u106 106),(R Z7710 u28 28),(R u83 Z971 83)⟩,⟨Z1787,(R Z5495 u56 56),Z1787,Z1787⟩,⟨(R u113 Z2558 113),(R Z5813 u56 56),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3320,Z6586,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,Z6909,(R u1 Z101 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5274,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z1980,(R Z5601 u106 106),Z1980,Z1980⟩,⟨Z2783,Z6006,Z2783,Z2783⟩⟩,⟨⟨(R Z352 u103 103),Z3877,Z7206,(R Z352 u103 103)⟩,⟨Z1446,(R Z5366 u106 106),Z1446,Z1446⟩,⟨(R u44 Z2243 44),(R Z5685 u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z2995 u106 106),Z6180,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4527 u106 106),Z7531,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1591 93),Z5445,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,(R Z5757 u56 56),Z2435,Z2435⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6458 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u83 Z1018 83),Z4703,Z7774,(R u83 Z1018 83)⟩,⟨Z1825,(R Z5517 u56 56),Z1825,Z1825⟩,⟨(R u113 Z2615 113),(R Z5830 u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3372,Z6654,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3726,(R Z6973 u88 88),(R u72 Z179 72)⟩,⟨(R Z1333 u28 28),(R Z5296 u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2035,Z5620,Z2035,Z2035⟩,⟨(R Z2834 u103 103),Z6048,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4224 u103 103),Z7252,(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),(R Z5383 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z5707,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3022,Z6218,Z3022,Z3022⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4564 u106 106),(R (R Z7635 u28 28) u88 88),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5463,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2505 49),Z5777,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 Z3242 128),(R Z6502 u28 28),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5200 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z5539,Z1848,Z1848⟩,⟨Z2665,(R Z5846 u106 106),Z2665,Z2665⟩,⟨Z3456,Z6694,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3464,Z6715,(R u1 Z8 1)⟩,⟨Z1096,Z5207,Z1096,Z1096⟩,⟨Z1857,Z5546,Z1857,Z1857⟩,⟨Z2670,(R Z5851 u106 106),Z2670,Z2670⟩⟩,⟨⟨Z194,Z3741,Z6993,Z194⟩,⟨Z1343,Z5301,Z1343,Z1343⟩,⟨Z2067,(R (R Z5625 u103 103) u106 106),Z2067,Z2067⟩,⟨(R Z2839 u103 103),Z6062,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z459,Z4236,Z7269,Z459⟩,⟨(R u93 Z1489 93),Z5388,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z5712,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3029,Z6228,Z3029,Z3029⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4584,(R Z7643 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5468,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z5782,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 Z3293 128),(R Z6516 u28 28),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,(R Z6820 u88 88),(R u1 Z36 1)⟩,⟨(R Z1142 u88 88),Z5235,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5565 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),(R Z5869 u56 56),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3800,(R Z7084 u28 28),(R Z270 u8 8)⟩,⟨Z1359,(R Z5319 u103 103),Z1359,Z1359⟩,⟨Z2145,Z5644,Z2145,Z2145⟩,⟨(R u49 Z2908 49),Z6102,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u12 Z515 12),Z4313,(R Z7348 u28 28),(R u12 Z515 12)⟩,⟨(R u29 Z1505 29),Z5406,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5729 u103 103),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3048,Z6280,Z3048,Z3048⟩⟩,⟨⟨Z928,(R Z4637 u103 103),(R Z7689 u28 28),Z928⟩,⟨Z1757,(R (R Z5484 u56 56) u103 103),Z1757,Z1757⟩,⟨(R u49 Z2531 49),(R Z5800 u106 106),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u128 Z3309 128),Z6556,(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,Z6859,(R u65 Z67 65)⟩,⟨(R u83 Z1191 83),Z5257,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1964,(R Z5583 u56 56),Z1964,Z1964⟩,⟨Z2772,Z5976,Z2772,Z2772⟩⟩,⟨⟨(R Z322 u8 8),Z3850,Z7131,(R Z322 u8 8)⟩,⟨Z1396,(R Z5345 u106 106),Z1396,Z1396⟩,⟨Z2230,Z5669,Z2230,Z2230⟩,⟨Z2967,Z6148,Z2967,Z2967⟩⟩,⟨⟨(R Z559 u76 76),(R Z4393 u106 106),(R Z7512 u28 28),(R Z559 u76 76)⟩,⟨(R u29 Z1564 29),(R Z5427 u56 56),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2393 45),Z5745,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 Z3091 128),Z6384,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u83 (R Z983 u81 81) 83),(R Z4668 u106 106),(R Z7725 u28 28),(R u83 (R Z983 u81 81) 83)⟩,⟨(R Z1813 u103 103),Z5502,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z5818 u103 103) u106 106),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3327,Z6596,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3677,Z6930,(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),Z5282,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1987,Z5606,Z1987,Z1987⟩,⟨Z2801,Z6016,Z2801,Z2801⟩⟩,⟨⟨(R u72 Z386 72),Z3882,(R (R Z7227 u28 28) u88 88),(R u72 Z386 72)⟩,⟨(R Z1460 u76 76),Z5372,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z5692 u106 106),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3000,(R Z6192 u28 28),Z3000,Z3000⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4539 u56 56),Z7537,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1604,Z5451,Z1604,Z1604⟩,⟨(R u80 Z2476 80),(R (R Z5764 u56 56) u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3183,(R Z6474 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z1029,(R Z4716 u56 56),Z7805,Z1029⟩,⟨Z1830,(R Z5524 u103 103),Z1830,Z1830⟩,⟨(R Z2650 u56 56),(R Z5835 u103 103),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3382,Z6664,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,Z6742,(R u65 Z19 65)⟩,⟨Z1107,(R Z5215 u106 106),Z1107,Z1107⟩,⟨(R Z1866 u108 108),(R Z5552 u106 106),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2674,Z5856,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z221 65),Z3762,Z7010,(R u65 Z221 65)⟩,⟨Z1347,Z5305,Z1347,Z1347⟩,⟨(R u72 Z2072 72),(R Z5629 u103 103),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u128 Z2871 128),Z6070,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4251,Z7310,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1493 93),(R (R Z5393 u56 56) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),Z5716,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3033,(R Z6250 u28 28),Z3033,Z3033⟩⟩,⟨⟨Z894,Z4600,(R Z7654 u88 88),Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5472,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z5787,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u128 Z3297 128),(R Z6524 u28 28),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,(R Z6830 u28 28),(R u1 Z40 1)⟩,⟨(R Z1147 u88 88),Z5242,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1936,(R Z5569 u106 106),Z1936,Z1936⟩,⟨Z2734,Z5875,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z285 72),Z3816,Z7089,(R u72 Z285 72)⟩,⟨(R (R Z1382 u19 19) u28 28),(R Z5323 u56 56),(R (R Z1382 u19 19) u28 28),(R (R Z1382 u19 19) u28 28)⟩,⟨(R u44 Z2151 44),(R Z5648 u56 56),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2933 113),Z6116,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4332,Z7362,(R u12 Z522 12)⟩,⟨(R u29 Z1509 29),Z5410,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),(R Z5733 u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3052,(R Z6358 u28 28),Z3052,Z3052⟩⟩,⟨⟨(R Z932 u81 81),(R Z4647 u103 103),(R Z7699 u28 28),(R Z932 u81 81)⟩,⟨(R Z1762 u106 106),(R Z5488 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2551 113),Z5804,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u128 Z3313 128),Z6564,(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,Z6887,(R u65 Z71 65)⟩,⟨Z1202,Z5262,Z1202,Z1202⟩,⟨Z1969,Z5587,Z1969,Z1969⟩,⟨Z2776,(R Z5988 u28 28),Z2776,Z2776⟩⟩,⟨⟨(R u72 Z328 72),Z3861,Z7149,(R u72 Z328 72)⟩,⟨(R u83 Z1403 83),Z5349,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2235,Z5677,Z2235,Z2235⟩,⟨Z2979,Z6156,Z2979,Z2979⟩⟩,⟨⟨(R Z563 u76 76),Z4445,(R Z7517 u28 28),(R Z563 u76 76)⟩,⟨(R u29 Z1568 29),Z5432,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2397 45),(R Z5749 u56 56),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3105,Z6392,Z3105,Z3105⟩⟩,⟨⟨(R u83 (R Z988 u81 81) 83),(R Z4680 u56 56),Z7742,(R u83 (R Z988 u81 81) 83)⟩,⟨Z1818,Z5506,Z1818,Z1818⟩,⟨(R u113 Z2602 113),(R (R Z5822 u103 103) u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3337,Z6612,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3690,Z6950,(R u83 (R u65 Z128 65) 83)⟩,⟨(R u93 Z1299 93),(R Z5287 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1996,Z5612,Z1996,Z1996⟩,⟨(R Z2810 u56 56),Z6024,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3886,(R Z7238 u28 28),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1468 29),Z5376,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z5698 u56 56),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3009,Z6200,Z3009,Z3009⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4548,Z7544,(R (R Z747 u13 13) u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5456 u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2491 49),(R (R Z5770 u56 56) u106 106),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 Z3199 128),(R Z6482 u88 88),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z1041 u88 88),Z4732,Z7835,(R Z1041 u88 88)⟩,⟨Z1834,(R Z5528 u56 56),Z1834,Z1834⟩,⟨(R Z2654 u56 56),(R (R Z5839 u56 56) u106 106),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3425,Z6676,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,(R Z6768 u28 28),(R u65 Z24 65)⟩,⟨Z1114,Z5219,Z1114,Z1114⟩,⟨(R Z1870 u108 108),Z5557,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2678,Z5860,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z239 65),Z3767,Z7029,(R u65 Z239 65)⟩,⟨Z1351,(R Z5309 u56 56),Z1351,Z1351⟩,⟨Z2083,(R (R Z5634 u56 56) u106 106),Z2083,Z2083⟩,⟨Z2878,Z6082,Z2878,Z2878⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4265,Z7316,(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1497 93),(R Z5397 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),(R Z5721 u56 56),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,Z6258,Z3038,Z3038⟩⟩,⟨⟨Z908,Z4612,(R Z7661 u88 88),Z908⟩,⟨Z1733,Z5476,Z1733,Z1733⟩,⟨(R u49 Z2523 49),(R (R Z5792 u56 56) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u128 Z3301 128),Z6536,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,(R Z6835 u28 28),(R u1 Z44 1)⟩,⟨(R Z1169 u19 19),Z5247,(R Z1169 u19 19),(R Z1169 u19 19)⟩,⟨Z1945,Z5574,Z1945,Z1945⟩,⟨Z2754,Z5954,Z2754,Z2754⟩⟩,⟨⟨(R Z298 u78 78),Z3823,Z7093,(R Z298 u78 78)⟩,⟨(R Z1386 u19 19),Z5331,(R Z1386 u19 19),(R Z1386 u19 19)⟩,⟨(R u44 Z2191 44),(R Z5656 u106 106),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2946,(R Z6128 u28 28),Z2946,Z2946⟩⟩,⟨⟨Z538,Z4348,Z7390,Z538⟩,⟨(R u93 Z1531 93),(R Z5414 u56 56),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),(R Z5737 u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u44 Z3066 44),Z6366,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u83 Z968 83),(R Z4656 u106 106),(R Z7707 u28 28),(R u83 Z968 83)⟩,⟨Z1783,(R Z5492 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2555 113),Z5810,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3317,Z6580,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R Z6905 u88 88),(R u1 Z90 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5270 u106 106),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z1974,(R Z5594 u56 56),Z1974,Z1974⟩,⟨Z2780,Z5996,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z334 72),Z3874,(R Z7203 u88 88),(R u72 Z334 72)⟩,⟨Z1440,(R Z5359 u56 56),Z1440,Z1440⟩,⟨(R Z2239 u108 108),(R Z5682 u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2990,Z6164,Z2990,Z2990⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4511,Z7525,(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1582 93),Z5438,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2420 109),(R Z5753 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6452 u28 28) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1005,(R Z4696 u56 56),Z7771,Z1005⟩,⟨Z1822,(R Z5514 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2612 113),(R Z5826 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3353,Z6620,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3697,Z6956,(R Z164 u8 8)⟩,⟨Z1327,(R Z5293 u106 106),Z1327,Z1327⟩,⟨Z2030,Z5616,Z2030,Z2030⟩,⟨Z2822,Z6036,Z2822,Z2822⟩⟩,⟨⟨(R u1 Z408 1),Z4211,(R Z7243 u28 28),(R u1 Z408 1)⟩,⟨(R u29 Z1474 29),Z5380,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z5703 u56 56),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3018,Z6212,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z756 80),(R Z4559 u103 103),Z7562,(R u80 Z756 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5460 u56 56),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2496 49),Z5774,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3234 u64 64),(R Z6496 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),Z5197,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1838 44),(R Z5535 u106 106),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2662,(R (R Z5843 u56 56) u106 106),Z2662,Z2662⟩,⟨Z3452,Z6684,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3540,(R Z6795 u28 28),(R u65 Z30 65)⟩,⟨Z1128,Z5229,Z1128,Z1128⟩,⟨(R u45 Z1886 45),(R Z5561 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2693 49),(R Z5865 u56 56),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3793,Z7054,(R u14 Z256 14)⟩,⟨Z1355,Z5313,Z1355,Z1355⟩,⟨(R u109 Z2122 109),(R Z5639 u56 56),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2893,Z6090,Z2893,Z2893⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4284 u103 103),(R Z7341 u88 88),(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 Z1501 29),(R Z5401 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),(R (R Z5725 u103 103) u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3044,Z6270,Z3044,Z3044⟩⟩,⟨⟨Z923,(R Z4628 u103 103),(R Z7665 u88 88),Z923⟩,⟨Z1737,Z5480,Z1737,Z1737⟩,⟨(R u49 Z2527 49),(R Z5796 u106 106),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u128 Z3305 128),Z6548,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,Z6848,(R u65 Z63 65)⟩,⟨(R Z1173 u19 19),Z5252,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z1956,Z5579,Z1956,Z1956⟩,⟨Z2764,Z5962,Z2764,Z2764⟩⟩,⟨⟨Z317,Z3843,(R Z7119 u28 28),Z317⟩,⟨Z1392,Z5338,Z1392,Z1392⟩,⟨Z2203,Z5660,Z2203,Z2203⟩,⟨Z2959,Z6136,Z2959,Z2959⟩⟩,⟨⟨Z555,Z4360,(R Z7504 u88 88),Z555⟩,⟨(R u29 Z1554 29),Z5422,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),Z5741,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3083 128),Z6372,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u83 Z972 83),(R Z4661 u106 106),(R Z7718 u28 28),(R u83 Z972 83)⟩,⟨Z1788,Z5496,Z1788,Z1788⟩,⟨Z2574,Z5814,Z2574,Z2574⟩,⟨Z3321,Z6588,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,Z6918,(R u1 Z103 1)⟩,⟨Z1254,Z5276,Z1254,Z1254⟩,⟨Z1981,Z5602,Z1981,Z1981⟩,⟨Z2784,Z6008,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z380 72),Z3878,Z7207,(R u72 Z380 72)⟩,⟨Z1448,Z5367,Z1448,Z1448⟩,⟨(R u44 Z2245 44),(R Z5686 u103 103),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z2996 u106 106),(R Z6186 u88 88),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4528 u106 106),Z7533,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),(R Z5447 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5758,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6460 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u83 Z1019 83),Z4704,Z7783,(R u83 Z1019 83)⟩,⟨(R u44 Z1826 44),Z5518,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 (R u83 Z2616 83) 113),(R Z5831 u103 103),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3373,Z6656,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3729,(R Z6974 u88 88),(R u72 Z180 72)⟩,⟨Z1335,(R Z5297 u106 106),Z1335,Z1335⟩,⟨Z2041,(R Z5621 u56 56),Z2041,Z2041⟩,⟨Z2835,(R Z6054 u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z441 65),(R Z4225 u106 106),Z7257,(R u65 Z441 65)⟩,⟨(R u93 Z1485 93),Z5384,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2300 45),Z5708,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3023,Z6220,Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4565,(R (R Z7637 u28 28) u88 88),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5464,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2506 113),Z5778,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 Z3245 128),(R Z6504 u28 28),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5201 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,Z5540,Z1850,Z1850⟩,⟨Z2666,(R (R Z5847 u56 56) u106 106),Z2666,Z2666⟩,⟨Z3458,Z6696,Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40329 ok40329)
