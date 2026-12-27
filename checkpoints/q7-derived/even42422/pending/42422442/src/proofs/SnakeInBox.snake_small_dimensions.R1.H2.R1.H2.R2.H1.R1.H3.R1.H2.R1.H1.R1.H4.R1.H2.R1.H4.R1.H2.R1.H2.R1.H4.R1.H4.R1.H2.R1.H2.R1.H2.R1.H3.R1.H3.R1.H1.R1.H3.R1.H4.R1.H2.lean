import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s23491 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 7084360455804573614104) (lf 155659) (lf 155659)) (node (lf 61026049777679) (lf 1153049057083326472) (lf 61026049777679) (lf 61026049777679)) (lf 53332287348761) (lf 3244369)) (node (node (lf 1417355) (lf 6641611579735509680158) (lf 1417355) (lf 1417355)) (node (lf 9002857885867424645268) (lf 135251071254566) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16443580645) (lf 98966985670672)) (node (node (lf 100615985488007) (lf 8855401021365870575662) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548467) (lf 1153022670817132582) (lf 1548467) (lf 1548467)) (lf 16309182643) (lf 117658683621416)) (node (node (lf 29140078370853) (lf 2097307) (lf 29140078370853) (lf 29140078370853)) (lf 1153027620231151792) (lf 3162391) (lf 963857187447488528))) (node (node (node (lf 7158066364012550996100) (lf 6420178592157042720796) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959783715651726) (lf 140749300678670) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 6510321693) (lf 3375457)) (node (node (lf 11745353871) (lf 8855401012569777553438) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407757334) (lf 130854232637496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16577847527) (lf 810731500307120152)) (node (node (lf 48932092846103) (lf 8855401031261475225664) (lf 48932092846103) (lf 48932092846103)) (lf 4362575917) (lf 16577781943) (lf 819750800632234030)) (node (node (lf 30239724216359) (lf 101166881374235) (lf 30239724216359) (lf 30239724216359)) (lf 12027736550504384708614) (lf 3178789) (lf 963865983540641808))) (node (node (node (lf 4764803079) (lf 8264916049926136627228) (lf 4764803079) (lf 4764803079)) (node (lf 16308936883) (lf 101165136543766) (lf 16308936883) (lf 16308936883)) (lf 53332690018385) (lf 3457393)) (node (node (lf 10182836929063844724740) (lf 6641611587432091074604) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651826838) (lf 135255500439656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925227) (lf 878300893853155356)) (node (node (lf 101165338640520) (lf 1107970729612066824) (lf 101165338640520) (lf 101165338640520)) (lf 4362592311) (lf 140753999036600) (lf 1080963977066709046)) (node (node (lf 57728185999399) (lf 78074452492296) (lf 57728185999399) (lf 57728185999399)) (lf 15973531790) (lf 3457327) (lf 5829873772398985314328))) (node (node (node (lf 13356032135) (lf 7896071240443822080028) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337380) (lf 91270471270436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1990887) (lf 3539325)) (node (node (lf 30238650343447) (lf 8265105209906579554348) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719513) (lf 828752497295687716) (lf 106115288719513) (lf 106115288719513)) (lf 16175194343) (lf 783715955963707422)) (node (node (lf 10551960965571011592206) (lf 1441819) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 864796144030826654) (lf 141303352131776) (lf 810731499300257808)) (node (node (lf 8633859947400709554314) (lf 6125057697579801018376) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 48934106587159) (lf 3408193) (lf 810731499300388888)))) (node (node (node (node (lf 1204357) (lf 7084369463003828371480) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852366) (lf 8559964868217642598414) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 189122443157528) (lf 3424599)) (node (node (lf 1417373) (lf 8264925058224903012382) (lf 1417373) (lf 1417373)) (node (lf 65424767508531) (lf 13288996934) (lf 65424767508531) (lf 65424767508531)) (lf 16443547813) (lf 123156241842192)) (node (node (lf 6715326495144419672198) (lf 8265006135112823734324) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564851) (lf 1107986675215024184) (lf 1564851) (lf 1564851)) (lf 7852564533) (lf 131952334995496)) (node (node (lf 88253503491431971867082756) (lf 138000521789476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 581699) (lf 3375389) (lf 98959536488464))) (node (node (node (lf 2483200005) (lf 7895918118056491204636) (lf 2483200005) (lf 2483200005)) (node (lf 132504104607919) (lf 91269397528596) (lf 132504104607919) (lf 132504104607919)) (lf 794719) (lf 3490145)) (node (node (lf 149538950225934) (lf 1008900880973791272) (lf 149538950225934) (lf 149538950225934)) (node (lf 135802102669491) (lf 720964) (lf 135802102669491) (lf 135802102669491)) (lf 16577781927) (lf 1008889885857701912)) (node (node (lf 48932092846089) (lf 698140414741495816) (lf 48932092846089) (lf 48932092846089)) (lf 4094074909) (lf 16577896681) (lf 1008913530592428078)) (node (node (lf 88859811120685952352403462) (lf 17181925552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 15503909063) (lf 3211559) (lf 963869282075574288))) (node (node (node (lf 2617434119) (lf 7895990175650529263644) (lf 2617434119) (lf 2617434119)) (node (lf 1482805) (lf 17181098006) (lf 1482805) (lf 1482805)) (lf 1585320401323098192) (lf 3252619)) (node (node (lf 99516339626131) (lf 8264925065921484406828) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813353) (lf 135256305746036) (lf 31339772813353) (lf 31339772813353)) (lf 1925293) (lf 878307490923020316)) (node (node (lf 1286299) (lf 16845488142) (lf 1286299) (lf 1286299)) (lf 4228309039) (lf 25502318652) (lf 1008911876090257472)) (node (node (lf 57727112224777) (lf 82472499068936) (lf 57727112224777) (lf 57727112224777)) (lf 184725470445649) (lf 3506485) (lf 6715317487938654404632))) (node (node (node (lf 22541666230281) (lf 8855401011470265925660) (lf 22541666230281) (lf 22541666230281)) (node (lf 99517816152213) (lf 108862657576996) (lf 99517816152213) (lf 99517816152213)) (lf 1925315) (lf 3441023)) (node (node (lf 84023517546404981246148614) (lf 7084360467899201519662) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526453) (lf 1153022670682914852) (lf 12953526453) (lf 12953526453)) (lf 1080995317913796782) (lf 819744752982736926)) (node (node (lf 855771350710796430) (lf 16845832248) (lf 855771350710796430) (lf 855771350710796430)) (lf 1441187619047702584) (lf 3449251) (lf 1008889885857349648)) (node (node (lf 164929764409380) (lf 1153011673687425032) (lf 164929764409380) (lf 164929764409380)) (lf 65427317907479) (lf 3522881) (lf 6420241640352802766872)))) (node (node (node (node (lf 1204359) (lf 7896071238244798824472) (lf 1204359) (lf 1204359)) (node (lf 97318524477583) (lf 101164599672846) (lf 97318524477583) (lf 97318524477583)) (lf 12765570287955020955674) (lf 3277145)) (node (node (lf 25840603766799) (lf 7084369466302363254814) (lf 25840603766799) (lf 25840603766799)) (node (lf 30239992635415) (lf 15973351534) (lf 30239992635415) (lf 30239992635415)) (lf 7047274535) (lf 702645109250031640)) (node (node (lf 7896026205551489900678) (lf 8855446060660679245876) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466539) (lf 135251742343256) (lf 1466539) (lf 1466539)) (lf 2007269) (lf 864785697394393132)) (node (node (lf 99517413499013) (lf 1130534359360454692) (lf 99517413499013) (lf 99517413499013)) (lf 1728707) (lf 3490077) (lf 783720896249823248))) (node (node (node (lf 10000343173) (lf 810733698323644444) (lf 10000343173) (lf 10000343173)) (node (lf 1080969475564880044) (lf 127553281785876) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 778271) (lf 3228003)) (node (node (lf 14161191059) (lf 1080962874132037672) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 135253218738246) (lf 100617327796375) (lf 100617327796375)) (lf 62129454243881) (lf 711654507528044572)) (node (node (lf 84122774184073) (lf 747682759421771784) (lf 84122774184073) (lf 84122774184073)) (lf 499741) (lf 16577798329) (lf 1008905283517022260)) (node (node (lf 1035927981531652258) (lf 1130534360702631992) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1622152) (lf 3457321) (lf 1008906378532012048))) (node (node (node (lf 10134560903) (lf 7084360458003596869660) (lf 10134560903) (lf 10134560903)) (node (lf 29140480991253) (lf 8560027923010472411158) (lf 29140480991253) (lf 29140480991253)) (lf 942181) (lf 3187075)) (node (node (lf 10537345173) (lf 8855247897879028072492) (lf 10537345173) (lf 10537345173)) (node (lf 31339772715033) (lf 6789149506826970382372) (lf 31339772715033) (lf 31339772715033)) (lf 1876141) (lf 1008892084880957468)) (node (node (lf 1286173) (lf 10403102742) (lf 1286173) (lf 1286173)) (lf 516143) (lf 210014640652350) (lf 1008923970718318659)) (node (node (lf 10920940896786378440712) (lf 11812274184) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 1728659) (lf 3473719) (lf 8855139800492854706200))) (node (node (node (lf 10268778631) (lf 1008893184392364062) (lf 10268778631) (lf 10268778631)) (node (lf 134702591025317) (lf 130852890460196) (lf 134702591025317) (lf 134702591025317)) (lf 8929278100447367282850) (lf 83567380201488)) (node (node (lf 87421443301511) (lf 7084369475098456277038) (lf 87421443301511) (lf 87421443301511)) (node (lf 516157) (lf 9076843009546522525732) (lf 516157) (lf 516157)) (lf 17248952559) (lf 1008895937332641822)) (node (node (lf 8191210140077751713934) (lf 1269848) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115691389105) (lf 3178761) (lf 810733698323546128)) (node (node (lf 11879686315) (lf 8560036922513145774088) (lf 11879686315) (lf 11879686315)) (lf 103367511432038939215151126) (lf 3260741) (lf 8264916047727113371672)))) (node (node (node (node (lf 1335435) (lf 8855401009271242670104) (lf 1335435) (lf 1335435)) (node (lf 96218744414351) (lf 17181032462) (lf 96218744414351) (lf 96218744414351)) (lf 2056403) (lf 3391835)) (node (node (lf 11745222795) (lf 7896071241543333707806) (lf 11745222795) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 12348588088) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7986798631) (lf 774708756306296856)) (node (node (lf 31337759301653) (lf 8265105215404137693238) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056347) (lf 1153049060304551992) (lf 2056347) (lf 2056347)) (lf 7986667575) (lf 1008900885470511148)) (node (node (lf 1026915284114751620) (lf 1044926383417786406) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1459221259480481796) (lf 3440927) (lf 1008900880973791248))) (node (node (node (lf 11074183301) (lf 6420241642551826022428) (lf 11074183301) (lf 11074183301)) (node (lf 3691421747) (lf 9076536755975767752724) (lf 3691421747) (lf 3691421747)) (lf 1827031) (lf 3309929)) (node (node (lf 1220629) (lf 1008911876090232872) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 2097232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16175145191) (lf 783712101566103580)) (node (node (lf 828746454143238280) (lf 85221278679048) (lf 828746454143238280) (lf 828746454143238280)) (lf 12685058221) (lf 17248886969) (lf 963877534855512118)) (node (node (lf 31338833174565) (lf 127553751547992) (lf 31338833174565) (lf 31338833174565)) (lf 1900680) (lf 3457325) (lf 1080969471201902608))) (node (node (node (lf 11208351879) (lf 7084369465202851627036) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864357) (lf 96767090294806) (lf 64325255864357) (lf 64325255864357)) (lf 1990885) (lf 3416479)) (node (node (lf 10537312389) (lf 8855256905078282829868) (lf 10537312389) (lf 10537312389)) (node (lf 35737953443865) (lf 828759099465728036) (lf 35737953443865) (lf 35737953443865)) (lf 7584211047) (lf 1080971123422527516)) (node (node (lf 12684861589) (lf 11007123492) (lf 12684861589) (lf 12684861589)) (lf 12953575583) (lf 17248952545) (lf 702645106632753168)) (node (node (lf 11745468587) (lf 130851011411976) (lf 11745468587) (lf 11745468587)) (lf 1720468) (lf 3506491) (lf 7084261376612771282968))) (node (node (node (lf 5033287691) (lf 7084324430306089467934) (lf 5033287691) (lf 5033287691)) (node (lf 9002857885867424759972) (lf 11812519974) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7852564549) (lf 10939072528)) (node (node (lf 118207768879239) (lf 7896071250339426730030) (lf 118207768879239) (lf 118207768879239)) (node (lf 516123) (lf 1107982276497424422) (lf 516123) (lf 516123)) (lf 141303419314353) (lf 95668450738216)) (node (node (lf 1368227) (lf 16846274670) (lf 1368227) (lf 1368227)) (lf 141300197695665) (lf 3162383) (lf 1080949679992307728)) (node (node (lf 1450157) (lf 140749300629512) (lf 1450157) (lf 1450157)) (lf 1108007568553951382) (lf 3211591) (lf 7084333434206809341976))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7896017195049270280216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142112669538808283150) (lf 82472901722126) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 189122443157590) (lf 3293521)) (node (node (lf 11611119749) (lf 6715398556030482104350) (lf 11611119749) (lf 11611119749)) (node (lf 1499191) (lf 17181229094) (lf 1499191) (lf 1499191)) (lf 15638241445) (lf 100066497314832)) (node (node (lf 118208171532423) (lf 8855446057362144362542) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548459) (lf 1153049059096592422) (lf 1548459) (lf 1548459)) (lf 9224480056519836713138) (lf 123156241842216)) (node (node (lf 24741763391493) (lf 2097403) (lf 24741763391493) (lf 24741763391493)) (lf 1153027620231119024) (lf 3326231) (lf 1008893184392282128))) (node (node (node (lf 1089541) (lf 6641539521041959993372) (lf 1089541) (lf 1089541)) (node (lf 8781505959233624260750) (lf 1153022669206519822) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 761885) (lf 3408225)) (node (node (lf 783713206178758790) (lf 8855446048566051340318) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730988573316399126) (lf 134152767569976) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 16040911047) (lf 819738699561877528)) (node (node (lf 31337759285257) (lf 8855446067257749012544) (lf 31337759285257) (lf 31337759285257)) (lf 4362575901) (lf 16577650871) (lf 878307492130979886)) (node (node (lf 30239321546759) (lf 138001058758712) (lf 30239321546759) (lf 30239321546759)) (lf 1761479) (lf 3195173) (lf 1008901980485435408))) (node (node (node (lf 1543626759) (lf 6641611578635998052380) (lf 1543626759) (lf 1543626759)) (node (lf 12282388627) (lf 108861718052886) (lf 12282388627) (lf 12282388627)) (lf 1585320401457348696) (lf 3482023)) (node (node (lf 86321931657363) (lf 6715398563727063498796) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 17181769832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1958123) (lf 819744752848519196)) (node (node (lf 101165338624136) (lf 140747891343368) (lf 101165338624136) (lf 101165338624136)) (lf 4362592303) (lf 140753864818872) (lf 963875879145463872)) (node (node (lf 57727112241161) (lf 792711608869699592) (lf 57727112241161) (lf 57727112241161)) (lf 15973728398) (lf 3506479) (lf 6346382606463792283672))) (node (node (node (lf 1122313) (lf 8265006121918684200988) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 11812503588) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1892547) (lf 3359103)) (node (node (lf 47830836387863) (lf 8855401020266358947884) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526455) (lf 8560118002699601379364) (lf 12953526455) (lf 12953526455)) (lf 16175194287) (lf 878297595452440606)) (node (node (lf 10551960982613777399830) (lf 1441947) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1581121) (lf 3162371) (lf 819738698689216528)) (node (node (lf 1417261) (lf 6789140484234552836104) (lf 1417261) (lf 1417261)) (lf 65426915254343) (lf 3440961) (lf 963853888912687128)))) (node (node (node (node (lf 1335429) (lf 7896026202248525037592) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594819598) (lf 90169483231246) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 778333) (lf 3490135)) (node (node (lf 94568470102148) (lf 8855220868584682405918) (lf 94568470102148) (lf 94568470102148)) (node (lf 31339772698647) (lf 1441872) (lf 31339772698647) (lf 31339772698647)) (lf 7449944167) (lf 123151745310736)) (node (node (lf 7895918115861830975622) (lf 8855301945472603127860) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564843) (lf 140749837828152) (lf 1564843) (lf 1564843)) (lf 1675403390463279156) (lf 878297596391964716)) (node (node (lf 88255274378863047984037892) (lf 828752501791981604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 614467) (lf 3391773) (lf 117653515862032))) (node (node (node (lf 4630683653) (lf 8264852999531353325596) (lf 4630683653) (lf 4630683653)) (node (lf 132504104607917) (lf 11812372500) (lf 132504104607917) (lf 132504104607917)) (lf 6510338079) (lf 3514795)) (node (node (lf 1225023080250851336) (lf 864786790262095912) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 105015777091751) (lf 16509747268) (lf 105015777091751) (lf 105015777091751)) (lf 15503777959) (lf 1008913529116033048)) (node (node (lf 10330428896601853558792) (lf 10402988040) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 499765) (lf 16577896633) (lf 1080959579020197934)) (node (node (lf 100617059360903) (lf 138001058037816) (lf 100617059360903) (lf 100617059360903)) (lf 14430036103) (lf 3309863) (lf 1008905279020367888))) (node (node (node (lf 4764917767) (lf 8264925057125391384604) (lf 4764917767) (lf 4764917767)) (node (lf 31339638579237) (lf 6125057705276382412822) (lf 31339638579237) (lf 31339638579237)) (lf 1843422) (lf 3277175)) (node (node (lf 10537312403) (lf 7084360466799689891884) (lf 10537312403) (lf 10537312403)) (node (lf 31339772813337) (lf 17181868148) (lf 31339772813337) (lf 31339772813337)) (lf 1974501) (lf 963859940924637212)) (node (node (lf 1302683) (lf 738675560569667598) (lf 1302683) (lf 1302683)) (lf 4228309023) (lf 208914994659388) (lf 1008913531800387648)) (node (node (lf 57728185999369) (lf 6789077433839769534472) (lf 57728185999369) (lf 57728185999369)) (lf 184724396580880) (lf 3359031) (lf 7084252369413516525592))) (node (node (node (lf 9739988966106397196292) (lf 8855446047466539712540) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 134702322573477) (lf 11006509092) (lf 134702322573477) (lf 134702322573477)) (lf 1925283) (lf 3473791)) (node (node (lf 87421443301523) (lf 7896017207143898185774) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622745) (lf 1098968476817063972) (lf 12416622745) (lf 12416622745)) (lf 1974385) (lf 819741998096760862)) (node (node (lf 999886538786652302) (lf 557083) (lf 999886538786652302) (lf 999886538786652302)) (lf 175926223028284) (lf 3482023) (lf 1080947480969019408)) (node (node (lf 164930771066922) (lf 792724803009429512) (lf 164930771066922) (lf 164930771066922)) (lf 65426780905495) (lf 3547567) (lf 6641602569237720039448)))) (node (node (node (node (lf 1335431) (lf 8265006119719660945432) (lf 1335431) (lf 1335431)) (node (lf 131403519221927) (lf 108861181181966) (lf 131403519221927) (lf 131403519221927)) (lf 1827027) (lf 3293529)) (node (node (lf 9961448974183116652550) (lf 7896026205547059920926) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424633258023) (lf 16376004724) (lf 65424633258023) (lf 65424633258023)) (lf 7986864231) (lf 711652308504789016)) (node (node (lf 7896026205551422750854) (lf 7896071254737473241142) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466523) (lf 17181311064) (lf 1466523) (lf 1466523)) (lf 16443547829) (lf 878307491996762156)) (node (node (lf 125906229502117) (lf 140754334023716) (lf 125906229502117) (lf 125906229502117)) (lf 178127595151426) (lf 3522845) (lf 810742494416699408))) (node (node (node (lf 11074084997) (lf 864776894657396764) (lf 11074084997) (lf 11074084997)) (node (lf 131954281685166) (lf 135249863294996) (lf 131954281685166) (lf 131954281685166)) (lf 15101321431) (lf 3309923)) (node (node (lf 12013723795) (lf 963870381587218472) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 17181491270) (lf 135801968418983) (lf 135801968418983)) (lf 1621357445551800420) (lf 89620666974236)) (node (node (lf 101715094462613) (lf 138000521560072) (lf 101715094462613) (lf 101715094462613)) (lf 12953559221) (lf 17248985321) (lf 1008905279020490804)) (node (node (lf 1035923583015338118) (lf 140754334187576) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 15570878600) (lf 3375405) (lf 1080963973643681808))) (node (node (node (lf 11208302727) (lf 7896017197248293535772) (lf 11208302727) (lf 11208302727)) (node (lf 64324987412517) (lf 9076536757075279380502) (lf 64324987412517) (lf 64324987412517)) (lf 106994141370981130044981282) (lf 3219847)) (node (node (lf 99516071190661) (lf 7084369473998944649260) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542185) (lf 747687704002871332) (lf 35737953542185) (lf 35737953542185)) (lf 131957100675244) (lf 1008913529384468508)) (node (node (lf 10478164998020038606868) (lf 738675561106538518) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 516127) (lf 210014640521278) (lf 1008923977362178134)) (node (node (lf 10920940896786378424328) (lf 101164197019656) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 16309215443) (lf 3359035) (lf 6346391613663047041048))) (node (node (node (lf 10268778629) (lf 6420241643651337650206) (lf 10268778629) (lf 10268778629)) (node (lf 134702591025301) (lf 134151425392676) (lf 134702591025301) (lf 134702591025301)) (lf 7852597349) (lf 89620666875920)) (node (node (lf 100615985504407) (lf 7896026214343152943150) (lf 100615985504407) (lf 100615985504407)) (node (lf 499755) (lf 1153049058962374692) (lf 499755) (lf 499755)) (lf 16175194289) (lf 1008893184392585246)) (node (node (lf 303139) (lf 15570526312) (lf 303139) (lf 303139)) (lf 141300197744817) (lf 3211529) (lf 864776894657298448)) (node (node (lf 11879686309) (lf 1153012773199069192) (lf 11879686309) (lf 11879686309)) (lf 135804116066455) (lf 3293509) (lf 8855211858086892765208)))) (node (node (node (node (lf 1597579) (lf 8855446045267516456984) (lf 1597579) (lf 1597579)) (node (lf 131403384938639) (lf 828759097989333006) (lf 131403384938639) (lf 131403384938639)) (lf 1728667) (lf 3490139)) (node (node (lf 96217938911367) (lf 8265006123018195828766) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855654) (lf 108863999754296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6912794663) (lf 774702703288090648)) (node (node (lf 48929945346069) (lf 8855401025763917086774) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150015983770) (lf 1153052358839484472) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 13798700558169410289718) (lf 1008900880973979692)) (node (node (lf 1026919682161262724) (lf 1071947981182058534) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1630279) (lf 3473695) (lf 810743593928343568))) (node (node (node (lf 1006706695) (lf 6641602571436743295004) (lf 1006706695) (lf 1006706695)) (node (lf 7717953587) (lf 90170020102166) (lf 7717953587) (lf 7717953587)) (lf 14967038111) (lf 3285391)) (node (node (lf 29139004497941) (lf 1008923970718318632) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 15570108504) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16175145191) (lf 878297595318222876)) (node (node (lf 84122707067016) (lf 1044920334828765192) (lf 84122707067016) (lf 84122707067016)) (lf 12685058205) (lf 140753999134952) (lf 1008906383028650038)) (node (node (lf 22542605918217) (lf 1108013062084804712) (lf 22542605918217) (lf 22542605918217)) (lf 16040648847) (lf 3506477) (lf 1008923970718318608))) (node (node (node (lf 13355835527) (lf 7896026204447548293148) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864341) (lf 1071953478404653078) (lf 64325255864341) (lf 64325255864341)) (lf 1876163) (lf 3441021)) (node (node (lf 12147990677) (lf 7896071249239915102252) (lf 12147990677) (lf 12147990677)) (node (lf 106115288719541) (lf 1044931881579905060) (lf 106115288719541) (lf 106115288719541)) (lf 7584210991) (lf 89620801191966)) (node (node (lf 103364630364308) (lf 16845668388) (lf 103364630364308) (lf 103364630364308)) (lf 12819292335) (lf 17248952513) (lf 711652306021711888)) (node (node (lf 11611234443) (lf 134149546344456) (lf 11611234443) (lf 11611234443)) (lf 16376283284) (lf 3522875) (lf 7895918115857467949080))) (node (node (node (lf 1171595) (lf 7895981169550786134046) (lf 1171595) (lf 1171595)) (node (lf 9002857885867424759956) (lf 101166210285606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7852564517) (lf 94568939094032)) (node (node (lf 118209782161559) (lf 8265006131814288850990) (lf 118209782161559) (lf 118209782161559)) (node (lf 417835) (lf 140749300875302) (lf 417835) (lf 417835)) (lf 1153054011731804336) (lf 98966985670696)) (node (node (lf 1400995) (lf 16846323828) (lf 1400995) (lf 1400995)) (lf 869299194305118384) (lf 3408145) (lf 783713199668314128)) (node (node (lf 1417381) (lf 828737104132898824) (lf 1417381) (lf 1417381)) (lf 1108003719927611542) (lf 3260743) (lf 7895990173451506008088))))) (node (node (node (node (node (lf 1106053) (lf 8264952076524132401176) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594852390) (lf 792716007318929422) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1549291054346977304) (lf 3359063)) (node (node (lf 1286277) (lf 7084333437505344225310) (lf 1286277) (lf 1286277)) (node (lf 31339772796967) (lf 12349472824) (lf 31339772796967) (lf 31339772796967)) (lf 2007269) (lf 105564055535632)) (node (node (lf 118209782210711) (lf 8264961099116549947444) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548443) (lf 1153052357631524902) (lf 1548443) (lf 1548443)) (lf 2007157) (lf 123151745310760)) (node (node (lf 55528357437477) (lf 747687708499165220) (lf 55528357437477) (lf 55528357437477)) (lf 1153027620096901296) (lf 3408153) (lf 1080950779503951888))) (node (node (node (lf 2483101701) (lf 6715326497336932417564) (lf 2483101701) (lf 2483101701)) (node (lf 106114751783085) (lf 1153049057485979662) (lf 106114751783085) (lf 106114751783085)) (lf 1826911) (lf 3440993)) (node (node (lf 44531361898505) (lf 810742494416699432) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107957927) (lf 135252279214136) (lf 101717107957927) (lf 101717107957927)) (lf 16040911015) (lf 864774695835664408)) (node (node (lf 48929945329673) (lf 8855446079352376918102) (lf 48929945329673) (lf 48929945329673)) (lf 532541) (lf 1112522164304265398) (lf 963865988708352046)) (node (node (lf 56628540153895) (lf 135251742343195) (lf 56628540153895) (lf 56628540153895)) (lf 1892551) (lf 3309861) (lf 819754091852234768))) (node (node (node (lf 2617368583) (lf 6715398554930970476572) (lf 2617368583) (lf 2617368583)) (node (lf 16308953267) (lf 10067050518) (lf 16308953267) (lf 16308953267)) (lf 1585320401457348688) (lf 3195253)) (node (node (lf 99516071190675) (lf 7084333445201925619756) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 135255903092846) (lf 1515577) (lf 1515577)) (lf 1974507) (lf 819740898585133084)) (node (node (lf 237595) (lf 140754333794312) (lf 237595) (lf 237595)) (lf 4362592287) (lf 2056435) (lf 1008911876090232867)) (node (node (lf 31338833158153) (lf 1152999579059339272) (lf 31338833158153) (lf 31338833158153)) (lf 130856783495310) (lf 3375413) (lf 6420169582758764707864))) (node (node (node (lf 13745036271623) (lf 8855301932278463594524) (lf 13745036271623) (lf 13745036271623)) (node (lf 101716973740197) (lf 101166076067876) (lf 101716973740197) (lf 101716973740197)) (lf 1892515) (lf 3383707)) (node (node (lf 47832447000599) (lf 8855446056262632734764) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639129) (lf 9002839860469435924516) (lf 12416639129) (lf 12416639129)) (lf 16040943791) (lf 810737553727979550)) (node (node (lf 10551960982613777399822) (lf 2056368) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1441187619047702584) (lf 3187075) (lf 864774695634010128)) (node (node (lf 1351112876580225060) (lf 738665111585325064) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 48934106488855) (lf 3473729) (lf 1008889885857480728)))) (node (node (node (node (lf 1597573) (lf 8264961083723387158552) (lf 1597573) (lf 1597573)) (node (lf 97318524510375) (lf 91268994875406) (lf 97318524510375) (lf 97318524510375)) (lf 761939) (lf 3178841)) (node (node (lf 1171471) (lf 8264952079822667284510) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 1441880) (lf 65424767508519) (lf 65424767508519)) (lf 7986815079) (lf 123158389325840)) (node (node (lf 7896026205551489900690) (lf 8265105214304626065460) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564827) (lf 108863463030854) (lf 1564827) (lf 1564827)) (lf 2007283) (lf 810742501865848876)) (node (node (lf 88255274414891845003001860) (lf 1044925283906158628) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 680003) (lf 3440925) (lf 123151745089552))) (node (node (node (lf 4630814725) (lf 8855148809891132719132) (lf 4630814725) (lf 4630814725)) (node (lf 105564995961004) (lf 101165002326036) (lf 105564995961004) (lf 105564995961004)) (lf 778327) (lf 3539297)) (node (node (lf 1543675923) (lf 1008901980485435432) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 2097220) (lf 101717107859607) (lf 101717107859607)) (lf 9076870068535266164902) (lf 1080947480969371672)) (node (node (lf 10330573011789929414664) (lf 16845438984) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 4094009373) (lf 17249001705) (lf 819754099167117364)) (node (node (lf 127005875364007) (lf 1044936279022436408) (lf 127005875364007) (lf 127005875364007)) (lf 15637995657) (lf 3326247) (lf 1080962874132037648))) (node (node (node (lf 4765048839) (lf 8855220867485170778140) (lf 4765048839) (lf 4765048839)) (node (lf 31339638579221) (lf 6789140491931134230550) (lf 31339638579221) (lf 31339638579221)) (lf 17181712606) (lf 3309943)) (node (node (lf 86321931657349) (lf 7896017206044386557996) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558569) (lf 17181884534) (lf 35737953558569) (lf 35737953558569)) (lf 16175112365) (lf 963856087936163868)) (node (node (lf 1269907) (lf 1044920335231418382) (lf 1269907) (lf 1269907)) (lf 516151) (lf 25502122044) (lf 1080969474624847936)) (node (node (lf 10920724715757726105608) (lf 90169080578056) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1761491) (lf 3408183) (lf 7895909108658213191704))) (node (node (node (lf 9740061023700435124228) (lf 783713199668396062) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103916265447589) (lf 11006574628) (lf 103916265447589) (lf 103916265447589)) (lf 1990851) (lf 3506559)) (node (node (lf 100615582834835) (lf 8264952088618760306734) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526425) (lf 1107975676206022692) (lf 12953526425) (lf 12953526425)) (lf 62129856913489) (lf 864777994370547742)) (node (node (lf 999903581552459926) (lf 1269828) (lf 999903581552459926) (lf 999903581552459926)) (lf 175926223028280) (lf 3514795) (lf 711654505045000208)) (node (node (lf 164930771066916) (lf 6789149491433807593480) (lf 164930771066916) (lf 164930771066916)) (lf 103367511432038939215151174) (lf 3178821) (lf 6715389545532692463640)))) (node (node (node (node (lf 1597575) (lf 8855301930079440338968) (lf 1597575) (lf 1597575)) (node (lf 131404458762415) (lf 127552879132686) (lf 131404458762415) (lf 131404458762415)) (lf 2056415) (lf 3342681)) (node (node (lf 96217938911371) (lf 8264961087021922041886) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633258007) (lf 16510222454) (lf 65424633258007) (lf 65424633258007)) (lf 7449927751) (lf 89620398538776)) (node (node (lf 1253401) (lf 8265006136212335362102) (lf 1253401) (lf 1253401)) (node (lf 2056371) (lf 1108016362028974190) (lf 2056371) (lf 2056371)) (lf 2007221) (lf 963864889196724268)) (node (node (lf 810742502000967812) (lf 138000521805862) (lf 810742502000967812) (lf 810742502000967812)) (lf 178125514752004) (lf 3359007) (lf 864785690750451728))) (node (node (node (lf 1220741) (lf 963856087935942684) (lf 1220741) (lf 1220741)) (node (lf 131954281685164) (lf 17181081620) (lf 131954281685164) (lf 131954281685164)) (lf 1843423) (lf 3178857)) (node (node (lf 14161207443) (lf 1008906378532012072) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 720976) (lf 105015642742935) (lf 105015642742935)) (lf 13282160193960349040680) (lf 107212853018652)) (node (node (lf 101715094462601) (lf 828747552714588168) (lf 101715094462601) (lf 101715094462601)) (lf 12953559213) (lf 17248985273) (lf 1008913530995081268)) (node (node (lf 1035927981061849222) (lf 1044943975603830854) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 15570878600) (lf 3391789) (lf 963875879145439248))) (node (node (node (lf 13355786375) (lf 8264952078723155656732) (lf 13355786375) (lf 13355786375)) (node (lf 33538930286629) (lf 792724803948953622) (lf 33538930286629) (lf 33538930286629)) (lf 1892581) (lf 3375485)) (node (node (lf 10268876933) (lf 7896026213243641315372) (lf 10268876933) (lf 10268876933)) (node (lf 35737953542169) (lf 8560036937906308562980) (lf 35737953542169) (lf 35737953542169)) (lf 1957999) (lf 1080953531236483100)) (node (node (lf 1279072875734867994) (lf 1044920335768289302) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 12953575607) (lf 210014103650366) (lf 1080987066810892384)) (node (node (lf 1400875) (lf 9127526408) (lf 1400875) (lf 1400875)) (lf 14430134419) (lf 3391803) (lf 6420178589958019465240))) (node (node (node (lf 83572078723204) (lf 6641602572536254922782) (lf 83572078723204) (lf 83572078723204)) (node (lf 134702322458773) (lf 135250937036836) (lf 134702322458773) (lf 134702322458773)) (lf 7047258181) (lf 85766403489808)) (node (node (lf 118208171548823) (lf 8264961095818015064110) (lf 118208171548823) (lf 118208171548823)) (node (lf 516147) (lf 828759099599945766) (lf 516147) (lf 516147)) (lf 16175145137) (lf 1080953531370700830)) (node (node (lf 319523) (lf 16846225512) (lf 319523) (lf 319523)) (lf 106115557171377) (lf 3293449) (lf 963856087935844368)) (node (node (lf 11879686309) (lf 828759097586679816) (lf 11879686309) (lf 11879686309)) (lf 1108007568553951430) (lf 3342661) (lf 6641611576436974796824)))) (node (node (node (node (lf 1335443) (lf 711654505716105244) (lf 1335443) (lf 1335443)) (node (lf 7010555477762724118670) (lf 1044931880103510030) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 137453853360282) (lf 3539291)) (node (node (lf 10671480967) (lf 8855301933377975222302) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407855638) (lf 12348751928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16040927463) (lf 783715955561054232)) (node (node (lf 31337759301641) (lf 8855446061760190873654) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 1153056760509939822) (lf 1548349) (lf 1548349)) (lf 16577880279) (lf 1008913530458210348)) (node (node (lf 8412526040113556504708) (lf 1130534359494672422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1468220762288046086) (lf 3490079) (lf 819750793317302288))) (node (node (node (lf 1543577607) (lf 7084324429206577840156) (lf 1543577607) (lf 1543577607)) (node (lf 12282405043) (lf 91269531746326) (lf 12282405043) (lf 12282405043)) (lf 1826975) (lf 3375473)) (node (node (lf 29139004465157) (lf 1080981565829988392) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925142) (lf 16509747288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16175145189) (lf 810737553593761820)) (node (node (lf 101165338640532) (lf 1071941932593037320) (lf 101165338640532) (lf 101165338640532)) (lf 12684992669) (lf 1153056760913526968) (lf 1008906378532118582)) (node (node (lf 57727112241189) (lf 140754334580840) (lf 57727112241189) (lf 57727112241189)) (lf 15973728454) (lf 3359023) (lf 1080981565829988368))) (node (node (node (lf 11208417415) (lf 8264961085922410414108) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 1107982275423682582) (lf 64324987297813) (lf 64324987297813)) (lf 1876131) (lf 3473789)) (node (node (lf 6641530511650192507012) (lf 8265006130714777223212) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107974297) (lf 140749300858916) (lf 101717107974297) (lf 101717107974297)) (lf 7449960495) (lf 774708756708950046)) (node (node (lf 1302559) (lf 11141341222) (lf 1302559) (lf 1302559)) (lf 12819292319) (lf 17248821441) (lf 774702701744422928)) (node (node (lf 15772000427) (lf 135249057988616) (lf 15772000427) (lf 15772000427)) (lf 1998996) (lf 3350935) (lf 8264852997332330070040))) (node (node (node (lf 11476787339) (lf 8264916051025648255006) (lf 11476787339) (lf 11476787339)) (node (lf 9002839869819446395028) (lf 11140792358) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6778560549) (lf 107213926793232)) (node (node (lf 100615985488019) (lf 8855301942174068244526) (lf 100615985488019) (lf 100615985488019)) (node (lf 11584834534455200006170) (lf 828753596807315494) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 7986913395) (lf 100066497314856)) (node (node (lf 1466531) (lf 16510050422) (lf 1466531) (lf 1466531)) (lf 9445602264933595545776) (lf 3457297) (lf 810734797835190288)) (node (node (lf 1433647) (lf 8560117987306438590472) (lf 1433647) (lf 1433647)) (lf 1108007568553853078) (lf 3293511) (lf 8264925054926368129048))))) (node (node (node (node (node (lf 1138821) (lf 8855247886883911794712) (lf 1138821) (lf 1138821)) (node (lf 11142328842320922066958) (lf 6789077437138304417806) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 189121973370904) (lf 3408215)) (node (node (lf 1417349) (lf 7895990176750040891422) (lf 1417349) (lf 1417349)) (node (lf 31339772796951) (lf 1441860) (lf 31339772796951) (lf 31339772796951)) (lf 1876133) (lf 123151745048592)) (node (node (lf 118209782145159) (lf 7896071253637961613364) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056381) (lf 1044936280431722552) (lf 2056381) (lf 2056381)) (lf 7852679221) (lf 123158389325864)) (node (node (lf 55528894341157) (lf 1130494776941264932) (lf 55528894341157) (lf 55528894341157)) (lf 565315) (lf 3424537) (lf 95660598951952))) (node (node (node (lf 4630585349) (lf 7084261378811794538524) (lf 4630585349) (lf 4630585349)) (node (lf 132503030849709) (lf 90169885884436) (lf 132503030849709) (lf 132503030849709)) (lf 6510338135) (lf 3473761)) (node (node (lf 149534722342920) (lf 963864884028997672) (lf 149534722342920) (lf 149534722342920)) (node (lf 101717107957911) (lf 17181376568) (lf 101717107957911) (lf 101717107957911)) (lf 16577781959) (lf 1008895936929988632)) (node (node (lf 48932092846101) (lf 698139315229851656) (lf 48932092846101) (lf 48932092846101)) (lf 4094074925) (lf 17249001717) (lf 1008901984982138926)) (node (node (lf 88859811120682653817520134) (lf 17181311003) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1630343) (lf 3162407) (lf 864790088797028368))) (node (node (node (lf 4764852231) (lf 7084333436405832597532) (lf 4764852231) (lf 4764852231)) (node (lf 8929043885775664726162) (lf 135249997512726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1585320401457315920) (lf 3277173)) (node (node (lf 10268876947) (lf 7895990184446622285868) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558581) (lf 17181818990) (lf 35737953558581) (lf 35737953558581)) (lf 16175161517) (lf 864776894858919964)) (node (node (lf 253979) (lf 10403037198) (lf 253979) (lf 253979)) (lf 532543) (lf 2056427) (lf 1008911880586788928)) (node (node (lf 57728185999397) (lf 81372987424776) (lf 57728185999397) (lf 57728185999397)) (lf 62128917192721) (lf 3424565) (lf 6641530511643681980440))) (node (node (node (lf 13745036271621) (lf 8265105201110486532124) (lf 13745036271621) (lf 13745036271621)) (node (lf 101716973740181) (lf 11006410788) (lf 101716973740181) (lf 101716973740181)) (lf 1990891) (lf 3408255)) (node (node (lf 47832447049751) (lf 6715425586424339398702) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288703129) (lf 9076626836764408348708) (lf 106115288703129) (lf 106115288703129)) (lf 16040911023) (lf 810734798842003486)) (node (node (lf 86441664369572064459407374) (lf 12349300792) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1441187619047702584) (lf 3285391) (lf 963853888912556048)) (node (node (lf 1351112876580225060) (lf 8560027915313891016712) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 65426915254295) (lf 3506497) (lf 1080947480969150488)))) (node (node (node (node (lf 1138823) (lf 8855256894083166552088) (lf 1138823) (lf 1138823)) (node (lf 105015240155303) (lf 11812323342) (lf 105015240155303) (lf 105015240155303)) (lf 761883) (lf 3211609)) (node (node (lf 17043571204107) (lf 8855247890182446678046) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424767508503) (lf 15570698344) (lf 65424767508503) (lf 65424767508503)) (lf 7047274567) (lf 131952334995472)) (node (node (lf 7896026202252887867526) (lf 8855401024664405458996) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056383) (lf 11811881040) (lf 2056383) (lf 2056383)) (lf 16443662517) (lf 819749701120606252)) (node (node (lf 88255274414894044026257412) (lf 1071946881670430756) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1630403) (lf 3473693) (lf 131948911853584))) (node (node (node (lf 1122437) (lf 783712100156768284) (lf 1122437) (lf 1122437)) (node (lf 131953275027628) (lf 9932832788) (lf 131953275027628) (lf 131953275027628)) (lf 6376054815) (lf 3162467)) (node (node (lf 10134659219) (lf 1008905279020367912) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 13288276038) (lf 135802102669479) (lf 135802102669479)) (lf 1908841) (lf 734173611149213724)) (node (node (lf 10330573028832560988180) (lf 738675560167014408) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 499757) (lf 17249001657) (lf 963869287243235380)) (node (node (lf 819750800901554310) (lf 1071957876786708536) (lf 819750800901554310) (lf 819750800901554310)) (lf 1900742) (lf 3424553) (lf 963870381587218448))) (node (node (node (lf 9597689991) (lf 6715425576528734748700) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864371) (lf 738672806824542230) (lf 64325255864371) (lf 64325255864371)) (lf 17181712606) (lf 3449251)) (node (node (lf 99516339658901) (lf 8264952087519248678956) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558553) (lf 792724804888477732) (lf 35737953558553) (lf 35737953558553)) (lf 1974445) (lf 1008895937198424092)) (node (node (lf 1269899) (lf 10403086356) (lf 1269899) (lf 1269899)) (lf 4228243487) (lf 208914994659388) (lf 1008923970718318627)) (node (node (lf 10920940888539839889416) (lf 91268592222216) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1990867) (lf 3424567) (lf 8264843990133075312664))) (node (node (node (lf 9740061028098481635332) (lf 963857187447570462) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716973625493) (lf 127554355527716) (lf 101716973625493) (lf 101716973625493)) (lf 1990819) (lf 3539327)) (node (node (lf 118207768879251) (lf 8855247898978539700270) (lf 118207768879251) (lf 118207768879251)) (node (lf 864792845495992472) (lf 140748494766116) (lf 864792845495992472) (lf 864792845495992472)) (lf 202317723713640) (lf 963857187447791646)) (node (node (lf 999903581552459918) (lf 13288824902) (lf 999903581552459918) (lf 999903581552459918)) (lf 175926223011896) (lf 3547567) (lf 783712100156669968)) (node (node (lf 97318390292645) (lf 747672310840082440) (lf 97318390292645) (lf 97318390292645)) (lf 103366625961301253300994070) (lf 3195205) (lf 7895981166252251250712)))) (node (node (node (node (lf 1204363) (lf 8265105198911463276568) (lf 1204363) (lf 1204363)) (node (lf 131403519221903) (lf 135249460641806) (lf 131403519221903) (lf 131403519221903)) (lf 1826971) (lf 3359067)) (node (node (lf 10671480971) (lf 8855256897381701435422) (lf 10671480971) (lf 10671480971)) (node (lf 65424633159703) (lf 2097328) (lf 65424633159703) (lf 65424633159703)) (lf 7986798663) (lf 83567380332568)) (node (node (lf 13745439023113) (lf 8855301946572114755638) (lf 13745439023113) (lf 13745439023113)) (node (lf 1400987) (lf 140753461706862) (lf 1400987) (lf 1400987)) (lf 2023543) (lf 963864884029186092)) (node (node (lf 1026919682631049378) (lf 828753601303609382) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1459221259480481796) (lf 3408159) (lf 963864884028997648))) (node (node (node (lf 1351813) (lf 1008892084880736284) (lf 1351813) (lf 1351813)) (node (lf 1466419) (lf 6789140490831622602772) (lf 1466419) (lf 1466419)) (lf 15101321375) (lf 3211625)) (node (node (lf 7748434236364146507923) (lf 963875879145439272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 16509747280) (lf 135801968320663) (lf 135801968320663)) (lf 1621353597059760168) (lf 878296495806578716)) (node (node (lf 101715094446217) (lf 85221278515208) (lf 101715094446217) (lf 101715094446217)) (lf 12953559197) (lf 16443580601) (lf 963870386754863158)) (node (node (lf 8486322024707295297670) (lf 127553751547984) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15570878600) (lf 3440941) (lf 1008911876090232848))) (node (node (node (lf 10134610055) (lf 8855247889082935050268) (lf 10134610055) (lf 10134610055)) (node (lf 31339638464533) (lf 828759098526203926) (lf 31339638464533) (lf 31339638464533)) (lf 1925349) (lf 3391869)) (node (node (lf 12147957909) (lf 8264961094718503436332) (lf 12147957909) (lf 12147957909)) (node (lf 31339638497305) (lf 1153012775078117412) (lf 31339638497305) (lf 31339638497305)) (lf 7584211051) (lf 1080949679992627228)) (node (node (lf 10478164998020038606868) (lf 11006148635) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 12953575599) (lf 1720439936224313406) (lf 1080987068958376032)) (node (node (lf 3154485291) (lf 127552476479496) (lf 3154485291) (lf 3154485291)) (lf 1999058) (lf 3473723) (lf 6641539518842936737816))) (node (node (node (lf 1138699) (lf 6715389548831227346974) (lf 1138699) (lf 1138699)) (node (lf 6936804533563976614036) (lf 17181212708) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7047258149) (lf 107212852920336)) (node (node (lf 100615582834823) (lf 8855256906177794457646) (lf 100615582834823) (lf 100615582834823)) (node (lf 516139) (lf 1044931881714122790) (lf 516139) (lf 516139)) (lf 17248952497) (lf 94568939094056)) (node (node (lf 1351843) (lf 15973179502) (lf 1351843) (lf 1351843)) (lf 141300197728433) (lf 3326217) (lf 1008892084880637968)) (node (node (lf 12685025453) (lf 1044931879700856840) (lf 12685025453) (lf 12685025453)) (lf 999917328870719638) (lf 3162439) (lf 6715398552731947221016)))) (node (node (node (node (lf 1597587) (lf 6346391615862070296604) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715651750) (lf 1107982274886811662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 794717) (lf 3318163)) (node (node (lf 11745222791) (lf 8265105202209998159902) (lf 11745222791) (lf 11745222791)) (node (lf 93696104703966975552176150) (lf 127555697705016) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15638257831) (lf 810737553325326360)) (node (node (lf 48929945346057) (lf 8265105220901695832128) (lf 48929945346057) (lf 48929945346057)) (lf 4362575925) (lf 16577880247) (lf 1080958479508570156)) (node (node (lf 1368103) (lf 140754334040102) (lf 1368103) (lf 1368103)) (lf 1468229558381068294) (lf 3522847) (lf 864786790262095888))) (node (node (node (lf 2617319431) (lf 7895981168451274506268) (lf 2617319431) (lf 2617319431)) (node (lf 12148170899) (lf 11812388886) (lf 12148170899) (lf 12148170899)) (lf 1843297) (lf 3408241)) (node (node (lf 10182728842672787832836) (lf 1080987063388209192) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076626847213796245654) (lf 2097240) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1974505) (lf 810733699330375708)) (node (node (lf 828746454143238280) (lf 1098963530357309448) (lf 828746454143238280) (lf 828746454143238280)) (lf 1564735) (lf 135256306679992) (lf 1008913531129298998)) (node (node (lf 31338833174537) (lf 5534662808028219293704) (lf 31338833174537) (lf 31338833174537)) (lf 14899789966) (lf 3440943) (lf 1080987063388209168))) (node (node (node (lf 13355901063) (lf 8855256896282189807644) (lf 13355901063) (lf 13355901063)) (node (lf 93089501971846011145191444) (lf 1153022669743390742) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1925351) (lf 3506557)) (node (node (lf 1237015) (lf 8855301941074556616748) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 828752495953510436) (lf 12416639157) (lf 12416639157)) (lf 7449927727) (lf 878296495940796446)) (node (node (lf 10551816850382935736334) (lf 16845684774) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 12819226783) (lf 141303419248833) (lf 783709901133381648)) (node (node (lf 15772016811) (lf 17180983304) (lf 15772016811) (lf 15772016811)) (lf 1761367) (lf 3375425) (lf 8855148807692109463576))) (node (node (node (lf 1286283) (lf 8855211861385427648542) (lf 1286283) (lf 1286283)) (node (lf 9002857884217955877012) (lf 127554489745446) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1908965) (lf 95668450738192)) (node (node (lf 118208171532435) (lf 8265105211006091182126) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564861) (lf 8560118003799113007142) (lf 1564861) (lf 1564861)) (lf 16577880275) (lf 105564055535656)) (node (node (lf 1351717) (lf 16846340214) (lf 1351717) (lf 1351717)) (lf 1153027620231151800) (lf 3277077) (lf 864777994168942608)) (node (node (lf 61026049810471) (lf 1153022668803866632) (lf 61026049810471) (lf 61026049810471)) (lf 9076798001593970114710) (lf 3342663) (lf 8855220865286147522584))))))
set_option maxRecDepth 524288 in
private def p23491 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbf2001c5630005011e0238c1c979f05e45e74bdd8a8a2f725e9c04d17a52eee0a58bba97570d5c5d54b9f80b22e7a05bc14d016d140e2a2850283c305ec0f041b182f206c20cec1770339066e0bb819a832f05dc0cb419982ee0662123c17d048d06560bb819482d7052c0b54171829605c20b4c14b02d12d161988b44856f017415b4ba580ba2e92610c05918412df60308b7c98770c4418582ba987303ac0104c37895e14fa0d3c49102ea2e440d34c35817204f2619c02b073130c606e801701152d461ad8b508b23164417e862b0bb116b62ee85ac981f07046074c2f854a0c6a616c02b177a2f665b78398979b07045ec8b91979a12da15bc179056e2e420dac43d077906ce0bc81b503660a945cb409382f2024a1ccc38708ea0e62615cb5906c92de61c48b78985307e411a4c2382ea069a607c1750922308a157c179055d026604c802096f30f941d042af855a2de2049c4a9055d00060008092976310a45d84c0d88f2142a2bcc6510af101de03b80928ba719942e982fc818302b408d802b018109fe19c827e8ca701ac326c5770bba17fc1cec389073911461c3812708a118561c384508c27013430a8c0e8c1f05e45bc45ef8a460afa228c02b080e183c30986530c3e17bc326839908a2146a30acc0d0b59160e05680e9080e160c2ee8614984f148c1fd4c178bde194c0268c16984b00ac056839901d217b42c0c6510b01308e14581a697b305d45ec4c2184222e8260fc46308ca008260ec495073d306e0208496983305e40da4c178bf22f4a5ecc49917b10abe15781b4982b162c2cb4c1383be0c6a608c02707f9303e0ba849b034d2e9624f8ba4981b17742ff8bd2892f0e2424b83e30741302e1098ba08c7313f428d41f78c7212da0f8c1f703e20c6a233c46709d10ff61c3847907310fee1fd841307f915d624b83eb07410b0630f8574857f0afc18482c098130024002810885030014085427d85020c0413e4c07828e10a41a98553165e058a602c43907460fd25bcc06116f128be21a844e91970c9419788ca822304445168125153904460918129145d043608880110219300e6018c0514de071454f4c058392072c5324c0393ae274c0e389cc98032b2c53b825d1469276e4e389db04ba27325ffc177006e06525fec34508562ed25fdc0af01b92fe60f58bf78cba16e632185b897eb01ec0454bf3812e00825f8c35b05712fbe057810a88af115422b84e8967b2cf41044bed81b609ea5f5c07b01452fa621c841c816b052c05a841c97cf032c1b74bb386ae2eca2edc66f05fa17ac2ed4be5853a2f8e33485cf8c9e173a0b7c35f02dd2f861ab84e897bf10dc2254bdd879e140a322c6370ca619125edc17b03b600825ecc28d034d2f5e1ab837a97ab004c2384bd389360e7e1c4839e842b085427446478c76191a5e8c179094a11c25e7c4a500a606ca03ec04f00f9168e2d186530ae52f362d386348c07187c3014bcb83b2087227fc4710a8a13fc20e4bc986460da25e3c3250a910e5e1c38396978b16842fbc6510bed2f0e5318a8f037a29e20c5c17303151d8e3b3876301ce1d6a5e0c32b0a912efe21a844a977b11d425b407d83b201f40514bbb81ea10ec0b84b4386ba2d0a5dacbb508852ee60a3834b01c2058a308c3430c212ede2228bb586d6179e314862b0bcd05b60a5816c976707641128220870b05dc019848904e2066a1c1c38505fe0e0a5d8c445175f15545d6c6630c412eae1128b608b0f193c2c34ba982f206ca5d2c17917492e9e0bc84ab03652e9615681b497470f341fc4ba182f2127c0d94b9f80fa08640514b9d8a2a14fa5cdc23d05751846192836a8acf159c3088406835f05e40d745f38c3e17ca5ccc6530b452e5e107820d06352e2631d86108adf167c222856f0c5916565c48594972b13541104b938c4211125c8c4a9036906de0bc81b6816702cc0844b8f815e04225c6c0a104412e2e19e815a971319943104b8781b2032c0104b85818e03540104b8381422e060ec822096ff182c222416f887a052c050816e96fb05e425581b68aff18ec2bf4b7b8ca617ba5bcc4ab03691816332860496ef162c31145b58cb216d2305c6570c451826315860a8ad315a43044b758be6187c2d24b73880e17bc329860e96e3171c327858c96df17bc329863696db130c269465b8b8e193c32d4b6b83b2087a5b4c18114c92d9e2b6865e8c8301a44e8456b8ad619025b2c32d16a52d8e331865496c30cd41bd4b5f85860c441114b5d82f605f418d4b5b811a088a5acc5e10b1719642c54b57969a0d9a05ac0b502d92d561c8841c96a7108c2a64b51847a2d3e0ec83390635054e0a2842302a52d3632b85e096970cec5a4c0cf06dd2d1e0d08a78968b108c2a54b43829603cc0b645a78ca2169a5a0c091141d2cfe337862f86ce17a62b785e88acb15943178452967b155433585c18c8617022dec6650b792cee05780209673052c0b74b37879a0f6a32bc6590cad2cd60a3834506d60594599c5df166319942ca4b2f8cda1676315859c8cc719943314b2d86660dea595c36b1653198c33285de964f0d0c592c323164705141b585e702aa15b62b685908af7162c32c857a82b70524068815a86df05240ad436d86de0bc41b64b21828a108419181528893051c215834502c5111e224840b088d2c7e167834106d9) (q (ReplayFast.packedGroup 6 0x11121d4c4bb07520eba672c16503db165422141e983da0bcc0f44ce388720f12603c3cd08720e8c60283f70a2e037c6034ce1865a055266fc0cf04f9337628b82ba82cf037c046816699b703441ec4cd98cd2154a66bcb290aa533562e585c499a716f41014cd189120662667c4a9036133361ab822e99630bb46584cbf88620d4c28c8cbe99970ccc173837e999301640d74cc789b633161a984310aa9330e2438198990b02e4642446788c2119a61ec1d7187933065f18556997f039c2ab8b2f02cd2e560468b94997b174c2d981e68b87170c1044cbb85d20dfa65cc05d035d32de5ff8adc8b8716742e14cb58342080a659c33718dd32c619b837e8b7716ec657c56d02ad32b61ab8229070132ae0eb81ea995313342638470994f0d1c2a94c758ab228ba2bfc3550afd18262ad8c7487e318241f84ca585a60d9a651c4db0aa9328611e827a993f145c06f82be993b0d9c64dcb4d0a99326614e8be30aa5196e195865b0a95325e2e78598992b12940d84c938cc61552648c3d1016d323e176837a991b0bb41bf4c8b819e09ea644c335044a3172643c3cd07ed3216282827a9907068414d4c81845631fe2ad8c7d85da0e0a63dc059004131e62ae8a2e98ef17042e84c7585d20e0a639c55f145d175611c81a10baa31c62e0820498bf146411c8c5e98df0d54636c2e306fd31ae1a98553165e0592634c0bb02ad196e32d826298cf0f341eb4c6581b60dba631c5d90cd93186219844c98bf176c2ab4c5d86ae0e0262dc3570441316628c855298af15742264c558472174a629c19f043d314624f81b08b0b161409546098c1219b22c2c58b0b092cb61aa82db1659313e01c8194989b037c28b82bc9897120c0cb4c49832e065422a80051751311e1aa82e106fd31160988bee96e7049c0158b73072d310e2418033033130fe016818d16ea0ff259dc0571675086e02c821a896f124425b4c3d8ba616cc0f54c2d806e066260ec5df06d5303e1b9831a97d3305c1cb463980722fa2303c47d0c7109d601c848904ea066a160c60707d907de16081f697d3120c137819a831b09640c6454f8cc2153a0c6c47b03192e6611e82bc971301840d94b7983de0c6a4abc9570c6d2bc611e835b05792bbe0768bda95db120c0cc4aeb879a2fa2573c05100e92b6e098807494e707cc0cc45fb8b4e0f942b3c5670bf529c6028813500e9299e019819494a310e41e14a3980a601d24abcb990319190e21e816c896b12d431b8b7b072d18e601683968c67173414e461f80560e5210dc21b0c85186e1ae82bc8b4f012c5bc451b89fa0ff428d861b0be115fe170837a8813110c2eb8622880f08f413b440389522ea20efc1df08e10e6e20983c28727105c1df4045872601140298adb07360f021c9c04500a629ac5318a690c920eb45388a6f14ce122c2768475096611d431b8b7b072503065b784b280f30d641c0404594c62984022840914da29ac5e985fb1712299c20383ad00f217ac0288a3b187a100c1e38a7709f22064090853914c901e6533840709360eb403c80c1147630f453281210ecd101e2038a6c888307f4117440797a617ec5c485f916f60454220813114760f942034441944e29dc01583fd0a6629ca03cc05100f1102602283ad14d1011602283ae87c30de411a40c194d230f451d8bd314ee17ec30d80c084e7162c59040c18a5e14d453a863914e501165308a0b018229b402a8a67008a17aa05fc27307ad01e63198074808b04d409b8a6f008a05d408a838714d628ec4ab8a27005630cc05685ed0be2000c2bf8b8900f202fa060ca6f0c3e169a05fc0c1017e102420383290842055422083e10c2e162231ac35706fd187e0e08a648b4f01542d385eb026e28e22d3ca6d0b4e01542f545a7808a187c5288a6f09222bac31a85a714ca303c51d4a51826228e6537849114ce30b4513461f808a187c5738af115da124461f8c2d183a04c451c461f94a2187c15f829707ce22ca528c499008a04c4528828d14ce30fc5374aeb896e11cc23a8aeb0a4e2bba620c5f717a530fe23a81a68c730a5c31c4bcf84b6299256fc33706dd294e1ac816894a32b7c51b8c2d15c5293e11f80b6949b090c05b464b8c962b62525c213179d187e5288a4d149e294c5258475008a187a61eca6914da0f9451d4b5f86b62d7a612c43d02d53076145828d14a518ce0048632979b0adc5304adb8c92298a332c413077d19161ad82ba8a17191428546598cce194632b8b648c9f10dc59c464b95b6070456746498426190e2528ba88c77156c1c146338216043c1ae8631887a2ce2315c533070518a608d8c248b07046c2c1461f89222f3230ec32f03d517ae01780748aeb013c03a418f871215d20afc14702bd05960a3816482e705cc0c7418982e606220c6c173031905560a2815482af05140ab4393870e0e4a1cac3870729059e0a3816682c7051c0b14161828e05820d4c17503510e861c483a08b3f17ac2cf45938bd6164a2ecc62b0bb1177631586288aef17742bb45fd8c3e17f22d8c6430b6115f6321857c8b8f193c2e345af8c9e16ba2ebc6590bad158e32c85628c2f199430b45cb8cca172a30dc63b0c95180632486008007194400144538c66114a30cc63108a5104630e84108c2f185c20845d98c3610422ebc61908210bf62ec82fc8bab175c17e45638baa) (ReplayFast.packedGroup 6 0xc6a635c7cf177220aa634c3450682225201bc03715d9306e1a18c1a98cb016460c4c5996b20db2622ca0f117223ec48a8cc9168d307e0d08a0c942b282c50a81c9037a27045c48a0c98370d0447a4c0d84820c6a605c38f075d2f560488164978b039c0af4bb3867209945bc4b8f93a229e45c4c053035d2dfe1188a9696eb08d454b4a73885e05924ddc34502c926e61198a96936f0d7418d49b5806e29ca4d6c33b18c92666073842f02c5265e06b83dc931b036c1ee498b884633824c2c4d5040925de5b2842316ce33824b9c47112da06b415d497196a208ca4b6c51f0a4211c24aac5bd0bbd186e11e861a92a70e8c1fd494f859e0d924a6c03f19f912ae2558b8892531454494494b86a2328a4a1c43118d5250619d8c8a927f0ca4634439780560e5a39bc4310e6d18561a68614927b10d41e14451866211420bac4a102e924ee01583fc92730144622418f8096063a327c3590c9d24de5ab8bc0926b0cdc0ad4583887a160a1fcc3531662198c1fc493186b233b21fcc4310e6e058c28b80df07f124be1b7807b170d24a611e80db1a05249e2f486108e6f0d4c2a946478662108c2c5865702ae32145a24615885a3162305c32106c917c62188b310cc6058c14785528b070d7c05081708b0310a4221456581b614541ed455f8c42110a29bc4270842110a28dc42f01c6058a260c42b088a2ec431084d516622ecc0468164889f10dc2af844e892f110c5d68552892703cc1ae82b888ff087c110807b18f511462118154873f164c330854c86270c4c1e1431788421112189cbeb00b60ef2186c28504050a862428cfe853f0a8417a829e818311d40608c10860b2dec30342af80a202bc098810e831711f4016818a84e300545ea418b872e2dd40c541fb978a0e7a0bac4c309e213a2085cb7f0a9903a6305854c800300044b140bf806e07ea000c001017e03a44b6895903762572074c41701260f0c24f86490426005402e8d09036102fe2498175017e124c04980e9125201746058417078503a605f849f0126105c074860f0362084c1e240e98926037c18683131a0a0af205fc41b07b2124c05f8929126224e427a8317082e0c34189841b0216255429883f90586250424c829707ce246c07487371a0e24f426d88f3013e088a074c4930a62250401182af126d02fe249893101d202fc4aa810b8072330a05fc493029a052c298863902662504497849904e20a0c49b80bf005a001408583df055f14dc28d893e84e3105c20d814b171e043402f83f482eb14e44a140e98926249c49c893701d214dc4aa8cc3000a14a449a8931029a0c34189814b05762504089828d09320f7c22840e98926249c0158387126205d427a847f127e11e41fe85ed0be2191c07485311282126427e8c0d0aca09742608973125d03a624983050626255413d81f518950006000848703ea18541388cc300720f72000c0011315024e02c858280030004002849680031854249894d055e254c49d898d004a26e408f803d012626ec4a780010ae201aa000c3e7023e00f42fb85790b02306c4da8ba70c1e07f4108828312960004074494f8926253449d8583129602944db42af829a105c20d814b00ba0adc157493b8392256230ac49312da24ec30a8976927724d44a7893a92db00dc661495192a224ec49881c1126925564c2892f126206e449a43e189ee0f8224bc149029e125a4a6c97112da24ea4a5c94d0392252a4a9c9550392254a4c5c493125525ce0fa84d292df259c0e5897292a325444b74985931607140df89849317265c0dd898a92ef26b40e4898a8c2b072c30a497192e226640dd898c92e3070c0e4898492df26b40e1899692db24c40de892e92a3072c0df8998929f071c0e5892e8c2b24ec0e2898c8b07053c0a582110145125e0fc808a83f7121c0fd81988927258c4a8849700a205340a58583056e127c525897d183225dc4b6849305060eb468b897112de042c62283e3022a18544a7449792a2125c60f85838b06257260fc30d0626106c029849f18320af439cc52907ad160e24b89670372160a39bc14d029e1cdc39c802092a3125c4b38973038e160e4ac8d1912c5125e68a8d1b092e05e409a8137029a053c0398c1f004230641c7828312a225bc4a7804b12e20f942c14497892e0eb468944979a2634542988135022a25444ae896f12e225f402484969a37013c02980551a36344e4b18d131a32256268dc4171a0e0f1268cc0331985345e20b841b075a0fd268ac02f0bd601542ba83929a2725740de8972998707d46614cfb826a33ec5384d11882e053c0a580a3042e0ef2687c4e30441343621881649a17108c198854c974f01845d34d078026005424e8d069a13130c252830d062611fc6848bd10a3e0af21cacb7b072934260bc8d0788fe0c4c20d84c308e214dc29885029a0b14b44a14d0385be09ea680c4f109a533fe2618bd0876b0e3c1da42af855a044c15783f4817f05340a4841b017e037267ec1bf025201ba60fc14d029e307a67dc2ad181133962158ce48acf0d141b4449787c6159c24b427184e2065a67cc4c5099611c264ec41f193933de21d8523020a0fe267ac42118d133ce1e683d899e30d7421d810502d933be1ae80f302d133b621d80f502d933ae1ae810102d133a62108ce096ef10846708b770885339e2108ce116ee))) (q (ReplayFast.packedGroup 6 0x260c54b897102e2040c2b0898104de2a5c6bc8aa70a2a2b2c63d898303c609241af8b4f1766099c53b8a3508f600a40b985a50be624ec556426f820615844dc4103820605c41138cfd09d60d1c1248d77152e17846af85151aea2a4c54285390a5e2a3c54a8473091a13f428584b28207340c16f8d0304de040a0b5c0e50a320a7a081c2c5068e05c41928365152e177c2f08b310cc6162c28a81031afe01a44ef84bf15862e2454181bd03e629da081c7fd101a1f9450d861503421f7440b8a83087606bc664810302d509be68181710a7214bc29a83471aee17842c585df0cc62cc419284f7151a36046bf8069171e27440cf8bc304de06445158a71023628fa6c0c7fd101a1f9450d8b470c2a1f745be81af102e040c1fd4d7f906e22d40a9861501722cdc45d4d7d84060bec14c4d039afa08f41a3817106720c941b585df0bc22cc432385150f9e212c13c8a1b106e340c0f7882b05b2052c1ae8969063535f60b88d7d1af22a9a6bec1711af213dc5424d7b806209da6bccd7905b20b3c45a4d79901a0b343f24d7786da0dac1918d758f9e0b3c42e4d73864a152a6b8c5b90b35170e26d85c2971b138c5c64d6f8a2e1cda6b6cbf3167135ae60a8a1a9ad308f45a8835b0a8e25ca6b3c51501ae09f2250c4a10a49358e5c48b009abb03ac5f942f385e6080a50aca1518a228320b8c2eb02e1353e04683c29a5f06846974d1f915a02444384985809e015c09d4171930a05c411a8d1e989b313443e4d1f82e233462b08a96989b25dc4154bbb92ee21720b8c98517760cec0678171047a33420b8c17109c62eec4c284bf1816347c0be8c4c99a333444a04c4d810a347c1848311047e02641e0860f04452eee4c28171064a0d1c5dd823d189a0daa693cb2f02c531361ad85df0bc22cc4331858b1a4635342188c1b8e6e31340b14b7f887a138c5bf4bbb868e26140b8832506d6177c2f086630b1634b428a8c1b177635341668737154e2a1428b84f90a7d306e1a3832506d617842c585df0cc634b430a8d131a9e219a5ddc325115220dc693887096ff02841e149859aca306c2b0898102e22dfc1a3832506d617842c585df183615840b88985154e2eec166845110b92eee45a85f110e12616192834706d6178428a8d3f06720d7c5dd827b0c8e0314367898497770c941af834706d6178428a8d3f0b1605f45dd4d57868e35a25caccc5172a3432689c0f50b05306e0b88347161635941138c1b19fb25944aa4c1b844e33f25eac98116ff260c5a84b4996ce1142585c3251ac525564b18b5082e305c42b08b7f064a0d1c1b585e112aa357c044884a92ab0ce45a4834702e20c941b585df1662286c2f086630ac2306c5858bd51aae228c44a84db154e2554146855096170ce4323885d04662c2c41b4bd5864a0d1c1b585e10a2a34fc2c5817d06122eee11f8451130b0d1c1b585df0cc62174369861510ce2fcc5dd4171930a344c192834706d617842c58bd516960d1c192836b0bbe2cc450d85e10b163534192834706d6177c33181709a2735941928d13109634ae1a38d629a27306c4c24cd3857e2e9c61341dd8a8e077418d4c398672064c289827898370d0c19c823d064a0dac2ef85e11662198c32381711aaa30e20b8c23d06ba124c07982bd0a2e12a42a9842502e202745d44291828e2cc42de82910ba526166ae8c1b064a0dac2f0858b130a2f56464898b1696212a4c2cb4b18363574192836b0bc2162c2ef8b31130a353450dc43117a926166ae8c1b064a0dac2f0858b1a5a177c2de822d0a2a286c046843d19a602e40a98841106e075c1e181a11309334e0468d6717760c2417f827a9437306c192836b0bc2162c6968a1b131634ac6694a1b91520b346898cc9143535a632a86610be218ba61ccd0d105503c60788c389acf18442f0858b0bbe198c30a845110cd35766ae8d6586722d226aecc1b064a35744258d6386d635862f08d5f8b1611426aec6110bc2195c2ef866318360c9425f85150a7e145c2a9840b0a99356e4648977109535660eb81e69a37346c4814d578112306c192836b0bc2162c2288d559056024442549558686082c4aa86109aa70ce418d827703222f6a6a8c1930a2609f26a7c98b11c1353643e898b105534b669688d69a9703ac6484bf3813a2fca6a4c3651a8f2ccc0b14d45869e059204cc09f0131350e21183311a66055a6a0c20305f60a8a683c09b1a0d34fe0c880d304f934f650d8cc915e934ee47d89151172332469cc2d11a6929ce048834f14e534de5088cc914f534d60d08a7a9a672d9c5a24d318b72163a697c091112934b64c5885c9a57068441b4d298c8e165a669c3430c22075c66985de964f108c5934d27868a262c692cb5906d5348e07985829a432ccc1b54d1f867625040678cd184ee02146684d1d8bc20db25f6c33b17d9346e04888a29a27232468988d699fb217467e88369a2f01745d44d1580d222fa689c1a1059a2bd2684c81701ce1f72683c09500413416406891901c62252281c2410a05340e41b87cf05b22a1267fc27904f600e40cc4cfd859a2a12651c8d7059e1fc23abc7550eae11c2645c23f00412c2e1668b0a990b0ce45a78b5d048211c2148c2030522057a328c6510bc131ee1928c6906d2177c2f08b310cae1534205842318d62172632c21f18ca08820efcb5d03be) (q (ReplayFast.packedGroup 6 0x7ca39fc43907791ca6409850b123e18545f1816a83e707cc033802905d223ec48a81a104660bac4098069139e1cfc44d87290122283239fc64314e20144004850b021d07ce033802905d222e20edc193090209e20e9c9b3137a071c4c9406783b6019c0e9873f06720dfc11e8339187207cc15e84a90a3e14b45d4805304e207744b7892a83e708f402e8ba1137e35fc0f949bf847a07cc19c81311381254620a83bc8e7f08ac45688bf0e7e08ac45f823d19e222ec19c842d129602243338647106d06260c48ce312f106260c485a11a36024467184db113e146458e41d380ce067c6678cc9035e01740e989510362127c5c481f383e6300a4a8cd1f116a34dc501828f142d074e6b480668313271451281cb1445019e0ed806703a626fc19c837f047a0aec29182b904560ce42968527031209ec49c8950937f019c0ed822b115a22fc39fc58510e11ca60278075000e028a0e9c1db0456019c0e981fb098f131c2f8c5a111e9131e26387fd111201a4290c2d101c229044e98c0915cd131e263834914f60b4440d8c7b0fb9074e03381d303b509ae228857b014d07be218835314be058c146859d0cda1cda0e9c22b199607ec0e9813d0172033c0f788f51112212c1a984310662054c2c48b310cc617c40b18737052e29ea0f7c3390b42131c53d895f12ba28f41478a810a5a1cfc53f41d383f6148406f80ef01f207bc263872911ea22241a9843102c6166c2ce85b10cda1cdc28b828d12ce25a45b581d30286274c13481bb14c9074e031813103a609f45328533037a2a7a0e9c17f04d630dc0e944c7834216820f7c33914f625744df84c703dd26fe53d813103ea26fc13e452192f2168429081a112b925e647a88ff11121d4e21783530c2a039c6934521867214842d081a114f6257c51e828f150214b453f813d0e7f071c5bc8a608b43247444a8585869e31ea290c3390b0a168406289390226015c29081ef894207bc18d892d037e257a2d0c33904f609dc29981ef0636257c4b481c112e9161611f811300a2015c263852194f634bc50844c7828609a4250c4a1038a06fc53044a1939e06e44e643bb877607040df89d6877729fc0e589ce83f722b445f88b510e20d2463d406783b6052c033833904560dfc0c4c339047a077415d8c390a42147c293875709d209e40bb81ef12da0c6c39484db12f1019e0ed822b00ce24c40c481fb1232247447a873b0e7e10b44a586671696195c42e8b450a0a12820fdc3bb126223fc3948727199614640fd8aa50a4e128669f8d5c83f71ca43938d5d1a7e07ec299852703822b021ddc339029606844af8b5d199624c40fd8d5d08da118c3a985250a322a020fdca7b032226fc69f41a58a2a265a0c4c1db0312019a0d1caa1154a119c2504189916a24c445d86150cce162c5a5817388a220da033c1e30492019c3fe88ad11ea01a416889d314f6190c0d281a31a76014411f80751aa6008c0c88a6515320e8c23e817303f62a6a0bac3310b0a054a033c14b0672131c0338175101a01a44e7892d13a606e44e681ef13aa0c6c0938269138d05d60d089cf14f607140fa8a6080cf076c19c837f098e09243f288b5045622fc26d8089106e05d40f189d314f62a84033843d16720eec54d8c410b4206240f98a6482eb0cc445f84db069205d4091812902a616243318551051a29f20bac4db139e2764146817513b92de60f78269063528262e58588937f29840e3853314fd131e321805100ea0644018851504f9076e014833911f62de444d834f03b6131c4df823d140e218c6948a1a940f0ce406789c183e609da4dfc8fb012222e448a81b1171206bc664849f00ba26fc0738473123d26fe4df8a0703962822263c02904661d1c3a589c1122a08f415d8c39098e25b24e0c029117208cc47d81a1138229ec60fc9cf03962e7e25f8a7e938300a445c88fb03422de444d8091141a013c5f541db91f6226c04888b90672204c03481db033e024c60f823d1afe24b45cf89c0983f22e448a82d11a6d076e4098339183e08f415c8d3b125a2704495831b00ae076c0514d3b867201446bd8074983f22e447d89151a76307a5bccb791b0608f46c0c0f31b02124a6c1cd691b05361658089f3038a2b5a6c1c02911f62de41198029122a22e40d087470e962a0c27c8d830322357621e816d1aba2ce26c1ca7b14fe34e60e38a6096f300a445c881300d234e46b4823d16f2360615e84a9175201640b44b79847a35fc0a5833902022e844968b79180535fe19c8a391af706446bd4d398052052c3a3874b067234e411e82bb03ba30e44b64d798aa6191c3334d39805223ec45c88131a722452049c093128d35de02c805d1405354e028810e843b028410e4bdb8a2e155a5cfcb9f06352dae19c831b1aa6034c5ed4b2f83b208745b5808d09aa2cbc6864c1980a630626b4c1af199201740b44d639ac627fa681c545190931ee26d8a1b165f2cbc662402986c600a25c6c8bf1206247403481a113f327e45c48afa959710b44a549b9844e07644dc4a3586be2d3a4dcc35f171925c608282bc929f038414e45f381be05b2137cc9504dd16962188bb88acb0f342b2450b897e13f61d183ae88f719941fb4473999e2df40d7805d07f500a6044802884df2df466483c084cf08f461c8b510a8a35a2081c341129d00a608185611302) (ReplayFast.packedGroup 6 0x357444d49f1869e286a4f0c237047a174c1a48914899b00a44f08d5b099a0d64199822f06f527b625f854293c30ccc28a80290ab60dfc184827919fe120c2a149d9969a0daa4e0ca1112832fac0028bf48e5308c4668463180d222b2263c505098d102e20585548b4310f41e1454f887a2d0a294c08d0c6114760cf8cdc8a07198c56544cd80520c562668351189a0c542c2886a899b21f42c288e4898f34cc4c543e99a620792186c5970b36158c2e0830c87a72eec46b43bb838e2bda1b0c5930a9d0c566b5898a85e727b44f081c713e108762c482870ba5084e2ad822e83df163c0edc5b903d106c62c4818986a22cc450d41398776274c53d81c3153d027e0de8a7a81270d641bf4067992a2a82014c06701260d5c014835b122a0d7c44d809f1026084c2d2409f85d6019c049835700520d6c48a835f11360c2445c809f102601a407082d1148234ec4e9409f80ce024c1ab8139041e027a09cc02900ce024c1ab88b906b624541af889b067e0c2419c8139044e15845418a1f154e06240e08acd10c62b0c29489408273019c0498357013f133c668409380ce024c04f8139055606c41b04139813e067c014809311f6019c19f88b9174e076c44d83610122286c15a859b02721704409820b00d213541e0805901460ef4003843900ea247c07189c883b70d740d8ccc9035e01746124139813e00a404988fb00ce0cfc44d83610122286c15a85970b36162c2be81db036204e2062c2f30a95027e062809f0052024c47d8067046607bc01482eb1172019c1ae891503420b1439441ef85be0d82062c0930052019c0f7835d122a027c47d82331172068453d8c1f005222e4033835d122a068453d82d1102608743a3874b0062031409882a197e6309210ec06706120ce428a827a83df00a404988fb00ce0cfc44d80911436165c2cd857d117207bc4098069014d07be2c580290362050c0edc0b9019e218c0e9c33102a506c603180a6813f00a4049806711f622e45a3891506ba226c2c284cf1245024e174806706aa027c0498359035e2e2402e83830b420fa4067813882e735ac0b9409f813e024c31d419387a614742878502831310c46bc8647052e270204fc06706b20d540fd85f101260e0c5428a79051a070454a852d151d024e033835906aa08ac1b981fb01262df40d88c95199e33245c4849f0311024e033835506b208ac2f8822b00ce0d641aa81fb06e60c2419c8a83098e2a9c50f81a1051607040df8acd111207bc56189df0a5204c413d407d83422a0a033c06705be024c0148a05043a135444d8915062a019e04f807d0052024c3a3874b00ce0a8411e81ad12aa280c45c8193099a076c2b081d28543024c0148067122a0a84271821d80ce027c0148093140a226c1a9843103b2087411042a1812600a4502889b08620d4c04f807d0e96019c0ec85611302281c11084d5094a13944df8cc513b2038433384590326204c6af88630542337a503c89b043b02340b282138b2e357c0448862813f027c014809300ce089c45c807d0ac2281416f891505d6226c409806901c2277c67d8a48813f019c113802901261d1c3a585611302099c03e80670c1e084c10883c080fb00a4049806700fa281c03381d9043a01f60498029140a226c033822700fa076416f8915013e088c26a8315937e03841758812813f158404f889b11722454175881300d203844ef8a49181201d203ec0290126019c03e8315140f272c44d431580ce01f40ec821c80fb024c0148a051136288c26a8315122a01f406f89bf86a610c46938cc4862b288c5028a1d012600a444d834b09aa019c2188cc51302199c336858b0b3a16940b1881301be1394273874b144a281c0678315137d28964318331186a054a511c0930052281444d806703b2088c0468a23122a08f415d85171285288e03381d90446024c0148a05143a226c0468943143f2a0c1468aa6943b024c0338a15844e1582502c16f00cd280e4aa85450a8e11c24eccd0317a1024e174809293970d4c59749bf9aa23212049cbab00cd01f611e82b880cf00a4033809305d201f404989bf05be35a203ec8fb1172226c048833912ca31144b18a0f047a0b7418d881300fa19024dfc029137e23ec049806713960b7c5a38914939700a44df88b8938b01440278168938705b402b8b38937f0ba4049496f8caa198c30a45a1833e06c466781af1992127c02e85a1115a23d43fe888900d20b4407089ca8b4316844df8091112a25bc3ee41db8672076a4e0c59702c50fa65d3819f0362325466781af1992127c02e83e908e625e22d0c8b51a3e281469e828f143d0fa62ad85a103f60d244df80911aaa346c67189b309b6227c3318a5b162a0fa42aa49bf938634f40e58a1c937b014408449b38b1211422d0c55b0b4125be03482d113e912a62ad88be83e70e8c39f419183420b4457a40938052019c049833906f623ec3a588b912ca2a144b181f3047a0c6c0c882bd09522ea402c8ceb141e024444d4191950a07cc11e805d1752127c54781c70396298c4e8819115de34ea0f9c19f03622e3c24f81cb151d024e19c837b11f60ce41bd874b11722d1c4b28a8512c629e448a81bf047a0ae44e880511a7603b45b5406780ce07cc01482e905be22e447d819f035e332402e8169113602444a48093176628520f9c06705be)))) (q (q (ReplayFast.packedGroup 6 0x5ca4ebc42d13ad32166478aa692f3212c194888912f210e41e683f91909068e0d188ad164f22e4593883699f72bac433462f866218ba615c2d5185624fa317c6670cde30243174c8f981217825b0c2e306f9081617d82370409068e5aa833503462d8432d87e496c300a4457883715df02ec67d465b86b2323a0d1c029115e2d8445a883716aa0cd4115865b115a22fc26d88b5115e20dc0a5837915de24c445d8acb0a32199c60481a295df22bc11c87e5059634344b48aee8cb70d6432d8c8d0fc9196e11c842301760b2c32d8d0d0a0a319c45d4b6186b234541718b6116a934565aa822b115a22fc41b8423005222bc67888bb1596199c2c5893f0a9e1f92686c0e51881340e12182bc99f70ca42118ce3873e054a66ecb310cc60304662808d19b904fe017813e966b0d1c2188b3506d602342ef8b310cc6058c39b8cc501be145c26a8b5e99bb13541114c3581be30d25b8cb7102a515461a7855099a7198c4a54ccf84ae093465e4c69864e31a2651c25103c9325e1a584310ea6238421c8c971662198c0b1873701be145c5d14c97866232162c4865518d7054c5a280b90a0a2cda618c035186130261988c0898a713546294c5f8692136c2168c5e98d316242c785d30b7231a2102c2bb033e0812634c2fb04960792626cacb188b357c3334c41869a14645f2861497bb0d141b54b5596aa22a2254c871066a0d541be8c2510e222b42c284a88337120c0cd4245848a14345ee420d841a30ea019c033033530de5988663136e0c445ca4c2d866200a42c486551316054c5a2825b119d30960ec8d5f0cce165c5ca420b89b62c6a103c20b05ee081a60fc52301f6334a60dc42306560e7a609c02910aa25dc4674a3d869e28f2606c0fb12a530262c5865702a6096c5a24bf784ba2d125cac35317292fd601880dc93330d2c4cc417390e222d4456834902e507be014890511ae34b40c081ee97db072458c4beb8b1a171c12f4bd184520d5c1be4bbb8b8e16625d9cbb3120a0b4c48a4bb385920b344844b598012004403a4b2f8b0a244254fc51108e126361648b0086c3108c198836108a1027e04f8a9e8ca30e441eb453f8b4a206a28ec7dd00d221c2244c27b007209e21e9c01b001a022a18ac43106a6058a060c3531a1900a6060816f0051057e244803304ed00a60af82df07a603040af835b047a00a44d6851d10fa226c6a6832f0629147628e89b7065e16242ef898b0322218a28ec8dd064a0d141b589b70bbd0f4e199815f05b608f401485150a39057e0af8b2f005208d4668415f935a2cbc1e982c50052057c46b89151a5a31a45ac860a82bf0f4c59782eb018200a429f832f02be226c18a8d4c82bf19441a5898d01c22ee40af8425011a2de2328c32f10261f3c32881908a7f14fc43e4b2f85d20f4a54dc589131526362cb8b310b16177c4c587cf10c60b3c305453f8696237454d87f1064a14861b48b330b490f4e4d6853f005231341e98521131a135401483d30ea607cc5dd498d886233144c6866d0b3a31aa290c7f111522cbc290453f969600a462683d3069610c45d980df02c6167433687370a2e00a406b851504fa050c621853e9777219c4bb88e09767035c09e4b7989c60f0a4f9c1c113e52dae1a0836496ab25dc41b4b4d9a2a206a23dc3a3087211ea58ac0e501c2227a573cb3f0aa9087e0bd8179043d15ae2b584ee95272fdc2a44a8f992e0a62244c277091206624ebc5190aad143e11e85130a1e25ca2a3c5471825139e216855489cb13942738470931b262c2c486631989040608080fd00410a561a684310e6e0a540b146318a8a3032246c9d7139e06f44e640d38c621ff2060cb150052034c39484eb15ce08b454b85350a5e14e45498a95151e12344c6800f13a203045434b47902601a445c400f8bd600bc007808a965f1fc403488a8963b203403488b4962b0ba40694aef95d622ea573c2eb01a52a861ea841c9537328c46e4a99887a2d546b64a5f95d6247a52dc32106d528f659885bd02be080c06f8a25833e0ae2511c5990b0e04ba50fc51517d928762448c2d04ed281e32a854c81a726b40694a0589aa29424dbc43106a62cc43318c1a891309dc244827a8b8708f44db42fd85fa286a2a8c0910b86286a17ec59d05f9147613c848719fd04ae2cc85870255133607081a105a235f20b8c66d0b3a146a069c4cd01a6218c0b8884b068600a4420832f03ae06442ef8b310cc616f450d882b087a154411e8cf106ba219c59c842d011a154c28e820292e3067c15d455190c635d41168a848817102c2a640d381a612f61918d2a862b162c2f08191868e0daa069c02901a623ec50188dc8313015c08440d381a606241998515005212f40c8823d04f209ec0bf80b906aa0cc418a81530b12163c33185b91ab223941a884db159615444b888e0832306240c88a0383ae262c2c7861d8b7218720c8c02901a6062425e81910629278657588e083230d6446b87f1045e35a40c888a8897b0ccc28a80290ab6278411e8cff097a150a4f0c55b0666062428a8145066227840eb898b0b12163c2dc81e502fe09e411b83510ba5278601487f11152235c03482d10342358a4b8c51712e106260148d5a81a7051428a8029099a23ec46e832f1316075c2c4858f0b7207940bf827d01a6278413c82ff131616243a3874b0312) (q (ReplayFast.packedGroup 6 0x14fc28e812b066e008c3c687990f62154403c8783028e16a462e87a28b530d3419385d48aa3008c11783570aa232c43b4455180461e341648799030205245ff8239004634344c98aeb0f7514fe659812a8a3b008c3df44cd86a610c46608667129511ce5c2814283b722fc16b881a83070b8c1c1412b80461eac3c687770a7e04ac16282c90f620e0c28e822500461eac3c6879903022d940ed865c8257008c3c187ab0eee1e342d481830f6208e4239812b0ed232242f9412b847202ec2f884cd037604aa239c0230f621e343df87a309b6068417384cd0f761da4176847315e9060e2d480230f061eac0c18c890aa1060e1718b61066a060a2d4c0230f061ddc3c687ab0b521ec42d582250f3206042f887690be71eac3c6879903020bb464b45f184720ca405d85a51776097a2d5c0230f561ec411c878d0f7e1e8c0d084cd03f71da43d187b10f1a0bb40fd44cd86a6038426645a98046147411285518f561e343cc818105c6325a29fc0230f1a1eac21e853f05920b5c3d88b430ed114fe21e853f02de008c3df87ab07060d643c687a309b60d4417187b10472154229fc43d0a7e05bc01187ab0f6208e41a683590f1a1efc3d184db0aa30684152453f82de14762a8822e899b2a3c2d2449996c615320c1c0230f460d443df84db0f32060c68f866719890e6607b81ab057d09c61cc8d04836f2e541388470831301740db4011802206221cccb151a11005e5d988b5115e0b1c45c4011802e0044051427184e2006c05142e7869a14644eb8be319050aa60c088b8854f2cfc30a42a582da2ce406f808d053231dc103420b887a17ca0fdc1a104163254580418f83ae317a0c1cd15041505ce17380cf19960c2450e40d3828a31a46678156804700a40c180231222034c014888d011200a41a98c7b11da21541988c2512120dac2f0858b191d034e01480231222060c29f833503f6322401488af100a01a447684db01a624140d089f91506277c5258ac681a70cd41ac8c6c8047060c04480d30be2008c4c1898102e60d1c18f836b0bc2195c4c18b53105621743a98cfa82e7226c48a875314bd008e06980230be20b940b98aa705a6218c44d83291812108c60d83530862165c0ab8c3502c5008e0c1808901a626040c1802902e6260c54b8233099a2a9c17785f106b607c401482ef050607f415382a5055229245418acd009212640d485a90b562dec2fe818f0046277a0c7cb470a3a0c7c59a4023831e2acc02a83ad00ea2ab45618023073117c6069853f952e05bc11944cd85a60b5c40941fb86b23232069c183066a034c6448c4705da024c55385f1059207ea059c05d0165034e06980890305034e0c18c8902e613340c183350a7e31bc06989790be2277c4e2c1a117122a0a29fc4cd03060cd41ac837f05c605cc069853f13bd034e0698b1d09b606845638c95150514fe321805114e200240188cf3021d13360c18335099a22fc1768c6f154e0b2448e44cd917e206c16b8183066a13341ab822516c2247411c834d15de21ac03c88a30a7e272c0708599033e3212266cb4d1036060c19a89c5114613345b08b8c938b0d644ef89c50bd5286e1a689d68aa30cd463744cd8306089448183511436166c68d85990b9e170419a88bf099a31bc48e41ef859234d20c1c18306c62dd20c2c35b186d060e01481ef121200a44578c130aa20d5c658880500d2233c04289df032a28e403a8a77150601545568183030a2fa455949e1830229da4d4cccd06fd07be01481ef13c226a445c49e193c232cc69d88d704720b2455382ed0fe2343447081491859325e5ff8ae893c332cc45a89e106ae325c65887e4992f08e40a482cb1a1a22ec616c98315d52786117807903f507be014817303de26a611a88dd030232da0f7cd3d1a7e05cc61681ef135221040b981ef192e05bc43e49a99082325c43e814b045e356c4d48c4d13c130b6420817306aa0b8c1bf8a97154e0c0411782d7185a1fc44db8afb10f934fe0b98d3b830200a469d4d3d82e600a447281811a772ffc53b45518052244411780790aa104ae1a6843101c204ac0b14d378302298a5b0c35516c12bee249821119dd175626d81d70ba908061008afa9a67177c52d4d2f88720fe229dc3250a9913fe282853a894f129c27f4d2d89521952694c1d7064e158a03cc33700f1253e11c82cb129d154601488cf111a15444764d278cae1524129c5b50ac6094c0f34d1f865e195c660840f0a99345622b8b6c8aa3075c2a84cc183ae0cbc2da8563049635624b8c5970b36158c2e0823712e2080a54cc43d02922d7404280b51531316616a8c59127d32162e7829898ab2ccc5b54bf794ca054e5fb8152972b006400980a2944b0bec11b8a2504052d56165829c964f0d2462a45018a020f541234173805222bc41b817316aa2c9c4388cc108460ca41a988b918561f945ca88b5058e1d4c6ab8b6b117617842c58c6a972b0d4c317832903b20d6c1728c85186e2e542ef859718120da2642c329044e0dac2b08c84998321c441b8c25844a0d5c612452186a61482130c23904c12b9e1a38ae697cb0d344eb851901ca2f92151c34d19820a8a647c45110a92c9e0b7817289532cc43318b9483470b2c12f4173834622b45938b5510e2347c06085970b1622b401488af106e108c2c2893f117e1f9411582ed0952) (ReplayFast.packedGroup 6 0xece1d985e68037105c00d83c7083e1cd41da49e980d202aa38ec3550e3926a616d8b9a8e9710a44a5473586a23232100ca2104022c5a391c359191d0ece1d98c8107a51c7616d8b988cfb0d4c28d46518ca229da325c1cb038e27a21ddc64b0cfa06e41dd45418ab612fc2a0471393520e0a2edc3510bb50bf60a3835305f91c2e63b8aa687a70f4c669846908b6134c1d9c38f002a12fc2f583b28e0f03a42c046e3897e13ea36fc35704520dea35dc3370afd1ade2148b7686c30d8420b801a8cfb2bd40de8b0689e3156c666436189e20d8426786b70cda1674333865706c2107c2a6832f0dbe19f44f884e30e151ade214836109aa33142aa835109c61b8a24cc499198913c61b084cf14b21adc27884f300f21c1c20f86bb0a991c1e1b084cf14b21adc27884f300f21954331836109aa10a42aa834706a2138c39146bb864a0cbc38946b786c2135435b8429083e0cbc271854d0d7619541a88c928d830d1452d45ff86860daa0d4c1a90bfd112e112844a86c31b04234846309d22efc1c783af07a6006c3838ab906c22a2a383c5610a722eaa36cc33706f50ec603a83b08da70b1c18f8c5513311aae56a8b330acd1a3659986108cef039c5244641883e0c9464245e786c21b621dac3610d750e461b08676848f179c1b4419d869e2fa200fc18115b1006e00d8015001a01d465d84bf0769006e00d81990e95006e5b383910036007c1768390803f1a343838015001a1aac03a864080371cd41b086d3066e052465d846908b6007c00a800d08da006c114822b06f20dc434681e10e3a0674383818112b60c6c1238c470d5601d403489cc87232d9c39a8cbb08b60034667822b0e3a0674383818114ca0b5c1c886aa999f18ec65d4b6784922d9a65dccbb08b611a42694cbb86c202243694c698a2a30d213dc333047a0b6c13d4c0b86b232ea5e5c351168d19464ef81bb150517f61e3844487232efc1c885fd06c22f2a2fec41f0bfa0cac669842906c2302c22286230cae152c282865098170e3c1d784bf151719dc1e386d88bfb302c667899706c21b6433b83c70bfa2a2a4cbcc0b0d8311a422d8abe8d6b128463445fd88d2116c0fc84d2833306641c885fd06c2336c36045fd99a60c941b085fd132e1ad2669c39119b5265e1698c2e8bfb0e4466d85e10cae0d845df83910da6107c6b9850507ad06661b08bbf03321b4c20f81910bc2195c6b98505132d06661758cd30bfa14140068cdf08b635940cc4cd38492333e5df8b66994f17a40c84bcb99b61b4a586c429194d2afe04484d292a30f8c52243eb87d62c32364c3610d91112e1ab8bca886b158455f4417882e31d42348463071e0e4421a841d12a20efc274821712c9105e20b844a96232c440e94c8b869e322a5e8c33317a1302e25f8c0a87030ccc1c04c2f868e0da25b3c68d00521cd2588cb671a1529665a48d0a86c30e441eb850506c10fae58883eb14b10aae1558c2e807b00f4012811d038a01ba666c337195933061978a43883e15321f1c3e314860f9c55843e387ca0f8c5234c17982e181a5abc33116ae342a5b7c2df17392b6e0288ada87fb0ff45b78bbc996f13a410b83be927704842fd45ad982e24ea0d4c5ad0351129e1c784a697a3156c1748bd0996712340e481c314c1323e19a822b0701323626d8bb099170f1c048856a990b0d142158bb699070cbc085456b8856107c2b54c7b8856042a511c43706b205b22d1c0e117720b2c511418d8b46063263bcd85037e06e44f44c6d8a5a14c45534c6994ca29ec0dd89d298bf34945904c5d868e10b466b8190986f2cfc6534c3581720f725d6c42b088a2eb439b41db83b62442616c35505c60dea49bc31f126d306e070834b03d93056176855b13d9304e003800500e611ca5fec1d3182a058a5f4c93f182a146a5f1c2391a192f261928c9b14b52f165ff818114d52eee5d684468bb7075c2ed894a97670ca40ab4baf80b22e825d4c351092d2e361a58bc496eb0cdc0494b53818e352a494c33b12512d361948cf489830d4c260447f843e11fa314c3870c51042e20f810a968f10a45d78442966b0cbc2a54b1d864a2ff258ac30715d52bfe1758d6695ef107c22145518122154256ac3450a352b4602e8bee958f0d145e44a9f81223512547c4150785297e21c83f6878b104c1e248d391a61d4c46d4a1d856e0fd24fec429176d27e625f83b893ef05bc11649eb86120bfc13c49e7992a33ac5d449e38bce0db24ecc33317ad12b61d284ac8b87052c2e149d7885211120c8c325032125e619081908903120424182788bfb107c1a385948be710a41a383251769125e21484968be30c942b3409f813e29920f6c42b03da058a179c5f10bfa17cc0de81c905e517f62f881cb03820bca2f9c9e303862b422f8c5f10be606e40e282f28be72bfc0dd89fc8be32b8c56a81bf13cd17562ea8af515ee072c4f545d58baa27dc0e089f48bab070c0df8b068b5706e453145a9867605245ae8c8b0635165619289d91ae515ae222859502c915461a78ce48a7f0d24641451d8bba111a286c42707d90b9e2868a9e854b1544655412b804604ac3d541fb8ad619aa095c0230a3a14fc0958c890f6208e43c682c9069a1e8c26d81a105ce1eec21c82a50f0610c42d4829901c207ea152c359054916a62e786691295154666985b28257))) (q (ReplayFast.packedGroup 6 0x22a012c065004a0b1437b828305c601241f286dd05ba1a6403489f6804b1bdc0bc800b02ee0064045802512d2027c54283e112650096005801901161bdc0bc801302ee128401285eb0e222d2c169870c80cb0494032846508ba05e4005817b002611bc0be81770032022c0a4825112d2299454283e1045a0d6c0ef82bb0b52056437d8a2d04ba2a8c2938aa687c305245434251801600640458149024a0194232845d02f6004c237817d02ee009437f825112ca298c1f083f3076e0d6c0ef85a902b21bec12b8a2a87e7002c0bd801300320d7407985a90d2a0b5437d43e182f205f415c8bf106ba0ede37c8b9516821b6a128c00b0032022c01286ff02f2004c0be822d046a2fc406f82510bd6124c07d86db0e020d1421781631662177c0c8425182fa05e41ad82bb17e20524128815906761bec16a81430d29094628b835b16ba31744c1870109f20fcc1db4025829205e4005817d02ee0d5419b837f15be0aec15c8b5d15b6256c4af892d004a14b44ba412580ca05e4005817d02ee00640458149034e04941aa833715be0ae45ae8adb094225a20d3c5ab150904960bc817d02ee08b411a835b17e20aec0928a6509862a22092c23502f204940dc81c7173d04960bc8177013e13e455340658016006404582e304a2056419d83e10df623640c382e50df6002c009817700ea01944ed853513bd019634a8179050601945138125145228ac0d38235097e28c2513ca8d14fa08d40d384bf15752366005801302ee289c17280750d2a27340928a6c87c30b8c00981770506012411a83e1160e23644e64b0782ee05e453081c3151329bc27c8a7687c30b8c1418049046a05e454483e1037629fc27c8a82951305e40098177095e32cc46cc2e50bd50f86005801305ca2362128c00b0032022c171814908ca11740bc801308de05f40bb828306de0944024822d06b6077c4ad895f037624b409b85ea84a30524128846508ba11bc0be86f906b6077c4b283e113050946171800b003207f4045814903ae0b140bd817d050608b4024896112ca1bfc19083430c16177c59885d304a20c6c1ae89f10db509460bb8a6302b20cec51582510df52a1e1aa833716b927de005801311b301d446c89de85bb05e40bd82dd05c21c3411682350e220d6c1a2831f06ca177c59884e30446023406043e586ba0b940a5800b002601d434c8069125a2d741ba89f6809305e453c817714c605e45e1800b002606ec4e88a7100ea0eb451f8a8d026e2a24543804907ca28ac23e86288b5705e40bb85ab14f123660bc817713a2123427c8234844308e45aa421f8442087c4b94729868a348454f471381c610040f6428f91b2225c14781fd177e1c4c044872891b30224389891711b20c845df891d08560d141b585df1662198c0b28163161a155404684d5177e2474389891707660f9c58b4713926a1c4a557c41f0e831004071835303d91c4e3a08897101e1c4c557891c8e2715743898b0705da203a583cb07145e247258bca5112352c1e3a08897155f0d4c2158aaf02ca146c046891b15f310e41d183be955f10ac598859d0c4219b466284d503e6246c20f8aa98802110a389c089066e1c4a327c3370c9e0dba3a0c359066e1d0452fc43d125f2ce44e1892e9447100429b464f944601ec3274a55864a326c1b549578746297a39cc2eb02791c562c5865718d512765988448882b0d1c1c9c31f084630aa147c16f11ed0a361568b8885170a3c1458af8842b29741468a5483e312742358215075a05ec009817d072607c418d8415196d07c624e83ad0e2a05f4183846b042a004c1c981f08e2b12742358215075a292c1178235042e0dd4199866502de1ce4009801d02fa05dc4ab82bb008a044c38a83e315511c56380871503021cba554caa914fa305c55743939a220e4a039c07300e200824abc6651809130e0e08bcc80f701ec01a800c88c3117c16f823d08c211544ab44a38986128c01f4ad9956e285c05289dc8af7029c2bd815495170c945ee4a2186a62cc433180c10aaa023426a893c801b003459d4997801a304a239c00d08e516a600685a885cf00341734101801a0402078c00d01e10a8600682a08a1f003428744e5801a13924cac00d1ab90266006809892f700345f94973801a341a0efc00d03bd099e0068266925f0034497447f801a11fa4b6c00d1951255e0068972896f00344b64477801a2e12238c00d19f107de0068b86807f00342384021801a0082012c491007e11dc0e2802512f6308c0fb806f0596255c25b41f788ee07da4bdc49108ee07145c8493389ea30a2383c2df17351b2620f87068be7100c15e81ae8bcf10a432a865f0cc617742aa84ed088914865b1873688db0b1c5b5446388b6118c4b44469859e1482231c25912f5116e05f895a816b02fc4ca8989037624ca058c0b1016a0bfc1b74417868a0c8c2108b2287a70b5435543b58c222ccc4f843b1878e2eda1c7c311060609da140c18103d106660048280802b0c7c652400d802a0664006401b847a26da00ac99700361b22006c38f002a00341d843b3883e17ca139c2730c450e4618f82d506d10d861918c2e8037006c1e980890721006e1e9836106ae022400d83b286c30ed41b0846908c6116c1c7846d036e0f021dac3d301120ecc1ac801b87a60cd41b08463003608940ec8c2d18c9) (q (ReplayFast.packedGroup 6 0x2a0401a89dd075a2ac424d8c4300660ce44bf893b148e0abc49c8c3b0b8500d601e802b15022aac0138039006a17d201ccaab007229d46088ac904ea187c51940358aee00d201cc0390ae62dec3038aaa807300ac5408aab004e00d64a68abc80572a5401a8a33155600e44ee8047008200ac6108a17007601ac1ca8572808f12cc56c40418072277401a8a330246045c5528ba5148d00e655580bf14ea11f40298ba1093e30641ad8283006a28cc01780391842086c10c847f075a01d455880ed157a291c0258040807300e450b404187c618a201ccaab017e29d423e803514660eb455883970bda17dc54a804714962b1201ac041006a27741d68abd0e020f8a01ac035017e29d201ac035148e00e401ec20f154900e65558027007a066a01acab7093e05e40578ba500ba345c55281fd00722af409480350966285a01acaab004e00ec052806f0ae200d42bc8077004100f601e81c503190106020820f8a722b32020c39d13ba2a940208ab1174e02fc01c8a75155630fc0cdcac900db14cc566404195560e744ee8027154a127c020806d175e345c523811d15b2194a036c39d13ba0104555806d043602fc5628a75092a0c141d0406d954a0e744ee806d007325f44bf81c514ea2a5401c8aed0336083c1348b4e80db27740208aab004e2b64326806c873b1c0405f8a75148e0eb4558804b15560e74182c3050bf101862478ab10922122c5408ac500c21922259cc2115290a3655e8aab09662ac43978a81051a2a940e38636851b292c562848f0bf600c45198c330bda17dc2d38047148e285c108828c8bf728e453881150bf6291a259cab709662a04397c1bd0c6f346453a44b380aa11d45258ac509da122c25986370bd62dec6198a33026e2a9405f81c714e91c961e7841c821f0024002810e84a309445a64641878e1902224c5231819046e19185df0bc22cc42c584490236055a287c2df0a1d0f4e18f83d28e430ccc6054711829628d2386c2cb17c5129610d84a48e0300c456d448386aa26a20b0c43102c10a3e147885e8067120c01946fb817e261a378c0bf13211b9605f89888dc302fc4c94253864e094a069c32d01a51b761988c6a861b0d24186429186920a4217ac2f51449081617a82048d9f0d246a0439580560e520c7c327031d054e19481528a1f0d6c28744a5894a279a133c2df04cd1b2e1a5894e8d87023435ec43916f1091e12384428d5f0d6c341467781be08e462041138e421b84009801d022619dc39246a788d611945f044a186ae089425043b1863e0ec234fc34713f91a761b88a108d330f1c646469586e61582322c2e5183d18be5df8560891b05e40bb848c83f707ec662448d891a14e435a45378662107c62f825d0b29124e0bc817b02fa2574541895f181d05d616b817487cb0b8c15d420181ba085410083471ac218bc5868517064605e41b482c518120b4c15f859701be112436d420181ba08541ae8d610402145c1a3862f161909462c58623144508060bc817d04a20aea06ecbbf042a1cc406e80fb9abe188a06ec3e501ba0f742828b49040103760bc800b003a02e406e8b2105ca124c2c480fb0dca2cc4331872f089214dc315c3e70e6d0f9639683e50b9b0d045ab449382f205f41728492852f05e40bb8a75091a298414b8135147516a61a28bc884ff05f40bb827e87c30d1419284310517288460e42158ce6085436a8bbf0d9e0a2c653862c8517107c1e389d6842b085425f800b002601d40bc8177091a1aca10ac2150d8605dc57f8bbf0d9e0c941a086bd058e32720d3c17902ee069c5e18539152d08560bc82e501f61b2c0be84930d5e10bc192817715fe1af410a80df068a0f846a4421582f20afc28b8c5c8403107c6b9413188521552092c46b08ba3402084c5a906b20d5410082ff02fa05dc174827904ee04242e68179042a149c1c14109817214141748013003a042409880cf18fa14cc6a18124842b18ac145821514ad0a2e14b828b15e918ae584828b14b904c6009801d026204222e6c5a904020d5437e82ff02f205f40bb82e904f218ac1dd45ab88562a7a100c5ab0b9a16a41008c7d06aa0d5c390835900260074084869d01c22922100c5ab0c8a331426a85cd0b520d5c1ac81790026006405182008c8b16ac2e685a906aa19b42ce86450e5a31f42d2869e8c8b19b42ce89f10b520d54341866d0b3a199c0a385a9067e08e46948c7d0b4a1a622d5c5cd0b56107c2d4835706aa0d6419f86dd0dca1ba4370832f0472075c50389a70ba5176e235845d09a51736235845d0ab6134a2d5cbbf0b520d5c1aa8359067e11ac232845d08de1c64378873b0e4e1cc40a3843104720cac2d5855b0bb61d5a2d5c1d704720cac0a385d30b1234a42e685ab0d9e24d435380e105960a640d087028b57108c49f8c7d0d4d16a64b2896316ba16a40bb8179178611ac22e84bf09a516a619b83330df61acc005801d0b52037434a80bb145516a6235845d18fe134a261c2ed00e912860bd817d066a258c18d448d9966123453f81bb14dd0b7653b8aa704ae0b721fbc1d3168a054c5e743f58b16195c6048bf687e705e40be864487cb0b3437d43e185a61aca1b0c51904410b7612c8d4284a30b141b040fb81f617ba0acc3f507ee145c06f8c98824b05e40bb82f30d65019633085e907210126005801906de) (ReplayFast.packedGroup 6 0x6a45e9400b8016297a03dc00b00f501ce0058072836f002c25141b3801611820d3c00b125d066e005864e801b002c00641978016265a0c6c00b08e5062e00582e682fb002c253410180160402078c00b01e105ee00582a082f3002c2874177801613920a9c00b132902660058098824b002c4bd4123801625ca089c00b04cd0426005896c81bb002c25b4041801611da01fc00b08e1009600581f68043002c01f40138042002e00981a7001500761a88b3c8017004c0be810901ba1bfc33c896500162efc091870306820d0c37e86f9004a1c44100400b8026037437f867912ca002c19f83410082044a005c00b01121bda005c0dd0dfe0c941b585df00262a5c4b08109001605ec00e81e302a6174c0eb86f906be049410f41538cf2009437e801302f229e454b8293050a00142978a848247037437f8bbf007a1c0a084c6db00262efc381841f022e1bfc084896509420edc33c4117868a2952089c0250df9037600981090112296435940af97722ccc58f40ad83020fa2045ca77158606f4541406183722c0a025cb19160206f4574404988520062023c3510d31010e1a8841f0d3101060a4833d16b900661e38c828027011c009855b008e004c115800b0032022c0208047002608ac012804908de1174235822908ca06dc0258179066e010c030809100fa1ba2030c46f08ba11ac23281b715f2044a021c17902ee2834505804303721a72025c22b04521be436d81470dee075c1978091004a251c4a486fd052216244c586b3066e2d741b889f1061a2842024c04700260d640a5822b001600644c1806116b9004e00980af008e05e40bb8a8314ee1bfc0de84f51585004e056841f015e011c0bb832514ee004c1138089042a012437c83430b2a14dc62f850501ba02e413f4049815e05dc53b8179150619440de8ac3075a2acc60b8aac802702b420f80af00820094025801306822952009c17714ee05e400580130dfa1c3c0c086510e5a012403a40ad815e02b402081170e3200a4398870302ee278208bc0ad0e8e02bc0238041044e1c9c1a180290e620c9438182d306ca178432b858b02f2002c009817714ee19440a9807517160852057c4f7008d02b663a8047808e02b4198832f0daa022438f40ad808e02b45df8754815b11ac22e8abf008e01bc3a680410daa02b402582250e121cac20f817908a2162459885ab0dea052c1ac843d16ba2ce422d895f011a06ec2bd404b8016012a056c04700de1d34235845d066a134a03bc55509aa07ca037c41f00db0d1c52a4047808e18bc0208a2f00460f1c55c4061866e022a023c04703f208ba023c46b08ba08942694043928e25245ae404180860104342837106ea0de433c804713022d72023c1790016004c4cf86e10376130c4a24041868e0102021c6790086011c342832502ee08d4030833d0672085434082d307ea3472030c04700c2010c119868500da01dc037845b16b901de232845d08de05f40bb86e115d2077c16686ae80db011c0308043046608d4342806d154e010c023823300c21a1411a806d00de25a45ae406f80862efc34a406d82f205f40bb82d3059a06e4340868304f20fcc5a88527133d01860bc817712b225740dc8966808f010c347804706ee0dcc33c85db044a19fc235846502f205dc27484db00c22d744d7899b0372263a030c6f1136206e44ce404780861a3c0bc804706660dfc353835506ae1a0c33f84db160a068433c40478cf21a04021868f02f205dc0238b0115d206f40dd8181163227fc33d81f1044a2c6c26d867e808f05e4005801302ee31dc16480750d06311c19b82dd0ce5010e0bb8043045619e433d80470d0206042ad8a76808f010c2ad80430666011c33c82290cfe0dfc1aa86830342124a023c043045619ec33c82290cfe0dc41ba804703020ba4340404782ee011c4ac8b5c808f05e437d81a105c61a0a021c685008619fc11380610cf619e40bc800b002605dc0238075097e012434082d3030229dc04f853500d703441ee40498676033c02440618016010c33f822700970064045404782f205dc246865080871a141a181fd064a05dc1b585e10b16195c33c822d011208545df81d3168a1a2405c850504fe1a04100815318020fdc297868309f20a5c1774041977e1a2401ec41f14a900ee5988663062a327c39b4039824204744ea4035874610e427183bc80670c94234402d82922baa015c60f1439009e15a82b10635000e056804300050016015802d155627740138ac117b200ac54a8035155600145de8ac0805b2a5468c8a7500662b145258a8100562b042488aab005a001401c83fd159100e62798aab000a12145b681e3031500ce5558d1914ea00b4002802b158211d424584b5005600cc5604005800a00e44ee403389da2ada002c033150200ac560897d12fe072c0e48a95154a001453a403980562b041468a94806700ac56081c3037a27740198a74800b121c0fa8cc3032e001c002826d04ca06cc5cb845f03c20aac0d740358056018456040339a322a52015c02b150200cc53a803513ba2aac1d68c17156100ce55e803513ba0eb401c8a330c7200cc38083fa807301b45558039154a2b2423c8b7307be00ea01cc03513ba0eb4558802b15022aac1c28038807700d44ee802b15020eb45588aab006628cc03680398b5a2b22019caa50056))))) (q (q (q (ReplayFast.packedGroup 6 0xa442c98155066201da14bc51518cd09ee28a827a852301dc0f08421028a0e341c584290821080628a854283c32efc0f0874900ee108c19181450402177c2f082910e2a1d42100cbbf04021aa403b81e10e920c8c1a382af06d1080603b8423052e2efc218842d0de61d4407ac0f50746080214bc077177e07843a48323068e05141c6838b0c2e307210cc2e30c7507865df80770d16108c1c5838d177e01dc0a281e10c2e16240148733042b0ca40aa41e1977e10c4379842d0ea224c4354807700521ccc49f858d0b8e02ec19483cd19ee1cf4165823903c2098a03bc077177e086437982150da20f641e8808504ca04941d386648433085403b8bbf0da2086414b8bbf00ee085436883450d1600a41b78733060e0cf416a871b0c16177c5df80770da205245988ad515d61d4214bc077177e1aa45df80770da224d43a48215029226b40ad8733060e2bac3a886d30e7a088617280f7827a03b407b826484332b7c3a44215977e01dc36880d10d52036c0658bbf00ee1b4413280890d162efc38d873307121c145ff8069030229a402a89cc819f0f34697406580ca14ea03bc41f00ee0a5c366842704421ac410a86d704320f1c06784450c42198c3a586150d72348c362429780ee088435882150dae08641e380cf1a2624c435c86c706863232110c077042a1b5c10c83c7071a0e2c0a3842b0751086603b8674842b0e1c4b58387155a01dc2ad82150d8d033e03b86910852033c20086cd079a0a5c358843b19ee1b141a68219180a321c28b80df0aa619a42e782210d7e14541eb429780ee033c2008c070d99082e52d820b0bbd099603f8085002501de067807705f2100421483870112099414b83750ce21a9434d80190d5a156c5564265883e10a417c826508020e1c34989350dda25ac10a4265871a0e2c0a38c6304c90be6214841f07160e3417c86ef028e185c32a808919821c5a17cc29705821d0a14bc29704290bc61d2803e84cb0d4c13242158852107c10a407780ee09a60a48b1502b501de1cb8429083e0e341c5830d0852107c1c6838b00ee0bc417c86170caa09a203bc07701fe26b41e684290dce10e41d181f10a461bac165823902b101de21483a10bbe198c03b43a1935a0e8437383910dd90ea630b8b92872f0e5c1d0caf9010a02c604b80b0872f10a420f838d07161a4c186c1470bae04be333859707423312067c12f019d0a5e1c3896a84d3152c0f0c50518cd04be214830c819f0a5c0f08bbf0ea2033c09786a9177e24d421a412f977e04bc2b28733059609a439e42af85b21c12067cbbf0ea204bc06789350d522efc382868b05ae0aba067cbbf0ea204bc3a483970de610ec1d4873319e21cf416780cf0d510ea65df82d5058e1aa45a1873c872f0c941a38397011a34840604397977e1d441cb85df12f2133c38d439788620d1c3318a050aa904be5df812f0de610c41cb87490be20c942ef8ae716620e8626a80c1011a29421cbcbbf072e24d4354439795be2efc05c812f0de610c406d87330b461cf40a482e313562baa1cacaeb0a8a069e1d4803e825f2efc21d81a7068e0e5405c843b177e0c941b485e30b0e0344354812f01be0e8c643439588762efc1ca81a7834e1d221cac347166e141419283690bc2195c2a440798ab608ac03c40cf81ea033c39c40ff8876069a064c3d501fe03245274297977e1b4420f8bbf0da210a40f0838d0716102417c8147168e1ac426a8219036907861ca83970d62078414b854f0d890e5e1ca8397177e1b4421381470522157a1cbc395177e107c3684297885a0e341c48296872b07841ca84270742051c1cb43a1926a0e5421383750dda0c9420f838d0716102417c8bb4873b0d640a9439787160e3420f8408872b2efc3458bbf126a0e160e4820e86eb0214068815b060201fc5a980f100260bfc4c2816886770d7c091816885cf0b94105c235030907865df820b0d521a4420f8bbf0d52078428c86a3177e1aa421389290d420cec35282e705a61a5a19dcbbf0d5224a4350832b084e0e341c58355061e1a4c0a385d90cbe1532187c33700150786213838d071214340f0856905f23362173c41f064a0b9a105c20b084e0c361c3838d0716107c4b58408860b0d7432142e7871a0e2c12382f90811082e5df820b0da1083e2b08022841710b45df820b041e1bca105cbbf135a1ccc16087490e1a1cf41ae82d5068e022438d842d071a0e2430585df0c0a082c1f742c1866e0d6400542b583ae07da0d3c33706b2069a157c0290e650a862ad8720853f068414f4297869a14641f6856919b10a461c6838b085a185a0f0c38d07120782107c353041e146a146c6570b161b7213fc433174509d657583cd029e09b407c83ab190d09b602083d884cb18ac13242698a4607c20f0c1e10581099e28c800484cb051c1c6838b0822167c0b1420f8b3215a4107423387ce317210fc6671add086e2cb80c084330e8c3664215871a0e2c6538410841f0e341c480e307dd080621d8c86837f2c6450081bf160507de1a48cb483eb24fc504822083e30f3460241e187160e342eb41df8662042a0e4ccdb07a20f3c01f807f00e612ec1dc40b1887a0494058830f060e05b4006836e81630524058841c837707244fd81bb15c107260dc81bf13c906f656981c515f906a631e863f0cc6195c205404d809a) (q (ReplayFast.packedGroup 6 0x62c2b089211302260c1e380190ad611145d68bb111b6023431086230a2e1354598858b062a169406f8913116e2d7c5a880690356241c4ef8b4d00ea020c430420394b221820c5ca5910c2009625f84c513f20ebc03f83a500aa00940c583dc819702bc03680cb0112080c47c84171091080e20f85ab076a165c0aa8860819702bc03680cb04060c3447c4203865e107c0c3c38d0b55032e46383b511b501b620f806d113102a605780cb0152227c0c38c250112219a0c3c817005224344708187004622ec5ff82d70302298c1bc8a64830f08a40c384f110cd061e44f843106a6205c014890d01762ff410c8270815302bc47f889f069e00a4486858513e2249405488e1066a08ac14c40a980ee27c42cd85c10afa165c2da8585069e0244014890d0656051c3a781d71a52082411d84df09ba02a40f281870792180430c40cb852610ac05782030712032c40c841f078e006426087ee8197080c149838907d20224057820305260e241f4842b083e0d4c06583f5078e00642b58bad088a2ec41f988a7011a145c31084d506f201a459889df0b4a17ac02888d500a62d7a1fac33702920d5c471832f07ea2cc433183150b4a0304662873701be246c04684d50a2e2a3c1e0840909562d7a204c6630e6e145c598831501be0afc0d583fd936e090c13240cb883e10ac1ab80cb0db2006417488bd17fe34dc48743e9815e0fa41fbc41f184a21a41f6c3c709810fa620f842b015e0f9447180cb078e0fcc1bc8ab887cb00644bb8868852702bc101841f08520a4c45083e9078e022422280fb10510a4e2ad8c89199a10d2101c0af04060a4a1c5c23d0c8d0a4e149808907d90e1e443804311410a4e21482930816107c1c3890110920f1c5d684450a2e18843118b310b160c541fe893f01be0fda1c3c41f0b0a27c4434859702ab0cc42c58154852720a42118408840702bc1c3833707160f943fd835113e202444a1859b0b8202243f7832f03ae0bf4101855b18de0a4c40543e5815e0e2c1c383370ab631bc0868a4901c223cc459809100d228644ef80850ae90e2e1c383370fb6221c43780690ab631bc4ef89c511250e1e1c3822b086a0e2c3e687fb0fde06c60d8898a87170e1c1158435083e0f9216dc2db07150f962ad83e5021a0ff4524859701c2162c42d8ce911a90f962ad835505c631bc1f28301063a0ccc4db83e30b12212449f88ea886b20a44bb887a882310ac6458019118d0a662cc85cf102e078448c8271059608e414c81a11175102e3fd858510311026443804711410ff64f885a511e50fde38e88ea87eb107c50343f3883e10a447183c7175a111428b862116620c542d280df11aa2bc446683ef865631ea065c42911c60f1c22286211662169406588d487db10a420f83e907da0064197890113e20e361c6859687db231c2c288e287d321ec00c88a087cb231c04889430a2e15021f1c353028e27c404881d71286145c4b843d581be294a1e8ccc9035e017452943b780fe004a1d6c18105922ba21cbc71d15a2120a0cdc10d147d02be0cd84290f7602bc5ef8780852b147432f41a9868e2cac4a5419b852a1dd40cd80890f2d066e1d687bd015e1e040d487bb052a1dd40cd87b5068e296c1cb85de875b06a463a87ba852b0a5425e87b485870d7c5c1429583521eec057878102de357c22787a10cce252c3de41a9852a02241618797065e02bc3c0841f052a05bc3d08351075a1ef466084db0352179c27743ad8ab602bc3c0835907430cdc4c18a98858701bc3da4295815e1e0414a87bd07420b0a1d4c3310d3d0e863ba8c450e950a562678797015e1e0414a87bd198219541cbc66312960b0e0b787a0852b02bc3c0843d0eea0cb40a289b316fe198c2de87a106a2075c2aa85d309aa0f0c0468295007a1ed214ac3510aa602bc3c08359046e145c0eb83510406067c14983e50f5d02be14a82c30f7a02bc3d08cc70cce162c22880890ee90b0e26782958f2e0a543da835314b6177c59880c10862198c2aa808d09aa24f401e87ba852b1e5c05787a108620cbc14a82a50f790a563cb80af0f420d4c0a382c30eea0a543d483970f5e08e469485970b4a0e821cbc2950f2e0b0c3ba83550f521e5c2ad82e319621e2c3b3818105ae325a14ac0af0f421e5c63987bb083e0cbc0eb82e9072e1ebc2ad82950caa2cd428289ec852b0d4c0a38b310cc60a542e943a1926a1d9a1cbc79718e61eec20f832f05f20e3632b854c85870cbc05787a103ae10c41a9814713662cc433185d3062a154c14a80c10aaa08dc06f85170f5e023426a835507822e9c161438b866608f432382f8851707641ad89cb0c6206b408440cb85c60612057c0af01961ea43da830d0f7610c41a9831f05150c361a9803c81970c3405780cb0f762b7c2ae87a919121e5c3c58c4f13c1032e05787a906560c342188353083e0e2c3cb8cc10caa2cc433180c10aaa021404684d500fe0f041cd83a70026032c1ec438b86ae076411284a9140d0e2611483878ab62a5a057c30d16961d9c21883870f6a064419284690bbe1ebc1ad823d015e26da1c3c0db15bd045e2118116861b29643ba40af85be0ba417587af0f6a02bc3b3430b844a0ba44ec4307861626da17fc2ff136d0be62cb86670e6e0c5428b80df0e390abe2ae8c6e852308ac0f0c55b16c101de0f080770842) (ReplayFast.packedGroup 6 0x466191842108560d1408d8443048e04640f643db878e339a093c42b003104860c081e682370c8c093811b0ace1624090849c824f2c84191811b024e159a1e4c6c110750e960a2859119c10a7e168829e852b0f1c14a8cc084e7148c1718540823304641394189874a062208dc4210235071e23381c6809b126c02643618a8a1c92158c34d06c102ce15880b2874f070403b43a3809e17aa0d9c35b036505661a6815887130d146a4436181ca0d820e1c41f038509d61a98274855702ec5fe4275874610e4598866302ca058c04680df14a2199426a8bdb07fd072e16c886c838f115c0db41c3864a091a0e0c389079a30142938c66835b136c5e5402183b206b401082aa837b192c50041bb80e61ad20dcc43904e900862a28020813f0e9c0dd81bc80c3027c03081c11a71018653781b914fd012e02580610382071c56b41bf837e072c4ff81c3160101860308af28783342c2a6832b10ad044608889c713a6049c4ea431b88360c6a1d3c1bb13dd041e0d581070bdd0c6e20c850106350e965d3849f1a2e309a0c4cb7d0a5a127c0c483fa87430684367414d829a02621c4c98307110e36493862c808301041ed438993022baa0a6c14d1541020604080128043134426480208397072c0df42b984860ae21c3c6610bd22a2a07cc31f08d903be07c80ee86df06844c640ef81de004a19ec22b0c110c3e215856f0b550b1e6b889f0853316d418f834303ae328c694429385be2bc211dc0c306dd06c62ad8cb080ef2efc0d8836300ed074606a813c836301e405780770362074444f8345041e2c2c0e4886683a305bc0e842038676104c0618a4c83a302bc03b81b111fe07441da889e83a306c403b807911fe0d0c0578029121a10f45a18919058e0dd45ab8866836301bc03b419794b220a2054c2ed175501de03c8077015a02a41148c7e81970cd417686de815301e405480cb11c225dc49a886681970bb41ab8335044a196c36c889f184a219a054c079015e032c49a8197078e02a44344197883e10a422286230b1611444348019107d032e20f82ed06ae0cd4112865b0db210a40658d5f0c4611141e383f71141032e43483ed105102b648f807700f202b4267820316fe226446d841f09c60cbc042854d0caa2cc40608315011a037c03f83c107360e9c00980c3016e0c2418882430c1e3372056c91f00ee02bc49083c702de2264215801911b602240ef886080ef01dc0658079015e0bb42ad8197005223fc486832b015a227c26788e103ae07440d8886683a300a44868337188e246411c82fc815b00a4486832b0e462dd4470886703ae262c05688ba832f01e405781970476133c0e88263118d0746198841f052607442d5429390f6098e2638c148477107c26789351052212441f85ab065e07462cb86570a96141460a419786b20bb42ad8093060236041508b75154e296442d8853059220d2065c0af11f2247c06588990b56165c32b81971982236a0cbc4cf00ed032e03b8079123e107c26788db065e0dd4430839f19d101de0e88197015e08ec03b88ff0b0a249203bc0af032e08ec20f8077019610441978187120101de0cb80af0476022403b833104c624042d582919abe165a131c3c718f5072e0e589f280ef01dc434419780f2054e1768359032e054a0e8c91f015e107c0e8408386b2020c0a9423b870e227a03bc849191620a2001c0770005078603b845282eb0cd41484079977e01b6057806d00f205d40f08b7f041d0826211893e83c305d403c80af11fe083c48f8325102e0d0c014890d05aa0d942f084cf11c2075c32b853b03c22f1a005c33d00150806192834306ca17845e481d7126e0786207825282eb01bc057817500f201b40f08b7f1242022402488da83c301e447c81e103ae330430e865c83c301e40ba808911b5074647c8047124105d603c806d02ea0cc4228841f073d05d6430817503170c9420f8c9b0c2105d60b78848815708e429f4079815601e4036835911fe0c3c40b8359015e219c2118029121a24fc05d85890cc6062c492894b084a05b445d80df00d205d20c5c0af102e219c014890d084624fc2c685c70b1e16e42d885890b9602ec198855b0316238419a822b03c20e0c45d8919058a01a40d082390a7e07441318517095e13fa0c5c33103ae07940c088ba80f301e4055c16f00d902a61e3897711c501e6036841f015e02a43fd8079008e206203cc3590ab629643e6833700f20a843f787e3100606043708a98815302bc05480ab041202240c583c70401062e20f8429088a188c2c5823b0e6a062a11dc90f169a21a2104c4cf0155062e4248b4d11d502ae057841f06b202ac065830f0315032e06583c711c5062e21483e481570d642ad83a114b2107c424883f065e075c5fc854c81530d6405583c7031602a4044820194b221a20c5c0ab078e062c4718429135a0f920c5c2e90ab612fc10040ab935a02ac07d841f13ad02a62ad80a88197231c39a88e28157107c4248351085211145d8862709aa10f42be883500d2353c05540a984560e02036c0af015201b440b889f123e00a448682d5064a0d14107843108d20ed45738d490722246447f84d501be177c2f2835b1662198c2d880c10e6e023428b8b5f1176067c03481cd030223840ec8227095101b6054806d061a02bc05480cb00da10a420f881106a6))) (q (ReplayFast.packedGroup 6 0xf1c0e08bad088a103400d8620816302c420f80c58e820e9a00dc355003502c620f8333016202d641080b504be070444340b5885218843118b3107160a3412383f1110502c6214888b0ef6024e00c808910e501f6004807d0ff226b43e284170fa9020e03787f880fb00244d6808300fa04641a2841f0e260a5c424407d883e1d0403e4083910a0d1c0418401052e221a041c429110a072c0e1407d852e23e2039c38b0c45007620f8b1c80130074004806f034a23a43cd893111d6109c039807d1086108464088ef078e111431086630c2a11da03ec00900de00740d288e9010601ce004801d034a2304039884319d2164c3308cc080e70024037801d034a23a41ac81b101610076004801d0f3601cc47783c7085201b664188c10112077c421401d803a01cc004833300da1d7c3ff841f08520f1c16087c5088a188431183a70cc60e2c241406d866610fc03e841f01261e440e0808900da1dbc12f83f10c460e2c3ce4093883e3304197865f0ada17744d6876f02ae097c05c808b88e602ba03ec2c1066601f40e083a70802022c31186250b16161c228840107e20774422407d887e01f420082a280fb10fc03e84210b02188c2c58ce90716070446183f100d9022e22383c7109a288c480407d909a0a5441c40738012007415087f508520b04421848511d610041f88b7711ce05d4460401d801201bc474879f0ff210fc20f81c100da10041f8825f11e218942c3801d01ba22aa00ec429118a2ddc494884680130314004808b00de1e9c3c481c1015e01cc10386690cd6173c2e08359087a153c0b68b390f4a037c046851907410026004808b00de03140398153121610a41e3874b011219b442885dd062d0026062807d00121eb4045806f0f4e24c4057842706b21e4c0eb84db0a52007203ec0090116031403787a706b2156c176809306021e246c087a507a201f2004c08b016a24c406282ed00ee109c03980b1073a153c0048007013e03ac1e3826f17fe06ec45840eb8842339c39a88d081630bb411780b080e710f404580b506b22ce40b680eb012e12fc03983b8816b0314037808b06ea2964428409f9076006442b408b818a022c04f8089016a1d840218806816b0e9c20080b5083e06b43d640b5880202d41e381f9161d02d62458856813f0314037817d0116027c1608189087e02d407f840109fa01b207fcabb156a13b420f8bca816b296442b409f870214e4062808b00de05f41608189029608bc0da8c4b01fe003c21f80b5013e10042384381811608bc54b42078e961eb20c4c7eb12ee1f1a087c3bb14ce175207fc52d03122e9c5d0807700ba10041f540b186b21b62045c06f018a05f4207806f018a05f410382e30ab60f4425f80b1036a02fc04540b186b210f459c816d01fe043c058420780de03140be855b16ea0bec10381b485f710f45d384a5077906d621f87e1106222940da82a3838201b202cc05919d5081e0df8a67097e012a0dfc70b189606fa0bec7a7100205f41d38401099e242c3a583c7177505f640088cb0382121c4834131878e077a07ec20705f602341ea82a2818b069406240c9810e0e72062ca5900de031406489ad0f95032606280fd010a04c4064817c836f14f457689ea82fb01dc2008351083e2d1c26a808501621682098c0c501fa10fc098856500d904c60988401010a0fc420f8351008e2ea45a3828f0a2e135416f861b07ca1682098c7b90e96199c32b808919821e5207ec41f038203f2092c4d5078503f621e835110c210041f88ba9168e216428b84d506ba1c1c5d383bc8193064c064843b036d031606289ad01fa0a843e840fd80861d62062c9ad03820ba41ac80c50ab605f41c040c580ee10041a8842905d20ccc1ac8af70c42188c33185bd0cae154c098847d0a2e135411e87070e3a03f420f819f0b42023409284890a0a03121f4c2c507d106d620086b682fb10f40a5847f0a2a06d426584c509ea05f429e448b86621b221fac51507e9121e20086c8890b052c1ca44838c2a1fda23fc4e106c200fa23ec74b051e18544344475884211d223cc231087e334223bc54f11cd11d61a38b24848b147c12244738a2a2cda1e1c08d0b4106de09283c3077e132c0db447195d601b20fdc4b109b207ea237c239069234a4319446d8656349a235c0ed1a050bd61a2824b88462f220f3c1d703ce092c61e424f811a0bd20f3ccbd049e2a4c0f3446798922ba205bc301016d10d621a887c88cb21f421a888c88c3043c5fd445f85ca360222ec243018e324222bc8af047222d2229c7370cd2173c365444f98e219aa21ac18110e110960c088b486230d746c042a7868e0a9a183c311060d106e198832f0f85106619583310f8d104626d8498881f156c391440d8fee14643fd440b886e315a19ccd610be10a2e19c828a83ef02340fb43f39332136c1f9427f81be09fa14fc5bf0b9e0a7a204c41f0a750fc62008429069a14641f8840d092d0fc630a80e507e10ffe1998c6e87ef068453043f586720b7c11e80bf04f107d607281f487e716743368a1a84bf109c55441dd81ba20ba096c2fb04bd002e1ae800a81bb0d7416f823d18720ce40a581dd01ba2e6406f8069025a02e428a8ca087170b7c1c543f18a320fc21f4c1a102d50f9604b810086330cdc616424791e62ee444341ed869e1c4a08dc31912a9) (q (ReplayFast.packedGroup 6 0x79205ac1ab0bbd012602481c9031501260378049085202d431081c1009201bc3ca800710f2237c2c288c505ce234a024c18b039206ec03780370092242c19383a700de107c0c580070ea6245c068854d07b20f7432a84130a222db41738312809301240da41bb836a001c0378049113906d6003806f08521dfc01b87a7064e330432a86c904ea2cc433181b4836f0b2413041a59abe086a0c5ca59031606940038827006e214441e8327011a03040dd8596831711d40c540ed81da11720c5c1a5011a00dc0c5842b068a059459885df036d03ae21480ea836f0f2418f836a834f199c2cb8623034e110a0dac1a700ed069652c8007036a209c01b8773036e0694423822d1681069641e88510ee61af44198bff034a06040deca0b008a02944e641b7800e06d4413842b107a1dcc00c8864836b11d4186818b800e207c190818a836719540d586c8835b0e6c0e3866483572cc433181a78c560c520d2c83d034a214200fc2d3003d06965e28832832f24c403b418d97fe0b72003c007029606220c5c3470386296a0c4c43d06c211fc17883bc82fb0f441b7415594b21dca09fc3c708420ea2097c16d02d2104c04d809504d9001e21e816f08f20d64176839d1386001c017818c81e30cec063813c819b03cc172812f019a04fa05bc085016e01fc07840b786be0cec0b680c30476104c05b412f968603cc10141198c2a2ca407c40fb85fe0e2a075c82d00321db206ec81f126a21e201bc1a5006d02d63ca88df083e17f2058c0cf0bbd01f60dc807680f32d1459a881e807f00fc0de89fe807f00fc5f68ae8807f07143258af2805710e43078211078a00aa01bc03f0492007421f830b006e044c67e8a15130100de4d68073007e092400e8037074e0c2c03781a705221f2a039c03f099e00fc124801d061610fc2b08bd5087e092400e803f0616158401b8073074e0f7c071810d149101ce01f8249003a0c2c01b83a7084e1004058812e807f01cc03c8037049200744d6807d0a2a296401f87cd0f8206cc3a987c880fb02d4039407980f2100403980b500ed01e603e842b00f202c657b86230cae102203cc07d0856107c22186230c422cc460d8079049200741a98497062a037c4d685170526357c42c407d935a01e420f84290886188c01b83b302f901e6039824917a20072039c9ad00e600dc03c841f036a106c03e839f08a101f63e585a90f8501e603981c100fa107c1a98741016201e443040b198d2062a03ec0370382107c0c4887b103e03ec5114073806e01f403987df0fa20b6c4078753103211cc05c80b103a501ce03e803706660a5c039841f0e8201da039c82d1142288c039815480fb00dc07580dd036a10a419981190fde1f0c3a9807d0fd9046601b8cc10032195432b8b3105f21d8c18a40dd81d604643e180dd0315046601b81190f8225dc3e940eb81d60a5c0cb8515083e1d0441f8c350315065e14b80eb06a610ac20f80190e2602ba0c5c41f0662338a08cc119198103ae1998037083e062c075819710f6207c039825e832f107c0c440eb831608f4174833301d6148c11e82e9066612045ce418b806e107c14b818910f60fc443b41899982197c2ee825f032d05e657c821703e5054e0d583b6829b10e40a6403f87ae0f3c01f40db8a8e05e201bc24902de007600e83a7006e156c174833307be0e0c637837f04560c2428a848919fe06dc22c84550a4901b62ad83fe806f002400d83a7003a00dc17480db02a60d5411e89b70b1209ec49480b9083e074c3ac806d0fa1054e06d89ad14b2054a06dc7df00861d6a01bc3a70036062400e800900360e9c01b840107be09ec1cb841f0a2e2ea201bc01d0012006c1d3840107be062c19e803707e2209435b8876806f14542ad82e90666036c50f827d061209041be89b5006e1154292853c83170554200841f035905561f88896803b05541d3801b0316007421383430c2208cc6a3418b831600244d681b594b21f020aac01b031600243ec834f02aa0e9c21384bf0ea620245b789290a2e1f2c622855283170e9c00d8009083e097c31685e90c22062420f825f0c4626b40becd5f104d05561d3801b001205f40aa818b0369070e2f081bb8cae290a0dac7d9102a322c3b2415582aa107c1c6825e82ab022420f81ed04be209c0aa8622834f1f644cc880882fb0e9c00d8009135a05f40c98343064a0dac2f0858b083e2f2422887c2832729643e5417d883e07b40be4189883e07b20bec25f0c4618b432b85e90c22330443c41538fa20fcc3e4412f87e2224208cc657025d03fe27d84b9007d03ae28a8cfe816b064c0d34079979220fa036c3c7061d006e00480791102006c05a88e9074e01b40ba875311cd01b60048079110210ac3cd88ef078e01b205ac079003602d426788ee816b01e400488810c821e6a00dc0790f3601e405a88e911820024440842b0036006447780eb04c6210a075c079016a23a449a801a816b01e44608079001222041a2841f179102c6067858880fb0e2c17c4079834a006e00d87f5001222040e08aaf11d5006e03e800900f2006c3ea855b0666142c3fd875318de1fda03cc00900fa0a5c058801b0ab60ba41998079083e1c4c19f837e8163006c199841f016a156c1998565110e0fc46378882803702c43ea82e90035037605c84728037107c21587ff0ebe) (ReplayFast.packedGroup 6 0xcac07382390a322e3465f85970b3616642b185c10b9e07fc367403d977e001c01e8935041d00fe003820e807b001c49a87b6806f10bc3944021884a235a00cc0070255002e1af816902da025404d84130081001e01b80068013089c08d8008800f296400c800b000e214c01e8020800f00640058021007e1f1c20f80070e822dfc411403f94b20084003803f0196010a010ca5908520124023841f0032002c003877110ae027c3e383c7074e130422283f11046189c427814b0afa0082024ca590032011c01f8335000e089432d841f00161dc442b83ed1045011e52c80438032002c037885080430084225808d13d220c200cca59003100f601a800680330124021803d074e0cac0058007080200643e88a430caa06ac5bf87c08033107c214800b00320f1c04987c3088a1f2c31080470cc618543e4403d80860124005803d0eb1012652c803f000e02a401f8049099e0cac20f83a700ca0464049828f083e002c0038d230a9a0e1c4164065874e109c0058865078e042a024c00b00de1dca023c2e31756001a010c33500422eaa00dc1d101e1002e00d8025008e002c02480790852019420f80c5001501e620f804700160124062877c80cb223c00c808910e9016e16b8a64808f016c005403d88020e9a005c025000e022401e800b03ba02240038047078e1fcc0b780850fbe1f9c0c0807900ee05e457c86e50299011e2148082807b05bc093401b82de001a005c20303ba001c00581dd01121d7420f81a70cae3302005c16f0eb50026113828a800f0024003801b02960592004c009008e006a004c009000e006c21e803d0296002c03287c508fe0d842ad80ff045625dc3f4400b8012001c00d803d099e028a004c025000f0e9c00d8429000e002c040803d0012094442683c701070cac08540818036002c003803d00121dbc12882028017001c00d8009087e0b040e080770e1a10042b0800b04622c4a005c01b0582070403b803d0012002c0f688f0800f10a400d803d0012020404180e9000e1ffc3e283c708421114311858b0429001e00d8083007a10a404080e90192001c3f487ff07b61f12074c01b06b210f401e80090ebe0e9c2a7878702da1e741648676810700f400d8009010603a43ff80eb0ff103a60408083003600f40e08077001203a408c80ed027e153c47b40ed909a03ae20f809281d300f42148847026223f2051c0070f8a11d43fc40938852081a041c03d00de1e7a040c01b058200f40ee8082807b006c01e800900b707040498076808f107c00480a304bd00f600d814b031200f4040805b083e011c52c87d08103016c040803d807a019600d80c9007d00f61a8803d00b6064c1a8841f14aa016c032803f099e107c0238a5910c9028e19580e880cb016c032808194b21d62032c03f02aa133c00d8009007e0e9c08c8429065606a43d98cef01e60b94076809d03a2020202dc01b0582016c20f804703ba0d4452a80251029016e02d82c10035016e0ee8765003607742148009065606a4012876a803b0f440f7401b80b6006c0c38a591041006e02d801b030e077c00e8a590eda1f042ad881d00d2277c267800e803b296420f81df003a061c02d88270f82208c1a8806480b7061c0ef805b074e107c0d387411abe1f1202dc0eb0856006c1a785ab0b3a19b42aa84d5042e01dc1ca8a510e7e053c02d80a2842f061c0ef80eb0b56165c32b801d083e1d0420c8a4281d7061c0ef80eb083e1d040d38d5f0eb101e620f832b00f1077e0ef803e834f10ac0d341df899e006a0c3c025003505961ca80768037059400d818714b220b20c3c1dd038200743ef88a1111e024e200804386561b2200dc3a7030e059421381df0086006c3ea8251012620820efc427030e0f1c0b281dd083e011c0ef8820840f0d1c1d841f3863e17fa0c3c165030e00dc3be4187885205943c2877b1296199c32b841f065615320b2c037030e05940f981c1120107ce1a9841f0e261ffc0ee8a59109905960b283c7030e0fbc00d4187883e05942d585850b2e15440f983a70802061a0f9c1dd0cae0f020b2c1650406107c00d87410ebe00fc195839f171611443b7416588560d3c0f987ad1296136c33689bf0b3a0594046820715f202ba103c0e30ec200fc5c58c450ee107ce0f98203838202ba0f9c41f0e8207cc0c3803f171629643bc41f3883e0cac20841ed883e0b544f1825e83bb022401f4127807e00dc3f58761100e049c3eb4187883e201c3b5832b030e1f7a026c0e10099072e0a18a64839300d403b41c7849e33ba0e2c1d7074902ae16480aa83872fac5d941b383422b3a06ec1c3185901ce5bf82fa80e3006c4764049822a01ca00ec249003900fe52c8049007e0d8c00380dd00e203ae603807680e300fc0248935083e00dc41d832b06c6001c03c80dc807f296402482ed007e03ac60a85410a0a145c20f807081d700dc0248935007e10ac04f8327083e070403b807983661532038c521166900fe0038049126a03ac0e2803717fe00fc20f8c150a0a01e432f856d19d100fe40e82ed0ab612fc0c08541075a012c01f8add104a0adc038822906aa0acc2f941c5809224d4003803714b2208a075ca59009224d400380ea83870c0c62d41bb84521aea0dbc1d705f9050e6278a670285027e04f8770836b0bb40a0418b864e06040db412d825a)))) (q (q (ReplayFast.packedGroup 6 0x90c0e88122805b089411480bf0396008c1bb802d005205bc118804700b500b6034815d007224ac016403980460454034815d001e04540a4802d0bd6014c02a805100c214b415f83fb04e2254403b402d822a24b435a89d3172e00e405989c880570134114800100460ddc0e5822506ae04fc197802b02c625dc07680190582051c014814f06a6035c282846317ce2b7c06c8099005a0554154870d0a3626fc095859709aa094c0ea81530445035e1a983570a92195459885a50a3604ac0aa810707f900ae0268225027e24d4096401981da0b040984001809a02fc00c82250316035c0748001039600ac16d80d1027a05820b3c16f042d05865b2893501e104f60268019017e072c0748001044a062c06b802b03fe19742dc828081b7088c0b382be81af03a414782c905a207fc57f80d080570d5c199823d01b609e200cc2290056035c1bb801881af072c05f8225031603a401581ff030208a413681f502de085c21881fb06a6035c2aa86670b6a0a0206bc1ff052609b426b80d715c613b453540d78a662b94284850714d607843018274805708940c5832f017e072c06b827d0a0a0d5c074800106660e3c3188407042603442a486551662198c14786150a2602bc09e81771a26037c015821716b6058206bc21301ae0342109c21303960ccc1ab837f039602fc1998277047e08dc13e8407051e343405781150a4e04440b789bd12a5084e05c89ad054507d60e5863483d70cb42dd81ea839708a40b9c37905d20062096c97701d9032e2c7858d0b72171c096404d851a084c011822b01960cdc026817301960cdc109804d188e098c146802304560a2c0a6807103020b240e5404d81960b0413f828d0426008c115828b029a09ec034802900e22ffc0c082d714ca27342f5802f14e228e402a8a3b14c2013453440cb851a084c011822b0052032c145814d00e20604066832d03ea098c16482e704f6072e17681ca85cf02ec5b881a283eb191417182e681970a34109802304560a2c0a6802900e2060406680cb18de0b8c18082e70622108c13f8ce10b122cc4060808d17fe13d40228c028197098c038814d019614641a6828d004608ac14580cd084607d413d8bff05da0eb2109c21314b20332173c0cd051a053413d8069005201c405d82d705bb28b44e98b5917e9084e10980890515084e0f1821285b707fc16b80e8856725dc130415b866e0acc0ad80d085670b0410b828f03fe114c386851703e201da0d2c17504d2112405680150566153c08581a504410ace0468cef0442024405b81d906b6089c68741a3847202ec0d140a98152085c0148231052e0224577823a8553058c0718130854700a458880f0853b02dc0d08250800f001c22b4299800e10d20edc00703b509c600382708047001c0114017800e005a14bc0070fb90a5600387f08527001c343428f800e1ec2146c0070f450a2e00388c884ff001c444427b800e1ff213ac007079509b600387be84d3001c3db4265800e1012131c00711e90986003885c84bf001c4824251800e2452127c00711c1091e00388668483001c492423b800e20aa119c007112908c6003888c8443001c44d421b800e228a10bc0070f0508560038812841f001c3a2420b800e248a103c007119d07fe00387aa83db001c40241df800e24320eec007121106ee00388168357001c40641a7800e206a0c9c0070f9d062e00387988313001c46b4187800e21f20bcc00711b9059600388e482c7001c3f24155800e22ea0a7c007115d053600388ac827f001c4544131800e21c2095c0071169049e00388b88237001c420410b800e218a07bc00710a903c6003877681db001c41b40eb800e22fa074c0070f1903460038768819b001c42540cb800e23fa062c007120502de00388fa816b001c43540a3800e247204fc35308620a3433385970e6e058c28b827e8137001c5df8910812b0d1c5ab407d800e222447a875300f9024e00388d70a322382041c007113e2b2c4444081828e133203cc01504d201da037c00700f101ae5df80070709019600388dd05522422023c00708c900565a58bbf000e005401e816f111a011c03287531209019600380cd03762234484842f099e01bc4674047926a001c00a820f0f55005649a8015004a00fa00ac015008e00f405b8064802b001c172803d019a011c03584cf002a21f4438843505a62ffc00f84f715d10056217801500df01bc3604015800e133c1a388a9002a01be03785de80d7001c023820f007a01ac00380cd0f060d1449b807985a61e32023c06b000e01e401e8089016e226c00389150696039c11c88dd0a32005c02388b880f301e4035c50500d501e6003803d019a226c2168bc10caa01be172835b06a6198c2a9851708d60e641324065800e1e0c36987b080870d1c105403d977e001c01e804300e21e8c014c0070051010e49a8042809325bc2a5404386ea00f45a580070f562234484868d14e501060038b2e807b0dd40218c75000e0344020803d0232088444a4043808200f41b18b8b0462012408c8043110501260688b8b0c22258451585df0bc2198c14c8acb10fd0106012803d17160d8c118832b068a2a3405a836a807b010463a803c808324d402040478316335414e4021800e0082020c007113623ec3db809100822454021c2e501a203da020c34f028e) (q (ReplayFast.packedGroup 6 0x3c202dc1a9014900c65b28b110caa02e43318615011500ae078805b01a200ac1348031082a03e40ff4031831600ac13483470012028c1ae803105be34cc33185530a2e01cc5cd403180b600ac13480d101e210540ff402b80b6034400483590056145c018806d03fe062c07482db03020b8c2ad8c6f07060c041148467057500c600482a10316016c14780f101a2108c19681ff017603a40c081a3195e1722015c55b00120d640c5805b01460344078802b051a00045e881ff04320a3c07482cb04720d3419681810346171465686630b960c0c2ab8c53053500ae0c5805b06a2075c2ad800906b2028c06880f1065a0514074806f051e0b8c01885570066199c335819f0ac6170410283ff05b631b401540318012062c02d80d101d201bc14782e30ab60d6426a83ff001203a402d80d1031603c40ff82db017606042d08073013a025c5ff84bf024628dc01882f280df075c05181a1006613540e080af01ca0f0c04f405b80b62dfc004405b81e2062c1968009028a0a3402d835905da156c1bf82a1060207fc074845f02fa0a3a02dc28d06a2062c0eb80a304d2153c14780490cce19a4335866f0ac6173c2e085e906ce0a2414382850066049436740498c2a035a019c351089e155a004c04901e2085c019828d00b609a4037800905ea062a004c269067200242b08981022604ba004c009025f0a3c094c2cd01d101be134809503fe01bc134405b851a0bb4000835717560dec0c583031a5a0582019c21700b600cc09482ed1902156c097818d03fd04be02d803318fe32040c581d70ab603a417681fd066210c41a9814519960ccc1ff8309051e09bc0d08a7b025e02e40e9821d17f904be0af84f5027104a61988d2b04d1012610b80f101a204a4198812f04d2105423481ff00920a3a097c12f03fe0ba409e828d029300044ec413d85d207f402d80330ab60ffc074828f03420b440708a7b19722902097c43108460aac1048be901be03842c48077051e198c1aa82e30a460af41808c6f185a156c000855509b600ea024c049158e0b64074412986a6085a08bc26103420332083c325065e05e207cc029051e09a406882cf064a0a9c1d340eb81d6077419180f681d70c7c194810a81af03d403b40c58042097a05ac1e5164e16ca051c42d0405026e11882c101ed011e023820680af156c01dc03b034e026c02b80a30e1a0704120409b8252026a01dc03b05da041a01dc0570146070412080330c2a19bc2f480d7016a000401d40b580ae028c105802901f2026a01dc1c10482005407580d7018a0d7c02b80a30c2a199c32b858b016a27641bd809b063a08e4211854b02ae096c01d40eb80ae028c3a9821a81af00cc0e0824100ae028c30a86690b9e146407580ab0052026a02bc033007e0d5406b821b0252026c08b803300ae069c09780b50d7602240008165064e0f8a097c03301ae086c08b8423023603140008185184a1624670816482370a444f840578066046c094811503b6035c10d8033025e04f40f8824101c6024408a811715be2844520805717dd04f619b8355022e00041bd412f81ae086c1a985170a461cdc0b8824081af035c2a781a681af035c08d803281af035c0194129805200ca08dc11b01d5048e08082b90025046e05a8029013602ec08a811705ae01a416e411785c6041e01f8032815b02ec6188a2a8037089c5c0400b86be33b40568d230016006c128852b04cd03ee1af812e81b7350c07640cb864e032c0ab40d9868e0d4405b40d7858200fa05fc16f019902ce4bb8206814b05bc146409f853e0ad204cc347049501860f682d302c5016e6228cc680b304a45224053868e30da019c26d00662f7c3c2403384da31e40198779022e1ee2019c03300f21daa019c03300a602bc02c83d30f71016602980af00660d4c02c877908462fa202cc053015e00cc136870d0f660cdc157405384da014c3dc855d18c209b2029c26d086600cc1a283910bbe0f341fc4033813601643dc80331696045c3bc40338ed600cc16f805301be038c0578523184e17bc5788ba680671dac3d9805900661ee2029c05900a61ee202ccc7904d9014e18a8b310bbe17c416c878e809b157440a404b840e05e420a829480930b7c11e85df01f61782023c02d0176011c0248c7510fe0d4c218809f11c6038c5fe4049808e00b40b281870176074c2c48b310cfa10542d2824f02f209cc0c44047809205940168209005a011c12484bf009a062402582e317fe04fc1c1854100c208a402c8402809b16242e582b10a16093a024c437009200b2025c179082a00b2024c44d0816156420a88de808f156c20a8178805b2efc08d402b837e299c0254001809a0894000802b005a009c14a8935044a009c52c811a80770124620850501be002a013c02d0052009c0f6803992ee24d407b4027805200b4114802306ee072c05f818114ca256422d82c900a6015402d80a3016a00e44c5821b0b1200ec1838211004e011a02dc02d039600a405f818114ca0b24029805512ee0acc01c823b03d216cc2db8a6b1662198c01d85af018233140cf80a509da073a02ac9770325014e1148023126a06ac160837706ae07b414b8085028e0a042d98b310cc6014c1a984310aa6331428b84d501b62f9c0a9405386a60754106846d043d011e0a081b9008900e667780f315f6) (ReplayFast.packedGroup 6 0x4c5ff822b000200f4007802100320cac12482290ab60bb402e80470016023c03e405d971206bc02e8140808f0fdc0c440198042003c01e832b000208ac09f81d7008e05742a780190256051405a4047800208ac09f81d7001e00f41148131069e02441768935008d008600782ed0041011e09f80ed0846034c4e040218ab60004115803d00420a640488047027e075c007807906aa311c0d8830101da28f454d4079800208ac01e802105320d3c0a38047027e09240038d290b2e27c2010c0010456011c09f81d7001e00f4195815d0a9e0064010814508462c9c2c4865502ae097459a4047801e00f4000822b0452011c176854f07a207bc010404782fe00f4000822b0452011c1aa83710042002c5c481ee808f08ac01e82990302003c00089f10b2e162c0d884510059003e012803d001e01e4076822b027e108c00081d703d5003e007803d04920604115829509d6011a007c03d06560924000822b17fe025400789cc812b0254076808f027d025603482950326023e6ac8d31131501e607680bb02c500f6038803d0002053c0f6806900f202444f8859b0afa029a01ec08f0027000401e8077010a01fc0778adf0186004c21c83ab077e013c0da408f800208ac02480f7029e081c4c581d70b122cc42de89f104620d6421e854f167207dc12f40798082026a005c6b518a2300a002cbbf00070b9401580ab00f20254176800500062e2405b822d05d6019453381b2800700a41768079000a05e404a8135058a018c03581dd00ca299c085820f022a108c06580bd01f608841358a6d1476023c00180e70c1a0992002c2ed00160014113803e800b01e417680ab053a2e2404a81c100ee1464541852f0009002e17680790156018c005829d171d002e176809500f204d451f800b0442039c03b8035007d025603c82ed04a101e61628079015e025413040af815e00ac01480f7016704641d340af858a1732055c12b05d60bb40a7812701560f3408c8076815704dc1ec40a58652070a026c04d007500f60fe803c81470cbc0f340a183322fea04fc231052e0e4c11d401f83da0a5400f8162813b008c0154071805200aa037c1ad02ee0e6a020c07100de010404f8351066a0272038c04100520d3412f40418052010403880a10076070462681de8143027c01480a1040e08ac02080710382077c22885890b96156c0ba8383029e0fa412f40a1805201045018070808300a40208231013e07f4000806f1abe199c0e082c303be1354273406f805202ca020c09f00520544020811b00e201bc103898b0b122cc428d80c10d86077a020c029016600a404f8151008201bc03840418052010204fc029097a0772030c1bb03da04640d5403380b6018410a402b805626b4004402b805600cc13481ff001201e406882d5063e027c0e080af0d56059a04fc18b006609a40ff800900f2034416a8201051900ce00482c1042e00cc19b81ff185a31bc000855b00760cac66386670b6a0224655818a813b00046164099985a0a94000408b805200c404580398072081a045c0810492060412b82c904b20b5c0458031053203142ad803b006216146a180010d7600b2045c2951a8602240c94081811604c4014814f0102095412c813f0062058c2ad82cb007616140958001029a0d540ec84a90caa1522045c2c10116053c12b825901b5022e16080488103053c16281310ab600ec0968081066e00045eb814c80fb03b407b818114ce07f45c4811715ad01ce0c4813f0156081a036c2c71ab1019e599831480b7016c16c82d703b9016e09382d5029d015e02b802900b60c9401a80770d560b640a7405780ae016e16a831f068a0e4435585df019e01da02bc029076a01c2019c15b001100c601980890012016c02b80c900da00c400083790456089401d80670b0a08ca033c58504620b240f784db00cd00c6044806d0062032402d83570152076402b8073066a1d4c218806f139601dc16482390c1e0c6c21c815880e730941304031811201b406480090066156c01d803104661614131403180ae016c064806d05da00c4038807d0592268a018c05701120024019805b019201b42ad803b0342161401884db192a2a42037cc2501ed01b619a81f90afd015e064808901da0024019813100da161402b406d984a053202dc089009300a40044033811200246408022806308c416482ed15e900ae0448009801200ac018828f00b6012419a89310cb602bc20780e90002146430a803b0342028c26d866b0066170407e4049806209a4147812901e20024018805b051e09a41a08323167e012202dc00901e201b40378269064609a401d80a300b501be036803b01a200c4147802b00de07fc185828d014603a44a582d1034219a42e7816b040501be018828f01a21c34101406d8056002420780f101a200c4147826906820b3c5ab40318012153c0188269005603c4068841507ea07fa018c02b01e20cd461681750076028c0008c45129500ae015803b031603c4018828d014619644a54031831600c403681ff00de09a404c80f080df0b7c0fe814880db07f40188009014201b426a806f00020372037c0f1084609a462c8d2301a101b60c580f1065a028c5b286550cba198c2dc855505ee04840744031805603c40c58009028a00c40ff828f00760704057818f014900c6147818b0062))) (q (q (ReplayFast.packedGroup 6 0x61a00cc01914c5001e01c8043004614b406f803f05da00c400a8249006e050c15b8a63021e00640408007032d010e01f8015049200e41768031028600dc53180c5003224c41338076803300fc01880370032008a01cc03f006200dc01f801d05da00c400a82490046050c531801981162a1200ac029002a077400781ed006200e2004c9350011005601183630ac1003e01f81c10052003c00a801900aa004401d820912ee16243318043010602a40c34043805204540108a2b003a0d64230864280330004014800f00aa00440e08077007608242818588802b00a40078055004200440e08077022a057407180150002108c0ce4015947e0284515400f83820454160800f00e60c64007cbbf011200da006c2c100c631e40068015009a01a4024804b0002003c08880190262043414180910085012e160800d002a012c18c810c809728fc024cc79001a0054026806900ee0b04154404397de01ec6bb805f141a184c509400d95f20f3403f8adf010a00344ab400f801e05ca00cc0630032047402c40378002003c22040278382013200ec01d006e33c401582c1004e00c40268021162100de0b7801d0582009c4bb801d051601b4678824f085a00741608027084600ec4a580710cce081c2c5893f0091007600e8b7f00a600dc02d8071064a03641b585e10086162c4c5804a80b7007c02d807103b9016e01b8053042a0044104858f0b7205bc05b8107195605e2029c05319e2007400a802d0349014e691807119e20054075801105ca0364079835d084611442c4858b0b7a17840c880b702f2071c0e240498a9e0132021c01f002101062ef86630c2a0e9a00fcbdf00e2007a01ec16303da060414a401f97be010c00f82c105de0d7401e80410771007e0448bff05822f7c021801f004a08d200fca8514c6016c00f806480870b04035802a808314e425f809c807b0e8c0178a7102d100860108010806f00ac267803e805b0d1c5858010804302ec02040118012042c015802901ee00f4004802b00520044021823b0382091c075810b006e00b401f89b9019a17fc122842d068e177c331855509aa317428b8021097e12b408440218056002401b802d007e0044021823b13720c141568a85154e13e45d383ae8023002401580290216008400840438012042c015802901d610c407b8043048e03b41e982d30326014c1c482e507ce2a72021c009005600a407b810b01da0b4c058836c806f00dc03880f6807b0b4c0764037806e00ec124803d04c2078c004810b0056010c11d805703260b940768bff05a62da2021c03d04c200240858037007606442f08657008614145e3404386ba190c4fc870107b900de015803701be00f4130800902160c840218105048e10b40d480be80870024085823b00ce1b0201bc0370012042c0e08583048e03340f985030bbd00de275803d04c20024085832103c608ec024824707a600dc0c980cd05ca010a024c03d04c2148c4a9403d805600a407b800902160464008401d807e00aa004c02b001208ec01382610ea60042004c16f001100460e082468013004411d80cd005203dc0138261007a00240248379003a03b2024c0cd004e09841a4802901ee01240c9803105da00b44b080a31509012638683a6807b00f40138261005203dc01881930596003c11c855b074e2f9426a86e2807b003c066802704c200a407b8239005a00f40c982cb0ab6070412380e50a322f9423789a509aa268429884fa807b003c63f4011804e0984066802901ee08e401e803b001e0cac0088031036e00b2008c0cd012205740c9805d147e0044507403d8b0a0332013c027007a000402480f705c603b416b8a84807b01bc036803b047616140154027832601b4018802d01da00ac01e8027045d00f6018802d01da012401e80f680df03b403e802b165a03dc2a7819305ae01a421e814b05c601b44fa89a316b22fd41ee8245083a14441d1806e80fb0d5421e8b3902da025c080800f000207f4043822e80db003c10c405d84c2038411d4055808203da026cc79037601340d580550ea60a5a02ac05506b210f4207806d02d9013663c805502ea0d54036804d0c860a5a026c05502ea013463c8335185a00ac2c2800080ab31e414a81bb085a0cbc03e804d00aa26b414a82a50002017203ecc790056002c2ad896300fa0a5c21e836108fe03fa03ec55b0056002c0ae8079830601ce138819a80db31e40dd804d00e6043414b842f00da064c0448337052a0cbc04c406d82a201b44bb829480e731e40dd816f009a0b040c98c4d04f501b60158193052e1614612827a80130b040118008809b00ec026881500da0f843ef406d97be00ea026c06d06c60132036ca2f007501760b181ed052a00f65ff8d36802b005403b402181ee04641304007800e3104095401993a62a7408f8a40801f003c639802a802706f4535400f98e6002e1158001007a092400780210032002c0eb80131262153c049818900e60b240d085d10b620734023c06313f1004e000800b03ae008401e824904562ffc0c380910026282c11582291281004e009800e8017003c009822b007a0924007800b0a9e2ffc170835500420cac0008a65008e00b40c380910ab631bc18082fd147a09342c481d2808f00f4007800b0a9e00841958001011e08ec195806c8017003c01e82490456) (ReplayFast.packedGroup 4 0xe00a8007001e004c110801d04a200a40ee8239002e000400f80110846029403280190006271c06380d5026605ea00cc127150a274c1138b89053a29ea00ac00f0026088400e8029002e007c093811500d2008417782dc8027003c000802903ba004c00380150b2e162c1048025002100560098007001e00044f8867d039202da009c06b0022003c00084510b122cc406089f1011a02dc2718a51001e0c5406f80c1011a00a400080771332094417281a50282050c0328044801f000401483470026005c19283650bc2162c0078057000e01ac2288010801f003c0098325068e00a400b83650bc2195c00a8077023208cc00f8d0b002100562858000801f004c19283470052005c1b285df0cc6097c30a8077019e08c407a800e8027004c035802c802700740148001068e0094000800700ae027a007c02903ba0c9400380410205001e0138007052e00740d5821501f202cc0f64009899e0002003c0270002085403883b504f6001c01a8060800f0854192807106a6001c2ef803306d1001e1da827b06b610c40008b310cc626ec662808d09aa00d400d8bff007a004a000c03f001e009c01f80230012001c00a83730002006432180368033161401d4015800e00fc17681d1007e00c400a8249073a065400c4009801200fa01bc0311406)) (q (ReplayFast.packedGroup 2 0x4001800b015900160008003001631fc002800d005e003a006c0010006002c00689d0801f01d4027805108f5001600080030016156c1608078800700040238001002a001c00780130442007401480170006001400c814300ca2992001c00301720054003800f0026088400e813b02de049c14e8cb9139d) (ReplayFast.packedGroup 0 0x2efc01580010006002c63f8009000a001c01480550022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23491 : (runProg 6 (evenMask 217) (s23491,get4 s23491 0) p23491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h62 h63 h64 h72 h80 h84 h100 h102 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u103 (R u102 (R u100 Z2057 100) 102) 103)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u124 (R u106 (R u100 Z2282 100) 106) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have u118 := (R (R (R u102 (R (R Z1971 u98 98) u101 101) 102) u104 104) u110 110)
  have u70 := (R (R (R u102 (R (R Z1972 u98 98) u101 101) 102) u104 104) u110 110)
  have u54 := (R u118 Z2734 118)
  have u6 := (R u70 Z247 70)
  have good : Claims4 f s23491 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4980,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1167,(R Z6873 u64 64),Z1167,Z1167⟩,Z2249,Z3691⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z5222,(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨Z1359,(R (R Z7421 u16 16) u80 80),Z1359,Z1359⟩,(R u113 Z2550 113),(R Z3998 u72 72)⟩,⟨⟨Z555,Z5573,Z555,Z555⟩,⟨(R u93 Z1485 93),(R Z7587 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2939 113),(R Z4290 u84 84)⟩,⟨⟨Z894,(R (R (R Z6346 u16 16) u64 64) u80 80),Z894,Z894⟩,(R Z1656 u80 80),Z3422,(R Z4778 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5059,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1198,(R (R Z7117 u24 24) u64 64),Z1198,Z1198⟩,(R u45 Z2333 45),Z3758⟩,⟨⟨(R u103 Z346 103),Z5299,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1385,(R (R Z7440 u16 16) u80 80),Z1385,Z1385⟩,(R u113 Z2612 113),Z4071⟩,⟨⟨Z575,Z5739,Z575,Z575⟩,(R u29 Z1502 29),(R u124 Z3034 124),Z4374⟩,⟨⟨Z941,(R Z6449 u24 24),Z941,Z941⟩,(R Z1789 u36 36),Z3488,(R Z4820 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5097,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),(R (R Z7296 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2440,Z3829⟩,⟨⟨(R Z483 u42 42),Z5418,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1411,(R (R Z7477 u16 16) u80 80),Z1411,Z1411⟩,Z2681,Z4140⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6022,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u29 Z1554 29),(R u124 (R Z3103 u108 108) 124),Z4498⟩,⟨⟨Z998,(R (R Z6733 u16 16) u80 80),Z998,Z998⟩,(R (R u103 (R Z2026 u101 101) 103) u104 104),Z3540,Z4904⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5142,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1329,(R (R Z7398 u16 16) u80 80),Z1329,Z1329⟩,(R u113 Z2512 113),Z3879⟩,⟨⟨Z518,Z5494,Z518,Z518⟩,⟨Z1445,(R Z7515 u108 108),Z1445,Z1445⟩,(R u103 Z2819 103),Z4198⟩,⟨⟨(R Z746 u16 16),(R (R (R Z6301 u16 16) u24 24) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,(R Z1604 u127 127),(R (R Z3314 u126 126) u127 127),(R Z4738 u72 72)⟩,⟨⟨Z1091,Z6793,Z1091,Z1091⟩,Z2193,Z3615,(R Z4939 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4991,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1172 u24 24),Z7062,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R (R (R Z2268 u36 36) u42 42) u60 60),Z3719⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z5230,(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1364,(R (R (R Z7425 u16 16) u24 24) u80 80),Z1364,Z1364⟩,(R u113 Z2557 113),(R Z4030 u72 72)⟩,⟨⟨Z559,Z5603,Z559,Z559⟩,⟨(R u93 Z1489 93),(R Z7641 u24 24),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u62 Z2964 62),(R Z4298 u84 84)⟩,⟨⟨Z904,(R Z6356 u24 24),Z904,Z904⟩,(R u49 (R u1 Z1675 1) 49),Z3451,(R (R Z4786 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5067,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1236,(R (R Z7189 u16 16) u80 80),Z1236,Z1236⟩,(R u63 (R u45 Z2385 45) 63),Z3762⟩,⟨⟨(R (R (R Z377 u6 6) u16 16) u24 24),(R Z5322 u84 84),(R (R (R Z377 u6 6) u16 16) u24 24),(R (R (R Z377 u6 6) u16 16) u24 24)⟩,⟨Z1390,(R (R (R (R Z7446 u16 16) u80 80) u98 98) u108 108),Z1390,Z1390⟩,(R u113 Z2616 113),Z4103⟩,⟨⟨Z585,Z5966,Z585,Z585⟩,(R u29 Z1506 29),(R u124 Z3080 124),Z4404⟩,⟨⟨Z962,(R (R Z6492 u24 24) u64 64),Z962,Z962⟩,(R u100 Z1799 100),Z3500,(R Z4832 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5109,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1307,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1307,Z1307⟩,(R (R Z2461 u16 16) u64 64),Z3854⟩,⟨⟨Z491,Z5426,Z491,Z491⟩,⟨Z1415,(R (R Z7486 u16 16) u80 80),Z1415,Z1415⟩,(R u118 (R u102 Z2770 102) 118),Z4148⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6112 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u29 Z1564 29),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),Z4535⟩,⟨⟨Z1005,(R (R Z6764 u16 16) u80 80),Z1005,Z1005⟩,(R (R (R Z2051 u36 36) u38 38) u39 39),Z3569,Z4909⟩⟩,⟨⟨⟨Z158,Z5179,Z158,Z158⟩,⟨Z1341,(R (R Z7402 u16 16) u80 80),Z1341,Z1341⟩,(R u113 Z2516 113),Z3883⟩,⟨⟨Z536,Z5510,Z536,Z536⟩,⟨(R u124 Z1452 124),(R Z7521 u64 64),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R Z2835 u127 127),Z4206⟩,⟨⟨(R Z771 u80 80),(R (R Z6308 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R Z1629 u16 16) u64 64),Z3333,(R Z4746 u72 72)⟩,⟨⟨(R (R (R Z1118 u6 6) u24 24) u54 54),(R Z6805 u64 64),(R (R (R Z1118 u6 6) u24 24) u54 54),(R (R (R Z1118 u6 6) u24 24) u54 54)⟩,Z2208,Z3619,Z4952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5006,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1180,(R (R Z7071 u16 16) u80 80),Z1180,Z1180⟩,(R (R u45 Z2312 45) u61 61),Z3729⟩,⟨⟨Z308,Z5247,Z308,Z308⟩,⟨Z1374,(R (R (R Z7430 u16 16) u24 24) u80 80),Z1374,Z1374⟩,(R u49 Z2579 49),Z4051⟩,⟨⟨Z563,Z5643,Z563,Z563⟩,⟨(R u93 Z1493 93),(R (R Z7671 u24 24) u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u124 (R u106 Z2986 106) 124),Z4326⟩,⟨⟨Z926,Z6388,Z926,Z926⟩,(R u113 (R u65 Z1705 65) 113),Z3456,(R Z4799 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5075 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1251 u72 72),(R (R Z7196 u16 16) u80 80),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u63 (R u45 Z2398 45) 63),Z3769⟩,⟨⟨(R u65 Z441 65),(R Z5348 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,(R (R Z7459 u16 16) u80 80),Z1400,Z1400⟩,Z2635,Z4123⟩,⟨⟨Z593,Z5978,Z593,Z593⟩,(R u62 (R u29 Z1510 29) 62),(R u124 Z3087 124),Z4450⟩,⟨⟨(R Z984 u84 84),Z6520,(R Z984 u84 84),(R Z984 u84 84)⟩,(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),Z3512,(R Z4844 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5116,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1315,Z7314,Z1315,Z1315⟩,(R u49 Z2492 49),Z3866⟩,⟨⟨(R u106 Z498 106),Z5439,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1421,Z7490,Z1421,Z1421⟩,(R u118 (R u102 Z2779 102) 118),Z4171⟩,⟨⟨Z671,(R (R Z6234 u16 16) u80 80),Z671,Z671⟩,(R u63 (R u29 Z1568 29) 63),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4675⟩,⟨⟨(R Z1014 u24 24),(R (R (R Z6781 u16 16) u24 24) u80 80),(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R u109 (R u106 Z2116 106) 109),Z3577,Z4917⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z5203 u84 84),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1348,(R (R Z7407 u16 16) u80 80),Z1348,Z1348⟩,(R u113 Z2521 113),(R Z3975 u72 72)⟩,⟨⟨Z543,Z5521,Z543,Z543⟩,⟨(R u29 Z1468 29),Z7555,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u118 Z2868 118),Z4234⟩,⟨⟨Z776,(R (R (R Z6322 u16 16) u80 80) u108 108),Z776,Z776⟩,Z1637,Z3351,(R Z4755 u72 72)⟩,⟨⟨(R u70 Z1124 70),Z6812,(R u70 Z1124 70),(R u70 Z1124 70)⟩,Z2212,Z3637,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5043,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1186,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1186,Z1186⟩,(R u109 Z2323 109),Z3735⟩,⟨⟨(R u103 Z342 103),Z5262,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1381,(R (R (R Z7434 u16 16) u80 80) u98 98),Z1381,Z1381⟩,(R u49 Z2590 49),Z4062⟩,⟨⟨Z568,Z5693,Z568,Z568⟩,⟨(R u93 Z1498 93),(R Z7722 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u63 Z3018 63),Z4350⟩,⟨⟨(R Z932 u84 84),Z6426,(R Z932 u84 84),(R Z932 u84 84)⟩,(R (R Z1736 u36 36) u42 42),Z3463,(R Z4808 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5088,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1255 29),Z7213,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 (R u103 Z2419 103) 109),Z3799⟩,⟨⟨Z459,(R Z5368 u84 84),Z459,Z459⟩,⟨Z1407,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z1407,Z1407⟩,(R u124 Z2659 124),Z4135⟩,⟨⟨(R Z612 u80 80),(R Z6002 u108 108),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u93 Z1531 93),(R u124 Z3096 124),Z4492⟩,⟨⟨Z991,(R Z6630 u108 108),Z991,Z991⟩,(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),Z3531,(R Z4855 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5127,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1322,(R (R Z7336 u24 24) u108 108),Z1322,Z1322⟩,(R u113 Z2508 113),Z3875⟩,⟨⟨(R u106 Z503 106),Z5450,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1430,(R Z7501 u24 24),Z1430,Z1430⟩,(R u63 Z2792 63),Z4176⟩,⟨⟨(R u70 Z714 70),(R (R Z6294 u16 16) u80 80),(R u70 Z714 70),(R u70 Z714 70)⟩,(R u93 Z1582 93),(R u124 Z3307 124),(R Z4733 u72 72)⟩,⟨⟨(R u93 Z1070 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),Z3595,Z4926⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5211,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1355,(R (R (R Z7411 u16 16) u24 24) u80 80),Z1355,Z1355⟩,(R u49 Z2530 49),(R (R Z3986 u72 72) u84 84)⟩,⟨⟨Z547,Z5536,Z547,Z547⟩,⟨(R u29 Z1475 29),(R Z7576 u24 24),(R u29 Z1475 29),(R u29 Z1475 29)⟩,Z2884,(R Z4258 u84 84)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6336 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1650,Z3382,(R Z4764 u72 72)⟩,⟨⟨(R u118 (R u70 Z1137 70) 118),(R (R Z6828 u24 24) u64 64),(R u118 (R u70 Z1137 70) 118),(R u118 (R u70 Z1137 70) 118)⟩,(R Z2238 u108 108),Z3644,Z4968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4985,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1169 u24 24),(R (R Z7053 u16 16) u80 80),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R (R (R Z2263 u36 36) u42 42) u60 60),Z3694⟩,⟨⟨(R u70 Z290 70),Z5223,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1360,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1360,Z1360⟩,(R u113 Z2552 113),(R Z4002 u72 72)⟩,⟨⟨Z556,Z5577,Z556,Z556⟩,⟨(R u93 Z1486 93),(R Z7622 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2942,(R Z4294 u84 84)⟩,⟨⟨Z895,(R (R (R Z6348 u16 16) u64 64) u80 80),Z895,Z895⟩,(R Z1657 u80 80),Z3430,(R Z4779 u72 72)⟩⟩,⟨⟨⟨Z35,Z5060,Z35,Z35⟩,⟨Z1200,(R Z7127 u64 64),Z1200,Z1200⟩,(R u62 (R u45 Z2339 45) 62),Z3759⟩,⟨⟨(R Z347 u72 72),Z5303,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1386,(R (R Z7441 u16 16) u80 80),Z1386,Z1386⟩,(R u113 Z2613 113),Z4075⟩,⟨⟨Z579,Z5743,Z579,Z579⟩,(R u29 Z1503 29),(R u124 Z3035 124),Z4380⟩,⟨⟨Z944,(R Z6452 u24 24),Z944,Z944⟩,(R u103 (R u100 Z1796 100) 103),Z3489,(R Z4821 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5102,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1292 93),(R (R Z7298 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R (R Z2458 u16 16) u64 64),Z3830⟩,⟨⟨Z486,Z5419,Z486,Z486⟩,⟨Z1412,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1412,Z1412⟩,(R u118 (R u113 Z2708 113) 118),Z4142⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z6026 u64 64),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u29 Z1555 29),(R u124 (R Z3104 u108 108) 124),Z4531⟩,⟨⟨Z999,(R Z6736 u24 24),Z999,Z999⟩,(R (R u103 (R Z2027 u101 101) 103) u104 104),Z3542,Z4906⟩⟩,⟨⟨⟨Z141,Z5143,Z141,Z141⟩,⟨Z1330,(R (R (R Z7399 u16 16) u24 24) u80 80),Z1330,Z1330⟩,(R u113 Z2513 113),Z3880⟩,⟨⟨Z519,Z5495,Z519,Z519⟩,⟨(R u124 Z1446 124),Z7516,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u103 Z2823 103),Z4200⟩,⟨⟨(R Z747 u16 16),(R (R (R Z6302 u16 16) u24 24) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1606,Z3317,(R Z4739 u72 72)⟩,⟨⟨Z1095,Z6795,Z1095,Z1095⟩,Z2197,Z3616,(R Z4946 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4996,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1173 u24 24),(R (R Z7068 u16 16) u80 80),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u45 Z2297 45),Z3722⟩,⟨⟨(R (R u70 Z294 70) u72 72),Z5231,(R (R u70 Z294 70) u72 72),(R (R u70 Z294 70) u72 72)⟩,⟨Z1368,(R (R (R (R Z7426 u16 16) u24 24) u80 80) u104 104),Z1368,Z1368⟩,(R u49 Z2576 49),(R Z4031 u72 72)⟩,⟨⟨Z560,Z5604,Z560,Z560⟩,⟨(R u93 Z1490 93),(R (R Z7642 u24 24) u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2970 u42 42) u60 60),Z4316⟩,⟨⟨Z906,Z6358,Z906,Z906⟩,(R u49 (R u1 Z1678 1) 49),Z3452,(R (R Z4793 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5068,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1242,(R (R (R Z7190 u16 16) u24 24) u80 80),Z1242,Z1242⟩,(R u45 Z2386 45),Z3763⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5329 u84 84),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1391,(R (R (R Z7451 u16 16) u80 80) u98 98),Z1391,Z1391⟩,(R u113 Z2617 113),Z4104⟩,⟨⟨(R Z586 u16 16),(R (R Z5970 u16 16) u80 80),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u62 (R u29 Z1507 29) 62),(R u124 Z3082 124),Z4406⟩,⟨⟨Z979,(R Z6508 u108 108),Z979,Z979⟩,(R u103 Z1809 103),Z3505,(R Z4833 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5110,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1309,Z7307,Z1309,Z1309⟩,(R (R (R (R Z2483 u80 80) u104 104) u108 108) u110 110),Z3855⟩,⟨⟨(R u106 Z492 106),Z5432,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1416,(R (R (R Z7487 u16 16) u64 64) u80 80),Z1416,Z1416⟩,(R u118 (R u102 Z2772 102) 118),Z4166⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6114,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u29 Z1565 29),(R (R u62 (R Z3181 u61 61) 62) u64 64),Z4536⟩,⟨⟨Z1009,Z6768,Z1009,Z1009⟩,(R (R (R Z2052 u36 36) u38 38) u39 39),Z3572,Z4910⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5183,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1342,(R (R (R Z7403 u16 16) u80 80) u104 104),Z1342,Z1342⟩,(R u113 Z2517 113),Z3884⟩,⟨⟨Z539,Z5515,Z539,Z539⟩,⟨(R u124 Z1455 124),(R Z7528 u98 98),(R u124 Z1455 124),(R u124 Z1455 124)⟩,Z2840,Z4207⟩,⟨⟨(R Z772 u80 80),(R (R (R Z6309 u16 16) u80 80) u98 98),(R Z772 u80 80),(R Z772 u80 80)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),Z3335,(R Z4747 u72 72)⟩,⟨⟨(R (R (R Z1119 u6 6) u24 24) u54 54),(R Z6806 u24 24),(R (R (R Z1119 u6 6) u24 24) u54 54),(R (R (R Z1119 u6 6) u24 24) u54 54)⟩,Z2209,Z3620,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5007,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1181,(R (R Z7073 u16 16) u80 80),Z1181,Z1181⟩,(R u109 Z2318 109),Z3730⟩,⟨⟨(R Z323 u39 39),Z5252,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1375,(R (R (R Z7431 u16 16) u24 24) u80 80),Z1375,Z1375⟩,(R u49 Z2586 49),Z4055⟩,⟨⟨Z564,Z5657,Z564,Z564⟩,⟨(R u93 Z1494 93),(R (R (R Z7672 u24 24) u64 64) u108 108),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u124 Z2987 124),Z4328⟩,⟨⟨Z927,(R Z6400 u64 64),Z927,Z927⟩,(R (R (R Z1733 u36 36) u38 38) u42 42),Z3458,(R Z4800 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5077 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z7200 u16 16) u80 80),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,(R u109 Z2409 109),Z3773⟩,⟨⟨(R u65 Z446 65),(R Z5357 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1401,Z1401⟩,(R (R Z2649 u36 36) u60 60),(R Z4126 u84 84)⟩,⟨⟨Z594,(R Z5984 u24 24),Z594,Z594⟩,(R u93 Z1527 93),(R u124 Z3089 124),Z4451⟩,⟨⟨(R Z985 u84 84),(R Z6532 u64 64),(R Z985 u84 84),(R Z985 u84 84)⟩,(R (R u100 (R Z1867 u98 98) 100) u104 104),Z3527,(R Z4845 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5121,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1316,Z7318,Z1316,Z1316⟩,(R u49 Z2505 49),Z3868⟩,⟨⟨Z499,Z5443,Z499,Z499⟩,⟨Z1424,(R Z7494 u108 108),Z1424,Z1424⟩,(R (R u118 Z2782 118) u126 126),Z4172⟩,⟨⟨(R Z694 u16 16),Z6238,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u63 (R u29 Z1569 29) 63),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4676⟩,⟨⟨(R Z1015 u24 24),(R (R Z6782 u16 16) u80 80),(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R u109 Z2121 109),Z3589,Z4922⟩⟩,⟨⟨⟨(R u100 Z182 100),Z5208,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1349,(R (R Z7408 u16 16) u80 80),Z1349,Z1349⟩,(R u49 Z2524 49),(R Z3978 u72 72)⟩,⟨⟨Z544,Z5526,Z544,Z544⟩,⟨(R u29 Z1470 29),(R Z7556 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u118 Z2870 118),Z4235⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6326 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1641,Z3352,(R Z4757 u72 72)⟩,⟨⟨(R u70 Z1133 70),(R Z6817 u64 64),(R u70 Z1133 70),(R u70 Z1133 70)⟩,Z2235,Z3639,Z4962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5047,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1193,(R Z7107 u24 24),Z1193,Z1193⟩,(R u109 Z2324 109),Z3739⟩,⟨⟨Z343,Z5263,Z343,Z343⟩,⟨Z1382,(R (R Z7435 u16 16) u80 80),Z1382,Z1382⟩,(R u49 Z2591 49),Z4063⟩,⟨⟨Z569,Z5694,Z569,Z569⟩,⟨(R u93 Z1499 93),(R Z7729 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R Z3023 u60 60),Z4351⟩,⟨⟨(R Z933 u84 84),Z6434,(R Z933 u84 84),(R Z933 u84 84)⟩,Z1765,Z3464,(R Z4813 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5089,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1261 29),(R (R Z7293 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u109 Z2421 109),Z3823⟩,⟨⟨Z471,(R Z5403 u84 84),Z471,Z471⟩,⟨Z1408,(R (R (R Z7468 u16 16) u80 80) u108 108),Z1408,Z1408⟩,(R u100 Z2660 100),Z4136⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6006,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u93 Z1532 93),(R u124 (R Z3099 u108 108) 124),Z4494⟩,⟨⟨Z992,Z6666,Z992,Z992⟩,(R u103 Z2022 103),Z3533,(R Z4889 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5132,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1323,(R Z7339 u24 24),Z1323,Z1323⟩,(R u113 Z2509 113),Z3876⟩,⟨⟨(R u106 Z504 106),Z5458,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1440,(R Z7506 u24 24),Z1440,Z1440⟩,(R u63 Z2796 63),(R Z4190 u84 84)⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R Z6296 u16 16) u80 80),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,(R u93 Z1590 93),(R u124 Z3308 124),(R Z4734 u72 72)⟩,⟨⟨(R u93 Z1076 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R (R (R u106 Z2185 106) u108 108) u110 110),Z3596,Z4931⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5216,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1356,(R (R Z7412 u16 16) u80 80),Z1356,Z1356⟩,(R u49 Z2531 49),(R Z3990 u72 72)⟩,⟨⟨Z548,Z5537,Z548,Z548⟩,⟨(R u29 Z1477 29),(R (R Z7577 u24 24) u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R Z2891 u104 104),(R Z4262 u84 84)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6340 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1653 u80 80),Z3393,(R Z4770 u72 72)⟩,⟨⟨(R u118 (R u70 Z1140 70) 118),(R Z6832 u108 108),(R u118 (R u70 Z1140 70) 118),(R u118 (R u70 Z1140 70) 118)⟩,(R Z2239 u108 108),Z3647,Z4973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4986,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1170 u24 24),(R Z7056 u24 24),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R (R Z2265 u42 42) u60 60),Z3716⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z5224,(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1362,(R (R (R Z7423 u16 16) u24 24) u80 80),Z1362,Z1362⟩,(R u118 (R u113 Z2553 113) 118),(R Z4006 u72 72)⟩,⟨⟨Z557,Z5593,Z557,Z557⟩,⟨(R u93 Z1487 93),(R Z7629 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2946,(R Z4295 u84 84)⟩,⟨⟨Z896,Z6350,Z896,Z896⟩,(R Z1658 u80 80),Z3433,(R Z4780 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5061,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1229,(R Z7162 u64 64),Z1229,Z1229⟩,Z2382,Z3760⟩,⟨⟨Z360,(R Z5314 u84 84),Z360,Z360⟩,⟨Z1388,(R (R Z7442 u16 16) u80 80),Z1388,Z1388⟩,(R u113 Z2614 113),Z4079⟩,⟨⟨Z580,Z5853,Z580,Z580⟩,(R u62 (R u29 Z1504 29) 62),(R Z3051 u127 127),Z4398⟩,⟨⟨Z945,(R Z6485 u24 24),Z945,Z945⟩,(R u103 (R u100 Z1797 100) 103),Z3495,(R Z4826 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5103,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1293 93),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R (R Z2459 u16 16) u64 64),Z3843⟩,⟨⟨Z488,Z5420,Z488,Z488⟩,⟨Z1413,(R (R Z7484 u16 16) u80 80),Z1413,Z1413⟩,(R u118 (R u102 Z2763 102) 118),Z4143⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6028 u64 64),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u29 Z1556 29),(R u109 (R u93 Z3150 93) 109),Z4533⟩,⟨⟨Z1003,(R Z6747 u64 64),Z1003,Z1003⟩,(R u103 (R Z2029 u101 101) 103),Z3563,Z4907⟩⟩,⟨⟨⟨Z146,Z5144,Z146,Z146⟩,⟨Z1335,(R (R Z7400 u16 16) u80 80),Z1335,Z1335⟩,(R u113 Z2514 113),Z3881⟩,⟨⟨Z522,Z5499,Z522,Z522⟩,⟨(R u124 Z1449 124),Z7519,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u103 Z2829 103),Z4202⟩,⟨⟨(R Z748 u16 16),(R (R (R Z6304 u16 16) u24 24) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,(R (R Z1627 u16 16) u24 24),Z3318,(R Z4740 u72 72)⟩,⟨⟨(R (R Z1116 u6 6) u24 24),(R Z6799 u108 108),(R (R Z1116 u6 6) u24 24),(R (R Z1116 u6 6) u24 24)⟩,Z2198,Z3617,(R Z4947 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4997,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1175,(R (R Z7069 u16 16) u80 80),Z1175,Z1175⟩,(R u45 Z2298 45),Z3725⟩,⟨⟨Z300,Z5242,Z300,Z300⟩,⟨Z1369,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),Z1369,Z1369⟩,(R u49 Z2577 49),(R Z4032 u72 72)⟩,⟨⟨Z561,Z5638,Z561,Z561⟩,⟨(R u93 Z1491 93),(R (R Z7653 u24 24) u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u124 (R u106 Z2975 106) 124),Z4318⟩,⟨⟨Z907,Z6378,Z907,Z907⟩,(R u49 (R u1 Z1679 1) 49),Z3454,(R (R Z4794 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5069,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z7191 u16 16) u80 80),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,(R u63 (R u45 Z2394 45) 63),Z3764⟩,⟨⟨(R u1 Z408 1),(R Z5335 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1394,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u98 98),Z1394,Z1394⟩,Z2626,Z4107⟩,⟨⟨(R Z587 u16 16),(R (R Z5972 u16 16) u80 80),(R Z587 u16 16),(R Z587 u16 16)⟩,(R u29 Z1508 29),(R u124 Z3083 124),Z4422⟩,⟨⟨Z980,Z6510,Z980,Z980⟩,(R u100 Z1854 100),Z3506,(R Z4834 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5111,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1310,Z7309,Z1310,Z1310⟩,(R (R (R Z2484 u80 80) u108 108) u110 110),Z3856⟩,⟨⟨Z496,Z5437,Z496,Z496⟩,⟨Z1418,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1418,Z1418⟩,(R u118 Z2773 118),Z4167⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6146,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u63 (R u29 Z1566 29) 63),(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64),Z4538⟩,⟨⟨(R Z1010 u24 24),(R (R Z6779 u16 16) u80 80),(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R u109 (R u106 Z2110 106) 109),Z3574,Z4915⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5194 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1344,(R (R (R Z7404 u16 16) u80 80) u108 108),Z1344,Z1344⟩,(R u113 Z2518 113),Z3885⟩,⟨⟨Z541,Z5516,Z541,Z541⟩,⟨(R u124 Z1458 124),(R Z7529 u98 98),(R u124 Z1458 124),(R u124 Z1458 124)⟩,Z2846,Z4211⟩,⟨⟨(R Z773 u80 80),(R (R (R Z6310 u16 16) u80 80) u98 98),(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z3337,(R Z4751 u72 72)⟩,⟨⟨(R (R (R Z1121 u6 6) u24 24) u54 54),Z6807,(R (R (R Z1121 u6 6) u24 24) u54 54),(R (R (R Z1121 u6 6) u24 24) u54 54)⟩,Z2210,Z3632,Z4954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5008,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1183,(R (R Z7076 u16 16) u80 80),Z1183,Z1183⟩,(R u109 Z2320 109),Z3732⟩,⟨⟨Z340,Z5253,Z340,Z340⟩,⟨Z1376,(R (R (R Z7432 u16 16) u24 24) u80 80),Z1376,Z1376⟩,(R u49 Z2587 49),(R Z4058 u84 84)⟩,⟨⟨Z565,Z5658,Z565,Z565⟩,⟨(R u93 Z1495 93),(R Z7683 u24 24),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u124 (R u106 Z2988 106) 124),Z4346⟩,⟨⟨(R Z930 u84 84),(R Z6404 u24 24),(R Z930 u84 84),(R Z930 u84 84)⟩,(R (R (R Z1734 u36 36) u38 38) u42 42),Z3460,(R Z4802 u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z5082 u84 84),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,(R u109 (R u103 Z2410 103) 109),Z3793⟩,⟨⟨(R u65 Z447 65),(R Z5358 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,(R (R (R (R Z7461 u16 16) u80 80) u104 104) u108 108),Z1403,Z1403⟩,(R Z2651 u36 36),(R Z4128 u84 84)⟩,⟨⟨Z599,Z5986,Z599,Z599⟩,(R u93 Z1528 93),(R u124 Z3091 124),Z4452⟩,⟨⟨(R Z986 u84 84),Z6578,(R Z986 u84 84),(R Z986 u84 84)⟩,(R (R u100 (R Z1868 u98 98) 100) u108 108),Z3528,(R Z4853 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5122,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1318,(R Z7320 u24 24),Z1318,Z1318⟩,(R u113 Z2506 113),Z3873⟩,⟨⟨(R u106 Z500 106),Z5448,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1425,Z7495,Z1425,Z1425⟩,Z2787,Z4174⟩,⟨⟨(R (R Z695 u6 6) u16 16),Z6270,(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,(R u93 Z1580 93),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4694⟩,⟨⟨Z1042,(R (R (R Z6786 u16 16) u80 80) u108 108),Z1042,Z1042⟩,(R u109 Z2122 109),Z3591,Z4923⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z5209,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1353,(R (R Z7409 u16 16) u80 80),Z1353,Z1353⟩,(R u49 Z2525 49),(R Z3979 u72 72)⟩,⟨⟨Z545,Z5527,Z545,Z545⟩,⟨(R u29 Z1473 29),(R Z7567 u24 24),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u118 Z2879 118),Z4238⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6328 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1643,Z3357,(R Z4762 u72 72)⟩,⟨⟨(R u118 Z1134 118),(R Z6818 u24 24),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R Z2236 u108 108),Z3641,Z4966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5057 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1195,(R Z7112 u24 24),Z1195,Z1195⟩,(R (R u109 (R Z2328 u101 101) 109) u110 110),Z3741⟩,⟨⟨(R u103 Z344 103),Z5264,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1383,(R (R (R Z7437 u16 16) u80 80) u108 108),Z1383,Z1383⟩,(R u113 Z2602 113),Z4066⟩,⟨⟨Z573,Z5698,Z573,Z573⟩,⟨Z1500,(R Z7851 u64 64),Z1500,Z1500⟩,(R u124 Z3028 124),Z4352⟩,⟨⟨Z934,Z6436,Z934,Z934⟩,(R (R Z1787 u36 36) u39 39),Z3465,(R Z4814 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5091,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),(R (R Z7294 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 (R u103 Z2423 103) 109),Z3826⟩,⟨⟨Z476,(R Z5404 u84 84),Z476,Z476⟩,⟨Z1409,(R (R (R Z7472 u16 16) u80 80) u108 108),Z1409,Z1409⟩,(R u124 Z2665 124),Z4138⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6014,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u93 Z1534 93),(R u124 Z3100 124),Z4495⟩,⟨⟨Z993,(R Z6672 u64 64),Z993,Z993⟩,(R (R u103 (R Z2024 u101 101) 103) u104 104),Z3536,(R Z4890 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5133,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1327,(R Z7341 u24 24),Z1327,Z1327⟩,(R u113 Z2510 113),Z3877⟩,⟨⟨Z506,Z5459,Z506,Z506⟩,⟨Z1442,(R (R Z7511 u24 24) u64 64),Z1442,Z1442⟩,(R u63 Z2802 63),Z4194⟩,⟨⟨Z724,(R (R Z6298 u16 16) u80 80),Z724,Z724⟩,(R u93 Z1591 93),(R u124 Z3309 124),(R Z4736 u72 72)⟩,⟨⟨(R u93 Z1077 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),Z3613,Z4932⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5217,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1357,(R (R (R Z7416 u16 16) u80 80) u108 108),Z1357,Z1357⟩,(R u49 Z2532 49),(R Z3992 u72 72)⟩,⟨⟨Z550,Z5538,Z550,Z550⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z7581 u108 108),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u49 Z2895 49),(R Z4266 u84 84)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6342 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1654,Z3395,(R Z4771 u72 72)⟩,⟨⟨Z1148,Z6833,Z1148,Z1148⟩,(R Z2240 u108 108),Z3649,Z4974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4987,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1171 u24 24),Z7057,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R (R (R Z2266 u36 36) u42 42) u60 60),Z3718⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z5229,(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1363,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u98 98),Z1363,Z1363⟩,(R u118 (R u113 Z2555 113) 118),(R Z4029 u72 72)⟩,⟨⟨Z558,Z5602,Z558,Z558⟩,⟨(R u93 Z1488 93),(R Z7637 u24 24),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u62 Z2953 62),(R Z4296 u84 84)⟩,⟨⟨Z901,Z6352,Z901,Z901⟩,(R u49 (R u1 Z1669 1) 49),Z3434,(R (R Z4785 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5062,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1231,(R (R Z7188 u16 16) u80 80),Z1231,Z1231⟩,(R u45 Z2383 45),Z3761⟩,⟨⟨(R (R (R Z374 u6 6) u16 16) u24 24),(R Z5321 u84 84),(R (R (R Z374 u6 6) u16 16) u24 24),(R (R (R Z374 u6 6) u16 16) u24 24)⟩,⟨Z1389,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1389,Z1389⟩,(R u113 Z2615 113),Z4102⟩,⟨⟨Z581,Z5962,Z581,Z581⟩,(R u29 Z1505 29),(R u124 Z3079 124),Z4402⟩,⟨⟨Z960,(R (R Z6489 u24 24) u64 64),Z960,Z960⟩,(R u103 (R u100 Z1798 100) 103),Z3498,(R Z4827 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5104,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1304,(R (R Z7305 u16 16) u80 80),Z1304,Z1304⟩,(R (R Z2460 u16 16) u64 64),Z3847⟩,⟨⟨(R u106 Z489 106),Z5425,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1414,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1414,Z1414⟩,(R u118 Z2764 118),Z4147⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z6110 u16 16) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u63 (R u29 Z1557 29) 63),(R u109 (R u93 Z3151 93) 109),Z4534⟩,⟨⟨Z1004,(R (R Z6749 u16 16) u80 80),Z1004,Z1004⟩,Z2050,Z3566,Z4908⟩⟩,⟨⟨⟨Z152,Z5178,Z152,Z152⟩,⟨Z1336,(R (R (R Z7401 u16 16) u80 80) u98 98),Z1336,Z1336⟩,(R u113 Z2515 113),Z3882⟩,⟨⟨Z531,Z5509,Z531,Z531⟩,⟨Z1451,Z7520,Z1451,Z1451⟩,(R u103 Z2832 103),Z4203⟩,⟨⟨Z750,(R (R Z6306 u16 16) u80 80),Z750,Z750⟩,(R (R Z1628 u24 24) u64 64),Z3324,(R Z4745 u72 72)⟩,⟨⟨(R (R Z1117 u24 24) u54 54),Z6800,(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,Z2199,Z3618,(R Z4948 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4998,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1179,(R (R (R Z7070 u16 16) u24 24) u80 80),Z1179,Z1179⟩,(R u45 Z2301 45),Z3726⟩,⟨⟨Z302,Z5243,Z302,Z302⟩,⟨Z1370,(R (R (R Z7428 u16 16) u24 24) u80 80),Z1370,Z1370⟩,(R u49 Z2578 49),(R Z4034 u72 72)⟩,⟨⟨Z562,Z5639,Z562,Z562⟩,⟨(R u93 Z1492 93),(R (R (R Z7660 u24 24) u104 104) u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u124 Z2976 124),Z4322⟩,⟨⟨Z908,Z6386,Z908,Z908⟩,(R u113 (R u65 Z1701 65) 113),Z3455,(R (R Z4795 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z5074 u84 84),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R (R Z7195 u16 16) u80 80) u108 108),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,(R u45 Z2395 45),Z3765⟩,⟨⟨(R u65 Z434 65),(R Z5347 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,(R (R (R Z7454 u16 16) u80 80) u108 108),Z1395,Z1395⟩,Z2628,Z4122⟩,⟨⟨(R Z588 u16 16),Z5974,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u62 (R u29 Z1509 29) 62),(R u124 Z3085 124),Z4446⟩,⟨⟨(R Z983 u84 84),Z6518,(R Z983 u84 84),(R Z983 u84 84)⟩,(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),Z3510,(R Z4843 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5115,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1311,(R Z7310 u98 98),Z1311,Z1311⟩,(R (R (R Z2485 u80 80) u104 104) u110 110),Z3861⟩,⟨⟨Z497,Z5438,Z497,Z497⟩,⟨Z1419,(R Z7489 u24 24),Z1419,Z1419⟩,(R u118 (R u102 Z2776 102) 118),Z4170⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6174 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u29 Z1567 29),(R u62 (R (R Z3183 u54 54) u61 61) 62),Z4673⟩,⟨⟨(R Z1012 u24 24),(R (R Z6780 u16 16) u80 80),(R Z1012 u24 24),(R Z1012 u24 24)⟩,(R u109 (R u106 Z2115 106) 109),Z3575,Z4916⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5202 u84 84),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1347,(R (R Z7405 u16 16) u80 80),Z1347,Z1347⟩,(R u113 Z2519 113),Z3886⟩,⟨⟨Z542,Z5517,Z542,Z542⟩,⟨(R Z1460 u84 84),(R (R Z7530 u64 64) u98 98),(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R (R (R Z2862 u24 24) u54 54) u64 64),Z4231⟩,⟨⟨(R Z774 u80 80),(R (R Z6314 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z3339,(R Z4754 u72 72)⟩,⟨⟨Z1122,(R Z6811 u108 108),Z1122,Z1122⟩,Z2211,Z3633,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5042,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1184,(R (R Z7080 u16 16) u80 80),Z1184,Z1184⟩,(R u109 Z2321 109),Z3733⟩,⟨⟨(R u103 Z341 103),Z5254,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1380,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z1380,Z1380⟩,(R u49 Z2589 49),(R Z4059 u84 84)⟩,⟨⟨Z567,Z5659,Z567,Z567⟩,⟨(R u93 Z1496 93),(R (R Z7684 u24 24) u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2999,Z4347⟩,⟨⟨(R Z931 u84 84),Z6406,(R Z931 u84 84),(R Z931 u84 84)⟩,(R (R Z1735 u36 36) u38 38),Z3462,(R Z4807 u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z5083 u84 84),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1254,Z7204,Z1254,Z1254⟩,(R u109 Z2412 109),Z3794⟩,⟨⟨Z455,(R Z5367 u84 84),Z455,Z455⟩,⟨Z1406,(R (R (R Z7466 u16 16) u80 80) u104 104),Z1406,Z1406⟩,(R (R Z2652 u36 36) u60 60),Z4132⟩,⟨⟨Z605,(R Z5990 u98 98),Z605,Z605⟩,(R u93 Z1529 93),(R u124 Z3093 124),Z4490⟩,⟨⟨Z988,(R Z6606 u104 104),Z988,Z988⟩,(R (R (R u100 Z1869 100) u104 104) u108 108),Z3530,(R Z4854 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5123,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1321,(R Z7332 u24 24),Z1321,Z1321⟩,(R u113 Z2507 113),Z3874⟩,⟨⟨(R u106 Z501 106),Z5449,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1427,(R Z7500 u64 64),Z1427,Z1427⟩,(R u63 Z2789 63),Z4175⟩,⟨⟨(R Z696 u6 6),(R (R Z6293 u16 16) u80 80),(R Z696 u6 6),(R Z696 u6 6)⟩,(R u93 Z1581 93),(R u63 (R Z3237 u61 61) 63),Z4696⟩,⟨⟨(R u29 Z1044 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),Z3594,Z4924⟩⟩,⟨⟨⟨Z194,Z5210,Z194,Z194⟩,⟨Z1354,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1354,Z1354⟩,(R u49 Z2526 49),(R Z3980 u72 72)⟩,⟨⟨Z546,Z5528,Z546,Z546⟩,⟨(R u29 Z1474 29),(R Z7572 u24 24),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u118 Z2881 118),(R Z4254 u84 84)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6334 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1647,Z3359,(R Z4763 u72 72)⟩,⟨⟨(R u70 Z1135 70),(R Z6823 u24 24),(R u70 Z1135 70),(R u70 Z1135 70)⟩,(R Z2237 u108 108),Z3642,Z4967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5058,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1196,(R Z7116 u24 24),Z1196,Z1196⟩,(R u62 (R u45 Z2332 45) 62),Z3756⟩,⟨⟨(R u103 Z345 103),Z5298,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1384,(R (R Z7438 u16 16) u80 80),Z1384,Z1384⟩,(R u113 Z2605 113),Z4070⟩,⟨⟨Z574,Z5738,Z574,Z574⟩,(R u29 Z1501 29),(R u124 Z3029 124),Z4354⟩,⟨⟨Z936,(R Z6448 u64 64),Z936,Z936⟩,(R (R Z1788 u36 36) u39 39),Z3467,(R Z4815 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5096,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2435,Z3827⟩,⟨⟨(R Z481 u42 42),(R Z5408 u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1410,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z1410,Z1410⟩,(R u124 (R u100 Z2671 100) 124),Z4139⟩,⟨⟨(R Z615 u108 108),Z6018,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1553,(R u124 (R Z3102 u108 108) 124),Z4496⟩,⟨⟨Z997,Z6732,Z997,Z997⟩,(R (R u103 (R Z2025 u101 101) 103) u104 104),Z3539,(R Z4894 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5134,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1328,(R Z7352 u64 64),Z1328,Z1328⟩,(R u113 Z2511 113),Z3878⟩,⟨⟨Z512,Z5460,Z512,Z512⟩,⟨(R u124 Z1443 124),(R Z7512 u98 98),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u63 Z2805 63),Z4196⟩,⟨⟨(R Z745 u16 16),(R (R Z6300 u16 16) u80 80),(R Z745 u16 16),(R Z745 u16 16)⟩,(R u93 Z1593 93),Z3310,(R Z4737 u72 72)⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2189,Z3614,Z4933⟩⟩,⟨⟨⟨(R u102 (R u70 Z282 70) 102),Z5218,(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1358,(R (R Z7417 u16 16) u80 80),Z1358,Z1358⟩,(R u118 (R u113 Z2549 113) 118),(R Z3994 u72 72)⟩,⟨⟨Z551,Z5572,Z551,Z551⟩,⟨(R u93 Z1484 93),Z7582,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2933 113),(R Z4270 u84 84)⟩,⟨⟨Z883,(R (R Z6344 u16 16) u80 80),Z883,Z883⟩,(R Z1655 u80 80),Z3417,(R Z4773 u72 72)⟩,⟨⟨Z1161,(R Z6838 u64 64),Z1161,Z1161⟩,Z2241,Z3651,Z4975⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23491 ok23491)
