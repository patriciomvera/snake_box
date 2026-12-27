import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s38592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14020088513050675347516) (lf 8707745983091911983112) (lf 57349)) (node (lf 125906229502117) (lf 900827139535339566) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091037) (lf 7896026213243641315372) (lf 16980091037) (lf 16980091037)) (node (lf 2056415) (lf 1130517864806744072) (lf 2056415) (lf 2056415))) (node (node (lf 13490004103) (lf 3309861) (lf 7674638246268285353998) (lf 13490004103)) (node (lf 59926403964941) (lf 1135014321366990912) (lf 59926403964941) (lf 59926403964941)) (node (lf 8412670170696942895236) (lf 7822320302841473335342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 1130493676355878932) (lf 1925351) (lf 1925351))) (node (node (lf 5436219401) (lf 3408225) (lf 8707745990788493377558) (lf 5436219401)) (node (lf 105564995961004) (lf 15033720928) (lf 105564995961004) (lf 105564995961004)) (node (lf 59928551710733) (lf 112162400469046) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908965) (lf 1071947981182058534) (lf 1908965) (lf 1908965))) (node (node (lf 1261038683465875464) (lf 954852741669879836) (lf 8707800048277673082928) (lf 1261038683465875464)) (node (lf 9076653869361651925158) (lf 9372080982320913285148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 8265096220299510841420) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 1062977065811017832) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1335443) (lf 2089213) (lf 9076437672385918910476) (lf 1335443)) (node (lf 15503515783) (lf 1144021519413788718) (lf 15503515783) (lf 15503515783)) (node (lf 17114341567) (lf 9298059827641410191404) (lf 17114341567) (lf 17114341567)) (node (lf 8389369933) (lf 1130493675819008012) (lf 8389369933) (lf 8389369933))) (node (node (lf 24740957888523) (lf 3391797) (lf 6125057704176870785044) (lf 24740957888523)) (node (lf 130304007577765) (lf 963882476215304259) (lf 130304007577765) (lf 130304007577765)) (node (lf 8486466154191170060422) (lf 1144009971320078382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 792718756635082774) (lf 7315693637) (lf 7315693637))) (node (node (lf 3557007381) (lf 3244397) (lf 7305703376888051138596) (lf 3557007381)) (node (lf 64325255864341) (lf 86871887822876) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912724033677) (lf 8265042170506912530496) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 1062946279485440048) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10537312397) (lf 864780749256523806) (lf 8560181070686570725444) (lf 10537312397)) (node (lf 12953526453) (lf 8264961087021922041886) (lf 12953526453) (lf 12953526453)) (node (lf 134704470204565) (lf 1135030259721961550) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298262528114529304756) (lf 5534653800828964536328) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 9002749775282748817420) (lf 13221568645)) (node (lf 15637815461) (lf 1144013272338382900) (lf 15637815461) (lf 15637815461)) (node (lf 1581245) (lf 9371900847131911159852) (lf 1581245) (lf 1581245)) (node (lf 6510338127) (lf 1130533258238197772) (lf 6510338127) (lf 6510338127))) (node (node (lf 918820095354028164) (lf 3522881) (lf 7674674278363839266836) (lf 918820095354028164)) (node (lf 25841409253391) (lf 1335374) (lf 25841409253391) (lf 25841409253391)) (node (lf 4899512329) (lf 100067638165556) (lf 4899512329) (lf 4899512329)) (node (lf 7449944167) (lf 747687708499165220) (lf 7449944167) (lf 7449944167))) (node (node (lf 954862087519248516) (lf 3277175) (lf 7674737337554715590692) (lf 954862087519248516)) (node (lf 134702859460757) (lf 7084360458003596869660) (lf 134702859460757) (lf 134702859460757)) (node (lf 61028331806735) (lf 9371900858127027437632) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438324303) (lf 1130537659237564472) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14966579343) (lf 1134996726899245086) (lf 8707908152260916215888) (lf 14966579343)) (node (lf 2056381) (lf 1134993975838097438) (lf 2056381) (lf 2056381)) (node (lf 122609976533143) (lf 9372081019704308629600) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783975) (lf 7231790284410349322248) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2617434119) (lf 3424537) (lf 7305586271203111387150) (lf 2617434119)) (node (lf 3154468875) (lf 900825483422752832) (lf 3154468875) (lf 3154468875)) (node (lf 46734412128261) (lf 7527091332868290822190) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843297) (lf 882790748645785614) (lf 1843297) (lf 1843297))) (node (node (lf 96217938911367) (lf 3457357) (lf 7674584207470803320854) (lf 96217938911367)) (node (lf 131403384938639) (lf 1135023665269669972) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044949476249747652) (lf 116560312827956) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911015) (lf 1130533259848810532) (lf 16040911015) (lf 16040911015))) (node (node (lf 819742003734659206) (lf 3473791) (lf 7305793449980110340134) (lf 819742003734659206)) (node (lf 65424633258007) (lf 963856087936253980) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510223433) (lf 116561655005256) (lf 6510223433) (lf 6510223433)) (node (lf 1990771) (lf 1044943975603830854) (lf 1990771) (lf 1990771))) (node (node (lf 1351843) (lf 94568939372588) (lf 1351843) (lf 1351843)) (node (lf 8389140541) (lf 783720898397323308) (lf 8389140541) (lf 8389140541)) (node (lf 1549291054145634376) (lf 1130485978969063432) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 16577798329) (lf 9076473698983914684424) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 1106053) (lf 16980549869) (lf 8560226073697495678984) (lf 1106053)) (node (lf 30239724199943) (lf 954858789453594670) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362592303) (lf 9371765739143089799212) (lf 4362592303) (lf 4362592303)) (node (lf 1728667) (lf 1130533257969762312) (lf 1728667) (lf 1728667))) (node (node (lf 1006739467) (lf 3260711) (lf 8707745986390446866446) (lf 1006739467)) (node (lf 33538124849165) (lf 918844286085726280) (lf 33538124849165) (lf 33538124849165)) (node (lf 56630687948871) (lf 9298059828740921819182) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990891) (lf 1130504671472320532) (lf 1990891) (lf 1990891))) (node (node (lf 1225023082331209736) (lf 3539297) (lf 9076734915458884042774) (lf 1225023082331209736)) (node (lf 7717969971) (lf 1135030264486920288) (lf 7717969971) (lf 7717969971)) (node (lf 59928551661581) (lf 12214452278) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960523) (lf 828759092217905179) (lf 7449960523) (lf 7449960523))) (node (node (lf 221203) (lf 10469531676) (lf 9003074054247129382960) (lf 221203)) (node (lf 9076653868811560468630) (lf 7895981169550786134046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135158293) (lf 117661435084876) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549875) (lf 1130538761970434152) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 872488965) (lf 17114603713) (lf 6789068428839538032652) (lf 872488965)) (node (lf 11879637157) (lf 900818886352863267) (lf 11879637157) (lf 11879637157)) (node (lf 12819226783) (lf 112161729380396) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 1130500272888872972) (lf 15101305037) (lf 15101305037))) (node (node (lf 5167620109) (lf 3424567) (lf 7674584206371291693076) (lf 5167620109)) (node (lf 130304812884133) (lf 13690830883) (lf 130304812884133) (lf 130304812884133)) (node (lf 4899528773) (lf 9371900848231422787630) (lf 4899528773) (lf 4899528773)) (node (lf 6778560549) (lf 1130511268676403222) (lf 6778560549) (lf 6778560549))) (node (node (lf 46732801187861) (lf 3285391) (lf 9002803831672416895012) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 94568469331996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130306960629957) (lf 7822338327135587500096) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 1098975076504469552) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14832345229) (lf 89620801503262) (lf 8707800059272789360708) (lf 14832345229)) (node (lf 516157) (lf 900806792127774750) (lf 516157) (lf 516157)) (node (lf 1098995421161226388) (lf 117661971955796) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 65428660084791) (lf 8559919828922833928200) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 9002803818478277361676) (lf 11074183301)) (node (lf 12416589961) (lf 918834384642531382) (lf 12416589961) (lf 12416589961)) (node (lf 1581233) (lf 123156845821996) (lf 1581233) (lf 1581233)) (node (lf 8523604055) (lf 1130537656284774412) (lf 8523604055) (lf 8523604055))) (node (node (lf 918828892453707908) (lf 3260741) (lf 7674728321559367811092) (lf 918828892453707908)) (node (lf 91277957943850287122169894) (lf 138546787237955) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729796874249) (lf 900818886755680308) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986864231) (lf 792723702625468452) (lf 7986864231) (lf 7986864231))) (node (node (lf 2080563207) (lf 3219847) (lf 8560226089090658467876) (lf 2080563207)) (node (lf 9002857885867424759956) (lf 7896026204447548293148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 100949364644900102929465414) (lf 9298167925027583557696) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438291503) (lf 936856485035114564) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 15101075615) (lf 1144001175226966046) (lf 9003074071839315427408) (lf 15101075615)) (node (lf 2056383) (lf 117658348077086) (lf 2056383) (lf 2056383)) (node (lf 1108007568553951382) (lf 96767426125872) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 9002677715489687502856) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10134560903) (lf 3473693) (lf 6789140487533087719438) (lf 10134560903)) (node (lf 11611234443) (lf 107215269249088) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115943859833552900) (lf 8264961095818015064110) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305041) (lf 936826793187565582) (lf 15101305041) (lf 15101305041))) (node (node (lf 95668115988618) (lf 3408207) (lf 9076536757075279380502) (lf 95668115988618)) (node (lf 8781505959783715651726) (lf 1144030866671910996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1044949476249747592) (lf 123157382692916) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9076870068535266164902) (lf 792724804284579878) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 963870386419851398) (lf 774708756574732316) (lf 8781587019075087368230) (lf 963870386419851398)) (node (lf 93696104730989123407855638) (lf 8265096193911231774748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027423944) (lf 117661166649416) (lf 14027423944) (lf 14027423944)) (node (lf 16443662547) (lf 1071965573368102982) (lf 16443662547) (lf 16443662547))) (node (node (lf 1351717) (lf 1008900885470511148) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 9297942734051098345516) (lf 4094009373) (lf 4094009373)) (node (lf 761883) (lf 1130494775062216712) (lf 761883) (lf 761883)) (node (lf 1908921) (lf 6789149491433807593480) (lf 1908921) (lf 1908921))))) (node (node (node (node (lf 1597573) (lf 14093884496544902529118) (lf 8707908112678497615880) (lf 1597573)) (node (lf 10847144907794593103878) (lf 1008901984982138926) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4228309023) (lf 8265006130714777223212) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 1130537656016338952) (lf 1810525) (lf 1810525))) (node (node (lf 11476770955) (lf 3375405) (lf 9076734911060837531662) (lf 11476770955)) (node (lf 90673421184014633310388236) (lf 963880284506996808) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 98531217821732469624815622) (lf 112161863598126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 1130531059751780372) (lf 1990819) (lf 1990819))) (node (node (lf 12013707411) (lf 3260771) (lf 6789149506826970382372) (lf 12013707411)) (node (lf 12282388627) (lf 16913031292) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082885) (lf 9371909859828724056118) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726059) (lf 882802294390292528) (lf 15906726059) (lf 15906726059))) (node (node (lf 1269907) (lf 1144003926019784732) (lf 7674737348549831868472) (lf 1269907)) (node (lf 4362543159) (lf 7527055295275178770462) (lf 4362543159) (lf 4362543159)) (node (lf 64327135043605) (lf 139651667968076) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549861) (lf 1130537662727225452) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2483134469) (lf 139654889996480) (lf 7674521151578461880332) (lf 2483134469)) (node (lf 12416589991) (lf 1008905283517022260) (lf 12416589991) (lf 12416589991)) (node (lf 11806208975238779568176) (lf 963864884029276204) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16980353237) (lf 1130511268005314572) (lf 16980353237) (lf 16980353237))) (node (node (lf 95118293049483) (lf 3473723) (lf 6789194534027151147028) (lf 95118293049483)) (node (lf 8707655931444491223180) (lf 1135019264605519939) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874311) (lf 9298167915131978907694) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 1130531059885998102) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516339626117) (lf 3178869) (lf 7674674287159932289060) (lf 99516339626117)) (node (lf 99517816152213) (lf 7379481341585722294300) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117504253868195217548) (lf 954868679756595264) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127393965) (lf 882806692436803640) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10551816850382935736334) (lf 954849988058832926) (lf 9003056050843736145988) (lf 10551816850382935736334)) (node (lf 516147) (lf 109961766567966) (lf 516147) (lf 516147)) (node (lf 7986667591) (lf 139652204838996) (lf 7986667591) (lf 7986667591)) (node (lf 65427854778423) (lf 6493893499862860808200) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 1105927) (lf 3244303) (lf 8560226075896518934540) (lf 1105927)) (node (lf 828759099600830600) (lf 12215148598) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 680003) (lf 139649520484396) (lf 680003) (lf 680003)) (node (lf 8523603999) (lf 738675560569667598) (lf 8523603999) (lf 8523603999))) (node (node (lf 5301723147) (lf 3211591) (lf 9076734914359372414996) (lf 5301723147)) (node (lf 97318524510375) (lf 139651063988302) (lf 97318524510375) (lf 97318524510375)) (node (lf 110514274869385) (lf 109963242962996) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798631) (lf 1130511269615927332) (lf 7986798631) (lf 7986798631))) (node (node (lf 47832447049751) (lf 3441021) (lf 9076734923155465437220) (lf 47832447049751)) (node (lf 1499191) (lf 105563585773596) (lf 1499191) (lf 1499191)) (node (lf 100949364644899552838074382) (lf 7822338331533634011208) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773485231) (lf 1062957274601717828) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 123158188507292) (lf 810742501865848876) (lf 9076870070726705397868) (lf 123158188507292)) (node (lf 1400987) (lf 138549069316126) (lf 1400987) (lf 1400987)) (node (lf 712789) (lf 138005219033115) (lf 712789) (lf 712789)) (node (lf 140204310192311) (lf 6493929528659879837704) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11208351879) (lf 3408159) (lf 8560027918612425900046) (lf 11208351879)) (node (lf 15771984011) (lf 963875879145463872) (lf 15771984011) (lf 15771984011)) (node (lf 125908377215173) (lf 7379562416274619760686) (lf 125908377215173) (lf 125908377215173)) (node (lf 942181) (lf 1130531059349127182) (lf 942181) (lf 942181))) (node (node (lf 3288457229) (lf 3277145) (lf 6789194535126662774806) (lf 3288457229)) (node (lf 35737416622125) (lf 14362894422) (lf 35737416622125) (lf 35737416622125)) (node (lf 5167996939) (lf 7527172402059630149686) (lf 5167996939) (lf 5167996939)) (node (lf 1621353597059760200) (lf 1130511269750145062) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 188437) (lf 819744752848519196) (lf 7674674293757002055728) (lf 188437)) (node (lf 101717107859607) (lf 8265105201110486532124) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 9371954905720602493000) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 1044949473161969744) (lf 16309182643) (lf 16309182643))) (node (node (lf 88255274414894044026257412) (lf 11543273516) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 7527082324569524437036) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825608356753915930) (lf 1130500272620437512) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 7674638242969750470664) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1597575) (lf 17114783983) (lf 5460875833932270125068) (lf 1597575)) (node (lf 11745419399) (lf 13087653934) (lf 11745419399) (lf 11745419399)) (node (lf 8523341855) (lf 7527172396562072010796) (lf 8523341855) (lf 8523341855)) (node (lf 6510321693) (lf 698139315498287116) (lf 6510321693) (lf 6510321693))) (node (node (lf 7453250302387237781643) (lf 3359023) (lf 6789077440436839301140) (lf 7453250302387237781643)) (node (lf 130304007577771) (lf 1135017065582231619) (lf 130304007577771) (lf 130304007577771)) (node (lf 127008023044231) (lf 963865983540903982) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852597349) (lf 1130538756333289492) (lf 7852597349) (lf 7852597349))) (node (node (lf 14161436819) (lf 3211625) (lf 8560036937906308562980) (lf 14161436819)) (node (lf 1482805) (lf 1144052854756982908) (lf 1482805) (lf 1482805)) (node (lf 112713566560397) (lf 138550679928886) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 936845489918836784) (lf 1941613) (lf 1941613))) (node (node (lf 10478164980977407000588) (lf 878297595452440606) (lf 9002947957855609290808) (lf 10478164980977407000588)) (node (lf 12416639157) (lf 7379508364282998194206) (lf 12416639157) (lf 12416639157)) (node (lf 134704470319253) (lf 1008923970718318670) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443547829) (lf 1130538762238869612) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630814725) (lf 3227907) (lf 7231862344203410636812) (lf 4630814725)) (node (lf 15637880999) (lf 13087703092) (lf 15637880999) (lf 15637880999)) (node (lf 1441187619047669808) (lf 1144008871808450604) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353181) (lf 1130517865075179532) (lf 16980353181) (lf 16980353181))) (node (node (lf 112710479093893) (lf 3408193) (lf 8781442893991406600212) (lf 112710479093893)) (node (lf 1433647) (lf 117653516173379) (lf 1433647) (lf 1433647)) (node (lf 57729259986953) (lf 7379517383576880857140) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 1130534358420930582) (lf 16443547813) (lf 16443547813))) (node (node (lf 810733704834072708) (lf 3309941) (lf 9076626836764408348708) (lf 810733704834072708)) (node (lf 101716973625493) (lf 8264925057125391384604) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707854109071898083468) (lf 7896161332227578953792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930401964) (lf 1130531062167699512) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10671546511) (lf 10603487262) (lf 8707800060372300988486) (lf 10671546511)) (node (lf 1564861) (lf 9371864810638310735902) (lf 1564861) (lf 1564861)) (node (lf 135804116164807) (lf 138552827412566) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798732086115580952630) (lf 5534689829625983565832) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 4764803079) (lf 3490065) (lf 6051198666989325418510) (lf 4764803079)) (node (lf 1044936280432230536) (lf 1144014371850010678) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1728707) (lf 7822230230848925761582) (lf 1728707) (lf 1728707)) (node (lf 17114587351) (lf 792718756098211854) (lf 17114587351) (lf 17114587351))) (node (node (lf 5301985295) (lf 3342663) (lf 6493992586751244533782) (lf 5301985295)) (node (lf 131403519221903) (lf 14227767331) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035269) (lf 112162266251316) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 1130517866685792292) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615985488007) (lf 3359103) (lf 9076861023945032040484) (lf 100615985488007)) (node (lf 65424767508519) (lf 109961632350236) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436465225) (lf 1008916274136858696) (lf 5436465225) (lf 5436465225)) (node (lf 131407344877742) (lf 1130537660042870852) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 303139) (lf 900814494413422636) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 6715398563727063498796) (lf 1548349) (lf 1548349)) (node (lf 6510256201) (lf 1130481580922486792) (lf 6510256201) (lf 6510256201)) (node (lf 16577896681) (lf 7674521149379438624776) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13356032135) (lf 3178789) (lf 9076536752677232869390) (lf 13356032135)) (node (lf 26941055131661) (lf 12886237248) (lf 26941055131661) (lf 26941055131661)) (node (lf 117111747289221) (lf 105564793733166) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 1130534357884059662) (lf 1925349) (lf 1925349))) (node (node (lf 5436219407) (lf 3473755) (lf 9002803823975835500566) (lf 5436219407)) (node (lf 11879702701) (lf 1144031964036055126) (lf 11879702701) (lf 11879702701)) (node (lf 15772246155) (lf 109963377180726) (lf 15772246155) (lf 15772246155)) (node (lf 15638257865) (lf 1130517866820010022) (lf 15638257865) (lf 15638257865))) (node (node (lf 3825377289) (lf 900809546141335580) (lf 8560172052492199690288) (lf 3825377289)) (node (lf 105015642742935) (lf 9298167905236374257692) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430150867) (lf 954875276826361932) (lf 14430150867) (lf 14430150867)) (node (lf 68727329415221) (lf 1071971070926241872) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12148056197) (lf 1144008874291871788) (lf 12148056197) (lf 12148056197)) (node (lf 12685058205) (lf 9297969755648862617644) (lf 12685058205) (lf 12685058205)) (node (lf 2056413) (lf 1130511267736879112) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 9076626821371245559816) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 286725) (lf 14020088513050675216444) (lf 7674737322161552801800) (lf 286725)) (node (lf 125906229436549) (lf 918841538044854318) (lf 125906229436549) (lf 125906229436549)) (node (lf 9298023808193998979228) (lf 8264961094718503436332) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1826971) (lf 1044920334828765192) (lf 1826971) (lf 1826971))) (node (node (lf 13490004101) (lf 3326245) (lf 7674674275065304383502) (lf 13490004101)) (node (lf 26941055082509) (lf 1144019869408149568) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670172895966150788) (lf 7896107279136445759534) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 1130494775867523092) (lf 1990887) (lf 1990887))) (node (node (lf 1225023080049508360) (lf 3473761) (lf 7674737329858134196246) (lf 1225023080049508360)) (node (lf 1466419) (lf 15033172035) (lf 1466419) (lf 1466419)) (node (lf 59928820162629) (lf 9298077847537477845046) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908937) (lf 1130534359494672422) (lf 1908937) (lf 1908937))) (node (node (lf 1269787) (lf 1008913529384468508) (lf 8781587024572645507120) (lf 1269787)) (node (lf 9076653869361651925142) (lf 6420241643651337650206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16309182611) (lf 116561923440716) (lf 16309182611) (lf 16309182611)) (node (lf 64328208916533) (lf 1130533264412213352) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 1597587) (lf 17114833089) (lf 5534689831825006821388) (lf 1597587)) (node (lf 100617059360903) (lf 819754099167117364) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292335) (lf 9371846803936382615596) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 747682759690207244) (lf 6241755165) (lf 6241755165))) (node (node (lf 1946263557) (lf 3424565) (lf 6493992585651732906004) (lf 1946263557)) (node (lf 103915728511117) (lf 963882483530252364) (lf 103915728511117) (lf 103915728511117)) (node (lf 1035945575395639430) (lf 8265096203806836424750) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 1130500273559961622) (lf 7315693605) (lf 7315693605))) (node (node (lf 5704491029) (lf 3162479) (lf 7674638258362913259556) (lf 5704491029)) (node (lf 64324987297813) (lf 7084324429206577840156) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306960662733) (lf 109964048269376) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429720636300764741676) (lf 1130533260654116912) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12684861589) (lf 864777994370547742) (lf 9002902928456405270596) (lf 12684861589)) (node (lf 12953526453) (lf 100066161770526) (lf 12953526453) (lf 12953526453)) (node (lf 1098999269653364932) (lf 16912449614) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023543) (lf 6493884492663606050824) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 6789149493632830849036) (lf 10000375941)) (node (lf 12416491657) (lf 1144013269854871604) (lf 12416491657) (lf 12416491657)) (node (lf 12953526449) (lf 8265105209906579554348) (lf 12953526449) (lf 12953526449)) (node (lf 8523620447) (lf 1071941932861472780) (lf 8523620447) (lf 8523620447))) (node (node (lf 918828891447050372) (lf 3547567) (lf 8781478922788425629716) (lf 918828891447050372)) (node (lf 61026049810471) (lf 639043) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729259970569) (lf 7822284277342989189172) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 1130494776941264932) (lf 7986815079) (lf 7986815079))) (node (node (lf 1237015) (lf 3342711) (lf 8560181053094384680996) (lf 1237015)) (node (lf 134702322458773) (lf 7896017197248293535772) (lf 134702322458773) (lf 134702322458773)) (node (lf 61028197556295) (lf 8265105220901695832128) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438324271) (lf 1130538758749208632) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 8191210140077751713934) (lf 1134993975838007326) (lf 9003056057440805912656) (lf 8191210140077751713934)) (node (lf 1564851) (lf 1144001175227056158) (lf 1564851) (lf 1564851)) (node (lf 135804116066455) (lf 139654889193596) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 7674512142180183867400) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 4764917767) (lf 3375389) (lf 9076473702282449567758) (lf 4764917767)) (node (lf 7181033515) (lf 918839882200670272) (lf 7181033515) (lf 7181033515)) (node (lf 97926681115943860034904130) (lf 819750794927980590) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585320401457348688) (lf 1130511268139532302) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 783713206178758790) (lf 3490125) (lf 8560027923010472411158) (lf 783713206178758790)) (node (lf 7010555477762724118670) (lf 1144030862041055267) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 936859236700815496) (lf 9298113875234985246772) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577781959) (lf 1130534359360454692) (lf 16577781959) (lf 16577781959))) (node (node (lf 963857191810515078) (lf 3506559) (lf 7674728331454972461094) (lf 963857191810515078)) (node (lf 65425170161703) (lf 1008892084881047580) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709085556937) (lf 9298113886230101524552) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986913395) (lf 1130531063107223622) (lf 7986913395) (lf 7986913395))) (node (node (lf 1368227) (lf 107213927071788) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 7822203208151649861676) (lf 4094074925) (lf 4094074925)) (node (lf 778333) (lf 738675560167014408) (lf 778333) (lf 778333)) (node (lf 2007273) (lf 6789140484234552836104) (lf 2007273) (lf 2007273))))) (node (node (node (node (lf 1138821) (lf 16980484317) (lf 8707800026287440527368) (lf 1138821)) (node (lf 56628540203047) (lf 954870335063883822) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362592287) (lf 7527136367765052981292) (lf 4362592287) (lf 4362592287)) (node (lf 2056395) (lf 1071941932593037320) (lf 2056395) (lf 2056395))) (node (node (lf 5033271307) (lf 3309863) (lf 9076689875064563744782) (lf 5033271307)) (node (lf 59926403915789) (lf 918844288233209928) (lf 59926403915789) (lf 59926403915789)) (node (lf 47834057990151) (lf 9371846805035894243374) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925315) (lf 882790749048438804) (lf 1925315) (lf 1925315))) (node (node (lf 1204243) (lf 3162467) (lf 8707908120375079010326) (lf 1204243)) (node (lf 12282405043) (lf 1144037461594194016) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947140) (lf 1144014369366589494) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960491) (lf 828759098861748272) (lf 7449960491) (lf 7449960491))) (node (node (lf 221195) (lf 13087506460) (lf 9076861030542101807152) (lf 221195)) (node (lf 1515577) (lf 94568603549726) (lf 1515577) (lf 1515577)) (node (lf 7852433477) (lf 123158993305676) (lf 7852433477) (lf 7852433477)) (node (lf 16443662549) (lf 1071986464089030764) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1409359877) (lf 2072801) (lf 7674512144379207122956) (lf 1409359877)) (node (lf 12416508069) (lf 954862087988478004) (lf 12416508069) (lf 12416508069)) (node (lf 17114325167) (lf 9298077842039919706156) (lf 17114325167) (lf 17114325167)) (node (lf 16980386013) (lf 828747552983023628) (lf 16980386013) (lf 16980386013))) (node (node (lf 5167751181) (lf 3506487) (lf 8560027921910960783380) (lf 5167751181)) (node (lf 130303739076749) (lf 13691543628) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259987013) (lf 117659421818926) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 891797948437413910) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516339626131) (lf 3309935) (lf 9076590807967389319204) (lf 99516339626131)) (node (lf 93091568025196665124454420) (lf 9297933718055750565916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121509793800333) (lf 112163071557696) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 1130537658700693552) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14832607389) (lf 86866653634590) (lf 9002947964452679057476) (lf 14832607389)) (node (lf 499763) (lf 7822320294045380313118) (lf 499763) (lf 499763)) (node (lf 9003002017000365523092) (lf 123159530176596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975162455) (lf 9076428662987640897544) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 13221666949) (lf 3391755) (lf 7674674273965792755724) (lf 13221666949)) (node (lf 15637881009) (lf 954863187500105782) (lf 15637881009) (lf 15637881009)) (node (lf 565315) (lf 9298167914032467279916) (lf 565315) (lf 565315)) (node (lf 6376054815) (lf 698139315632504846) (lf 6376054815) (lf 6376054815))) (node (node (lf 1171471) (lf 3293509) (lf 8560226080294565445652) (lf 1171471)) (node (lf 91277957880799342247591950) (lf 138551552344142) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7047028745) (lf 7822320306140008218676) (lf 7047028745) (lf 7047028745)) (node (lf 7449927751) (lf 1130500274499485732) (lf 7449927751) (lf 7449927751))) (node (node (lf 3691241495) (lf 3375485) (lf 8707800041680603316260) (lf 3691241495)) (node (lf 9002839869819446395028) (lf 100066027552796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 100948774286038799349235726) (lf 138551351017536) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438094895) (lf 1130517868833275972) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 15101075613) (lf 1144021518340046878) (lf 9076861048134287851600) (lf 15101075613)) (node (lf 1466539) (lf 9371909846634584522782) (lf 1466539) (lf 1466539)) (node (lf 1108003719927611542) (lf 129752774959212) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577650871) (lf 9076464691784659927048) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11208302727) (lf 3490077) (lf 7231862345302922264590) (lf 11208302727)) (node (lf 15772000427) (lf 954868679756505152) (lf 15772000427) (lf 15772000427)) (node (lf 117111747322053) (lf 100067235512366) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843421) (lf 936833944174329870) (lf 1843421) (lf 1843421))) (node (node (lf 95668115988614) (lf 3457359) (lf 6494001593950499291158) (lf 95668115988614)) (node (lf 8781505959783715618958) (lf 1008923975214694486) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1044949476249731208) (lf 138550545711156) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1908841) (lf 1130500274633703462) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551422750854) (lf 878296495806578716) (lf 8707908129171172032550) (lf 7896026205551422750854)) (node (lf 93696104703966975552176150) (lf 116558702215196) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15034097868) (lf 9298122893429356281928) (lf 15034097868) (lf 15034097868)) (node (lf 16443662515) (lf 1130534361642156102) (lf 16443662515) (lf 16443662515))) (node (node (lf 10773348927599370608674) (lf 1008913530458210348) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8389107757) (lf 9371729710346070769708) (lf 8389107757) (lf 8389107757)) (node (lf 778315) (lf 792708304429342728) (lf 778315) (lf 778315)) (node (lf 135256306679992) (lf 7305658325498614562824) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 1138823) (lf 14093884496544902529086) (lf 9003056017858387312648) (lf 1138823)) (node (lf 10847144912192639614982) (lf 1008913530592428078) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8523341879) (lf 105564659515436) (lf 8523341879) (lf 8523341879)) (node (lf 6510321749) (lf 1107970729612066824) (lf 6510321749) (lf 6510321749))) (node (node (lf 13624254603) (lf 3391789) (lf 9076861011850404134926) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 13422362659) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821735768159698950) (lf 9298077843139431333934) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8929278100447367282850) (lf 1062934734143586324) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161191059) (lf 3309923) (lf 7231871364596804927524) (lf 14161191059)) (node (lf 16308953267) (lf 17046683683) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323595) (lf 123157516910646) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 1130511270421233712) (lf 16040943819) (lf 16040943819))) (node (node (lf 1269899) (lf 774708756708950046) (lf 8560226100085774745656) (lf 1269899)) (node (lf 4362543157) (lf 7895990176750040891422) (lf 4362543157) (lf 4362543157)) (node (lf 102762974726246480931749908) (lf 9372081008709192351820) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549845) (lf 1108015258624950299) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 6125057699778824273932) (lf 4630618117)) (node (lf 11879637129) (lf 1008913530995081268) (lf 11879637129) (lf 11879637129)) (node (lf 11806208975238779568176) (lf 1008900880974069804) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832803997) (lf 891797947766325260) (lf 14832803997) (lf 14832803997))) (node (node (lf 112710479093899) (lf 3506491) (lf 7674638249566820237332) (lf 112710479093899)) (node (lf 8707709976289488486540) (lf 1144026463994478659) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120453641) (lf 138550143057966) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 1062934734277804054) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108525670533) (lf 3195253) (lf 8560118002699601379364) (lf 117108525670533)) (node (lf 134702322573477) (lf 7527055294175667142684) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707800064226900869260) (lf 12885540928) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930598604) (lf 1130511270958104632) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10551960965571011592206) (lf 963859941058854942) (lf 9003074065242245660740) (lf 10551960965571011592206)) (node (lf 516139) (lf 9298059819944828796958) (lf 516139) (lf 516139)) (node (lf 5839052823) (lf 9372081013107238862932) (lf 5839052823) (lf 5839052823)) (node (lf 13798732086116386390102) (lf 6789041405042750504968) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1006706695) (lf 3375377) (lf 8707800028486463782924) (lf 1006706695)) (node (lf 1044936280432230564) (lf 12214362166) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1614019) (lf 9372080991117006307372) (lf 1614019) (lf 1614019)) (node (lf 15101321431) (lf 1130493675953225742) (lf 15101321431) (lf 15101321431))) (node (node (lf 5301723143) (lf 3227975) (lf 8707908119275567382548) (lf 5301723143)) (node (lf 97318524510351) (lf 963886881576763476) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035271) (lf 9298059832039456702516) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 891802896575283236) (lf 6912794663) (lf 6912794663))) (node (node (lf 100615985488019) (lf 3473789) (lf 8781695104366632828964) (lf 100615985488019)) (node (lf 31339772796967) (lf 9298023790048298139676) (lf 31339772796967) (lf 31339772796967)) (node (lf 1712209) (lf 112163608428616) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 1130533261996294212) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 123158188507292) (lf 819749701120606252) (lf 9076897092324469669996) (lf 123158188507292)) (node (lf 2056363) (lf 139648580960286) (lf 2056363) (lf 2056363)) (node (lf 6510272585) (lf 698134917183275016) (lf 6510272585) (lf 6510272585)) (node (lf 135805189939383) (lf 6789077433839769534472) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13355835527) (lf 3440927) (lf 8707601871202370748430) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 963877535526600768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117111478853765) (lf 7527136368864564609070) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 1062934733740933134) (lf 942183) (lf 942183))) (node (node (lf 5435940877) (lf 3359067) (lf 7305703369191469744150) (lf 5435940877)) (node (lf 3288719405) (lf 1135024764781297750) (lf 3288719405) (lf 3288719405)) (node (lf 99740291179273090748661770) (lf 900819986267308086) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1621353597059760200) (lf 891803996086911014) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3825393673) (lf 864780749122306076) (lf 9076626843361478115376) (lf 3825393673)) (node (lf 135802102669463) (lf 117658213859356) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839167571) (lf 138551887888456) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 1130531063778312272) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12148121765) (lf 13087637548) (lf 12148121765) (lf 12148121765)) (node (lf 12953559197) (lf 7822230229749414133804) (lf 12953559197) (lf 12953559197)) (node (lf 1827037) (lf 828747552714588168) (lf 1827037) (lf 1827037)) (node (lf 1007731) (lf 7231952413996934955016) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1204363) (lf 17114783967) (lf 6051171644292049518604) (lf 1204363)) (node (lf 15503581351) (lf 1135002774548742190) (lf 15503581351) (lf 15503581351)) (node (lf 12953575607) (lf 900814488709169196) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 698140415009931276) (lf 6241820749) (lf 6241820749))) (node (node (lf 1155085) (lf 3457327) (lf 7674521155976508391444) (lf 1155085)) (node (lf 130303739125925) (lf 1144024264971190339) (lf 130303739125925) (lf 130303739125925)) (node (lf 1035945575462789314) (lf 1008901980485697582) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258181) (lf 1130493676490096662) (lf 7047258181) (lf 7047258181))) (node (node (lf 7748434236364146507923) (lf 3260777) (lf 9002758795676143108132) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 1144052852273938499) (lf 64324987412517) (lf 64324987412517)) (node (lf 130305886871693) (lf 139650191573046) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792478797) (lf 1130517867491098672) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10478164998020038606868) (lf 810737553727979550) (lf 9076734934150581715000) (lf 10478164998020038606868)) (node (lf 12953526455) (lf 98966650126366) (lf 12953526455) (lf 12953526455)) (node (lf 134705007206597) (lf 14362001486) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443416757) (lf 1130537662861443182) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 9463472261) (lf 3293443) (lf 7305649320498383061004) (lf 9463472261)) (node (lf 15637733513) (lf 1135006073083625524) (lf 15637733513) (lf 15637733513)) (node (lf 1441187618913452080) (lf 8265096202707324796972) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 9298167940976408625308) (lf 1044920335097200652) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 112711552835717) (lf 3440961) (lf 9002803822876323872788) (lf 112711552835717)) (node (lf 26941189316623) (lf 117660831105102) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436416069) (lf 7527091336166825705524) (lf 5436416069) (lf 5436416069)) (node (lf 15369543845) (lf 1130537656955863062) (lf 15369543845) (lf 15369543845))) (node (node (lf 954848892909928580) (lf 3162487) (lf 7305793448880598712356) (lf 954848892909928580)) (node (lf 134702591025317) (lf 95667980976156) (lf 134702591025317) (lf 134702591025317)) (node (lf 61028331806795) (lf 8265096213702441074752) (lf 61028331806795) (lf 61028331806795)) (node (lf 9298226494919463764140) (lf 1062950677531951160) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12819095703) (lf 10940039198) (lf 9002947965552190685254) (lf 12819095703)) (node (lf 1548467) (lf 963857187447881758) (lf 1548467) (lf 1548467)) (node (lf 118211661586583) (lf 139652339056726) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783987) (lf 6124985639985762959368) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1543626759) (lf 3522833) (lf 6789068429939049660430) (lf 1543626759)) (node (lf 1044936280432214152) (lf 1144014369366499382) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1613893) (lf 98967723868206) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 1130500273023090702) (lf 14967038111) (lf 14967038111))) (node (node (lf 43433863667727) (lf 3293515) (lf 6789140491931134230550) (lf 43433863667727)) (node (lf 96218744414351) (lf 14228414548) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455598217) (lf 9298077846437966217268) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 1044925283906158628) (lf 15638257831) (lf 15638257831))) (node (node (lf 118208171532423) (lf 3383707) (lf 6789194543922755797030) (lf 118208171532423)) (node (lf 65424767508503) (lf 9371846795140289593372) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510223439) (lf 13422411848) (lf 6510223439) (lf 6510223439)) (node (lf 139654017663150) (lf 1130538759554515012) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 319523) (lf 900827139401121836) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 7084333445201925619756) (lf 4362575925) (lf 4362575925)) (node (lf 794709) (lf 698139315229851656) (lf 794709) (lf 794709)) (node (lf 16577896633) (lf 8559964864919107715080) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1122313) (lf 3195173) (lf 7674593210272011567118) (lf 1122313)) (node (lf 59926672416811) (lf 12885450816) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412670172896167502018) (lf 9298023799943902789678) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 1130537656418992142) (lf 1990885) (lf 1990885))) (node (node (lf 3288440841) (lf 3539291) (lf 9076590800270807924758) (lf 3288440841)) (node (lf 106114751783085) (lf 1144031961552699459) (lf 106114751783085) (lf 106114751783085)) (node (lf 1053954476615417994) (lf 9298059833138968330294) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1908967) (lf 1130531060959739942) (lf 1908967) (lf 1908967))) (node (node (lf 172041) (lf 900827138327379996) (lf 7674737344151785357360) (lf 172041)) (node (lf 135802505322647) (lf 9371954881531346681884) (lf 135802505322647) (lf 135802505322647)) (node (lf 16309199059) (lf 13690847308) (lf 16309199059) (lf 16309199059)) (node (lf 64329148440629) (lf 1130534362313244752) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 15369412773) (lf 810743601377476654) (lf 15369412773) (lf 15369412773)) (node (lf 16980091061) (lf 9371756731943835041836) (lf 16980091061) (lf 16980091061)) (node (lf 1810587) (lf 891797947497889800) (lf 1810587) (lf 1810587)) (node (lf 2056427) (lf 7305793433487435923464) (lf 2056427) (lf 2056427)))))) (node (node (node (node (node (lf 548871) (lf 14020088513050138345532) (lf 8560181037701221892104) (lf 548871)) (node (lf 8412526040113556504708) (lf 95668451000366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 100067101294636) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 1130531058946473992) (lf 1728715) (lf 1728715))) (node (node (lf 109960357789828) (lf 3162407) (lf 8781478919489890746382) (lf 109960357789828)) (node (lf 59926672416805) (lf 1144019866924638272) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630279) (lf 8265042160611307880494) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 792718756500865044) (lf 1892547) (lf 1892547))) (node (node (lf 1225023082331226124) (lf 3490145) (lf 8560226081394077073430) (lf 1225023082331226124)) (node (lf 3691421747) (lf 15033983072) (lf 3691421747) (lf 3691421747)) (node (lf 44535388872717) (lf 9371864823832450269238) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 1130537658029604902) (lf 1925227) (lf 1925227))) (node (node (lf 237595) (lf 10469269532) (lf 9002947953457562779696) (lf 237595)) (node (lf 9076626847213796245654) (lf 7084324430306089467934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8929188018558074372242) (lf 9298113888429124780108) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936101522781798484) (lf 1130534363923857512) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 7158066364012550996100) (lf 2089185) (lf 6051198665889813790732) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 864790095440904244) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292319) (lf 918828887218683948) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 1130494775330652172) (lf 8389369885) (lf 8389369885))) (node (node (lf 5167489029) (lf 3359031) (lf 6789140490831622602772) (lf 5167489029)) (node (lf 130304007577741) (lf 1008918477656555596) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646665) (lf 116559910174766) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 1130504671606538262) (lf 7852564549) (lf 7852564549))) (node (node (lf 3556941829) (lf 3211631) (lf 8560081973902582349860) (lf 3556941829)) (node (lf 93089501971846011145191444) (lf 7527046286976412385308) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510062301325) (lf 9371846814931498893376) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127639757) (lf 1071953478740197424) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14832345237) (lf 900809546275553310) (lf 9076689904751377694788) (lf 14832345237)) (node (lf 1515701) (lf 7379562407478526738462) (lf 1515701) (lf 1515701)) (node (lf 990909030104334484) (lf 17046683726) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975260759) (lf 6789032397843495747592) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 6789194529629104635916) (lf 11074117765)) (node (lf 15637880997) (lf 864791194952532022) (lf 15637880997) (lf 15637880997)) (node (lf 12953526449) (lf 117659287601196) (lf 12953526449) (lf 12953526449)) (node (lf 6510338079) (lf 1130534357749841932) (lf 6510338079) (lf 6510338079))) (node (node (lf 918828892453707914) (lf 3178821) (lf 9002839851673342902292) (lf 918828892453707914)) (node (lf 61026049777679) (lf 1597518) (lf 61026049777679) (lf 61026049777679)) (node (lf 7047094345) (lf 105565196386356) (lf 7047094345) (lf 7047094345)) (node (lf 7047274567) (lf 792723697592205339) (lf 7047274567) (lf 7047274567))) (node (node (lf 2080563219) (lf 3449251) (lf 8707755005684329529380) (lf 2080563219)) (node (lf 6936804533563976614036) (lf 98966515908636) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 61029271330887) (lf 117660629778496) (lf 61029271330887) (lf 61029271330887)) (node (lf 61030076637231) (lf 891820488761327684) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 12953313437) (lf 1135014319085289502) (lf 9076843033735778336848) (lf 12953313437)) (node (lf 1564843) (lf 116558836432926) (lf 1564843) (lf 1564843)) (node (lf 1108007568553951430) (lf 137997836312584) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783927) (lf 8559955857719852957704) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4765048839) (lf 3391773) (lf 6125057700878335901710) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 105564055650368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 97926681079912863791333380) (lf 7822239238048180518958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321425) (lf 891797947900542990) (lf 15101321425) (lf 15101321425))) (node (node (lf 86871016292486) (lf 3539277) (lf 8707601875600417259542) (lf 86871016292486)) (node (lf 8781505959783715651750) (lf 1144030864524427348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560226109437932765320) (lf 117659824472116) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 1130537657895387172) (lf 16577781927) (lf 16577781927))) (node (node (lf 963870386419851410) (lf 3539327) (lf 8707745999584586399782) (lf 963870386419851410)) (node (lf 65424633159703) (lf 10469621788) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159329734856) (lf 9371900862525073948744) (lf 123159329734856) (lf 123159329734856)) (node (lf 111830139851395719213236274) (lf 1062958374113345606) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1400995) (lf 954857689941966892) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 8264925065921484406828) (lf 4094074909) (lf 4094074909)) (node (lf 761931) (lf 1130493675550572552) (lf 761931) (lf 761931)) (node (lf 2007225) (lf 7674584199774221926408) (lf 2007225) (lf 2007225))))) (node (node (node (node (lf 1204357) (lf 9335178535360133824700) (lf 9002947931467330224136) (lf 1204357)) (node (lf 10846928735012479320070) (lf 963865988708352046) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8523358271) (lf 864785691690139692) (lf 8523358271) (lf 8523358271)) (node (lf 1663131) (lf 1130534357481406472) (lf 1663131) (lf 1663131))) (node (node (lf 80396297311661228071944203) (lf 3326247) (lf 8707800029585975410702) (lf 80396297311661228071944203)) (node (lf 90671650296583557193433100) (lf 109962102161480) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217821735768226848834) (lf 918829986730311726) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925283) (lf 1130511268542185492) (lf 1925283) (lf 1925283))) (node (node (lf 82814444134824463330082835) (lf 3195235) (lf 9076861016248450646038) (lf 82814444134824463330082835)) (node (lf 12148170899) (lf 16912769148) (lf 12148170899) (lf 12148170899)) (node (lf 100344237589254090412032012) (lf 116560447045686) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 828759096714264624) (lf 16040960235) (lf 16040960235))) (node (node (lf 1286299) (lf 1134996726765027356) (lf 7305793459875714990136) (lf 1286299)) (node (lf 35737953558581) (lf 7084333437505344225310) (lf 35737953558581) (lf 35737953558581)) (node (lf 5704818709) (lf 9298167931624653324364) (lf 5704818709) (lf 5704818709)) (node (lf 16443662517) (lf 1130534364192292972) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2483101701) (lf 2072769) (lf 6051207673089068548108) (lf 2483101701)) (node (lf 11208532105) (lf 954870335466537012) (lf 11208532105) (lf 11208532105)) (node (lf 17114325151) (lf 9371864818334892130348) (lf 17114325151) (lf 17114325151)) (node (lf 15101304989) (lf 1130504670935449612) (lf 15101304989) (lf 15101304989))) (node (node (lf 42334217805837) (lf 3359035) (lf 9076536755975767752724) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 13690830915) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 40136939708425) (lf 9371909855430677545006) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 1130512368188047382) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108525670547) (lf 3482023) (lf 7231952429390097743908) (lf 117108525670547)) (node (lf 101716973740197) (lf 9371720694350722990108) (lf 101716973740197) (lf 101716973740197)) (node (lf 130305886822541) (lf 9298077853035035983936) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 1107982275759226928) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 8117414155484147122316) (lf 107212987547678) (lf 9076734940747651481668) (lf 8117414155484147122316)) (node (lf 499755) (lf 7896107270340352737310) (lf 499755) (lf 499755)) (node (lf 1098999269653250196) (lf 9298167936022699835476) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975162423) (lf 5460875831733246869512) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 13221798021) (lf 3490059) (lf 7674728317161321299980) (lf 13221798021)) (node (lf 15637815433) (lf 963870386754863158) (lf 15637815433) (lf 15637815433)) (node (lf 581699) (lf 9371954890327439704108) (lf 581699) (lf 581699)) (node (lf 8523604047) (lf 698140415144149006) (lf 8523604047) (lf 8523604047))) (node (node (lf 2080497675) (lf 3342661) (lf 8707800032884510294036) (lf 2080497675)) (node (lf 91277957943850287122169870) (lf 139648916504654) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455614661) (lf 7896107282434980642868) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 1130504672546062372) (lf 7449927719) (lf 7449927719))) (node (node (lf 5838725143) (lf 3391869) (lf 8781587017975575740452) (lf 5838725143)) (node (lf 9002857884217955877012) (lf 7527136358968959959068) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 100949364644900102929465358) (lf 139650862661696) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584176538450182190) (lf 1044942876092203076) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12886196380) (lf 783720904101576748) (lf 9003074085033454960744) (lf 12886196380)) (node (lf 1466523) (lf 123155906297886) (lf 1466523) (lf 1466523)) (node (lf 1108007568553853078) (lf 138004682096667) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310421719) (lf 6051207670890045292552) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13355786375) (lf 3522845) (lf 7305649321597894688782) (lf 13355786375)) (node (lf 11745452171) (lf 954870336271843392) (lf 11745452171) (lf 11745452171)) (node (lf 125907840344261) (lf 9297978763947629002798) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843409) (lf 1130517865209397262) (lf 1843409) (lf 1843409))) (node (node (lf 783713206178758790) (lf 3539279) (lf 7305658333195195957270) (lf 783713206178758790)) (node (lf 8781505959233624260750) (lf 14362001443) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663051) (lf 139650057355316) (lf 1663051) (lf 1663051)) (node (lf 1621353597059760200) (lf 1130504672680280102) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1543675913) (lf 878297595318222876) (lf 9076861025044543668262) (lf 1543675913)) (node (lf 93696104730989123407757334) (lf 9298113862040845713436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15034097864) (lf 9371909869724328706120) (lf 15034097864) (lf 15034097864)) (node (lf 16577880275) (lf 1130537660177088582) (lf 16577880275) (lf 16577880275))) (node (node (lf 10773348923200854310916) (lf 11543085091) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8389107741) (lf 7084360466799689891884) (lf 8389107741) (lf 8389107741)) (node (lf 1007711) (lf 792718755695558664) (lf 1007711) (lf 1007711)) (node (lf 2056315) (lf 8707610875103090622472) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1204359) (lf 14093884496544902398014) (lf 9003074032256896827400) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 11677319203) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228243487) (lf 9298023798844391161900) (lf 4228243487) (lf 4228243487)) (node (lf 6510321741) (lf 1130538755527983112) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476787339) (lf 3457325) (lf 6124994653782087483412) (lf 11476787339)) (node (lf 90673421238059478307602444) (lf 13422362691) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127008023060679) (lf 9371864819434403758126) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 1130533258775068692) (lf 1876069) (lf 1876069))) (node (node (lf 12013723795) (lf 3342691) (lf 7305658340891777351716) (lf 12013723795)) (node (lf 16308920467) (lf 17046986878) (lf 16308920467) (lf 16308920467)) (node (lf 114912724082829) (lf 9298167919530025418806) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 891809493645049904) (lf 16040943787) (lf 16040943787))) (node (node (lf 1286173) (lf 878296495940796446) (lf 8707800052675719594040) (lf 1286173)) (node (lf 106115288719541) (lf 8264925058224903012382) (lf 106115288719541) (lf 106115288719541)) (node (lf 134704470319301) (lf 14227767374) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549813) (lf 1108015261108060268) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 2483200005) (lf 3195139) (lf 6493992581253686394892) (lf 2483200005)) (node (lf 15637815463) (lf 12080930868) (lf 15637815463) (lf 15637815463)) (node (lf 1441187619047702584) (lf 11543363628) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353229) (lf 1130512367516958732) (lf 16980353229) (lf 16980353229))) (node (node (lf 112711552835723) (lf 3350935) (lf 8560081965106489327636) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 1144026468625399884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028807) (lf 139649654702126) (lf 7047028807) (lf 7047028807)) (node (lf 15906676901) (lf 1130533258909286422) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136348821) (lf 3228021) (lf 8707691955289546227748) (lf 117110136348821)) (node (lf 134702322573461) (lf 7822203199355556839452) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898132620) (lf 1135012667535769664) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930598572) (lf 1130512370469748792) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10551960982613777399830) (lf 963857187447791646) (lf 9076861041537218084932) (lf 10551960982613777399830)) (node (lf 516123) (lf 112160789856286) (lf 516123) (lf 516123)) (node (lf 7986667543) (lf 123159664394326) (lf 7986667543) (lf 7986667543)) (node (lf 13798732086116386258998) (lf 7674485120582419595272) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1543577607) (lf 3408145) (lf 9076734909961325903884) (lf 1543577607)) (node (lf 1044931881714614408) (lf 13087719478) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1630403) (lf 6715425586424339398702) (lf 1630403) (lf 1630403)) (node (lf 17114603743) (lf 747682759824424974) (lf 17114603743) (lf 17114603743))) (node (node (lf 3154370575) (lf 3260743) (lf 9076861015148939018260) (lf 3154370575)) (node (lf 97318524477583) (lf 1008922875703066708) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455614601) (lf 9371846808334429126708) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 1130512369127571492) (lf 16040927463) (lf 16040927463))) (node (node (lf 118208171532435) (lf 3506557) (lf 9076843009546522525732) (lf 118208171532435)) (node (lf 65424767508531) (lf 7822320292945868685340) (lf 65424767508531) (lf 65424767508531)) (node (lf 53331750412365) (lf 954873077803106376) (lf 53331750412365) (lf 53331750412365)) (node (lf 139654017663206) (lf 1071964473856475204) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 15033958558) (lf 864785697394393132) (lf 15033958558) (lf 15033958558)) (node (lf 2056347) (lf 9372080983420424912926) (lf 2056347) (lf 2056347)) (node (lf 794711) (lf 1130480481410842632) (lf 794711) (lf 794711)) (node (lf 9372058511608756486326) (lf 7231799291609604079624) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11208417415) (lf 3473695) (lf 8781388847497343172622) (lf 11208417415)) (node (lf 1417261) (lf 1008911880586788928) (lf 1417261) (lf 1417261)) (node (lf 125907571875973) (lf 864786791201767470) (lf 125907571875973) (lf 125907571875973)) (node (lf 106994141370981130044981282) (lf 1130533258372415502) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3288457225) (lf 3391835) (lf 7674638250666331865110) (lf 3288457225)) (node (lf 4362477615) (lf 1135024762163740739) (lf 4362477615) (lf 4362477615)) (node (lf 15772262603) (lf 7822320307239519846454) (lf 15772262603) (lf 15772262603)) (node (lf 197919140266056) (lf 1130512369261789222) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 188425) (lf 864776894858919964) (lf 7305793455477668479024) (lf 188425)) (node (lf 100617327796375) (lf 9371909845535072895004) (lf 100617327796375) (lf 100617327796375)) (node (lf 7718232147) (lf 139651399532616) (lf 7718232147) (lf 7718232147)) (node (lf 2007157) (lf 1062963871671484496) (lf 2007157) (lf 2007157))) (node (node (lf 11611185285) (lf 1135001675037114412) (lf 11611185285) (lf 11611185285)) (node (lf 16980123837) (lf 7896017206044386557996) (lf 16980123837) (lf 16980123837)) (node (lf 1810643) (lf 1130504670667014152) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 7305739390291907379208) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1335435) (lf 140204310388959) (lf 6493893502061884063756) (lf 1335435)) (node (lf 12282290311) (lf 1135002771931029550) (lf 12282290311) (lf 12282290311)) (node (lf 12953575599) (lf 7822320301741961707564) (lf 12953575599) (lf 12953575599)) (node (lf 8389369941) (lf 1130485979237498892) (lf 8389369941) (lf 8389369941))) (node (node (lf 3020005387) (lf 3506479) (lf 8559964871516177481748) (lf 3020005387)) (node (lf 130303739125901) (lf 1144024269602144328) (lf 130303739125901) (lf 130303739125901)) (node (lf 963880284776317062) (lf 11677581358) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047258149) (lf 747682760361295894) (lf 7047258149) (lf 7047258149))) (node (node (lf 1220629) (lf 3309929) (lf 6789194542823244169252) (lf 1220629)) (node (lf 31339638464533) (lf 1144052856904466556) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510062301381) (lf 9372080996614564446262) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792478765) (lf 1044931880975925296) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10478164998020038606860) (lf 810734798842003486) (lf 9076861034940148318264) (lf 10478164998020038606860)) (node (lf 12953526455) (lf 9297969747952281223198) (lf 12953526455) (lf 12953526455)) (node (lf 121510330671253) (lf 1144031961552699470) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461525) (lf 5239505895649074839560) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 7674584201973245181964) (lf 10000343173)) (node (lf 12416589989) (lf 1135006070465912884) (lf 12416589989) (lf 12416589989)) (node (lf 12953575601) (lf 116559775957036) (lf 12953575601) (lf 12953575601)) (node (lf 1826911) (lf 1130531059214909452) (lf 1826911) (lf 1826911))) (node (node (lf 112711552966797) (lf 3473729) (lf 7231952420594004721684) (lf 112711552966797)) (node (lf 61026184060967) (lf 123156241842254) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874309) (lf 819754093462863924) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 1107970730551590934) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 954862087519248530) (lf 3211639) (lf 7674728330355460833316) (lf 954862087519248530)) (node (lf 134702591025301) (lf 9297942725255005323292) (lf 134702591025301) (lf 134702591025301)) (node (lf 61028331806791) (lf 116561118134336) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135037413527748780) (lf 1130533261190987832) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14966579351) (lf 10603749406) (lf 9076734941847163109446) (lf 14966579351)) (node (lf 1548459) (lf 1008893184392675358) (lf 1548459) (lf 1548459)) (node (lf 135804116164759) (lf 138553498501216) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880279) (lf 6493920521460625080328) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2617368583) (lf 3522835) (lf 7674512145478718750734) (lf 2617368583)) (node (lf 1400875) (lf 1144021519950659638) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 9297969756748374245422) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 828747553117241358) (lf 17114587295) (lf 17114587295))) (node (node (lf 81605370723245044522893318) (lf 3375437) (lf 7231862349700968775702) (lf 81605370723245044522893318)) (node (lf 131403384971407) (lf 14227767363) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595131529) (lf 12080234548) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 1130531060825522212) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782210711) (lf 3408255) (lf 7674638259462424887334) (lf 118209782210711)) (node (lf 30239992635415) (lf 112160655638556) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436448841) (lf 1135017065582280776) (lf 5436448841) (lf 5436448841)) (node (lf 139654017630382) (lf 936857584546742342) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 352291) (lf 918828892922937388) (lf 352291) (lf 352291)) (node (lf 4362575917) (lf 7379481350381815316524) (lf 4362575917) (lf 4362575917)) (node (lf 696393) (lf 1130484879457419272) (lf 696393) (lf 696393)) (node (lf 2023657) (lf 8707538817509052563464) (lf 2023657) (lf 2023657)))) (node (node (node (lf 73733) (lf 3227941) (lf 6789194530728616263694) (lf 73733)) (node (lf 24741897609229) (lf 1135012670153392192) (lf 24741897609229) (lf 24741897609229)) (node (lf 7822338331541218279556) (lf 9371810776238875213870) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 1130538755930636302) (lf 1876163) (lf 1876163))) (node (node (lf 5435924489) (lf 3318163) (lf 7674674279463350894614) (lf 5435924489)) (node (lf 12953460911) (lf 1144031966183538774) (lf 12953460911) (lf 12953460911)) (node (lf 1679437) (lf 9371846809433940754486) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 1062940781927301158) (lf 15638257865) (lf 15638257865))) (node (node (lf 466965) (lf 918823944650850332) (lf 9076689893756261417008) (lf 466965)) (node (lf 135801968320663) (lf 138548935098396) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916691) (lf 1135019264605536332) (lf 14295916691) (lf 14295916691)) (node (lf 68727329300565) (lf 1130537660848177232) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 15369281669) (lf 878301994572759086) (lf 15369281669) (lf 15369281669)) (node (lf 12684992669) (lf 7379517379178834346028) (lf 12684992669) (lf 12684992669)) (node (lf 1827027) (lf 1130512367248523272) (lf 1827027) (lf 1827027)) (node (lf 2072701) (lf 7674728314962298044424) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 114852565098911132447113276) (lf 8707754990291166740488) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 107214061289518) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 9297978762848117375020) (lf 4362592311) (lf 4362592311)) (node (lf 2056403) (lf 1062934733338279944) (lf 2056403) (lf 2056403))) (node (node (lf 1138699) (lf 3211559) (lf 7674728318260832927758) (lf 1138699)) (node (lf 59926672416781) (lf 1144021520621748288) (lf 59926672416781) (lf 59926672416781)) (node (lf 47834058006599) (lf 109962840309806) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892515) (lf 1130500273425743892) (lf 1892515) (lf 1892515))) (node (node (lf 1225023082331226120) (lf 3514795) (lf 9002947939163911618582) (lf 1225023082331226120)) (node (lf 3691405331) (lf 1135030262339436640) (lf 3691405331) (lf 3691405331)) (node (lf 59928820162573) (lf 1008906378532208694) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 1130538757541249062) (lf 7449976939) (lf 7449976939))) (node (node (lf 253979) (lf 10940022812) (lf 9076734929752535203888) (lf 253979)) (node (lf 9076653869361651826838) (lf 7379472335485979164702) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 9371900864724097204300) (lf 1744981) (lf 1744981)) (node (lf 13724904574675183108148) (lf 1130537662458789992) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1089541) (lf 2089153) (lf 6493920523659648335884) (lf 1089541)) (node (lf 8486322024707295297670) (lf 878307492533633076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325175) (lf 7822338316140471222316) (lf 17114325175) (lf 17114325175)) (node (lf 15101305045) (lf 792718755963994124) (lf 15101305045) (lf 15101305045))) (node (node (lf 3020136461) (lf 3408183) (lf 7231862348601457147924) (lf 3020136461)) (node (lf 103915460010125) (lf 1008918479804039244) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120453701) (lf 9298113871936450363438) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 882790749182656534) (lf 7852564517) (lf 7852564517))) (node (node (lf 5704687637) (lf 3244399) (lf 8707655926492527198244) (lf 5704687637)) (node (lf 93091568025198314593337380) (lf 8264916049926136627228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306155323533) (lf 918839882334961728) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 1130534360165761072) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12684861581) (lf 900806791725080606) (lf 8560226106682844512324) (lf 12684861581)) (node (lf 1581241) (lf 105563719991326) (lf 1581241) (lf 1581241)) (node (lf 1098999269653364884) (lf 1144052852273938510) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975260727) (lf 7674476113383164837896) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 7674638245168773726220) (lf 13221601413)) (node (lf 15637717129) (lf 900827140072210486) (lf 15637717129) (lf 15637717129)) (node (lf 1581241) (lf 9371909854331165917228) (lf 1581241) (lf 1581241)) (node (lf 6376054863) (lf 1098963530625744908) (lf 6376054863) (lf 6376054863))) (node (node (lf 7527046286980775231620) (lf 3195205) (lf 9076626827968315326484) (lf 7527046286980775231620)) (node (lf 91276186993368266130636814) (lf 138549404860494) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436416009) (lf 9298023803242437673012) (lf 5436416009) (lf 5436416009)) (node (lf 7047274535) (lf 792723704772952100) (lf 7047274535) (lf 7047274535))) (node (node (lf 5838659603) (lf 3187075) (lf 9076689887159191650340) (lf 5838659603)) (node (lf 9002857885867424759972) (lf 7379517370382741323804) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 61028197523471) (lf 123158187999296) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438291535) (lf 1130512371275055172) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 15100797085) (lf 1144003926154002462) (lf 8781713142954398154832) (lf 15100797085)) (node (lf 1564827) (lf 9371900839435329765406) (lf 1564827) (lf 1564827)) (node (lf 999917328870719638) (lf 85221681618958) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 8707529810309797806088) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 9597689991) (lf 3440925) (lf 6493992582353198022670) (lf 9597689991)) (node (lf 11745468587) (lf 105558351306816) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115941660810297348) (lf 7896026214343152943150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843423) (lf 1130512367651176462) (lf 1843423) (lf 1843423))) (node (node (lf 95667109314694) (lf 3359055) (lf 9002749780780306956310) (lf 95667109314694)) (node (lf 8781442908838841073806) (lf 1144030862041055299) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1044945627757707400) (lf 9371909858729212428340) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15503777959) (lf 1130538757407031332) (lf 15503777959) (lf 15503777959))) (node (node (lf 963870385950048390) (lf 109962102112323) (lf 8707800042780114944038) (lf 963870385950048390)) (node (lf 93694038668630720082395158) (lf 1144000075715428380) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159329734856) (lf 8265105225299742343240) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577896691) (lf 1130533262130511942) (lf 16577896691) (lf 16577896691))) (node (node (lf 1466531) (lf 954870334929666092) (lf 1466531) (lf 1466531)) (node (lf 8389107765) (lf 95669054717996) (lf 8389107765) (lf 8389107765)) (node (lf 1007709) (lf 747682759421771784) (lf 1007709) (lf 1007709)) (node (lf 16443580601) (lf 8707601867903835865096) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 9076734907762302648328) (lf 1335429)) (node (lf 10847144912193109418018) (lf 963877534318641198) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4228309039) (lf 7822284272944942678060) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956932425629850) (lf 1098963530357309448) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9597722763) (lf 3326251) (lf 8781587005880947834894) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 109956397858883) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217785703672605851654) (lf 7822338317239982850094) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 1130512368053829652) (lf 1990851) (lf 1990851))) (node (node (lf 10134659219) (lf 3228003) (lf 6494001601647080685604) (lf 10134659219)) (node (lf 16308936883) (lf 16912449603) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114947084) (lf 117659958689846) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 1130504673351368752) (lf 15906726091) (lf 15906726091))) (node (node (lf 1302683) (lf 1135014318951071772) (lf 7674728341350577111096) (lf 1302683)) (node (lf 3825655861) (lf 7379481342685233922078) (lf 3825655861) (lf 3825655861)) (node (lf 7852433429) (lf 138552156323916) (lf 7852433429) (lf 7852433429)) (node (lf 139104664576213) (lf 1099008061853302892) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630585349) (lf 1843393) (lf 6493929530858903093260) (lf 4630585349)) (node (lf 15637733541) (lf 963869287243235380) (lf 15637733541) (lf 15637733541)) (node (lf 1581121) (lf 954857684640317484) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 882790748511567884) (lf 14832804045) (lf 14832804045))) (node (node (lf 81000834017453136196747268) (lf 3391803) (lf 7674593213570546450452) (lf 81000834017453136196747268)) (node (lf 8707709976289488486564) (lf 13691805772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436416071) (lf 123156980039726) (lf 5436416071) (lf 5436416071)) (node (lf 15638241445) (lf 1130517865746268182) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136283283) (lf 3424627) (lf 7305739405685070168100) (lf 117110136283283)) (node (lf 101716973740181) (lf 7084333436405832597532) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898132676) (lf 9371864829330008408128) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 1130538758212337712) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1302559) (lf 954852741804097566) (lf 8707908145663846449220) (lf 1302559)) (node (lf 499739) (lf 8265042151815214858270) (lf 499739) (lf 499739)) (node (lf 1761367) (lf 138552693194836) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 5534662808028219293704) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 7231862348606289805445) (lf 3244301) (lf 8560172032700990390284) (lf 7231862348606289805445)) (node (lf 15637880969) (lf 1008906383028650038) (lf 15637880969) (lf 15637880969)) (node (lf 614467) (lf 138550008840236) (lf 614467) (lf 614467)) (node (lf 6375989279) (lf 1130485979371716622) (lf 6375989279) (lf 6375989279))) (node (node (lf 3154239499) (lf 3162439) (lf 9002947938064399990804) (lf 3154239499)) (node (lf 91277957943850287122137102) (lf 139646433083459) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595147973) (lf 8265042163909842763828) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798663) (lf 882795697320525860) (lf 7986798663) (lf 7986798663))) (node (node (lf 5838921751) (lf 3416479) (lf 9002947946860493013028) (lf 5838921751)) (node (lf 9002857885867424645268) (lf 7822284264148849655836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 100949364644900102929432590) (lf 9372081002112122585152) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503516619794991923246) (lf 1130531062973005892) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 15033680028) (lf 878297596391964716) (lf 9076861061328427384936) (lf 15033680028)) (node (lf 2056371) (lf 9371954882630858309662) (lf 2056371) (lf 2056371)) (node (lf 9076798001593970114710) (lf 138005084799003) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323415) (lf 6124994647185017716744) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 10134610055) (lf 3359007) (lf 7674584203072756809742) (lf 10134610055)) (node (lf 15772016811) (lf 963875884313002048) (lf 15772016811) (lf 15772016811)) (node (lf 112713432342661) (lf 9371765740242601426990) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 1044920335231418382) (lf 843877) (lf 843877))) (node (node (lf 1006739465) (lf 3539285) (lf 7674593214670058078230) (lf 1006739465)) (node (lf 1450033) (lf 14362001475) (lf 1450033) (lf 1450033)) (node (lf 5302231115) (lf 105565330604086) (lf 5302231115) (lf 5302231115)) (node (lf 197919140266084) (lf 882796796832153638) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 3825393685) (lf 810737553593761820) (lf 7305739412282139934768) (lf 3825393685)) (node (lf 93696104730988573316399126) (lf 9371900838335818137628) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123159329734856) (lf 123158724870216) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880243) (lf 1130538759688732742) (lf 16577880243) (lf 16577880243))) (node (node (lf 10773348927598900822020) (lf 11544059948) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953559221) (lf 7379508371979579588652) (lf 12953559221) (lf 12953559221)) (node (lf 778267) (lf 792708309462679560) (lf 778267) (lf 778267)) (node (lf 1024123) (lf 6789194527430081380360) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1335431) (lf 14093884496544365527102) (lf 9076861008551869251592) (lf 1335431)) (node (lf 12282355879) (lf 11678277678) (lf 12282355879) (lf 12282355879)) (node (lf 8523341871) (lf 9371810775139363586092) (lf 8523341871) (lf 8523341871)) (node (lf 8389402717) (lf 698136016963354636) (lf 8389402717) (lf 8389402717))) (node (node (lf 13624270987) (lf 3506477) (lf 6493929535256949604372) (lf 13624270987)) (node (lf 97318390292621) (lf 13423370312) (lf 97318390292621) (lf 97318390292621)) (node (lf 118210990497927) (lf 954858784151945262) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 1130537656821645332) (lf 7315726437) (lf 7315726437))) (node (node (lf 14161207443) (lf 3178857) (lf 7674593222366639472676) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 17046683715) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886871749) (lf 9371954895824997842998) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 1130512369932877872) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10478020865789331144716) (lf 783715955963707422) (lf 8781587028970692018232) (lf 10478020865789331144716)) (node (lf 12416639157) (lf 95668115193886) (lf 12416639157) (lf 12416639157)) (node (lf 117112149942421) (lf 1144030862041055310) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547861) (lf 1108015258960576620) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 6789140486433576091660) (lf 4630683653)) (node (lf 12416508041) (lf 12080144436) (lf 12416508041) (lf 12416508041)) (node (lf 1441187619047702576) (lf 1135001672419491884) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832738461) (lf 936833944040112140) (lf 14832738461) (lf 14832738461))) (node (node (lf 95118293049477) (lf 3375425) (lf 8707655917696434176020) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 116553870327875) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 4899528713) (lf 9372080992216517935150) (lf 4899528713) (lf 4899528713)) (node (lf 16443547845) (lf 1071941933532561430) (lf 16443547845) (lf 16443547845))) (node (node (lf 117110136283269) (lf 3277173) (lf 9002839860469435924516) (lf 117110136283269)) (node (lf 103916265447573) (lf 7895990175650529263644) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854107422429315212) (lf 1144019866924728384) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1067481769849749676) (lf 1130517868027969592) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10551960982613777399822) (lf 1008913529518686238) (lf 8560226107782356140102) (lf 10551960982613777399822)) (node (lf 94905178124558540946620442) (lf 9298077834343338311710) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 65426780905495) (lf 9298167937122211463254) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798700558169410289718) (lf 9076437670186895654920) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2617319431) (lf 3457297) (lf 9076861010750892507148) (lf 2617319431)) (node (lf 1044936279761125512) (lf 1135007172595253302) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1663171) (lf 7527082325669036064814) (lf 1663171) (lf 1663171)) (node (lf 15101321375) (lf 1130494775464869902) (lf 15101321375) (lf 15101321375))) (node (node (lf 5301854223) (lf 3293511) (lf 6125057705276382412822) (lf 5301854223)) (node (lf 131403519221927) (lf 1008922877850550356) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595147913) (lf 918833285265195060) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 936838892849070116) (lf 16577798375) (lf 16577798375))) (node (node (lf 118209782145171) (lf 3539325) (lf 9003074047650059616292) (lf 118209782145171)) (node (lf 31339772698647) (lf 8265042150715703230492) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436465229) (lf 963880277192065096) (lf 5436465229) (lf 5436465229)) (node (lf 1144045712696983726) (lf 1130534361507938372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15033958556) (lf 864785690951942188) (lf 15033958556) (lf 15033958556)) (node (lf 9224227824150015983770) (lf 6641611587432091074604) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 712777) (lf 698136016694919176) (lf 712777) (lf 712777)) (node (lf 2023669) (lf 7305586267904576503816) (lf 2023669) (lf 2023669)))) (node (node (node (lf 13355901063) (lf 3490079) (lf 9002749776382260445198) (lf 13355901063)) (node (lf 26941055131685) (lf 1008913531800387648) (lf 26941055131685) (lf 26941055131685)) (node (lf 125908377247941) (lf 7822284274044454305838) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 1071941932995690510) (lf 1892581) (lf 1892581))) (node (node (lf 5435940873) (lf 3440987) (lf 8781442895090918227990) (lf 5435940873)) (node (lf 4362477613) (lf 1135024766928781398) (lf 4362477613) (lf 4362477613)) (node (lf 13758980235) (lf 8265042165009354391606) (lf 13758980235) (lf 13758980235)) (node (lf 197919140249672) (lf 936839992360697894) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 466967) (lf 878307490923020316) (lf 7674728336952530599984) (lf 466967)) (node (lf 135801968418967) (lf 123155772080156) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839151123) (lf 9372081006510169096264) (lf 5839151123) (lf 5839151123)) (node (lf 68727329415253) (lf 1130533262801600592) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15369347237) (lf 1135014320024813612) (lf 15369347237) (lf 15369347237)) (node (lf 12685058221) (lf 98967589650476) (lf 12685058221) (lf 12685058221)) (node (lf 1810635) (lf 882790748243132424) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 7674674271766769500168) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1597579) (lf 9408965512754617893054) (lf 7674485122781442850828) (lf 1597579)) (node (lf 15503646887) (lf 1144009973803499566) (lf 15503646887) (lf 15503646887)) (node (lf 12953575583) (lf 109962706092076) (lf 12953575583) (lf 12953575583)) (node (lf 6241820701) (lf 738675560435449868) (lf 6241820701) (lf 6241820701))) (node (node (lf 5167489035) (lf 3522863) (lf 9002686729286012026900) (lf 5167489035)) (node (lf 97318390243469) (lf 954875284275494988) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035937878814244998) (lf 1135002771931119662) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852630117) (lf 1130494776001740822) (lf 7852630117) (lf 7852630117))) (node (node (lf 3556941843) (lf 3342697) (lf 7231916400593078714404) (lf 3556941843)) (node (lf 64325255864357) (lf 7379409283991684235292) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306155323589) (lf 7822320312737077985344) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792429645) (lf 1130531061630828592) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 85837127663780156267462668) (lf 819744752982736926) (lf 7674737355146901635140) (lf 85837127663780156267462668)) (node (lf 1515703) (lf 7379517371482252951582) (lf 1515703) (lf 1515703)) (node (lf 134705007206549) (lf 15033172046) (lf 134705007206549) (lf 134705007206549)) (node (lf 134705544077493) (lf 5460866824533992112136) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11074084997) (lf 3326211) (lf 8560027917512914272268) (lf 11074084997)) (node (lf 11879620745) (lf 1135014320561684532) (lf 11879620745) (lf 11879620745)) (node (lf 1581247) (lf 9298113870836938735660) (lf 1581247) (lf 1581247)) (node (lf 6510338135) (lf 1062934733606715404) (lf 6510338135) (lf 6510338135))) (node (node (lf 774704907278172292) (lf 3506497) (lf 7305739396888977145876) (lf 774704907278172292)) (node (lf 61026184060943) (lf 123158389325902) (lf 61026184060943) (lf 61026184060943)) (node (lf 7047028805) (lf 7896026217641687826484) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 1130538756467507222) (lf 1892455) (lf 1892455))) (node (node (lf 954862087049461892) (lf 3252619) (lf 8560172045895129923620) (lf 954862087049461892)) (node (lf 103915996881045) (lf 9371729701549977747484) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535523106831) (lf 9298113881832055013440) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 1130534360702631992) (lf 1957999) (lf 1957999))) (node (node (lf 12819095695) (lf 13087522846) (lf 9076861042636729712710) (lf 12819095695)) (node (lf 1548443) (lf 10603839518) (lf 1548443) (lf 1548443)) (node (lf 135804653068487) (lf 139653010145376) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880247) (lf 6789068426640514777096) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4764852231) (lf 3408153) (lf 6051207674188580175886) (lf 4764852231)) (node (lf 3154485291) (lf 900825489529700416) (lf 3154485291) (lf 3154485291)) (node (lf 55531042086981) (lf 7379517380278345973806) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144037465621446814) (lf 1130504671069667342) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 96217938911371) (lf 3391821) (lf 7305649325995941199894) (lf 96217938911371)) (node (lf 105015105872015) (lf 14228676692) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107132035209) (lf 1144013269854961716) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 1062939682415673380) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782145159) (lf 3441023) (lf 9076590809066900946982) (lf 118209782145159)) (node (lf 65424633258023) (lf 9298077833243826683932) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510223437) (lf 1144024264971239496) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983726) (lf 1130517868967493702) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 417827) (lf 918841537910636588) (lf 417827) (lf 417827)) (node (lf 4362575901) (lf 7527055302971760164908) (lf 4362575901) (lf 4362575901)) (node (lf 794697) (lf 698140414741495816) (lf 794697) (lf 794697)) (node (lf 2023609) (lf 9002686722688942260232) (lf 2023609) (lf 2023609)))) (node (node (node (lf 598025) (lf 3260709) (lf 7231916388498450808846) (lf 598025)) (node (lf 59926403964965) (lf 1135012667535679552) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412634141899923931268) (lf 900815588220796974) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 1130485979774369812) (lf 1876131) (lf 1876131))) (node (node (lf 5436219405) (lf 3375457) (lf 7674728322658879438870) (lf 5436219405)) (node (lf 12953460909) (lf 15033172003) (lf 12953460909) (lf 12953460909)) (node (lf 42336231399437) (lf 918834384776822838) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241481) (lf 1130533259983028262) (lf 15638241481) (lf 15638241481))) (node (node (lf 466953) (lf 918841536836894748) (lf 8560226095687728234544) (lf 466953)) (node (lf 7010591510958326464662) (lf 139648446742556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309215443) (lf 1144026463994495052) (lf 16309215443) (lf 16309215443)) (node (lf 68727329300533) (lf 1130538760359821392) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 99517413499013) (lf 864786796906020910) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091053) (lf 7527091331768779194412) (lf 16980091053) (lf 16980091053)) (node (lf 1827019) (lf 936833943771676680) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347548) (lf 8560172030501967134728) (lf 14020088513050675347548) (lf 14020088513050675347548)))))))
set_option maxRecDepth 524288 in
private def p38592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c5437a4851927e21429b6c00d001205829b5c00902c54da636380610425126e22a849a998f01cc24f434f83f204dc1a5c34f07760d2a5fcc65b0b9124f633a87b3121a252449e4bed82d2331c1f58bec82d30f841ed83dd17f105960b4801502c91cf608781388e731cf433c8738a6cf158c3148538a6cb1fbc31080ab25be1c84149936392a622564968894a6c31b14379535f84be0b329aec6bb04094d6e1be837304a54d662cb860ea6af023c05f53558156414a113c4250852089a9a9c42306fd4d460878162a3e70b343f891f2a69f1acc91941ed83b200c414581eca69b043c09f534b826a0d229a4c08f01c54d1e04780c2a68b043c0478024a687078c9a0c6e5044d4b6620e92d8a67f039c134808f05694cf632d85c4a6770da499cc95f115325144545337855e0adc13480c0a66b023c06053338326063406053318af61dca997c08f01c94cb61978138a65707941348024a6530d641095327802e1a4a992c6d3091f11342475323889a0194248487f90fe24de4948936a6430c2c1eb531f809604ea98ec1e30dc21a4a98dc1e10d254c66378931784224c563ad8916a58700549615313899212c46fe531184ce0b8a987c55b1ab54c367a0831d1d2d4c2e0208480a6131a4c3fc876d0c1d4c1e0ec80310d3a07c2982c55b1b354c0e1db88b712b622b2980c40908654bfe1f08800a5fb112c23252fb889a123297cc947119d4bde2fd860d0a614bd60ec81ec90031fbc40052f380d20212978c25304b6086404252ef85c61d623b4c7f90ed121f6225869b097a1192427c84f10f94bb613383d68ed31da430752eb863a1a7401a81eea5d31a6c25f86f2a5cf043c09d40c9885203aa062c0c500160322972c62f08d614c2971c1870822052c0da52e1830e105406d81b6a5671024959478f8f3a1e3c34952df87d61c8440252dd8cc610dc96dc905120e22fa96cc26705f60ba20a0c7f50c621e4c406413d827a00340a04837809611f241ac007106e20d296bc71309f54b4e03b92d2a5ab198c40b895911fd21864a28860a5a711542e186e309454b46215881ea59f1ab423d52cd8d821bd2965c69d03d9166e3ac870d056916562ca859b0c1d4b263db86710de54b1e0dc92c582c64b0e00d80e4a583075431681cca5170014000928aa57f0c4c1eb52bd8c5e14d295dc79b0fd54ae622a84d30db2128295bc30b07014abe0dc92af01c54ad6025813ea5670f8421b52b18096168409f52af8036058a956c947122d49160c69244a557043c0b352a9889219b40ea481f8fee207a953c45303c2013401252a58af2183a951c6b30a52120a49cd2a10de5248e4a38922907b20f449c4e779cf239dc30752a190f6246294fc4cd25054a7635d804d08fd4a6e47e88caa53306e40b092978036038a43dc94910f54a560dc80e8a527134c948c6d925054a3e08883d6a51b043c4b0c049068604fa441c1b912c1210642088828133064c04c528b8d361bcc91b8466a51324a44785287812e0392922c60f078206b2437d24510dd127622a849ca50b496c273528388aa127a937c45524dd4a0691a8e58a4ff0ccc35c876b0f4149f60fa8024a4c7498c437527b8e7e0ba293cc54b24ef210c43a4849909221ba3ffc7ef0ffd2586072801b02c123ae4b088eaa4eb1c343aa5273888e43c2938c7f7044e1b84372881ea4df1b9c24f526d83c6089a935c11502c149a60878160a4cf099c17c82e8a4cb06540eb526392b623fa930c133025a009292fc62f0b494976371925b88aa128a92cd2470cc5495e22a86e7094549560f186e7044d494e31485630a6149460e38bb4909f24fc42748e792b6239a490c93f1241493e6de8731189149363148530a4972524463524990ca2402421c84311d5224e4a788929093212447f8662a48f2534480524592b6252a921c8cb11fa2202920c6350a6d48fe1f8921ca47b1c0c275523b9146251443352398de648de4638949123148d60c7819301c948ce386873492a3228c4a28950a463099c172522f84ce1cbc0fb82aea45b1a0c3448754a45719dc33c8754a45321ac4aa522781361c6490e5225826e11e42d65223871248861e582eca43f07940f383d6a43b099c159521b910a251c462521985ee307a90bc4f70c1d48563fa83ff0e6220328fbc7ef23ed47e620391f8a42747f421a52119086215c082520f917221964a78864a41b47f42194859917e0414422c84510b1482e0f983f7055930861f083dd184122864a788a0a413115c22c860e8a2b14543075207823a1dd42d3520580ee127a901c30b2403099c1fb83d6a3ff0614312819aa3fb253445c51fb8812101c62f51f9860a0da28fbc625100547d635b84808ebb21e43adc947110903ae3ad86810eb903a6074801301d523064b28433108f211c460489f908e227a485c7f10c9a205a419c833121619d28f9d1f3102d25864968960a3e7258444dc92d113522664ad8898a3e3043c01251ef8af2169a4a6c94f129947b645b91eb92b621ba8f4c96310ef241c43b495992b625628f3c09b0565479613382f923c70fdc15751e1886e477e4ac895b116d477620483df030a0bc421b80a7117e0674435c84510d521560c280a7033a0414432894f10a910ee3208662887310ec1d48438a3b7061430c83df033547660c38645081606d28ebc4f50a5d47561c884070871) (ReplayFast.packedGroup 6 0x43ca135439863204faa1ac8f1222e08dc0be9130a85f06e4071542b916a2232a14c42903a94b360ed844d110a233c10993b50921452e8a0810f2852235c47e891d0b5a12d436292e926c24e4c9c592cd227a1a548a7914b229a114c2d0870d256a1e3498e542991e201ac2d684b50d8a113424893990b5e4544a13c37d02cd508e01e92f2a81313dc29a531783b64b3415e9316a80f23c49e5c041273b019c04253978016039a98cc1db057a4c62985c885119e084c108849106a20aec2d7930aa6fb196496852c7806e4ba491b932ca5634ca4951d3150de53f9603492c691e33f942d684cb09033f949be911700ae16b49be91170d8e120422a939d256216bca1191231fca50d4854940721c216ec2e185c100ee4544a13835124d24e5c89e92a3123624a44788443037241bca14939b0342161c0eb86610bc14e5e2d6844b0d3600bc97489191292231c0dc846720de161ca15537da85e4e72996c44b0d364df2240d2b10b5e3f942d686eb228213a422686c500b2124446b88fd123a4e4c0bd914f21524d849748695227a114c0258480a547012c2d68ed91dae1bcc9c586950d32452c8a785a109064a8c9e552b1a846448c7f285ad273a502499691510d864e5c087943900ee08c4955911706a2076c02b8213111a22d448f92b0a8734e5c2d6932d22a21b0ca04939d1fca1bac8a084e900b24e642d888d7152223f41cf891d25564ba43799393001244f434a8481229d4e5e9cb8fe4a65b50249ce942322463f9476c8ed706e650d4854810f25560594009800900de06ec837942903424cb4a1bc2a3017d50d60bd8fe4a843483c2185359889a50822cec59d26b14b2636192c8a867112c233543183b6084a9f3c1db0d8e4f9aa17d4230462448a9cfc1db27f60b149cf542d8dba4ee2a15d39b285303bc81e534180ea078c1be9340a84f1b1c0ed8213111a22d4964c91f12864b22a11d39d1fca508c2d79427228216b417786eb04aa01e40ba90e106e205ec8549269037203d483754278b5a132c22686c500b2124446b88fd02fe05d40bd891d22624384854810f2726453c19e80fb207a010ca12c1a102714ac697486f3227a1a648a7833d2561508e2d68fe505de1bac9ce8255272e05d4870807506e24aaaa10c5b309214e769ce8fe4a707076c9c1541f8d8e4e8aa0ec07324b5506e34d86c10de14e4e34c9360a40b1c3440c8754a2931c3c307493f80f2495a492d23726c116b649f85ad094a452436c8455240a4e4c8a487e7229e1f848a88763124a1b440ed80610b6a0d943db89411252222410945b98b7e16e2a0cc88d0cea22d448a5205a40a4382a0ac45500ee170c2504925a29224fc36c84550b5a1294a0a9116921b1d3c33a892512922432a0bc62f0b4d4e4e49f91490db216b42528455272601b424f44818b4212029c9d1311fca24fc9c9893f0b5a12949489148a82b01e424f52d58c864b52a09c195278310bc0e6493fa28216b48a4893f228216b48a484b71fca44c411d911700ca1b4ca0991510b620d64994888d116a250c3db87632781504e3ee9148a8231a942c88786927f12dc1278fe4924f24fc493540f894a0212a06c1b902c5502e9fa90a8a763010404248ad92b622b41db45ada76216b403b806d28134384a03c1751fc950163808692a80713f49ef540187ee0d329d1c1db27454ffe05e813aa7fb1aac3868736a7f71b2c2a3848ea7f31a243ac53f786ae4e929fac03d01094fce3818084a7634ec47f291490b5a4fc622a86d909ae127a9e2c7b7278a22329d6c7cb070916b69d88fe522921fa49d645a98b5217d42d653ada28208ec88b9131275a4f8e03293e2a7df1f2c2e553ed88a612029f5c6050bfe17129f4c03b01094f9e1ab8212a7a7114c02393d2a7cb0cdc19783d6a7c74e649c79328a7c306e4934532983b64ca2232c4650a12452a391c7070e454f7e0d080c0a7bb06840e653db837203929ecc6850d0e00929bbc44d06ca4ddc9d2938fa71e235a9ebc1b9265d4f5622a86ab008e133c9e9c52d08fd14ae29585190c1d16e62dc860ea7a308449e7c2b901cd4f360d0804301814f2e28b860ea7931eec34953c780b24e629d8d3b122914f1645a8942919725244868674907b20f446553c3928e24ea9e0c7e3229d4ec60bf93b0a77f023c0734297808606840488297017d4ef622481d4a6531b4499453bb889600bc23353b98e1a1d629dbc6d50eb14ed62d793b386a2059a9d8c7e922614ebe2e0860ea75b1f748a853ab90ca21c23dcc26f07ad1ed63dc86730f694ea60179380a74f076c368836504254e960ed86d30425212e425808ca7470aec10853a1857203b29cfc8d7271e08429cec17f22614e6e0d0804325cd4e6622686cf0b6212429bcd37911190a8e151829707ad4e5e0bd90a8a72b053c248539380ee05cc8705391867a04fa9c7c8fd11154e36152852d01854e2e34b86f2a7131b743ea86890ebd4e1e3799385a5f2245a9c1c2bd04214e0622586a50b16119a985d06f037205922e6c45509a24c2a2e5c5cb0bfa1732937c07924dd4dfe2bc85c88ecf1d9c35b8692a6fb163423351f588a647d29bdc04303424cd29b8c36526e14de645a891f0ddd4dde36785b709214dd6021801b01224cb41eb43878dc601b42504385870a0f0c1c3537380764d1a975c1d925d54dc60ed9368a6df)) (q (ReplayFast.packedGroup 6 0x44ee24e9299228612f489d513f898a12ec89f53178126146449d52fb86a24aaa970c6c5091d4b7e02e941ea5af1b1c10852cf8d361bc2965c4c520e14ac64a3938f20794abe282887ca53b05f482c52998962129c89f52718da60aec92ad14f128d48be359847ea44b1b1437a891725f2123c97d805f0b6241e290ad1170da647e615d914ea3ef1414019869b247221f28a8c53f0a7a41d28a7c8d9285608428a6c4bb095e44ea8a5c4c5095e450a8a0c6e7094144f636c84a0a263064c9ba485587d22152891c0432875256e3639318929f1b1c98b49458d8e4ac24a0c6cb273d24be1f59364925b01bc94c492980de4aba441c06f110524560f192708947114c251491380ea509a488c4b527251d9e2298766921f01949bb490780ca4fda482c1d9259523f63f792de91f718bc912419b830a066a0d8c187036106de0c381b6900f1fbc40341eb83b207aa0f8c1d903e107be0ec81ee833b06140ce419f830a067a0cbc185032d06660c2819888c7112c2314469889611a247cc38d23f106d60c381b48367061c0d9421583b60852106c1db0419124622684908423076c108420f83b6083a409c7f1102520563f8881490231fc440848f785f248ba401c7ef1005124e2268492900b1fbc40248178fe2205a461c4bf28790436461810c90db230c436485b9186216a046c9070119238e4838904916b241c4714265916a099241fc8b5107d13ce47e84f2907723f441d48d791fa235a470c92d11c1215e49688568ecb25143b248a3928a228a42ec94f10b920e64a788389097253c42548df929e237a447c95b111d22964ad88a491eb24a44a04765925e1d9233ac9150ce923ce489867491b7244433a48b3921e19d22f8c8fb0be122c647b85f0915f23e42f8488f91e617c242ec8f50be113ce46d84f2876f22cc1db484d91620eda41cc8af076d09964478264821b2174086408d909a0232003c839000d20ee41d8006907f20fc00351178da6019429f848ea1531b7c24d506f80be4fea81ec06527493b6625b93c6998f1154663422783c6089a76bc1e126b925263fc933083db1a8c0f6494780ca4c9249dc45725ad24ce32792e0906f114c41b491f88a64b3a08dc19102351dce3fc877284e7079413944fb88ae13ea0d6c18d035908160f0820488fb114c23e448388a6120a38bc7fb0e2d128622a84a0862f079c18b458588b216120e1c18f038520363fa880c91e30fb48fb447f88a611fa23dc45308f5231e3719414911b01e492a488588a64a723b0c635242916b602f806520c9128e290847e870f0f2c1e28380856f0e1c8a0914b00ca445c02f906f11e20adc03484a31106167e0ae821701d1128e47883872282452c02f906f1fca0ada246c6c5089a4e1c24644658af217121c3c8f1056e01a41c38237226251040be90a9007a08cc2d692d322a21b0c3738455094617042dd85af021e078c01284d1227a1a6c25286f31232245c4a48947118e24cc49d84650f6e0d441c7859f110640f489180f120dd167e15b8ed71db24e6c04985870c1e1e1c2cf914e88cb0adc1c386e708aa23c403484a30b8216ec9699151046e44c4a20817d2152043c0f1803d004a16b4268913d0d36112c2528ed71db21d843b1914f110a183c27c80930d2640f4358803308c922160d2859f25cd127e18c873c870f16b4478849f09a244f425291170d8e076c15b8069258e4ba48548919122e25244a388c7110a223489883870002084415c824922460aec837939101cd22362d688f109a244f434d84a50d8e076c15b92d322a20d64958820f00ba0ae494a906e893f445c22a88f1056e01a424f86870dbe453448f91310b5a1b1c22a88f1056e01a4446906f280e44f425f92e9258e24648548949007a043c46393910049247e47882b700d205f4a05488d91e20adc2d686c703b601a402e82c50422223445a891f25d250d29b4c4bf258d119e3c98830870f0adc08788f1007a16b434d844b08cd084e36381db2546084a15bc38728850ac615883bd056d0e1e4788237070d43862689282870f438447885ad222e076c3638061229601b4a21817121524f449b4888d116a247c4a19449070e5112a24c5ad22961b1ca2488f0a7a316b44788061229601b412491230d8e076c1b291510dc64f4483782bb0422223445a891f250623c42d6944989a24ba489e53d1a29623c401e806d0b5a1b1c0ed8085094a134489e869b0de2246448b8949128e231c44293d1272323c401e85ad0d36112c00d808f207a00cc233c4672702161c9c8914ea65b12fc99654478dc64a0aa22d2830b5a1b8c8a887b70ce21bba1c3c455070e23c2a21d0e102ee44c21c3c5af0b6a0e1c8a854418dce23c4a1fc06d250550f601b932ca877068409c801b017d4f4e36f9282a6171b0c9519370a59b1c34399514b91e2452ca1d90a902fa0924898437b86f606ec0b052ad8d8a4b349569360a29716b48a084b5287642a40be91312296251c48b93930fca453a8a5d14b0b5a448c9e990e1228212d40ed86c5089a4c2aa1dc8f1229616b49e990e100d2450436284b5021e4b344a389170de94f4e2d69141096a452c0bb88cf26ee44c434c91510fb6453a9cac6b327a5233e0ed86c5089a4d8448b8947110a233c9ca8212a407108c9015435a76244f28a5c8f1222e50d411b90a9226205dc8a590e0a84f) (q (ReplayFast.packedGroup 6 0x496a339c06127cd0d0619e85a285471bdc38182b705460d0433948c98c4e169237ac05d242919ce83880f922490d0615182530dee0adc1a084a5119219cc832906d00c21b1c337891725f21bd4467467380b619cc88a853f282919ce9b79121121e1f7c33948c9894a1344464906520d61a6c98587df20f12326464936f223e1a6c98587df22550d0615186f706820ada339c05d228e485489545ada5324b7a1a0c253094a0d04339906520ce41b436385ad0cde253c48b875b25f240f410882b906a241d49cc890720f119ce339936f2242502c88b43418102020c25284d10682417c832906b0d8e1a6c9b49059021e4aac1a88397042604fc2c3928a86830d04464c0f9221d0d069b7911f0d8e017434d92e926d2084c48b83510eb64b7c86c92ab21450a8e1518341049205dc89943418546092437b84a50682419483480610d8e4f9c1ab888b11ae084c37ac4a50d3641ac268935920d90d0615186f7056e0d04124944086830d040bb8249225a1a6c3638081094a1bcc985891722724be488b925d225d0d0612484a509a205dc897890f222e44e497c891712221f5c89b42a38dee0adc151905f20ca41c41a0906d0b5a0924834834120da1b1c25293e320f21bd446489170eb64be4108894705724544483c819271123269f1907912221f5c83b46f586a24ac410991510d2e1b74839870d0f8a1d521a0c6c701021294268906b26d24ba482c8919021e492c0b3914106a2406c88e928b0b0e4e6a151c6f7094a0adc15190e321ae0d0486f911725f2245c37a481d8d364d8237ac4a50cdd0d061248081094a134492e90da85471bdc1a084e10682409412486f70102020c25282b705463b7476d9143223244cc29f805f27c6445c4a0913f2562455446c915306a250ac0b381650422006c08a811705724e2498b842d103a40e430742a38492020404184a5056e0a8c89791110a7e1b1488b92b125f20d4448b816700364e349c591348547129415b82a30ce7445429f805f28290a8e89f8081094a19cc1a882a302cd19ce02e86f48547020c25282b70036064408a8117271a19cc1a8835902ca0a8c88b92f9122e4e2c48891590fae455a151ced5037606f415180bf018606a428c93648ce7017410994310d2e222c8a288d7222d0d0681282490dee020404184a509a20d048889133225a017434d8907021e059c1a8821286830d040be90ab021e4d440d0813902ce06ec18592d307010d0681b8ec11d86444c0be869b2142043c9a8939b034204e414b81670376161c18c830b07ae0a8c1a080c5223613f423188c9249624dc48c87870ce64ba281bc05d02fa40dc34d903b223940de81b92fb214d40fe314852ea07725141a88167021e4b4c8565039835250da81bc6c70deb1bd4a18502584921bdc15b9039204a40da819d2f9122e4d82812c4a5010205f4079903b2066409429f810f27664ac281bc0f3206d40e612486f70102129415b84d120724374087816706a203cc81f935ca1bb43740be90a1204a42ac36391f6a07f017481f911d8d36084a81cc0f3207143768888907a2661b1c9e846f7856e241c37b806b0466419c9f480ff20351bde483823b056e44ec37b890721ba08dc11980f902ee4472957c12f023549c634c86f2a28300cc95750dd80d6450486f805f0a7e507a483c6f722764374938939120da4194369905f00c2093c83489071116235c9ac5271a1ba1bdc89d82b7280e49c29fdc6a5286549c6127943d0a7e4fec938944182ee4442938c05f24e24fdc88e543d849e4e4486f8177225d501e12690dda1ba44ec82f90650dee41c4a039067056e4e7c83686c700c2094c07f901b0076021400a85b302e2124482c92f9034204e448b833d28794e3ea18938f092150f64889076a877053c2485407a1ba41c489d86f720be41940308249287a41a286ed39f0dee44ec15b90dd280d4dbe363936f25bd501ea03825301f24494890910f222e243c97c912b122e1f6c4889128a80f437c29f9406a1bb4e7c37b913b056e092486e805b287614fc8a19115225e50f69f386f58eb61bd2a1dc6f71ab543960e682ff017d437615b90df21c6435c88b86c525f2245c079902d26c24e2c34d90e5272a4372965c04122971ab423f513f8d8e1b4c8a146f7856e1bdc9659391095e41b237bc2b70dee452c12680f9227d1bde37b94358082509e0368084a7f7017c9fd90d6a83f438ca0ac6c5091e502e9c2866ea80f435c02e90df27f749c486c53f786ae4ac29e8d12d214a4da489953c7861a046a89fc4af224143a62d286050a61436e87190db21ba43a486b869b00ba251237bd14d00da44f489f46f5922e19be37b866f0de91bb648b86eca74b16848fa539f80da12729c8c06d22794dde32e81c2a6eb13dc04c53659da63b5430752238846488a998c35706b243a298cd4311076222a89dc06925e644ec89e803b056e093498c93310a7e406c07f9066a66341b4992c0f922414c6689d823b25e601a4006816706a24c6489e803b056e4c94958935d20c94c96998906ca63301a489d913d25e601048a682b6a2774bcc01d8041004e01a415b913b264a4d94838906d203641ac3629319255d4d9699282b700d24bcc020803b001a059c1a8913b266214fc958935d81f203cc81a823320654cc6079903aa64b01a424e5319a46e4b3a94cd315259d) (ReplayFast.packedGroup 6 0x419601c86a9226a0c74819c8cd108207ba02dd10f231640cc8df911b22b2016c0138041007a00ec8da90d520ae12a42c68283226d016e02d8069281e016c81991bf223641e48e7915900d241943549112a0cb41e48e7915920ca446489691b5021e00e486a9135119a21040f7831d2255419683c91cf22b20c6483251358b1a50ca832c069221e462c042823b09be13748b691cb236a019436986f50072424c0f7906510f144b6034912d110e234411d916d00ca1b4c81e93b5092144b6034924b225a444e88991b4a25b00e4a1985870b1a04fc86a511980d2444e26e8084a0f34564034910f23161bac36284b50d3a41e4889919d0de6094c48c891703c6492c43d92f925d6435408780850b5a46d422984db004a472c88c8319063e04fc2d091d2a23307ac0f782830002415c247808f0a7e424a83cd10f2316009c020803d007646d486a90570b1a0a0c83c51138d3a01a4042823722da019425a86c500d2446495691b5021e444a88dd033237e016c12391cf223608b48b6511b807e12d40348065223643540878085255a446434d91b4a23700fc36284b500d24da48da8085223301943628069221e462c26d91cb0dea19bc84990db922e419697c90770b5e1242819c05b00d2443c8c59033004e010401f803d007646d48ac90d520ae16341419065050641e494891cea0f312fc89b5065894a44da819c05b2066424c22a806920ca45b497984a509a2135c26a91b5239e472c34d86c70de247dc48c90572496023c88a88c322b243540f091f0a0d316ec9d7506580d202140f1845500d2129426884d709aa46d48e791cb0cde246492588c3228243549a29056a067016c06592f3094a134426b91b5239e1a6c834916d0cde2464925887b11864354087822d20f1016e88c90570076016c8df806d2066473c26b8084a067016c8df806d20ca446482b803b206645b40429069894a436a819d12d2219016e88690652126016c88c90570b6641a488d916d0476473c11686c5096a4564248869d2065446e2d9805b0076443c8c582bb0da6446c8e791f90b66124489784a9239646d435684a2a2371b4c25a914f092141a6252910d0b66424c02d9069239e1b1424888d7123a446c8e584db25d246d288dd093221e03e48c55069a126443c8c584df01f2472a832d11920ae443488d9159226a1294834916d046e08ec8e7869d20ca46fc03185b30d8a40cc248506583c6129404780670076115426891b5222a1b048e8906705c24192834c4a52236456483491bf09a2135c8da91cf0d8e4452834c061011e019c2d986d309222364a159068a26b446482b806727d144be2d984af0921446e121911aa23344348979093226a446289dc03f010944660339118a27300fc15851378d524bd49219432a26b1294886910f231644b48b68177233a090c1279159239e00c4141869d0d8e44ce49c8904a25f443c078918aa25b08dc88d512b849e467288cc085007a05c486a510fa21e4462890c06d27e1436e26890daa22311148ce510fa222448486a824d049208fc8e7919d22b21b1c97592a1221d444625291112126017489090d5049a473c25a86c7237e01b4124823f233a456497588790eb6084416293d323a144961ab8212a24300f4888909322424434034810f224a46fc02f8085094a0934119823f239e45b48ac869d255944960349111046602148b6824d094a134486d91cea243092488dc1772339444612691cf224246d425f9121236a08fc8ac824d239e444482b82490466446a890c23f22b209348e7869d224209248ce823322da019c9e584a509a246fc88780650426245c1ab906d221a006c95651218d8e446288dc0310d3a45b4363919d23ee4b3c8e58919122e492c43d943325d607bc2c390d5063200f488d911f803604fa88dc03d00ce41b48df84d50109444601d808f2222472c119823f22da4564363911b236a12f488a511b80ce503c34e86c700ce1bc448b906d237e1344042511180ce00ec8888084a22b00e434e86f11232492c43d92fd25ea13f413a9372a223023c033911123a21b0425284d5237e44548369119846645b288ac917221d444e9b490d4a2230b64073510f847e438e8ac90df8d3a1bca86ec2d9277d436e04191b5212614e48c5805d0d361b1c124919d223a4da4379835721aa2464886924b10f6043c11f9079a2b216b601c943303de161ca1c45398d8e16b2299c5330bee14e283bc75b20da40f400d93b2a0e31b4c03282bd0a7a4952836c6d300ca1d6c834d3cf0421419e17086e124d9419601280e30622417e2128382a0371f542c1876f02351bde3628919122e492c97c887d0aae123a151c2a300d6419437b925720d91bde83282a30dee129415b823b046e08cc83890670d8a19bc48b891b25f24a2482c901b20bd41660319358a03741a407f901b094a41dc83c92250b62156c2f0858702fa4e6c82c5077a0d2244c94e5065854608ec83b906500be0adc29f86f7094a03e4a0a9124a1af075c856c1a1069525261898948a0cb41dc15b9065264942ae1378692a14f48dc33750a18b6a1eda83bc233054541d63cd8799090541ce2d08482a0d71a043995065854601ac92b40918e2a0244139503b8f36168a81cc66103a940de2d1813ea04b140c43e4edb884e0f5a10ac14b04293b0633081ce929f01a49a849078dbe)))) (q (q (ReplayFast.packedGroup 6 0x4ce699c881492a30f9c4a88802a7bf22a443953d78d6e11fa9e8c959102d4f3e2be811aa7970fb4312871910094e460f98346a5f715e42e352c78eea0d22958c4ef0a994a5e0388024a4ef01dc9345257a4ee15328f8c419102a473e8f481b6a3971b8c24d51bf8e96205a8cec121033525464a88328a317205c475854ca2db0f2c1575159883a0ba28abc7af102944c618288aca1db43b4286419f87c6186c0568129033d443610382e4913f227c4765017a02e0602876c8e110d14356371943e916b22d44aa509389f6183a82bc95311c2143a80bc86510bd3fae156826b0e653f5e10b82e29f9f01dc24e406390ae21d202ac0551fae01940318fce9faf01547f580611fad015602a805700b243b214bc6a9227d0a2626b939080b700e497d9243270100ae02d9017052e00ac82b918a80570a2484990d50055415e849806f00b6405c07d93d720ad438e03791f0a1bb1b4c10850d585b2092c8ce909300b6405c0b992b09f2f0ae41a885158b5e3e4a144c515237e0a248ac8f972316438c11e919c9f2f016c80b8f9701f6415a833c111062d3e6696382048a2b016c80b91cf09720a2428a91589f2b01c48334f93837201bc94b816a8a4b01bca064515a126016c80b8f93231603ec08090572396011428a801500de44348ab816d284a435228ad093011e01147cc8f9527b60394886852522ae43540d08515022604e27c9d09300b6405c11e8229233a45b40b98179221a435403792568513473c34e8f93237e0a24849806f221a01c48b6805b202e12e402c88ce8513016c80b91cf1f2646fc25c86c500b2424c86e905701f644c48b6828910f21d6c97c903d092216bc0a79077221944c602d901701f6462c849802b20ce0b84118919d02e644342cf8928a1bb016c0f4909321ba00aa7c9c1e9212600ac02d80731f26415c86ec08f21ba095417080e69f2f424c0399131221a4f5c8494f9380b6405c07d802b2126016c80b918b05b203a40dc82968513473c02d9017005a241413e82890d3a07bc015909301961cfc7c98f970d8e4a8c426c6c700ae4b5ca188305081e0b3444d884ca76b01cc9e953b3837205aa9c7c59127f5495e08786d300b6405c02b90930372503493485af06a24e3a888c6c725d1424e849805b202e03dc8e5866d00b6405c84980f5231603bc82b92570342016c80b817f2222075a9d7c8ad11220a4a963c0bd02794aa634193f8a4af435402d817b202d051e35d81468b5b1aa42d6522587ae1dae3b58316a3a3011c23e51b58d3a44fa872c6bb009a120a49dc093127509ce38a8272a1c7016c0bf9016805744c4886805b202e00ac82b80fd01de03ec8e59093231606e49544147809a4fb204ec44d03b201540148919122e21ec97c89050922051c04e8834866f1444307402ba4ae473c02d9017099600ac02d901700a20154029910d27ae424a015d0e3237e016c80b802b231603d4849808f00e64f6c14bc175221900ae92b91cf052e456434e802b21c646fc8e886c100b6405c19b91cb01ee1bc48498919122e01cc43d875b120a07bc13a8319224643540bc8525233a4d2411890e4866f495c8e7829722b21a7401590e3237e016c80b9131221a0cdc25191b5275e40ce02181a127361cf42c38319206650ca898c05b02ea405a19bc67f08aa016c80b8f9900ee05ec0bf90d5233a010c0d0810f088604e401281cd066e06ec898429780b6405c14b90d5244a424c0bc80f5233a08f48c55225852e435487191bf00e64cbc292c05b202e05b49124297a1c646fc14b9093008a11540f08073011e00940898f991f2a4b1c8e5932f0a2b023c9ef81c10a4a145214bd3b3052e462a9d9c05b01ea405a14bcf991f2a0a7c0d0829722460cfc198915707ae443421e81bb03994e9616292d68057438c8df805b202e009c016802f005645648da90d50d76128c8e592c780b6405c07b81012126462c0d0829f26ad128e26684a2a1c7474492b91cf0d82438c0238043236a4b1c86a50e585724b5c8b650e380b6405c02c91d124ae473c36090e521262504837916d11ae247407a918b0452438a457c69b115d4396047805b202e4394016802f005645648da90d503424f7c9ab8521053e472c080918aa1cb023c02d9017274a46d487291cb0a424f7c9d7c17b21a9439602d901700b2474492b91cf228e1a740809159231608f4872919ca28f1b0429e9146a74b023c92b91cf0d364744360938d11864bf4a0190d4a71b492c48c92e8a70f1aa497e92f509fa09d49a353838d5a1364251536f80964e92251c047094522bea1992fd0c3615cc28788e1115d45563569154a6bb1b349c1535983424d5a9a2c043017d4c962d7925aa5f70c7c97d531780ee4a42985c6a925f9474e36c91d2a5f71a9c0f752b1a52a4432956c4f50e2d4a761858382a53301bca1750e5811e016c80b817302f2443486a81b900860684872525d83724f7292bc05b202e1fa40bf919ca44b06e48865215837201bc99751f9857249528fbc0732521474e2698cc6a2af016c80b817302da467419c90d4a2ab133c23f5153a72e02128a8c4b10de1453e25386f4a28f4e1c2475145a4724bf28a1c067011e41b289fc03105064bd2896c037063a07ba895c06106ae50c288dc06b27e9446601c84ab03de4a849b051138616108c1c1510f8be6172283cc6772505) (ReplayFast.packedGroup 6 0x1a840f6888104b64a6c97e84a5095a4a4478a49958a121a840c6813d0b0e11a4466884103d907c6763818d164a009c01e8e85024206340f88881253638ec23446a38d4638fc07892351ce525fe0778e728d4713fc1df83d1056618342fd86091de6265470c8041007a14dc2d28e2f1c8e25fc6e584df09aa3d343518f449c8f0a1c2848c271c8e03c491a8e4a9c5f17ec020860d0a6e38bc4ca4e47831a38ee0918b249c5f18242fd8041007a16941438569236a30642ee8c268d471a8c36284b5127207b270cc4ff1de60efc1e882b3132a48d40788dd69b9703fc7a44995804e374c020803f007a38bc6e58e1f1c323cc471d87e31c32387c71783bf0bf60f343048e47069a16ac4ca4f31920a220494d932c9de703ec91a80f51c2d03b673280ed1de53a9e0c681211649390e03d8e2b8fd20942711c591184d280e0c9818f01db0b8407645658cda15924cac59113270c8c5f9497f92fe01340208de292ff37dc01f8ece92db3a9c798837126d925ae0c6818f0cda074a4b4c17f1c5513fe1df83d1056618340c883c70bf6064c27f896903c207a4953897f004a14dc4b5896d050e52747218e2305ca0af450c496d8bf6183429b83d1031a0f1c71f8f8b294e0b9477e82bd140602b44b6496b877e0f441598969032606440f080250bf618349538537031a52844b59499077e0f4415985fb0c1a064c0c88969254e14dc0f0802512fe07a427f83c7293a0b944ca496989fe0efc1e882b303220f1c0c9899312d2372c97782e503c627cc0125499815238fa977cdcb0326063ca4d89951f160afc0718e72932b526c0c9818f01da06440c989df03c6009422989949b97372ca4c8e3e92d3264c27f83bf07a20acc3068191078e17ec0c9853708a600940f182e5139e277ca4d8dcb12d238fa6e5c283050e3b7a4efc9df057e0aec78049df8c1a180c2fd86091caa0af473b49cf8326063c076499389fe0efc1e882b30c1a06441e385fb0326063c7908e271e4a3b1c4ef828b0a6e114c01281e305ca3ba4a4d82c501da396227fc3bf07a20acc30681910bf6064c0c784ff1e42389c4bf8ec70516277c29b8453004a078c34389931dd2273c0f68f1510f21b4c032875b04220ae407689e101b639624efcec7051606440c994a10a0e142478c8f1108a600940f1867f1b9611fa4bfce271e420efc1e882b30c1a06440c685fb0326078495380250a6e3c4428489df014e25fa4b4ce231c2e387c15d8285293513fe27f83bf07a20acca4f8191032625a414282871c3e078401292350d161a144f1c3d1078e4bba4b4c3bf07a20acca4f84ff12d217ec3068537246a278aa52c40b086952860c8819313ba277c01251b5a36a141c2818e2ea36b38dc2848f4893c70f440c883c70326063c171949b132a00944f08993236a27724cac18f13c6277c4ca91b581b639842848e169b97136426d825492d3064c0c88453004a1a3434383c7246a52143ac4573a46a0b8a27fc3bf07a20acca4f8191032638fc77e84ff004a07843438edf12d23d444e78f650ae6221c43d91b5227e3e0435387e31f1d273e94184d1099e09524b4c3bf07a20acc0f08edf1c7e0a0c0c689690c1a17ec22d8537015227722b9c193031e1b4c032857289ff0efc1e882b3293e3bf471f873f0326063c22984551ea23d9401986d300ca13fc76f82830d524bd44e7887889ff13fc7c082472949273e3ad8573a746528227fcefd08aa3d9403286d308a63d440198dcb07a2060c0c683c709561a6ca54929b11ae50cc97e9141091e124430d84ff0ae6191c42e88e90a9a032c15d82e312da02b44e754a980ca1b4c0c9818f11164b7ca50c211274239caa4fc60d032217ec0c981e3004a114c29b94a11c7e527c76f94a7845a529607d8e06a93f0634141949ea94317ec30684530a6e5284a4e54a38fc62032a50c28513e5527622a8453031a5274143949f93be02a44b5549d832206347178e331c3e1a84115822d045e38ac6e98e3b005e130c36286f11232492ca19858702f204ec70c549b8322064c4e789cd004952661428e1ea92f05340d95495815a0672a49c45908aa171aa48c6b30d62168aa47c61724262012a46c65b0f9605742e4548b880e0d9c21a9489915222eaa43c7fb0e26183aa42c1e503c60b8aa41c619233952060aa815b004951fe32187f1030a186442e547d8af21692a3dc26d05d151e622984570a5d51de30a9444a3e7097c06c82f3082e1d2c8f954758c3251aaa39c55b0c8251c630c946b28df4924331485b90b62422a36c0b903590a5630285ff0b910a4614a83ad052151ae1f480a7033951a62b68532a8cf24ec30742eb8d720812173c2eb078a0b9aa32c2170709518e3d18380a8c3186c287545f842e51761c382e4a8b7477c40a510d84ba4432a2cc2e904620bb2a2bc899058d515612f82f3125d514e2c0811aa8a310643288816913f0b3444f854ca58f0474963419f87d2067c3c0886d12ae512aa27c76f20cd49ee065927a913b21dc44e544d91320b32a25c7210c42201a47ec62111f951263c08950a88b13bc287544384464d4aa20c83b11e550f62068814a8731c343588732a86f0f9c3c08802a85f12142e2541f83e60d12a0ac30b0691503e421854ca81747f440154078d664fb2a01d20d10054fee3d1814307094fe610e837ea7e347f440253e786d2)) (q (ReplayFast.packedGroup 6 0x39cc97b8e3f266600ec07b8e06a3f352648fc475d8eba4bd28fcd23500e23bf4a4e8f21031e47e416c80e8a3f33d943698065246a019c70384b3031e3e2c29e91f901d1526697b8e3f0aa6527479094990326063c03982f901c552769ec92f71c7e154c1e883bf05de526e15794998c1a06342fd8193018a02fc023852ea7b34bdc71f85530c1a06442fd8193008a4f6497b8e3f293239cca4d80f91e41526e022818d0326526aa4cd2f71c7e01140c6819329323c84a4dc29f017d526603381011c0d503670380f71ce54f66953852f26654bde97b80fd1c0d4bde07992f71ce54ede2588f80a74305d475953198ca206da97bc067246938ce78c8f7926ba3bda70dc62507da201270bcf190a7a3c526e9d1ed086915062a0853f1ed12eee3128804972721b44ab8804966b0d9463349df910a147c15949a58dc24ee2414c5471931124e3e185c48147028c249882901e203d46e948298926013c4148dd31c2e01bc0ba8e1a9053124c051818d031e03fc07d89a51bfd124e051804f00d201b40338829092638cc0788e649053386c0788e4c8927028c027806700d2180c304806d0b8e06340c781cf039a0f1c1e8806b05c60f342d9849306fe20a407589df1726052c6334493831a063c96440a3809e01441e8818d0c060f1c304818f1c4e2cd472c80ef1bda01a4035806d1d423ba41718f150b8e076c36985b301462e4c06c8bba8147113404480d701aa124c59b88d1028a028c41a4b3580ce01bc59a51d382ea3a827b0c1f501090a5e01c86a923a60a5a027c04f031a063c4d24f4d9e9a12fc7b04f4d9e8a12d47a64f6189523d82977c547140d07c6359804109b607c2964c44703992076255881ca3a7490c97e51b589a24ed2798c70d276d38de0c8819308a60104012404f9c6e013c91a8f3101f2385a798cf311c6d273e1e883c7139d38de71b804f01e248d47354f3181fe013a794c8091c1d3bce91a8e769d4f1e243b94e478982131c7a441d1831a063c0e84e3b855a1ce24e7c2e5139d38be0c6818f039d387e2a392931bf531661908c589c330e641a4475d8eba08426e5c4b709823d12613c02d0052387a5f1c4a527a6132c6fd84ab1bed2c9643d89190ddd276691a8e5092f31b74902496780961cf2351c059092105ae0c8818d009204ea050c70d2639013e0508f0b0d4605ac050804f119f07840f18252809f05ac78e80a11e16013c4678967032206340c9818f004a114c22a897909c2269633681ce92f305ac78e80a11e16013c467808512cf010401f803d1e223b1c8328e84919f12fc6e58e2e86e7114c22a84e6814305ac78e804f0322063c050816302c20d441b883731dd23cb44678e19132a084c4bd8057123237b49258b24919f182430185c508aa3cb436385af0322064c0c78e2f004a0784763869d04264b2402e942b1cb24e8410740a18322064c7508c27119e114c050802503c63ba2467cbe3068306440c685fb0c1204ec1a0813881433a84030816b1e3a1b1c0278c271c5e389c1e88191077e064c22992a7004a0ab476380310d3a02840ba8ded09a2233c78a40a180c2076c0c6818f12ce25e44ec89a5014205140a593189c5f129425f84c51c473c4478c86b303e1386626584bf1bda372e0208f10984f3a8459a803d17c705c47424b359d4205d46f64b25808200f478888c31d09265634d869d1e220134763497b8d861bca0f8c51f08fd05ae713804f0c1a06442fd819303e205ac01284531e2225ec78c85310a0a114c788868b0d5617ec304873310123ca42d1858b153d25ee7138193032207c40b5802508a63c4401984551e2a1a2c02786ab07a20efc2548995055a3b1c39b86a909fa4bf446292f912f637b476c817f1e5a1f84785497b831a137c4bd80a713b5265612282471e161a8e0bf8dec82d7389c0f08ec700620efc1e882ad0d1a07c402786ab0d461cdc27e816b1e324bdc26e80fd1bd905ae25281e11d8e13642698f111e2a1aa40b588c525f91a8e0f083bf07a20ab434686ab0d461cdc28f8f1103c23b1c1df85fb079a18243f187e91e52168c78583470b160c7c51546a383c63ba40f08ec7077e0f44156868d0d560f1c1e687370e6a4bdc9f687931e521fa43ee8f0b07020d1c796831f06b2288a0b5c1e31dd201943698191031e1d6c97c905909223a842d7816b06a240f227fc19103264f6219ec7bb0fc61dca0f8c33d1e22009c02786ab07a20efc0f8870d09fe37b401f803d055a3b1c74287370d52163427e8469119a2104127912d1e1513fe71384ff02f61a8c74244ff932a389a0f8ce2709fe37b44ca84ff1bda389c0f886a38322180c304818f01de39640bf817523a63c2c750940d24d20dcc2e241f183e213fe19e8f111c4e0f441df85fb0c1200fc01e82ad1d0a16942c6823b1e4a0f440c683c71dd20b944e78e59058a2f8c0538b34809f13fc351804f067a3c424cac0fd1e310cf60208ded009604da027c6a31c4e3c8427f804f05163b1c01f804903e337b409bc17b1d09013e2fd860d08b614dc3518e271e42142427f83bf07a20acc027803f009237b4742813702f23c2a09bc1371d0a0cec7538bf0826f3a1422d85fb0c123ca42d58e22809f17ec306845b0a6e1a8c7138f210a121a8427f8027077e0f441598ec703e2013c5928995026e0cf4613858b1e512c966f68ec70a12) (q (ReplayFast.packedGroup 6 0xa7c05f899504ea0aac46686f70901265627e892516a903b615580be80a70274004804301da265427e8053249624940808b5481db0114021800904ea014c43d890501ea2762029c0530322063c46880f501da1b1424885af246a058c725816d1c9903b691a8e6480a7064c0c7805900ae014c0764995831a03120c1c1831e2921f627e85270a5a3c6443e8f10915f027413a82ab120a3b1a063c18d0326031a0c1c059013a06340c980c7013a06340c9818301820a7c05f84fd0a5a3c6413a82ab1e2221f476388cd0def210448241838d8a372404d8183031a011c02289951e223b1c37b80c504ea241443c888125f24a6c247849125fa13bc3238557115d1bde0238f110d8a02742938f190dee4b3a2a2c0a300f602745468f151e4a016460e80270a893076792818d0326030414f852d1c2e13946ad45458d8a372404d809d030606340238045132a3c4476391471e32149c0628275120a21e444092f92536123c24885450a8622ba546c09d0c1a180c2fd860901ea040460e8d511cee3de4546829e9aa31b1404e818d1aa22d5499980c5004e011c02282751d9e1a748994d518d8a016404d8183031e00bca0d869b1232245c92592f925fa123c24884fd0a8a150c99988af00124cbc6e34c1d813a06347b48f5d0a4e0a7c97b80c5004e01147a282751da6506c9508904975b4ccc5aac5270a5a3d22063c027005e00b47888ec70a5a0aac0634a8d801248d24bfc75b25f250ec81e4829905225ae1e6860910121dca492c69b25f920f615c88298e1a20643ab475d8fa2173a2dbc4cd09bd150638686df0eb1137e28f888489b31fa4785449f907a504214fc5272665085630183d1078e0bb430485c71c9a3a747558eb71d7a16c4162882882d7180c0a186090b9e0f1c1e882e31e32396478a8ee91e4a3cb42a082c50b6e326204ec215151a3dd414f8e0709aa3d9426f8f81013a3d440b58edf0d5212944928215053e381c04e8f5102d63b7c3548039094a06440c69433226a161c7498443807a04ea14fd3a1053e39cc0379234853f03bc71f809d1ea205ac76f86a9007208542529033276d05ae0b5803f1c0e0024022897e82d708545468f7502d63e0426f8e07048a25aa0b5c09d0bf6182422185a302d62a347ba8215053e381c04e8f5109aa3d9436293691d25110e14f8e0704863cec221817d1d25110e0c8818d068604e214fc1e10322064c14f8f6508aa009403b93a0853f085403d86eb013a1214273409d951a3dd42218a8d1eea085426d8e07276e027476f804d151a3dd410a84db1c0e06440c6817f02720ce479d409d853e3a4c0258a8d1eea085426d8e0700520a7c74984d91f021a742668f650d8a12940c6875d1f1e244448c809d10f63acc24f81ee8ebb0a7c7498191031a168409d429f951a3dd410a84db02f6381a10ac215053e1d74759806900ee381c25b8f648ebb085414f875d00da3d9425a81771f02093c79d475d82ea381a221d2f71c7d085610a8e07053e110c739806f2741110e10a8e0708863d445468f7525ee3e2a10ac18f053e014430186090429110e14f875d00d6381c2218f2100e247e23aec443053e1d747908e0702ea3acc03791f88ebb3bf42218f210eba0a7c1e88603078e1824033806d00d239cc1718f651d66171c15d85b31905110e0c7875d053e014430186090886381c10ac06700d601b40348e731dfa3d9475985c70da616cc82c8bad11b20354a1582148887110c4b5c17f1e75110e54684431ee91d763ae84c11c0d1d7614f806d09523d9214fce371f021d747a884bf053e38fc91a8e7312d603bc703496b92d61d747a885fb0c1a0a7c29b8e3f07a20efc0c68609007a00fc2d28e93056a16345aa8d51015a30724b5d2351ce60a7c71f80ef010a381a3aec75d1c0e25ac0424f8b81de38fa4b5c0411c0e1d764bf829f9c6e3e045468f7525ee3d4414f8f6527a63e2c3ae80270076010c7038e9309864cb45468f7525ee3d4492589192835110e221896a8ebb38dc7c08a8d1eea0a7c7b293d31f161b0422a92f71ea21a6c0c8818d032613fc05f949f004a331c13a8efd03c239cc76f805d058a00e43ae429f9c6e3e045468f7525ee3d4434d818d032644b49a293f709fa4f6405f8275053e3b7ca4cc039281b4c2c466884125e94fde0c6819301824f6601d80431c0e4ede0bd8e92a5ef011c97b5345951a3dd425c84ab1c0e3d4401d92f78a424cca896cf2125ee4fa47034e37951a3dd49498e371eca381c9a293831ea212b401792351ce615a427e912d01ea3c82896ca8d1eea4e0c7a8824104963b7c79d930b248644b29a2ce371c0e25fe71f923512fd44b6354818d03264bd48968275268a3a4a97bd23523f303d47394e3787a20efc0c68193048e093402782af007602fa546c19103264bdc71f91f91ce652642298047281a52847b2853f27b238dc9fb8025151a09349db53f7a81a4f649fb824d1f014fdea0680691d6601ac77e93d923f239cca508f650a7e12c49fb82491e7538dea0694992936020471b549b894a47e473994a11eca14fc02f940d293213747c086c5091e2364a15818f03c626a477e80d504214f662a992f71c7e4f641e883bf29355286a4c92f71c7e011ca0684d100da13fc941540da3f25032a4fc1910326078c03c8024a93b00ec06054998aa617ec306852f23f2) (ReplayFast.packedGroup 6 0xf1c0c182e90e1a0b8c0b58029018e028c29386ab045e4e0c94993fd0e66378c6fb8dfb04ea00e425491370b163ca20c1c16b026e00a406380a3013a060c10a86db045e0a8c414829e854708e46f980a3270637dc6f181e31bae37b40c881931c160afc70f82a31bf612a45039065004a010c6ed42a39be64e0c6fb83bf0bf60f343048455293e010c3f18ddb0b4a0d14707858d18b108560c181e302d600a406381371bae37b4051809d1c06085470582bf0d820a8c6fd8455293e27640218df726d2376a151c1910326121425a8547140e31fc012804709cd08560c189a50139060e0b58029018e04dc6eb8ded013a379c15d805d030637ec86e888b11ae085470184b512824e64705942d1c25085601480c7013a05ac09b8dd71bce01740c18dfb01464e0c6fb84a912823cc470541839bce028c6f689d90a8237dc70582150306380a10ac69b097e256a0c1c4550322064c2b9802503c238aa0b5c0a3013a002414f4137814602744ca8009053e00a4063899500e637ec0378ddf00e2379c36980511bda02746ff84af20e244bc4878e0b11b2384ca1586dd107a4372076c0ed1eba12ec7a240ed895212bc7a440c782d6013c0c7932f02d6013c466809d01da04dc25293330a5a21f40c9818d017e09d427e829f030625a4063416b810204de05188cd013a0634301860903260a7c05f80ed272a09d409b84ff00a201b4035806700d2171c15186f51e9a1b5436b834102d6085237ac193031a02fc13a933309fa0274076887d12d21bd209bc09d119a4e5409b8939010925a6354949892732334999809d0326063405f872904ea03b414f805100da01ac0338f4d13c60d0443e4137919a02740c9818d017e09d49ca829f0476093ca1f893900a204dc033806906823a840bb8f0a92734fa402748cd801200ec02746f59e8a3d2477786f51cc122be032896a90fb3b1c7888039175913660328940890337dc34d809d0a4e063414f80c5008a09d46f1893900a50d06240809d031a064c05f82ab0681120630686030bf618247808f551ef23da48a78e768683031c0c1805310f21d6c9ae8e3301f239520c1cf4901f23982063c2b701f23942029c0390d524bd2014c0a30052129404e93951c8e027426c829e805313640148a8d014500a601480c700a604047ae40538146014c43e88af018d014e0638073115d00a602983410052060c613824512d1060e04e84d9068200b4017848103063b3a240c09d09b203b60c6819301d90d0626c809d01460a7c1a080a3018e1204457818f0a8b01c4997448187a20f1c0c782e501d222ba1a0c0a3018e027402986ab0e1a0d0439987350a4e0aac240809d0a4e1b5438687590572151417088af820225b22a2c09d0a4e13f402c81011dee2d5486e921b2615120603d810109010d0604e80a309b206340c980c10e6202fa19ec019264d04de00b80190d561c3436a86930eaa0f34304833c818f1364029809d026e3c541a085451e32280c79280c7009e23344e740c7813a22bc06384d9026e3c541a093951e222eb604e818d0326030405f84fd04ea0aac76386a92819280e04e80c7115e151478c84d9026e3c541a08059031a064c3658e1701fa123c71380f711a24e5405f8e59249621ec78882ab270e3b1a063c029018e389a4e7cf2d01ee3964038806f1dd2243c75048af8a8a04dc03d84e3115e028a466c6d5240922be04e84d90305151604e85450a4e028a2a2c4d90a890d0625284ad0966388a09bc13700e6396426c809d01de389c07b829f1e3104de22a84d900a602740c88193009e009406393d51e2213048e98f1103c23b1c354804f026e3c2c83290331d0904de1a0813689b300240278043115e3a14029817909b122be02988af139e08e450181790012013c02188cc940703d472e49cf8012265643e804e915f2654004804f001e004404e80530d5622bc00489cf01ea39524cac009009e081c0228e4300a522be38686d50d2622bc3f0496b8da64952457d20512d520a600780110d561c3434988290fc31ccc05d87348ae7002402780450322180c304818f257209443f0839f02c21722029c053099615ca378c1e1008a0092029c0530ae7028c78e818f0ae6002407a932f1cdd15ce04e8101053e3dc20c1c52d2665014e0c18053014622bc4ca86f10ae61154a4f8047008605ec74546f18146014c45784551406527c0238043008a1bc2501c0a300a6060c4578995013a06440c98bad254e276415b8f791e323bdc34e8a02975b48d478880f51cc1276635984a2932b02745aa8009266522be0c1805301460274457800900e60a7c4ca48af93b2014c4578573813a15061e883c70ae61502457c9d90d36060c051807b115e3c64546804504a92a3614f809c915f48d407a8e55115e280e02b895a93b3014c22a80a3293e01144ec807900f60f440c683c7031e48d4174888d04b60e6c0e649d988aa527c0218079140605ec46649959e3225b607a8e6a919b3a1407a8e4a915f183430185fb0c123bca378c18f1d9e3a2c34e8f550d821bc448c887b25d605b44b6487d831e4cba0c1c1830012040407b92808def1b1c37841838306028c2a2809d031a064c08080bf115e490c43e4545a666028a0c1c0a3013a04040634053814615140c18053004e00bc0808bad0139014e03d809d031a064c02981010182))))) (q (q (q (ReplayFast.packedGroup 6 0x180e4188ce9225a180c6f3846d0dfe1e640fd86bc893f127c01b4de7906233a489687510ea61bc43c6881914071c0c3f5487d8722300a403c3911a251bc65808b050d25180e0e984899ea2362c4978c4883a7486c0e984890e5e1ca46f386f089134a5c1f0848904ce3bf43fb842b250239bc37886f90f824b443019203225e10dc45c894d0fd61c163ba879b100623c430e8b688de32c1421587f70de24b443eb83f708561fdc8fc887d079a07841a346f18c064952244c2671dfa0fdc21587f7031e3d1490f8b0510f9074e90d8a0303a619dc35986ab174215ac7ba41d3a436280c39987050d021c3c37881d317421c643fb818d2406122431e92d10fae1f74245914e891344bc1f084888de32e843fb818f0cba3d143eb87dd0ad63dd48a7859d0aef07cc1a5448b87ee04d431981ad05560d2a244c7ef16062bfc6cf8d8b1a262f346da84ef01ae18842ab8151030e06dc37888710912122c46f894d10ba3c9428588070aee15d4019809f0d4a5102501c26707ee280c10082b50f32435a5d0c7c326f9280e90d81d70fee10ac737826707ee0f840c69203243e2c1450192d11e8a18f432c912f086e22dc8f58bcd036e06d45d080d702a23662501c7dd0f821f0c43e87170c0a280c8a7c56b1eea453c24152a3861a009294bc2010dfe1e64759528184ce0fdc0c68637017a480415a83310359495658291f8a4371d443a9842b0fee206490d52398d621aac3f5523585f20ab290dc3f7160a486c3f186ff23f218241e6877326360d1a90dc1d123f248163cc87eaa3f30fdc900921f061e1a4a8f9c6210c3a36028f8c62f08d63ba42d14b9387d618945c98ed2a3a73d140ea519d8c6e06b28b6c26d0049455e10c80e105cd45460958024a29f3dd4004804124b613a28a3c42d03a944de13682eca26b011c27550aba43e42ac1eb4ba19a0e035c5d0512f8816101c5d05073881241ca896c3a519d144669078438a1bb0bdc4975073880e31a2838c30f07ad417e06a81b699373a841a64bbd87ae487c1358692972b2ef464d80d717292ef606a80d9177940ce6e992e29f334cfc7cc807309d13f5e8f684309f33019c99f4f8f808e120a7c5c76d0d253e06293856a9ef3019c4144f7589d61384036925a9ed3362c5bb8ed71b553d966c580bd16ed3d76235852e9eab035c32781b69ea30bdc6244e6f87ee0bbc17a8caf03e639ba7a6c73f1e8b1974216881e9e7704d40d64f318ea61a4a196c32d05693cb617a92b29e5302ac792c55728893a4e3908e929e4302ac0824f1d84d64ab278cc11d0eea3aaa78ac40724253c4642384349e1723c408e87750b513c061fe80bd05653bf63a892ac925f0f8447e892f12ae0ecc77bc847086d3bce21283d69ddf0be490e4ee98c0a14ba76fc3f7026a02f40d64ed7826a3aaa769c62528d53b3e1858ec7842e0e0275ec26723c53ade39f82c89d6711b435e4eab88d616a2112c6931d3a08941c04ea187960ad274ec7bf0f921a4a749c0ab05253a2e1668899116d3a16185905e9ce707cc12d4e6f84ce0aba735c0431f3139963f892d486db12ac1b64573899615ca14fc4b1053d3986363938a9cbb0f84a474e598962451a72ac6a92231394636291508a7312f429c4e4d897e44726e4c79b1b91280e3198a029c971a644bd42a38d4e0a8a723c55528ed390e32691f29c7f192ca4b4e378ca247c2719c3e5233938ae1fb93909c4f015c9d24e23807244da3f9c05d274504360c4810c8ecb1fcc3b2408d83160232425c18b109509960ee826489e7113c2794de785f2379a6efc3e91bbd371e3288dc6983b104c60e493987da24e270fc0392615386603290dc9c2f1874a1b4e1389824ea201bc037271d383e1f5944a840b1ad410245fb866a17ea29ec6b70a79382e22a949e9c0f1374965404d809a3b5a6f9c7f5031a1004406872b0e4a183c2bf86929bdb10648f589590ca2371c0da87a3028617226f3c42b0ea6086c9184de3835a4dbca344ddf8c4652526edc885272a0ab26ebc1330359372618581351c31371e20c88149aa30fb43128865129a066c96388f098b3187409183ed0335309e10b9352983b19248ab4be387ba0bdc2184bad8c3e51aa5aac65123d625640da835b1029233631188cc951b05d487a4a03826a1e6c2d349e3861a25aa2f7c959102e204c2f7835f11592766325814d0369273e2118fd6934b13bc30d85f0932b4b6c331496d87960eec0f982ae92d70b94174808f252d25061fb8940928f0fdc1d281f3128345b49c849398c4a067246cc04b0b3a501a466c0a9033921f63e093c8907b0d14095932a905310b49bb4205808a0aac10245298a2e14a4307436d8d8a1a6c9b0802f1232245c92592f928661744351436b86da0ec41b546f58e0e1d32378c64f24f206ca2fdc1110ed516b602b92d68ae71a6c91c93a88a83492c43d85ac8a7b012c83944ff80d24aaa240c19103261bc21e3c70d06831b7c3aa42a3864607ba14fc065228d085629e894683070024941416b8cc220c209bc46b09d5031e9518210805300a4063816b1bfe37b409b80f91bad05ae09b8029018e028c04e83d1031a0f1c293816b03060b8c17482151c060a7c6fd8455293e27640138043008a37dc5f18ddb1bc603142c68275226d0a7e01480c7042a380c04e80a3096a1b1414f80470901085604e813707a2) (ReplayFast.packedGroup 6 0x18f430e8143036621bc3ff483d83e620f412d94bd03e620f412d86db24da01c40e783cb241602f40d08b951eca15ac841905d02f23ed241ec1f303c60fdc035944524da1a140e791f324160f2c41e53379b7a526c99681c516ed407639993369f633ec480e80fd21013e8e7d88fa301e63fc27fcd49b03e6094ca5d8ff9039d4cb60f983f707da4cb471583450eea0474478922923fd4cb631283ed079625b49058719265952eea5d94bd8fc638aaa5dc1f30796482c0d094b98fc60d2aa5bc06902c13fe6a4d81f304a2094c0e2944503e61c0c37d87010fc6021471589471dfa004c00c8017061e482c7fc80c0a96b0c2c1fb82010f921f2c3df87d706924d440e7833d031a417a382c62507da0fdc431894b23fe24e43828805023a026c1a4871907960acaa59c6d7103d51160f983f7007a00eca224edf8c663b7aa58c3d70c160262a57c95d183952b643b89631b8d05463258419183a05449a554ab8e96367a80bc3ed202e47faa54c33107ad529e4358938a9430fdc0ff81310689527e18587c50701526e17f848b1a8d47ce05b91f2a93301fc690549791520daaa3bc03b05594fe64138dc0a5e3099c171923101961cfc6519318a3e70fdc0d080b125460d127f4c4a50de52506133920b03e63fa412d87e31c560d2c187830d008625044b54fe984ce482c01d8fe90e0608eca3b80849fd3099c90581f307ee0abc0c78253043649d44b589e325a2080482f87f90d25378e12d82531b0301ac9a1494183e61c0437d87e30d261c344a04d07a7ea0d2a651d1e928a132160ac93f8891710bc6de8c85074a0c640e9848b04ce075c0c683f703e60be4157920b017a02dc97886ab0e661fec345868d0e1a278c900842b1b7d3216407883098d31c6429a448b83ae0fdc18c81d303e6122c18583971c560d1409a83e118d2255c4238f2d190a17746514c698eea200c40086110c42187438c8d81017a378a245c31903a639bc1f09073091610dc45e8857072231a467b807f286e341a40cc1431051122e8398e6f07c210c445c894d03ae3fa41d281f307ee20c40ea865d085a206412987e3128e3bf424591f29fd30e948398e6f07c210c445d88611172253445b88a50632074c0eb8fe9292b01fc6b74ff98e521a4a7f4c1f31ff2344c4188fe903a93fe63dd8efc9fd31fdc0c683f70cba10b440c83d703e652541268fe90fc61f741a58ff9023a0d940c05495860652543dd87eaa92b1e8c3e18369029e36d2a47c429240151de07082e2a3e70ab415780bd0e3247cc4025467816e0ab2a2bc7cb289705741c15445a4160f2c1a24f3b8c663ceaa1dc65125c51bb63d387ad10661bb2a1bc0d9285b15640834bad8616080490187f91759504620383910869503643f8786a7ff19742168818a7fb0c340878344a7ef0f8440153d98fa2207a9eac22d05c52d8e5938e4316c536b63268814975b0c2c90184230ff60892448c0a7030a224414681e9068a0d2c181879b115a36b44318bac912306144488897115a21ac1818bad06921e6c6d652c7a58e0a32750c3f71d420d129e4c09b015606b431b8d8ca76f1e640fd834a9ecb3d949d2c5571b3d484606b9210a25f44bc46653a383f20d129d0c1f906954e460f48346922b10ac3a982e50dca3d1240cc91510323d129c7d1eb1ea94e1e1ef88cca37f19348df538388163d529becf1112c9278e1e183cb13c54dde6e3934ba3d206d29a2c5f50c0a14da985c86505ee4c2a999c1e7254549eea28927b26314cb604d9327900a48a449c505f8ff609ac1eb420187ee08043cc83468bdf194482f42c98bde0b2298dcc491da62dda8cec0bd23394c2e45c8436a423484443a4be597ca3b4c59c52f781364af296bc30311594b5620a81b6a5a306441869200a40b18941f692b90335435e37f92049e4b038486b48b591fa22d479252cb826251b2963c1e906894ae691488f0a5572254434529783fe4cd2940c46b28f9127e3b1849ea4ab06a405e9466a4731024959825f28ae22da90dc63b0c1d474e0958131004945462f981aca29f47b40d8512fa41e10da7aec62f1eb944b68f684369f2b0fe49a54f69a3da06da794c71910013c9631087211e511f061fb83cb06620ab20e9c1d3225a33a441887c123a61f143d187c30fae3c9248ad341122a01c44144f259cde0f8483984371172219445b88a51b6a3c94624892f1da617447b44f25a0e6344c403814f06d20c0c7154e6f85ea32ba3e0c83119d244b40e987c090333e5448a807503851f0640c87c090371ccc02193fe8f830f8465782f5256622e44a68a030f771dd43cd88030c3a36aa301c25d07ad074e301883119d244b48e981d303a9148e1e583bd07a242aa0e9c7c50f821f743eb881b1742074c3dd842b0fee39bc0fd834b0a463bf61e583bd068d148e33f867d031e3bf492d8f250e721acc7ba84e70a26148c04182330c1e0bb408990d781be0092792cefd03f619fc33e86bd1d6611d42b584e904663c941764e6f885639bc33f867d03f60d2c12d808309fe20a4792c0df22a2075a737c0e11e4a070a3ddc7c50f761f043eb81d31cdd3c9617482e707960ef448983489dfb038410c82ec9cdf3d441f08c4909121bc4689892f04de13d42038717086e1c6445c8b93129a3da430e88049bcf0c3c3b94603906233a4896875103a6206430192390e69)) (q (ReplayFast.packedGroup 6 0xfbc051821d164e2ddc301c349068e0124053860307a638a49ab82e8964f0d5418581cf154e51dc3ba879b19622da42e88b7086ab36f40e794770146209c1aa8b770e7e344c76988631b7e256420988170c9a367a1aacc4316ee0b1c20e83ef104e087468983eb0fde063c18c8185014e3b4c6588b9310c61a7c38e8aff160636fc4ac84131b3e193440a87a70f5a236c49b878702462c9c8228e29204e0d543018331115a09fc81a4b27808a2c9a621c7751f4520f62bc862f08d6168a382c6810e690d864ac87050fe210440c391eb12b24c641b080cb107a22b2593c41d07de4d5c95282e8907b0974174481382b2054c01240a383ae0b1c10e83ef01460c2c613883d1f462c14580877506920d1c024810f25ce38bc0e78f25190a273c1e98812907b0c2c1f78c4b164e35444ae89e913d61074185821707021e8c61383ef104e1f2c3eb87dd189a310c1a4834704b21924024810f00d2253c40880251e4a1cfca3d4813883a0fbc90f834907ae04bc8b6427b88223d52051c813014651dc0538b7681470fbc163841d104e0874051883d0eea31246de8dbf160a344c5bb87ef26360fac20981851726218c13d8959115a30741818db5068e25040fd8d9f0c9a20541aa835f1c5a410c10d90aa86c3104c3288dc706c206d2409c827043a0fbc163841d274601149ab80bf032609b4a3d873f189236f46df8d1316ee1fbc98d83eb082606145c9886310d609ec4ac83b710260c0c1aa836106920f5c72f811d01ea405a838c7f920e10116021804506954e8e04d821d0eea20f67d1883ca54b0f2c13680bf1f63010c9d14fa39b7a32c45bb483d989620f459342738c5e4a9204ac09504e53c867d18fb101de03dc8234d8d9e423632183c189060e22b2a1bc3f9259604c401d81aca5972e540424d438c6e0fe496542c7874a0b1c4108d42a15b16043074eb787f204c49d1487d90fa30426a1ccaf28ee36fc7218d9e91230f7421b42c7912208741638caf215a512c18094371896352412f840907ba10dc45b88b91132350c32e842d28ae1f14a4f881f040e3adaa2bc89307ba0fe49ff8d1507223c248ad8f0d10720c0c1af835d258e45cc87890450fba1f0c9e484ff04b150de657944b043a42b418c8d4703a64acc6b788bd00fe215ca1b8d9ea897209c1634d43858e34ee41381d4858f224416381c510612a9e2129456954b2a945538024979f34ec2e88d42913b06349048637154d226e3cd863328950b1e10e8831189232bc6de82c7083636fc163825f179e0bcc44e8bcc858f344c5e78dbf07d61fbc12f82f3179a061c06a85ef1c6e21c443a883911360d7c163489d81aa2272a5dc3450d720d22a5ac425070152ce03b8166a94f105c06c874b0c9a155c277889ea58f0fe404d81a1258d32162128c849de70c2c7794f218aae3c82a25c13523dd5106439886103014fe6129825b00d649b2448c1d7105a2242301c60316714aae9558292912322445bb539183f60d1a164c41711320b2296bc40d086d224644881d697cb082c104944096730fa41a3834903d204745f24891995e0fbc59c821d215a22441858347069207a408e92d7189641cc1f4944aa5af42b41f691ff10d2225462480a704be0a32448c21d195e42b41f78b3928ee097c96b8d15081e22443f893f89123029c1f48185112204740cb886310d222b444a830327220a3296bc25f014e0fa410e90ad030a1fbc769886310d2225414681e91a260d1c20792d6a8ef0874624544b84be2f965f28196a6c7196c0e14e938f8a0e0a59ccb3903ad30ce8fe843696f747f44784b398f2a2ce25b1c30b28952ce64138b3918662dec10e8b629c1f0fac70793631d254ae632d815d038530ce59c8c330eea32c46e08e431b4130ce10e8c4b189a105c10e877511e2252c4ac91bf1865451e4358962a15b0bcc624489d9ff217bc103889c99634ae47694be5a5560a3259cc775043a32c459c92b917c92f3e20a8417179d227644e82c6a0e7312c0538b78843b0e941fb821d04ce07cc17c82ad28ee529c856421d874a0874a5391471c560c2c4108d4720e639bc4038439116e25646578dbf237e367aa53c7950439528636a94b2a93703640825477a28e075aa22d20f08694f4613382f9055d4d2e30f934aa31719348c553778c3e0f7c9a5c12303354cde033806b05c507fe1fb81ff28cd4cb6342868b0ea94c9e1fb81ff28ed47ce3708756a28f20b410e4ff98ca2106418583811eca3de63d1814326ed379e1f688cc8e0b1cfca28421d843a1c14210914693070fb48ff47058e0a20c24a0c57f0f7a1e346f34705887e0872245c4190ca24d2ca28421d8916351c223870503c6087417d826707ee25040f9920b04320abc0e791f3017a19f434587329283087438281c51b7a0bec996898303c6209c4a04705888e087438282fb104e3fe47bc8dbea5e310649784f799a263de45e64ff986160e04a5a8f649ef310449784705888e087413382fb05c606e43828f6586160dfa382c21d1b7a0bec0e292310e7e209c6898dbf08262ddc6cf87050c9a4f4210ec3a504392e560348f789427026ca5349b787da1894993483da57224e210ec48b1a8e526c6de83f71ff207cc9969337107a0c2c10e8e2b068a1dd40e7818d2942068409a81a50256482c15883d326561c643eb8a13136e482456b838301aa) (q (ReplayFast.packedGroup 6 0x1cac37844e58ad6310c272904b1fee03bc84144e5900e351a244d209004908761638ca303aa10a46ac818d01460fec3fa83d704da097490f8639052206b40988f3b1b32203438c821d125e1ff41d28347180607a448a8807087222e4449924f07ba0a3a148cd590342278c6cc818d01460fec3fa82c719460754214921f0c7220841d28349008a0d2c1e5830d038208a4176932d01460fec6ac86391b3220340d083a5276e08741638ca303aa10a41a483cb0fea063490f830d008a07044f1834b04520bb438687370a5a149c120823f03d20c3c410809b0e320c6434983c70dba139424482912182463c8cc8ff72336464c261849e852324bc43e8291112e211408488072931278e05183fb1ab218e46cc8ca3031a1fd416381d50852487c62581ad026204ac0e083fb0c7220343fa84291042278c1e582e905c61c3410d875493c706b40958131031a10a490f8b05085206343dc83a513c6455c6dbc7551b431bec36e87ea9897028c6ac86391b32328c0c682c703aa06841fd880d0fea10a490f8821074a4edc1a4804507960c3c18681c105d21c346254d998f2a028a6c6c7511e612f3e4ac943c94ef1b843aa491594ee24545e7429387ba0a4a6accca303ad3526004813a9a2b0d240248346994720b40514c4d807a0942625c2e305d24cb498e41c1838248247924c43a74a362a608c0130012030a601c7b9068e07ec39b4b79803e004405f4b558ca210640da4b0188322d5244ec419263116ae31785370c0a16aa244cc031b3d0b4e21a91ed2875028e051839916020b1c2118217293e20c20e9c7211b15028e6de80a316020c646a381d32929028e68982c7014638bc58081d503ae0fe41d28429063220c43fb865d243e122427e86371a8622741698829164e52046a381d3286e15b47e78b7907223fdc7d9853f1fe92de66cc85d71ab10b4e21483f905a62de2244c21d0912351a5bccb7907ad2dc624a84e8964f09b40599374961309fc4004b018892028a4f5c64d28b524be7a88d46922b520448a40a3874a028a48ac4290cb6070c07080df1a862de4012812b28a50d7639f80cb05cd09de2bc81a588d6497a051c0a304ee0d7416381d5125e2454185881908460fe40c68349026204ac0d281a113c6309c0dc81bd139e0f4c90449e3804a3c9413694b0925f2454582830b07f2108c0c687b916d1245621181e3290a06e47b2481982b2510a1aec27701460b1c10e89e31032312c68a8d49080e3d440ea839117c622dc45e88a510ae0d7418183cb1062368460882e31052081c0a1836686bb09dc40c8d491a2a101c10e8c4b07222f8c45d88611172224c7a88f091e1e3c340ea83dd16122c1c4f180a307f2063416383d704ba09b441c92c7208a4f2408e813102563c94012907d01de3fbc0c0806b06ba456a40cc9e304ee028c163821d06322c9c0f383cb079e0c3c18681d51602351c7a8881913d6197448a81d316e21d442b6892f113a1a4c10192cb1e4a3c840d093b6980715646b74b718cba08741e582c705d22de424449eb84ee20c240cc21d058e2c046a383e107960c0c43e8c0313d60b8c10388311032522a580c30f079e0f2c0f382c7043a351c7a88b011062197448a8c4d0ea21e645b88692964f278c13b80a307f20634163821d06321ee40ea8d471ea22c9c7ca8349068e04c409581a5034207841db8c43106219740e99209028e4b2c79294690ade3c82593c21d1ea20b1c1fc818d0eea2c0462183d704ba383c418865d113a31343a987990f1a2c9a626c7d71e89310e4038f0e96031dd43cd8b0098771ac439a4c11843a312c16380cb038236345bcc30d079e079c27e8d43113a3c92101c13104060d2a5b8c92f113927ae18681e713d63c9409893a096734df440b4b278f721a4c8558a75149e0bdc1c88f0e9603304443e8c031876101c1f0861d281610d24f1c27728520b1a408c1e503c60b9213bc2c70146107413b81c5104e0b1c6df8bcd042e3fe213bc2771b791eee9ef83668c07514420c8651239d1516174854505c909e6033932e84ef028c0e2882704ee1cfc6898dbf179a328ca1d427781461eec13b9477058e107441381c504f20f2c17482e500e249ac18181e707d61fbc1fc8b051a2636fc5e686030832061ca1d814b129621c447e88391b1618dc6a189e3035a40bc198827d21b109e605187bb058e10741fc8827038a063413c43b78d6a1cd213cc2c71a2636fc5e6943b10ee258c60e8dc71b6a1e8c4a08811164d09dea3b83eb058e10741fc88270fde07140c68b051a262c046df8bcd0c0610640c3943b0296252c43b88fd12c6362c60e8dc728a218dc6a18db50f461cfc4a08811164e0c0c1e589e3076e0ba40d6827904ee220c198902c964f1ee41a381fb0de1204637d87ea8f77028ca3b83eb058e107441381c50f76252c301cd131b7e0d845e640a38146075a1aac73f1021028e05182c7043a51dc1aa81cf164e41cc5bc86030e7e0fbc20e830b031e1ee41f48b09160e209c5538b691b8236dc1a48b390c9204741d98197228e205a301c2c707de10741aa830b039e063c3dc8b2716f22c245839477014608743018b6986161e643c682248f731fec3dc4b27964e1cfc0e78355061651dc1f780a3104e2a9c6218b77014e354459c8dbf1b6a25741d98649102d2c9ea3b81cf031e0d5418582c7083a) (ReplayFast.packedGroup 6 0x1bc83b496b902225aa68fc5df0bb6347aa9cc3df2a7148ee0c8923aaa8b1f2c2e255438792183aaa0c40d0812101c637553fa6de0d12a9ec3eb100554ee00d813a87d30fa40ce5539a88a06727f8d1771fe212b48bd553790ca3162a9ac6b7090554ce03a86e8aa6348a447e552f88162762a96c8651272026c1fb82b3079635428f3cd5112720f2c8f352d581aa4b52a95cf2101ea03c407c8fa69f3b040407f8f9ca9bb537433155298dce1a4aa75c5df184514b629694eaaa4f09c438b552587f62032a91cb8d12c554861798c16aa3f190ca1e551d87860ee41a3551b8c86103496e5519a5b610e2a8bc01b001a030aa8ac1130275542e0f0950aa52f0fdc15792970565544e31c880caa231034732430d8afa0c32779c18f1de5543e30c8854aa1b0f7c0ce550b83ca0abaa84c6150c2634a2a83c3e125ad01160229346aa0b1c640145503850a0a0c82953398d5a4fb21b7d33906dd54062ed8b6e9a73176c2ea8d38a9ff103461954fda48e200aa7dcfa51fde03fc7fb54f987f24ccc1a4834703c2474aa7bc6370a5d53d60f081e304ad53be0f094eea9e7191442481b2a55f0bdc17a89cc861b0c3495754f18f3e0d1a5afc6170c3218545af40e3801600240714bbd87ee2ef25b6c6170c32184c5b654ef83c6094291cc2f1247153b6359847aa9d71acc7c74b2b87be0f741f08b2aa9bb498c0da4f6988163da276dc7f706163b6a5c2d4dd170953a633081d69ecb01bc0388f64a9cf02a45914bb78c2e18545db54e587ba0f844fa54e38c2e185469654e1a3d64b8aa6fc3f9031a4a8e90f92a307ad2e364718662970b2e141798b8c98670f8461993f6a9bb0bdc17a8b82a9b719142058def8cc6498c0db4deb9bde37ac4564d858c2e18543098d84a6773fbc0bd90b0836310540c381b083831e2c0e04bbb9bbe483c4484115831e04540e142c187da21944a689391776026c99d41b1a3d6229445681b105820d9aa25c775289553661829484a9af1aac91954d5873e085c1c389cea9a71ae43d054d180ea49b208ac11507ad4ede1d293b6a8cf07d4a3354cf8c66169208ac377022953367d3817b205523e620388f8a99700ec99a4f3180163cc2a64c00b001203927c5d2091f16183a08ac1150edf1dbc18b54778c9a0364a3b54c78c62168aa62c6b10f4123064608c1ca3fb47f4980519d87fa46726ebc63307fa02dc6eb45ef882e17baa61c65b26fd53068f589d8a97f104c328814b288351040da4129860a04a2a5ec3db065152c621781d490a3012415640dd90a20372a55c31128ad50660ed9419041d527e1528300a933522c3d0549587c22012a45c7bd0afe1712984c6e32611522601f92f29a2f104420c8d16a90b097c1f18838a8ef1d2c80b545d8cee1ad49fc5457873e309aa25c11d065151261c78328a23f002c88f4f79816e06b218dc423042e10643288c271ef20e02147c89310720c6c1475443a4564b320e9cdbd03a63122a1bc73f2571502e1ff83d6a7e70e7c1c053df83ee0ac247cc38d11f14e8e3178537274614d2451c2ad0e1a1ad4399412987ca04a445153d98036005407353c98f864dfa9d2c7c5103d3fd67fa8384a74711ac2b653a1871e0da299dc719056144c6207913089130f9409084891c654c6e3b88581062d0b4e20c82d2a6330c4c1c052f185f2085c21192f0a58f0c1419352b985f2085c21192309673103459c45838b061dca93dc30524f54a969f98250a4f70e34a45526b890e464291dc7f9062a0f5a913c6870d1a1d528ffc01b001a03028e7c01b0181201e8f58959100d466e8a38196a3331e0430e812712a104de3818136a2db0bd4897c3df225d36368ff88f1023a363283ec8a32452385a817c3ed205d41ce1c994451c653fd60658ff4a0871de4465502f92ba25941878f10a02f13bc2ab854c843b405c6df412982520872816c1f501760ac280bd4ab195d310e0a78c429ff30c441c14ff5840e0b2a167c2cf116d3e568f58959113a51440658f9490b3216421c4dc1a3d63702140c28111593e8e29485a285d7094c17582589f2b1cfc1764f51884e4f6279dc6d90d253cc600480e69e1b109495c4e0f8092095a6e0c8b717c536de38182589b33108c10b82fd0736366443b89631b8e51443d1873f28b936661cd82fd0832194444e81b50196050c6accd59139d36363ba91ee9ab30f2c613430f87da0c3a16ec40717c5025616e809485d700fc1754ca3842e0e1ca3281b9139d312e10383669887104c3d7933b1839300e11182e285a30b441c342cfa3d62272165c2cf07660b2a48ac6af056123e648a88f893c71e5c3c58d8c925f18947194915a91210c2451c3e50c3e04a40cd48978c4a04a4a24487d90ca219e45c88448a4f15e42934845880e10d2272c3ed0c4a21944a684e4900f106493d45278f461722272c939244e2012244c86711460c92187c865129a47fc19088f0858f228c4394291860a18940908e33043b48ec19441c18f2e1a4a0dec45908a6168a051c0a307f61fd41638ca31ab2063431c81d50852487c0e0830b072e321461383d71d6e06f40a9826d091107066ac80a307f618e414881ad043a0cbc6cc880d104207043868db68383356405183fb0c720a440d6821d065e0c3c1e582c70fea063465181d50852487c09581310382278c6cc880d05da086c11984e50e4a)))) (q (q (ReplayFast.packedGroup 6 0x4b7c49487f90c021fdc3038ea51c9e019c73b8ebf2ad63ab42e380650faa4d7436e8eb8aad71fec30583d50c0217e40f084550dc64c2499286b50d723aa475a8ebb19023abc26a8cc69cef180430387a306b24f8c2e4820f1d5a0af44838eb892530184895937104224d7479f8f430572506246bc8c3045a3a7c12181771dd9230e116866f1232492c46186bf0d8e24a4ab748c3845a08fc121888b118a1d6c3fc87f71186235c96f821128620ae41a88cf31cee4a3637191b58b861f5273bd2f90eb64d74a18835104220ae496f860b0ff218042fc87f70c0e46d43ea86dd125a39da8dac5af092224b47334cf386a2090c6798fe5925a397a679c88b0eb64ca44968e7c91af230c116823f0486222c46292f911ae3bd424885af1fca33cc3fd83d307921fdc36e95770ebd3f96ab58fe51cad33ce1168ef511164be49cc8f0691af08b41218eed0cde2464925803f07920f3c46b8381125233cc81bc17d1d0533ce03484ff092a0212494c22d08aa00fc3fd87f90bf2181c0f093250d263bc435c81fb1e0a00dc81b8e8291af11543fd860b07aa18042fc81e10dc6231c984932509aa1ad435c8ef11df23bfc6408f04918708b411f824311162314337891924961d6c3fd860b0ff20f5430085f90fee078400088d71186115437185c326124c943ea86b906a224a477893811e0924a696f820f057224a473193811cf5230e46b8001045a08fc121888b118a19bc48c924b0eb61fec3fb8cf300ca46d4461928d057a50647b5528d841e0d4449648c387a60f2417286dd264a3d1c34d94330b0e230c9c08e8f251a3db2679c22d11ae08fc1e983c919e60b9436e95718ff61fdc3aa4cf39dea017c94a8e5691af08b411f8243111623143ad88d719e646d477a805f1cad46d696f80651ccd33ce1e783c919e5235e46b9025879e0f24116824319e70e0444148d791ae08b411f8243111623143ad803f19e64b7c73e83591cbd33ce72b80f91df2135497948d7879e0f2411682430702000411f888b118a1d6c3fd83d30fee235c1718cf3204a4b7c15e8a0b1cf140963fd87f71cae0afc5058f0299e7083c62f8e5709aa319e07c8ef891af11541e783c9045a090c1c0823f111619bc48c924b0eb61fec1e987f903c2235c107892d05ca1b7c9da91b50d26135477886b51df2409477f4a0b8dbe1d7a46bc2b9079e0f241168243070224b2462c75b07920f3c7758f0f0d8e19cc751866f1232492c46283811e5e0d64994903d041e017478b8e5b0fee235c78984d1236a33f4793874b19e5235e000803f26d24a2c9c08e870b0e3cac1a1934c918b1d6c787866f1232492c3398ea325f21fec30583d50c0217e40f088c51e2e115437188c726124c9426a86b50d723c4c78d8f2319023caa462cf0f0ce63a8c3fb8e19207a4c8c15c83510b5e4e2479384d91fca396a445c23f048e245c445866f1e3d222e48b88c5048608b4123866f1e723bec6338f6327c6091c116823f0486245c33788c518ce3d8c01f81e11f1255c444586dd264a3d3caba8a0a91173bec36980650422222c46b932307a60f241728f8509b239c407481b90b663ac2505c8c50ff61fe434987d714163e1aabbcfe505c5282e01183d3079217e41e787750d4a00dc2c59381037a3a442318033141604fc27e8e3d05c638ac0225575848e08b412189170cde3d3c77d88c518ce3d8c36980652ae2084444588d7264616bc7c4803f0ff20f242fc87f7079e181c33b86b903f61f547c3837f006e3a4481bc10f206d55c61238f89045a3bec3fd87f705720af47c294198dba1d7a992c7fb0ff2078422986bb0d25320634f858b0a06118a633c247045a3bec121823f0ff60f4c30583d50c020f242fc860703c21154ab88f4f18ce3e2498486950d6a1ae40fb85a31f063e1c2c5938108c600cc27e85031c7a3dcc9b984d505c639c415d8c8098cf091c116823f048655c47a7844b08aa3bec79c87fb0ff20f243fb83cf03c21e8c36883590702319c34986950d6a1ae47c18f870ec650647c293252ae70ae43af53259df60d64368806d041e222447a93250f6d506615e87072831319e77d835907a60f2436f82e51f0a0af462f849518ce16d40be8eb109fe3a42ab8c4551df63ce43fd83d30c161fe41ea8601079217e41e781e10d76134498486931f120e0436f835905ca3e1415e8c5eaadf1b143638ef4aadb3d9c0f88f5eaad74be43ad92df1e0641bc77a55698d361a647ac556780ca5572ab2c05d05765572ab1c6b72a9555862c586a50f0d1b3e2d886cf0f6d557e1989066aabb1b1c06341b188160f6c1828431036222daa6dc0d70ab6536aaadc3f72402417c3ac45bf8b7e472aaacc4f50a69555e3e58160a6471b4c991487f90fe07baa2dc40d0c92516ca83555590ca260a9bed37d2879548e32195232879554e31385a29ac7176c6b155518c0a17dc2d1554f8ca64bea6a9c5610abe354a921c62f0b45352600a8d4888d3490c234554d8c5a06b2aa5c62723dd326e1fb81f319350cb61fb83cb06594526a4887330ff645229d5c983275606d2aa4ce3327562762aa3c30518850b3e1678438aa4b1e54a925483885e53a28dfc6d909351e76395879d10193b5e3cd8ed69b93105c8df458387f23722151c03505450f461f29482862b0c542c143bf87a200a438c83bf056537ce31c8df2a0ef) (q (ReplayFast.packedGroup 6 0x1aec22984d900aa09143fd860b07aa18042fc81e10a861b749848f6b12221f6c7cd45439cc2015c9ae93250aea1b7c2a14575a64a1ba42db8f8c8a874c942d682b90fee03ac37444d980aa091426c8eb1048a08340ba8e0489b3083402a823d048a0e7c7028f1f110603d473842a180de043c9d94241a586149202ac6d700aa08340f08e0504821abc37d93251bf2021c3fd87f905421a4a1a9c7dd1c290a866f88de90ff61fdc3f991251189021e3fd87f908aa3cea02ac2a100aa08341e483cf14021b5c6f48df90d8e1a6c0438dfd06a6000402e8dd925a60e0470a83590dde083470a869b0d8e1fe43fa8919122e492c3ad93c3041e0ae47c985af0f6e1d8c25f93691c2250cc6ee86b91e7d0d4e10680871bfa1b1c3fc87f72222245c3ad9329286238541a8928c821b1b1c37740878d361b1c10680650956251470a808724e21f5c70840878d3612ac03289451c2a112c36381db1b8a050c3f687f71232245c48e924b0eb64be4108943109224b8415c835106a616bc32393891c1a13642a187451bb2232c03793bf20da15d46ea8087006620eca1992fd0c362694458810d006e1d9279fc58706861e82500c2a102fe2802548c17b1d052806500820d054201546f48065041a4c9435f84b527c6385436e8e0d09b219bc6ec89170eb64be481e82111f2e1242500d3250d7e1aec229820d0dd6096415087fb0c160f5430083c90bf21fdc1e781e10dae37a46fe93090dbe0e0470a8e0d06b22a4468d8e091f0a245c3ad820f0e96342236bc17f0543015410683c9079e07846fa8eed00ae2804799932505423cd488e86d90702096499286df1e7e1b6479c86bf00ae3f9499286d91e721afc81284c91e6e16dc36b42a194023ccc99282a10df63ce2150ca011e664c9435f820d1bea3bb402a86eb05420962812ce6115223cf2150c4b90ff61fd48128e6105423cf2812c4b900ae1fdc48b875b25f2084424882b90b5e03ac79f84d920ee397a500ceed041a37d402a90251e6a1b4c2568a011e7246d479f84d91cbe4b3c03784ad0da6015c86d51b58d3608346fa84ad00ae1fdcaae82b901d528061068df5204a3cd42568eed07a60f240f082410d5e3c3c50086fd0daa0b9479f912b857a321a500cf0f1dda1fec1e987f907921a4c89582e51e7e0af4500512b8fee4cb2892c3d307921cfc15e82e514031c0c50050258ff61fe40f08455204a3ce43578f3aa04b3bb40f08055041a37d402b911d1e861b441e783c90702115426190250dbe3cfc96780571fcb245c3ad82111c4e0ae47f250258d361b441068df50896015c0ed87fb0ff21fdc0f086930d6a1ae479e8f41204a1d8c48c891711961d6c38382112ae63cfa88ec4550ff6182c3fc83d50c0217e43fb88c70b861b8c98484a50faa1a54380835104263ce202ac20d00aa37d40ba8ea492ff1b1c02b897f122d409634d84c30de51b5e7c28f3c8ce3142497e40558dae01540bf867095231fec3fa82a08ce309041068e051bd237849b8875b122e222447a83590d8e1bbc33890a085430a841db48c58eaa383202ac6d70482083402a88c51c0a37a46f08e150d8e19cc371875b264a245c9748df8918b409446286e31521231622a87fb0ff2078499286930d2a1ae4462912b0d8e015c89286f31d523aec88e8918a25705cc758511da496384a462c4cb09823d3a02ac6d704820f3c1e4837f041a2314992888b00aa44ac8da8e051bd237e41ab911ca36b05cc895c7f90fee3ac475f8ead1d5255bc3ea85af09224e1440e48c5841a23146f4902582e63a7a462c20d118a1b7470a8a9182e63afa462c20d00aa1b5c12086e9118a0d5c0bf8de0918b1afca18875b122e09044628a909f0b1a5c3774a918d7e08347b18a9124e21f5c7b64a91899637f2462c6bf28621d6c48b8241041a23145488173153b12d47024a91841a19bc0b98e04918b378475884b924e21f5c75d46d7841a096437d81e1079e0f241bf820d04b21abc36b87fb0ff24c944628692948f3bb47528f35121e3d0a462c45511161c0c300860708aa173c1e783c906fe1fdc5238a91153a1ebc7a18f0706ae3afa445c7f31bf212dc7a347f3895213046fe46d78ff61fe430087f70dae1f54a498692841b08b411f8243041a12943f9888b118a43541e783c906fe0f4c3fc86010fee181c2e387d50dba0b9473b84b51e2e3bd47568f6b06ae0af46354e77896a3cd2462c88b0fe608341218247118a129449484b5028e3cd4756816f1d1e16843f54cf3897e13147a54a0b941612c425e8f4694173d7c2558f4a925312d425f8f4691af07c47c847f3841a1fcc123822d1df6090c79c8eb106ae0f241e9823f007e083425283cf06fe4e741718f1f1ce20aec63548c5841a01b4252913a91871fec3fb8a0a911708343f9c4a52911083612388c30fe608347b147f39186091c445875b04863ce41168efb047e3c7c4628eb125f21fdc03286d31c3240f4991935d0fe60ae41a88cf30b5e4e247c2420d9186091c445875b04863ce41168efb047e3c7c4628eb10ff21fdc46b8e71057601743f9820d26521afc1a891b51f11235e123822d047e090c4618f1f11161d6c79c8efb118a3ac49699024918b1fec3fb806122560d5c9ae86bf041a55cc7c248c391161d6c121823f045a1fec1e487f7079e231433789192496230c1bf88d70d8e) (ReplayFast.packedGroup 6 0x44d2388c70d0e220ba23a2c6770d021cda377c1a1279a031400d82750276161c71146d78d4e00e443f95608a0b01048fa42978a0a0a5a019c6a100651ae62d293d70b4d1abe01c94328d471f1c2e246718dca1faa30dd0591d4916de24a85c48aeb0fb49098e1a8a870e6495d45219902492c48c938a8a2b4e349c044d98fbe3dfa16cc2d901d512e63fd83d307921fdc3aa80eb0dc20b8a251c05f0a7e4b82019c0330ce1118e3d388ca876f1fd43fb84470cda20c21a0c7f701d50b5e3fd87f705ae47ca19dc449106108466ad874b1ae908361068dfd098e3d7a106c4b7095e380202ad3131c0212e47af4037806e12ec2548f5e806f3d1c2578f4a805f1fec3fb8340800700dc00184a524de000c02a8037045e08346fe84cb1ec5000e1088037045e08ac00181e103fa1ae419d8199005e05fc7a090a727010cee19d8003006e08ac0bf8f328677000c02a80370456078419d42118006015401b822b04210cee35d81fd042305fc79a41fd8ff61fe422a95288007015401b822b045208bc10687fb0ff207847028dfd08aa1b9c99286930d2a1ad435c81f703fa38246fa8e110cde24649258df908961b9c2c5938108c6000c01984fd1baa55c470686c10e7e1c1c46587631c2a08449a081771bc108461e983c9268e0ba202ac037045e08343fd87f90c02181c24280551c0a1b14108866f122e4be482c8de1076e37e422986bb264a4c7410d821f0dca38342e2833a876f00dc1068055042208bc24285f90c0e116c27383b70d7238442d1848f8b1635821dbc20d00aa00dc1178e05090a116c273869b042219bc48c924b089a1fec3fc87f703c20edc7048a971aea2a4c98e86931c1a087c372870719f21bb470a43b78ff61fd41db8733055613f46ea803312490cee8378f931bb10ce637087fb0fee14fc3af82e11bb1084601b822f041a2a7402ac05504210a8608781b90a4a167c9344211806e08bc115819982fe3ce202ac17f006e015499286e5097208ac7a1866f122e4be476c4055897200dc115822900aa05fc7878f331e8206640fc81f3103a00bc48c924b124a13f407d80f51c5a4d1c72f41998d721fe43fa87a10b0e207491b8198813f1fe43fb86e506fa1f5202ac4b90d8a016401b822b04520db4938891725f21a8c24785af1e661fec3fb817902e63a34754891300ea043c9a881670a4a328c10f8e630ebe151c7ab4037841a015426c80371bd2027c778821106da3bd2108c45509861fec30583d50c0217e40f082111e0e4c2435c8f05214e384a108c4c30d3600bc3fc87f50d8625ec9b489191d06492c19c81992702161ca698f04813f083401b8de900aa08f4775809f02023be204fc03700aa08f4775820d1bd203ec07a8e251cae14849bd8a90806f13641068037042237f425a8037041a136404f89170eb6015411e8df1042237f4032935d1c1a386415c833b0dba38549b88de10d8e4b7c6ec82a106a24be428a932286771fec3fb875e842300dc10684d9013e245c3ad86c70ff61fe40f084550676128c36f88c3264a1a4c15c8df90d720844945858b1c21128e01b820d1c1a083402a823d006e37c404f89170eb64d74000800509b20e2c96f8dd90d8e0a841d383a50676128c48c924b03b61f7c3f28e151c221a643b19381119637e4383804d099a38241558e0101fe3752251cdf107a60f243fa87f7276a0b9470682bd26ba32246388c8b00c20f846f082d303722e3a19dc037041a015411e84d9074a12941e983c1097e13146fc8e010d76128c4ef804c8543083c81e82b9057a37f44618e0c813f13643378037041a027c6fc84d90d8e129437786971c12137c086c4c51c01027e88884d8806f136401b875b122e027c25c866f09b1027e01b875b122e13643638055021a1f94377809f099219ba086c7e52ad204320ccc69b09864eea01bc4d9099600da04fc6970d323e447be85b71ed900de02a87e500ae015411e84d9054200dc9ae92df0d8e50c41a885ad0572027c19d81991f3639ec4618f6d125a25fc75d433b80ae015411e84d9054200dc07d891726ba4b7c2d682b91eae398c718808f06764dc4754806f118641b47a3433b9eae1fec3fb94191eb5066626c82a1013e246492593a8821721b40cc409faad21bda01bc6c700ae16b40ed8f13005e1a6c19d8f2b0de61a6c017844b1232492c49293bb006e13f42c38e8700920ce409f810b106a033c04f8e5b26f638a219dc69b0ff21fd419d86b90f42161ca1992370ded0a8626c8055047a1fec30583d50c0217e40f084530d760a842a1857526123cbc72587e51e5515d62a18f1727263cac35d87f90fea0cec3d085a102f63a1a2a1d325122e4be42a18f270dbe1b7478b8ed91e5d150e7138e5b122e4be435d84530d8e015ca1883510b5a0ae43fd860b07aa18042fc81e1125a3a8c9b8814f1e5e1a8c9848f168543015c9ae8543054204047bd42a189b219bc26c86c700ae50c496f8543264a1b742ba8351122e4be41504575a64a1b7c0808f5e8a87015c9ae84d925be4c942d682b90d8e150c48b80fb0aea1b7c36e861b1cce3dbc71a9371011e4a64756461ba64a136436392df00ae4d742a1891701f615d436e92f928620d44150d3230b5e1b1c82c817b1db23afc74c82a11cf915d697c86bb1cf23914251808f1ed641b482c806f1d71150e02b935d264a))) (q (ReplayFast.packedGroup 6 0x12b6224844704b50196321863f15f90046008868b0cfa115c2298af129ee20b439a401194322c142d58f5b08a625fc4f991a908aa46e44ed85ab00ca08ec008406592fe27cc22991a9095a0adc3548b79238e11548dc89db22ce0194545824d23020af49ae888710f644fc8299373211a0b9c9774a8b88a625fc4f991a908aa46e42d58010895b25fc4f984552372114c8d489db0b56091c008d00b095a00424f9c68b0cfa1cda4edc68b0cfa1cdc4bf85ab08aa114c8dc91a9238212ac008ca8b13b6004400f80c326a925fe416897e8b57114c22a84e10d1619f439b85ab094a115422984e3048e0adc416897f23521fa43f1919500b647224a2c28b050646022d5ca19128a2c121b9ca19160a0dcc2fc87f50d1619f439a94791cc10dce2d58a19152e15ac22b84530fea1a2c33e87350bf214dc04d8a1913e6154c582845906e63c2c03d8f97038a06846ee85a515be184c331890310ae277c0814f979f2e0f4c1e48b7905d208cc1764f978fea1a2c33e87350bf23e5c50c856a9fcb105c3a580d92315162e0018ed10b163b924f9c70313e53e5e00c801f01ca07147854f9380060adc1428f1a9cc31a2c3fa867d0e7617e4730897f1eed3afe1e98ebe9eff28645824f5b8abe15845454f49827e06b279fc4131cc93cee34d803922893c461c5929c92ff25fc5884f0b8022115c229801f017e14da782c73327a13b6620484369d7f000c1574e93a8de377a5bcca19160a124c996466985f619a2578c68b0cfa115c2298b790a6214cc31a87348927124c2ea8af09d0754bc8f694a49cfb0e7ca324e6188ae114c2a9852f1289389e2ed8ade9a77198469d4e238cc252c270cc023131537ee47089029bef15543314ddd8c8219144d64dcb81b2405a651d24907a129a62ad8a68991306dc7aa80d5140d32063c090ba837b18cc0de4c71872610d24a8c95112ae0ec47884b8f88a61164a674ae9880206b21a4c3ef06912b5e18584271d252b161f09402957f0f9c9068e16956b1fd40c6863924112abe907819a86930c2c1ca8348954b0f84a084aa386160e5454fc41b06fd15de1d28576953b050c3d185ca9527156c5624a55929a385a51cc55f0cc528b617d923e943316ac50c8703152d2866229845513e6280633684e093e716ac54b49e78ca617124efc9bf01aa28624bfcaaf0e4227ca48ec6530b8d19a620e93108b5716ac33448c5896e132c26091a09117196430746d7895212d47ff46858f26114c22c94c6892719642494669894a1a142b6845308aa222c34286d7095212dc6fb8668918712fc80246d78d0a114c22a888b0dae37ec33446d78d0a114c22a888b1b9619a622b84590cd1159e322841129b903b622a84592a89008e011856708aa114c36b897f0cda03b236bc45508a619b401b46698cd21b3e332860e8acf008c22a84530ace1a1436786d7097613148d0824f048e08ec8c6914d22c21f8c3ee91a3234a0c7c1ac8a3914aa5474458c30b27e51b5e342845508a6467c25f91b7049e091c8c882b708aa114c8cf84bf236e1f8c3ee91bb237a0c7c3b186d68d9f008c3428453095e12a425a91a7049e08ec8c7916300ca1f8c3ee91ab235a1d8c9948359111223d436746858d0a115422987b71ff612bc7fe47b7897612a4801468589821eda2e9c8c5130516ae25288b08acf159c342458daa62377a2b3c5530b1a159c2e9890110ca24e404d894d1c361c644c1811d08a623c43ba85ab10ca3b4c4f3894d1c361c6451645d38046189433185d30c7a190c4618ad309262ba22b3c023094a159a488cabb1bcd22c600c8011010920760ee81df1071163601185d920fa277a011c81d0b1a008a41ac0d71139008e56f8835122222c44ef8319032a008c00c801108a6007c3178aa51bce21b44ab88f10eea04e42d4491188a6116448848c388a6116492f887f171d124e22a8459092522c65008625123a2a4c458881d08a62404432894d1186260c49c88f11c36047404d87750e3216ac56f4a93903a2a4c4808865129a24e42848e1a95272804312891d8cc618f454e48b19402189448e86630c7a22c248ec81d08a62404461891d153d22c622a84590cc618fc3218aa309262ad240eca0115260fb4312802300320044229801f116231c440e891d1202320455f8aa509de233455dc0a921d920766388abb1162280454983ed0c4a2b5c54f8a9d103a198a638cabb116228045498a970c4a116463888f112aa21ac4718983023a069456b8c81953a198a638cabb0eea2b7c5c7c62f037928b64328625032a38cc0eb8a2d07461124a964abb91622804549862520fa277c54e86632a6e2402458ca010c4a17cc31e88b10cc624044328c5908ae114c31e8a010c4a17cc45886631202253470d871910ca24e404d8537123a02a454f48b194022a4c229845913be41f456b88b103792a7622a84590c7e19043218abb09262b42549c66d08a63d2c7a4897e9403280454b4a33881a10d2500c55308a61154347c70309c11a1634586850cfa1a3c37849df814628ca4bfc6670cd648224a2cac50aaa2aba48ec865129a3c2c4c149119162168a462d2291c35230e432894d13061644478483588a6116431388351163169443fc775023a481241ac45308b2554a40ec90110ca23323f9c09b136d16362c5858d24091ede22a8453098e12dc8cf47658076) (q (ReplayFast.packedGroup 6 0x123c1e9860107921fdc035806d00d2019c0e182e3097a12e473a8e671c9e111c142890f170a38dc61144b981f212e225ecc671cad12e67b98ef90d3a55921a0c7e9052e0a0c177848f07a618041e484b900d601b403480670682070c17184c90576148407c84bc8a432f8406b8b828993128c73844b9852e4ec414144a39cda12c473343419df63bd42588ef886730bbc2478003056e3b7426286070c16000c30085f91dba0d049b28ee10d2e0bbc1e983c9046e3b0cab28e53276a0ce44cc82e522550d0600182b709623b8434b8e51122e4be42518e5300ce0ce4253808f046e41b4761433980ce000c77082b70c1617e49f485351c42141c60c428385de0a5c24787e9000612e41418339056e3b742648de486730bbc001834100aa1a7412a866f1232245c43d92f9120a00040168e011bfa396497083391c190d061a08f7289871acc39a42838006130c9ca8283056e379407e8e2085070a0c71c81011ba9130e17784bd0202130a26cc7fb0fee1b84170875e8987000c6f282851c1112e63f484b8897b3e4c7bb44b985de000c9378254894f000c25389bf1dc1129e14282831c81123e00183d307820ab49ca8ebe852f1fa414b8f731e9e123c1a083d305de0f0400182ad04ea3b743548039046e3bec97a8879094e262c7b144a7a5f2129c88b91431ce1123e3f482971e9e3dcc25d87e9052e3d3c29087fb0bf21fd43038735187652442478f868683040470242978a420bbc00187fb0fea0a5c15b8f4b00720d047bd86c1097233cc79d84fd0e761ac428a8f7c8973000c15b8f4b00720bbc1e983c104ea0ab4482887b1232506c50584c3131638021a0cf4b00060adc3fd87f50682380426184b904ea1ce461d84fd1efa387c92589191c96136225cc4c300060adc01c87fb0fea25a448284fd11021ccc94d86b11c263df21a0c4b900060f4c30583c10bf21fd425e42978a420bbc00183d30c160f042fc87f506821a8414b84b9097b14c471d44b9a7d2019c25c4297897a0a5c35e803b046e021478180670a7239e214bc2970d8212f434d80030fca162c945823712b63b0a14bc6c1097a1a6c3fd87f5052e3cec86f84fd1232245c43d805304ea1cec35889c5222a1dec07c8e7a8ef700e443d81ef24961abc0ec844b0fea1fdc4c7877b1aee35743a08832938b00e428a8e488d7b000c77182971c891a863f48521068212f43fd87f70d42040435e8a771c191af60018de500721fec3fa86c128363cec48c84fd10f6014c13a873b0d62145470846a185de14be00182548683000c7688341050638c4350852f1de2000c768869d00761af4ab2939d1cc51af601d942714151a8608082371bf10d061a0852f820237e21a0c3d305de0f04001852f055a3b4434e803b06823d5c11b8ef1053e509c7a34341868208dc77880031da21a7417783d307920ae417193b51e8e282cab3452f99e6307a264c4c9183d14863f485211e9e33cc0018ed11ea60a141e982ef07820abc60f45218bf2182c29782ef0fd2000c4e286a10fca1af44ed89dd0a420adc7c98039164a2412290c9dd000612f44e585211dc9277600183d305de0f041578edd1ee60a142818c2893b700442fc860b0a5e000c1e982ef07820abc3fd87f90d7e1a4c4ed8edd1ee60a1428189dc93b7078c3638cf31df2140c54449cb8d4200e41429132938b3ddc7c184bd0fca00447c180030ff61fe435e8f91138a1afc363869303c63bfa4e2c0031dc200e428a49bf850e38824d6cd9b19561d2c6dd42118422321a4ccc0031dc60a147c6498f8072492c43d86af0f0207ba4c5c06d27d125fe35b81fc92ef0104979443b8ab610ea443c3931d05208e2bc85a28ebb06b42d285a7008e1adc28c847e8d173cb48f685ee8d0b004415982af011e49f2249c0110846099c185920325a2064c1df8fb1004a3d9460143bd87960ef41a244818e721acc298445980221ad405044558022120402741bd801a4daa076cdc923d224ca032c40d00470bdc44840119efe1a2c4c58011037a389a008c0110f36389a008c5d50bb6008c55a868500222b4a011c7750045004633080111045008e249875d08aa11642ea8065147e2c7457b83db0726190c2068435116e2564011943d138a1e8c99e406589261d7430b93f712aa255c4718847154a221c31e864300ca03b452e48879526198a3aec68b002225dc2ea85db092629cc5368a8711361a140de8643144e2a043ba83e70c2e200c4aa88e30eba198a411c65b03a91d760088a688d17198400892648cbf0f6c6384023a3d625648ec8a9d2879007e3e58e7c80330f7c519401194322c1400c882d0022185c5884019838a262c011882d162100460088a19160a2de400c801f152603946ee866325b223fc8f589590cbe277c4df866311fe47ac22a8459191253cc20a8411028627f471f8a0f0cb21d721b9c41b06e519f620e82fb2461197e0088b790032007c07292d90cbe2b4451089331395197e32f89ad0bde281a32fc8351b92266222bc643147100464168010872b04740cd4011802228645828e19131e27dca398aca86e70e5494e4011943200447138b0480230dcc50c856b0021114e20c89d886e719f40e2818d06e618cc9048a1908ae114c22c868b0cbe51f42d181a110124902345c8230cfb18cc345867d08ae114c39a853703422e3a2d5c6172a79) (ReplayFast.packedGroup 6 0x171c224802d0fd61f5433b86dd042a24a402b804127da11fc2d384fd010a0054033813905da128c0ca81a106020ce413a803101124c1c42780ae842b55bc37989170eb64be411a82151e6a19cc75642359dea085682c8e9f1d5e085475c4057896a01567b6831f1e6900de02b8037049a0152107cceb17ee1c8466c405580ae00dc0028055046a083c3f18e10841f37a40018de51bea1fec3fc83c107920f3c3ba831f068e0d4c00887a306b20e04511820e80ab00dc002805502fe3cdc0ba8ea502f603f474480f71c5a397c224925c806f015c01b87f9000a1fec00894ef041d0a263fd87f50d561cca141c39105a5084e00182131d9a3b941908e8084274c3418f83231d11083600184a71d9638a41458f22806f015c11d803680b335dc5ad8cd520fa359201bc005006e0f241e780590fba0e020cfcbb3163e2e6483e8baa80b301a430086070fba4c5c2e28167001a021201bc7dd0476181c30085c905120f4c1e08003000a083415687fb0c1617e43fa805900ce021401e8041006e159429b87010e6900de30385f90b4a1804305924500060f3c1e0834507920e0c3fa8531006e067c523821326623b0a109c21306ae0d6c783419f99722d1c5fe8cf119ea067c67d42139cfe419475440598c02181c2e4800500b200f404280170ff61fe4008820f8df65012106c6010792181c01d823b010a01b403480670386171c3ee805903420734086c82f039d01661e483cf06fe000c02c810d1d4a3a6c18e8e7e821b05dc086419980063b9c18e8e98821b0f4c1e482e31e86397c7878eed0b6a0aec59a405980060f3c1e0834507920dfc02c8f431dda3a942da8365197d01660bb817d1cfd015e00280570332381202bc00500ae3ce4979803d02fa3a4202bc0051d6205dc79c40558fea1fdc016c66d067500161db810d000a1f941a04005800a0a0c02a87e9041a01640868057041e0e2c00187ed04261bdc48c891710f61d6c2d6840f0fbe3b9c6e8802d03de24141829485114e05d41b44213821a0a0c02a87e9041a0164002820f0426246437b4213852e0a7c086828300aa1fa41068059000a083c36381db10f6084c4654297850601543f4820d00b204340028057041e0d8c36382970716000c3fa87f715362a6412a84450de6298448b83e108661d6c45b85ad12b23724547429f850601543f4820d00b204340028057041e0d7c1b186c707161fb43fa87f70ec61e9c3798d77122e1f941d3875b1b9e3e6c69285ad05860f84981843284270a0c02a87e9041a01640868005041e1fdc6ba86c700061fb437989170eb616b43a182631ef63b8c6e6802d03de241407b83e31099083e77c82d91e05015e002810d00b21fa41418055041a000c1078ee31e061a7402b8212841f0014086805900060a8c02b829f041e1f7c77342a3821a1b04002805900aa000c3fd860b0bf21fd4761869d005a437c48c887b03de241418c8275054638940f682cf1dfd0a8e02a82a300090b660018ec3005a1b0486f891910f6241413a869d03de0c6407e8e250547448c548429f8d82000c02b94310eb6245c725820f0fca3b92107c69d0425001614b810d00b21fa41418055041a000c3f68df11c0237a47068de51b8a1114363869d21be0a7c48c89171bfa21ec3ad89230546376416c809b0902000403081ef120a378413a88c71c2a001410782b9060100161f1800503b608241b183050966118c3a644b38e161c1c9d744818006379436390df123221ec16c8073122e1d6c34e955d05721f7c9a48e1526e206e46f042d9800637943fd860b0bf21fd46ea803103da24147048275059f120439a4297821a01643f4828300aa083414b824900063bac7658f271cb61a74151c2c500ba557214bc24900ce000c7758f1b1d961b1c86f80851232010401d924b1e264504714410d85061fa478f810d0fd23dcc07b8e71054601bc14b42a38fd23dcc02a8efb00b203dc73887f70fbe3e241cf82a319fa0d940bd8eb127c23a42151c7e900b23dcc14180551df63c7c07b8e71088a1f7c7c4838b073e33e46918365059e3ac40dc8bb0852f05d475840598fd20a0c02c82971e3d01661418059098a3c6a106c20d1e3e3c6c262820d1e3e000c765869d1dd61b1c3f287df0de63cac7978919122e21ec3ad82a326e23a1c75194230a5d08363fb87e50fbe092416c820c896300b497a434180061a7434c8ee4841b1fdc259820d01d60ae41a084b11bfa38046ec8de90a7e22ba259c0030ff61fdc36f875705720a5c1a084b11c2a37946ec8de90d861a7402e80c6896312c434e84b9122e12cc3ad85ad1df112e637b86f30d863c1a259c9170eb616b407b8e568963000c7618ee51dce16b498a8e4a86833dcc73880f71c090a5e02c8f73098e04361248e0480b30924265810c80ab0a0c02a82d709b23c6c72d823701ee37c202ac7e9050608c478f8f1b1e4e015478b80031d961a7411b8e5900b237c202ac0031d9607647938f1f0d821a7478d805503c61fd40fe823721be37c448c887b052e00b40f78f130d6e1acc7958f230e0e35cc54a9042852f000c765869d007245142818f230d6215cc7954055852e49bc12480551ee638142598f62852f49bc78f8f1b09623c5a141c7fb0fea0bbc14b848f09860a0a19cce3d1c7212c471a4283852e0a0c9d883410fd20a5c141833905de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49a440284f909ee024c7a287191a021b7c47e81a30eb23bbc602436f8af20f843fe842f101e103441884350ca622dc6f681c717450db62ed85df1a1a33e42bc85a31a12116c2358d010c2a155427786631bf6142a1b4c40d06c70f6c312907286b7346c417835b0ba234321adccef2a5e21dc4b1882b1b8e34643d183e11d06221c1c58cc125761c0c2eb8cf886b321944a68983240e200a154d44526950a6e14d82a907ad0d5e1ad835722bd0d4e87d835921d50666340839906161a0c33b819886830bdc88c946a867701cc24e43398e1a1b7c01c43218ed216543d0431f8ca6119218ec0470a5a120c35b880c86131c3c04984fa8023004487142d9802253e216bc01117790b3e008933285470044951429f8022537a14bc01123a5070600881c0846b0044409423380222da2112c01113c508560088f24842700448fc41fd802242aa0f8c0110a4507b60088bac83d700444b540a1802202820ccc011044902be0088df2813f004474e406b8022520202bc01124c10156008932a80a7004498e405180221e3a01cc0110d2500960088024806f4a0c34084fa805f01b4870402d80864d62002c04108f90006016926f002200e4017802d03c600dc375800500061fec30587f90c0217e4303800126ca1b14029805500ae1b9434987670d2a084c9b0804b122e4be482c84911d36014402f934106fa043c7298f2524d1015e0018ecd0fd64dbc0be8e8080ab00b400086070c16000c30085f926ca014c0028037007200bc37583c1079e01543d185c5199a54fc3f54055802200b400086070c16000c30085f926ca014c01b86c5089a001401c802f03c6081c3fd87f907821fd43fb83cf1dce1b9434987670d2a1acc1a39361091a3b845148cd319aa333448b864d0b8e1f2c0a1934119724f442098bef06de1c74184883280a7000c2d785b10b663b9c04f8e9a800300440028037005a00e401781e300061fec3fc83c10c021fdc1e786070d3a014c35b936f0d260d1435f86e50de6171448c887b0002335466681ef043e00d465c87af1d31000600880370d3a0014016802f0ff21fec0f1803900a61adc34986bf0de6246c944891725f2246443d87f500060f3c1e0936f068a1e842c386070c021b942e287750fee015402b93990b6200046b68d6b091a1784482821b0c2e54f4641894b12b2372202bcf35063a3a3a02ac1991e85014e0088037000a00b401c81e30dd61fec3fc80530d6619c43494053800a00dc34e802d005e1bac0298f3d1ece3e443629361063e246448b887b25f21fac0f7905900023ad424885af013d014e00183cf078200141a380370d3a00b401c802f00ae015410986c526c2012c48c891710f64be40f6905900a638b4752805b821e5092029c31f02fe3aec0298e1080af000c1e783c1000a0d1c0178cd0807300bc0168037000a02bc0f5869d00723ccc7a386c526c2246448b887b25f24bac82c817f1d1a3aa46fc803d00a701d4042403980723cd4362869d06da4d849b48df51232245c74481f125f2186a01cc69d00b6015c035836d1eda07f401c869d0ff21fd4925887b0d5e387c02981ef0b0e0c643d086b11ece1c846b9406b8d3a1fe430087f50c0e37f47088e5526c20c6448c924b10f61abc70f80530b0e1e8435887d71c12171470a87210b6235aa02bc05b0d3a015c7b6806b03fb24644bd87d71edd01ae8328e8f03e205dc756405780d6419402d869d0ff21fd472a93610632246492586af0b0e4fd474b87d70f4208cc358805683e3043c01e854083d7000c30586010bf2181c76893650d8a000c1b693691bca446c74040afa4de00b202bce951d0e3a6436189ca805f00b401b8215000a00dc016802f0eea000c1e783c1068e1a6426584b5098a49bc76a80571bfa3d7c0f88f67015e3dac3608f85123221ec0f5828504663c5a057c0031daa0b5c78b848f050a2fda017c1e3005e39dc7a084bf03fa1adc799402f899602bc0f184b5098a12fc0178235052e0a7c0fe956d12510a7e35b86b11ea50a5e7be88d71eb100be25f84b503c60a5c0fe829f0d6e00bc7cd429f805e3d5a14bc0110ff61fe44948f6d1ed61adc98e4235896a000c360926f12523db476a936f1d1e3e1495092ea842b49bc49440af83c6384425a84bf1bfa25fc6fc402d806e1bac0028003005a095a018c95510d60f42016c0370dd600140018253006e0014018802d284602bc81b8eec815f00b4a1186c7015e25dc11a40af879e0f2401694230fae0e040be80af12ee3a3425f8cf8815f0d643eb8e98805b00b477681771d3d00b6057802d1d4a08540b88e88846b3a249b48f32842b00f49b78f33097e02143eb806d148d00b63fa87f702ee05f473f803d26de3aa488884bf007224649258925005a13f43778eaf22823872057c0031d861b1c76680af1d36508c740936912ee3b42057c00306ae01847268ed126de05bc7404031806e0014001834100623b3476186c7015e084ca118e9b26f219ca057c0031d9a02bc0bb8e9a815f000c77283cf07820d1c375860b0c0217e430394230b4e3a042c78ccb096a1fac46393648063001401b86eb0062508c10987eb118e00dc002803100060f3c1e0834719a225dc4944031800a00dc01886eb00da511c3f54031800a0f241e7837f006e0d0400183c1068e1bac1e987f90c0217e43fa87f70c0e) (ReplayFast.packedGroup 6 0x22dc8f589590dee26cc57c9451113a0b4c6e3873f019629343d18af324461a2c50646f787b6221c4dd46f38042005c0b181e303ce28944cd8a3b145e29041f08e830d1605444fd8a2307164d4a362c77506511af66e489a88d5f102c20689c68d4320ac58689870d4229e4412836916291a860e6896f144a28bc3578a230d42209452046a1880e18940f087af09461a844e846af8c4a078c0f381e1084a2094520840d0946274435087a327e51a86324945b287a0bbc160895c825320ac33f81e3001e008434881e70b0e1e8409f86af0d7a07343628129084a209436086f30c3a1a844b78a2f14824ddc324886306de25641c5946328791a861c987810d411bce2e88af2825320ac35786bd039a1b1409486f307c21e044b78a2326ee178443e46f390561af40e686c51476263452b861f080e19c2094c6f3147626340948a568de71bcc902896e8de71bcc90289708de70e4c377c30523311b16512897314fa174453786c1148a178418288968d83078c0f3842502ba1f2c1c446bd8d5e003c0108587027e19fc348882b0f42005c0e38a350d8229f44d087810d7a1b1484f81630f96177452f86eb873e280a362c1e302860534537839f27591af64d080170042058435e8a448d831b044e086c5104a2c62362c65108160e4c1ed81e303ca197c16984d9116e295c50d86c388463e52360c6c1104a271c20686be8d83102c35fc61b1c2d1af60a5909e8d5f049c51a46a1873e431234bc82d03991a566e08f548d273d5456646738f2647ba338c3e520e519be2e285c70f46050c9f3461b92ae211c32f45f98cb24f222f0c38f072228921e6c00f0042079c0f08347068a1e6c09d43bf831a1fd4200921e86db3da421c4331860a4e82094c38d02510aae211826705d206341fe83d706220c4c1b680b1016e0092050cf212a563e747da80fb203d00a605083ef079a00a4a0f40a18bc2107490080a112d905e61558fd921fa05e484d42ab85563f0c0b990c0855705bc0b68ff681430efc3308331083a178413383ef20e200a496882ab06961ac405085f903d64c9c3f18e728bf30aac1a586b11012487c968870d0fc21ccc10a80bd039d028617480a105c50efe41780a28663099c905410d8ab62efa083c10710b6198a014c2670bc20fbc20e80290f820efc1eb40298bc2107413383ef034200a48f1833107ae063c08645f3918a1edc109c6d71ff500a6014841d04ce010c2f092d103d6209c9154029883a178438c802924020cd4133804325a207ac3868da1042517861e783ef00060d1c3f1879900061fec3fc8253119e086c01c458b85d2204410a45738026002406045659ba606d22a0c62708d6494c30285a48a7f188c05495388a731cc4780452f8fde187442e44d988160bd489692d486b73d542ad921080630d6c68984d919de17542ed8d0f00623432253c2f529350d6e1ad882b1a3112066f688b686b70d6c66081c717461364677840b094e197a1adc1c717461204686889b1a1e20941ad44818c3a136467781c71746102c4128d1b09020f84205887123d6253445b8803100a10dc1db87750e320bbc4a38c048a4747b4499450385e24c0226cc4d9104e346a26cc1cb1a2607145d1882d1a32185c68484c9906a498c21d44c38b0205542e442d98036005416c44bd8f9e1f3401c44b98c8a4b52259c3e127e210da253c8b7271e3422251c3df014e4c2c1f4448f880218e4099946c89033d54684445988120bd496e4445881a197a1b6c26705c6487422c82ac806315e422280311a3220ac41086310f26344c68d85a70b46177c321811d19f211ac680861506de2d2c200880d0e320db21b7c3df155e0062018c44506de2d2c24783e10ffa11142bc81950c4a120424888b90032529468d8ba30062530c3f283a508c91246432894d1b19123e3fe842f0fae1f0c68d88310032552c45c848d823a5552018c7fd0c4a12042bc88250cb2344c2e285df006233e43f184cf0b45120621785790be618bc31385c90b8a340468988310286121468486410aaa13bc33188ff23d6239c8ec85491e9a2e8a232c5a712ce168a018c6170fd64aec3ba8cc100624fda1b7c63306dd11161c58393088a330468d88251a26176c2ea85df1a1a343c67c87c30e064aea222c393198205f41c584451a3220ac3ca8d130c86176c2ea85df1a1a343c67c889b0e062d2c3f591db0f462f3c4314445881a0e4c660817d07c211145a5898310ca21b445c8957086e23c470d82ef0eea1c644a382f718091116407842f0ffa20c41f0840d072633040bb862d038e2e8c328868b06b606d46358d0f10e247ac1b7894d116e34341db84370c3a3014177880503e6099c38c91e2876f0bdca83436f913633042bc818d07c229441c984450fca1f7c1db91ef1296255c099836f11ce211c68d865f294a1fdc32c8825080a2e8c30785c90b8a344c40f84ed00d6121439f84f71a12340432085550a91111644d8cc1072615e4528836f1a36196441287c3088a344c2e485c51296255c0a1807723d6211c8ec865f174610247a28c6b0dbe089494185a308c7133c3f544458af2063452887f70cb220943e1860f0b92171468980770c2e4fdc3ba91ef0b461fac099805709ee45521dbc89b19820e4c2bc818d07c229443f287df23de0dbc68d87f70cb2209430785c90b8a344c03b861700ae)) (q (ReplayFast.packedGroup 6 0x1fb62d493950ecd1d5e20485e30bca153444f88ed075a3bda253c7f52815108605489b6877f10ac1eb435d881a15d21adc35d29490b761c6830529790a1e203864125b90a0614080d901ae265a140ca0501aa26a20e8c82b0fea0a1c1ff8281243e07442248756850310fc41581d7112a10a4212840505ba0d6c140887886b720ac52782dd1616028c5188a7507b628441c682f5086222dc4ac88ca85bb0a1c1ff86f310560b74210889685bb0a1c1ff86f311290a1e415800f003a0b7405f81a7077e0a1c1ad86f303a90d6e435882b06b627a455e8a111c862c2a1adc00f003a0b7405f83bf050e1fb4202809b094e229c1ad44a7801e007416e80bf077e1fb420284a710a6215c4ac88bd102622444fc44a7801e007416e80bf077e1fb4202809b105622bc4098965108e22444f084a71399232e55e8dc9142122be5858acd143e129e2ad84a690d7003c00e82dd017e0efc143882b28510d6e4d0835b14c90a1e21e82868e9b0bcc06c950e85bb1d3441582dd0e9a21ac2148301009d229e4158a7513aa2a0c53288a71c860efc21489fe914f25cc4ea947314c921ae44a874d90561d34435843d112f0efc0e7489590560752440c903087521f64ca843890f70f94466486b83ca07841fa82ad050d219e7aa89ba8e9b063c3fa874c85030efc20f828114f20bd458a864310ce0efc212886b14a10a061df841f14f20efc20f84010c262b6c21287930502178430a85e90bce101417a843914a22aac51a88b90ec20c14a4289ee90f310a450b486b8cc6242442391d490cf156c560485b8c2e12ca1b6c64f080a0ee40f381e11266036c8f5836d116e0e2c21b92b307b628d45868809068d204e4098ac08eff0d5c58347798efe1de433a47cf83ce07841fb8344879b0fdc1cc83cc891b1f143e7435786ae2c320f1c1e303ce1f2c1c04357930e04a442783cd07ee0ee42178129104a0d5c24642858eea0a12427c3a5025112360f0848d162921360f381e12801207e1cb8ece86af078c0f282ef06ae489c172448d8c4a53fca838775117212341a548139b92285a408c34710fe0d123f6c2ef009d058e0f1839902c60e121aec8b723d625641ae47e1871a1afe1f08f1510050ec635f83b123311f3e0f181e7084e4fca3bdc64525c51da630b93f68def2dec21a46f3831e1dea154c3df05510d7644e835d28a10b761df81d6857f102c203899e85230fe41404285823a552a140c1e703c204d41a641ab858a0afc8ae41a392b205a63218816809f0a1c53c82910fca068c1488287074a04a40ea81d7073e013c1c586f302d21f3c3bd81a703561f8414291ef05ba2944346867f0e6a0a1c37b81e1080e0c1421888b7050227ba16ec5d5145d0a160b482850bb628aa142c28513a6292c52b82f7024e3202142c68d0cfe07842038305050a0bdc16e88b70e6a0a02142c9e50d7e27d2140c2850ed20c8c7648ec5206a0a0489347e19462293c58389e9080e0bdc3f091ef157e2b523f0ca4f002e00840f0816715d6053c84b90d9064643e23e7c6f305220e9409487e08de70a4414383a5025207540eb83bf10421bca0d1c7cf009e0a4414383a5025207540eb81a30ef61f8614388308f9f013c1488287074a04a40ea81d703461dec1df86f388521bca3e6c1bf27c91e3e1fc954c8f03185c619477b8fee10b490f4285850a46223b4d0a3204e0a2c85b47678c722ba237bc6f714f117862f08a23072629121abca1713de0bc453c43538ece0d5c1a990f086af0d941ab915a8ecf45cc1ab90fa8ebf0e9c1484287887e111c14388cf0e060002143c4410ebd0a16142828b050e44a2142d041050a41223afc1e503ce0f5c027c00f002e00740c680bf009d1d5e0f281e707e2542ca8283d6890f121c85f474d883e0fd490f416383c6005c01081e702c652d40b3429392a6255c44a884705260ecc219473b880e2afa349c693138d1c2e399950a8def0bdc4f746f393de2c545608e43142d1b0e0f181e5002e007491380e505da108c52846c193de23f455546a18c4e15e48f787db0b9119be1c6843885830b044334521835e0732169c71909650a460f1800f002e078495288ce825320bc094420d83c6079c54f4129946a1a84094882b001e008453c83db072608340e386c102722094169862723de1dd4290899116320a4452c45218c4e47bc3ba839307b6194c290898d14ae04841828329114222e400c4521881a15e41c983db0d0e005c1b48971086a0c1445c894d27ee178c310866f12fa069494142d395c226041b48ae4841b29e41c983db025220ac1068ae1135e078c0f28825294a2b9445b868b05a628243618a4a841b1a8496086f70af21a1c00b9283041a16942d384cf09a21f94a7a420d8d42194c960882b14f2073437b86f3104a489c343801725060e4c1ed86af086a22ec4308579031a04740d081a3041a11ac41187d70fc61724275814300f60602106c017003a0394346867f03c607940f0873309f60ad430783c905da4abc1808e5b1dd63c9c10682c50a411bce2bc818d0ca61a34343867f03c6079400b81e1003a1bcc2d281a103460394941856309aa1ccc27d82b50c1e1fdc1e4922705da4abc1808df11c5203bc72d46f78ca6005c01092fb2aae0c7a379c687002e4a7a350c82b0d42071c41286f314f2008400b816303c60f6c1c986af086a) (q (ReplayFast.packedGroup 6 0x114422787ef030a223c43184fd07da189449c819b013604740918540903702a42864801838e25d23e7c44b089e4e1c3118aba8eff1134227864f24f206da293c82b0a4d1a4e1c882a88a4f2c3c412877f105e20943e78521030e29ec40d844f08a214bc20583e10a4e213c2b24527830e1fbc40d86930c42113c228852f129a102c0a1814d10a21fb445b91eb1eaa256455b83e10a4e200455c4851830e206c22784510a5e213e1c9884d95ba04d451b481b881621c445c884e900311ac41187750342200438c93668f9f20943e787ef030e1144227884d150a106440d885d10e220d4533481b92ea18b4310861d14c629ac40d928112965304538484d835e214442681cc90a3102c3f7818708a2113c447885d116e21c4427c7ed02ee06d2426c61d15ba1884316840b104a213443b81b513b2050c0bb87ed116e256429392811eaa2ae2426c40b117e2a9432f8a370b063b5c524481b92ea29ac2a08a630ac611ac0d280bd0b5218144eb87751eba0fac79446a18ca61a82293cab31542149ca1e454194d6150453147ed87c252923e7c7ef030e1144227862507da223c42e8863116e252c4388983269638cc40192e3023a1dd43e787ed029a05bca528a6b2a9629c23f6cb55036a102c54247cf823a05c45aa8a430692296a3bfc64f0ca22b3a3afc77510791d5e32d92fa8e6b0fbc99042d1842e0e7c21194d505a20bb206ac73501b203545df4735993a035c5cb470b8dc600ba379c1a110a204fa1d6c0d90812156c320875725ba10ec1d6944d11fd1bc60f081c28d87467427d435b8846085c172835b07960e2c18d46c18f26246475587ec8d7b12cc2f28fe48d5f188422b4693889e114442e46918846517a346c3db024251140cb46878c5e4814478811d12aa284c874462b8c562032342d503121d19fe02191cf0275178617c89ce8a47108c17e839b28bd0d5620d82fd184e519410b83cb0f460d5417244bd8c8619145e344b3882e156c3a58e648927185422b4029888e00a2246c3dd2a3510f63118854879b05f47de436d878648820f7c32303dd0d5e3b190a083df50340f7400f801e254a19cc00f12890afe00789248557003c19c429f801e12f214bc00f0555066600781988523003c2494235801e1a12008c00f0021021e00780868467003c7c54225801e0a5a0e0c00f03810856007823483db003c11941e5801e08920f0c00f0429074600781ec815f003c057409f801e027a035c00f00d5015e007805680a3003c0284039801e00e2012c00f004904a603093a6809f05c40be90f0804305c40bd8fd0801f013c010800f0ebe075a027c1d1001e013c0f081e507fa04a4156428187b6546a010c82b0041079e329925a8253003c346867f07fa02f43854021801e013c346867f03ca00840f381e10252213c71591e30f9e482c3cd881a841b1f0c7a241e38722233a0b1c523256500763c9883c802f156c96e400f801e0744586400f857e078c330842f03aa078c217866103a220c410681630852078c177800f03ca005c00e87f7053e123421785e1087222fc471897115810836a4181e383c61a1c33f86910d1a1bc20f1c44902c607440f388250252078c53e8b190efe270410694e5074a0c6c1418a56841b0be40b141e383a2209409482ef057e0d5c4b986af03c6083430e828115ca1e6c148428185de07441f08437116e47ac4b9816307c21b0a0f1c2bf07c20bbc0e88973104a1abc21b88b9129a1124094835707f219ac336868d0cfe003c0f2801703ce078400e8735074a219c1a286c1053e0684305853482c711240e881e3106207440b1896f05de0a0453c41e385de07444b7816303c60a0415fc44914f10a064b982bf0502286c4e08a5701aa47540a5914e85030d5c4b982bf07c208342f186210c3a04a45558edf135e1364504420d86ae12cc3498c3283c725bc22493bd0de60ff40eb41638892078c0b181d683c711244b7818d07fa078c0b181d11061078e3fb8427243d058e4b7812907321f3c10683f703ce07841a3882503a20bbc1e681c7034229e44b5816303c60db41f0828086db286c4e0836d158d058e3eb8162841b04a41cc8017087a08340e481e326a11a4e3ba871912d60684426812885030a043578437116e47ac4ac8693113a1af44cb4973838e0d5a3bfc77f038e2c1a4b7c4490601219e433896f060125c630b843a92df10ac58a486794f20c04214840503a253941778437116e47ac361c867101e1b0c14189a892db0fdc76d496b83ca07841fe82b492cf47ac4ac8b5527f6371a293c6530a4d256e21484a692a707044a2c63300ae47ba494c6351019249607080df004a08d4a55437984b200fc129437586f20dd41eb49238622514a48dc6890e6d0c4e3df831307052466200951282cf00340048166921f25148234905835e388a119c39904651d362ad874c8537000c14d488787b6221a47cc18f291d1b5e25b86d68f6f13043db48ed871e551a339c6310ce5130e32d84c285b3003416c48238c4e208a02dc04300b5235e1cc8ad68f3b18d43ce41f1878a07c2467c03116950c2628d830891970f0475f48af8e523c72147c3e3051d229e0ed8be485931fc4164489f831a4952119c4230465225e1ed88f8912b0f6c93d48798d5651720f6c39903d907c61e981f090d70c4c3b948538816008a409c82d03a9) (ReplayFast.packedGroup 6 0x18e03181028b1b13843718f7486c30d846da4459929a1fbca4a92ff0bd20a3a1b0d3051b7216341f0861711d60d844b682f721ba36246cd84590c8225c496e89011212101c4a6884700621da421c877507262064672496d9b7216341f0861711d60d844c78d9b188a25c41fe8901121225344239495154a1c64018896d1b761034a8d84350cbe0bbc1c58ce511960a424b6caa50062099c0c7896d19ca0e4c70b84391b520bbc3e28dd7057e53524c7c3e10c2e11666cd8cab0c8211622c6c58d1a89103e20783309033350c1fc830b0732505440c82d9044a0784593498d85ea102412f8e8b17c5243617b848c91d7075c2c6c58d1b69206ea3b88eb1b911636413881b1b720d840e2858d0052263c2c682fb07e22dcc27289011219206e4138db906c2206c0e2898c9323157c6c4498d931a263e2a9855f0ac233945b98d891ad241f43438da8931b185c4c68b7519ce328c486498d8c86198c480886519ca0f445b9481ba60a071440d858d121a2404432894d1272260c4788e1b1267026c08e87750e32326a486c61712e2198c3218d9c8b1b31142c686431b75206e30b8b3716ea12cc5b046bd8ab61af21b0c36103a9201e1c890328bdf206c40145ab875e0fac20c86170cc6399447f890123d625644a688351b8e54f440287630d921a7c38e890c8b1b2dcca388cb1172616342a985610eea1c646c485db1ad247c46d44567861635421b0c361104e36ea1b0cdb506c216ac17d8267083a36e45e4880711fe159a2d5cdb91792159c47f91eb0bde20d464c456792e2366a1b0cdb50892073c6dc8bc9126631141b08d991a1e2c041c788ff19ca176c2ef84931b5235a476b8d8886c30fac30b841d1b32343c0b2814b06c249cc2b3894b0bb6177c2af81010b5636a46b48d891e3252fa499cbc9195603b46cd40db89de24cc06d874b24ad20461fb81f3061620424c3c40d07ba372417891e092ff15543a5951090031dd4400496f8eea1faa488c30b072e0c6a29cc26705f214e2426c12d034900a617d8028889f21c44ae8dc716aa1e8c0a18372853f0a7c4c3435386a24ffc1a9444b87be50421d7c3af089606544b7444b889e24441d7882d12fe213441385d50bbe2bec54d857908962acc41e887f0349112e416897f075e244430c855f089525fe2278b1b085e25fa4c4c6b708f52136227884d122117c63e58372889f24442ef8a95089e24441d786190bb617c44368e330baa2bbc51b8aad15ba11463cd883c889f244432183af0c321144227947f1202198c2aa8ac28be30ebc4888619030a114422787f10c8617c24b9c7c70f7a00e24b5c5790cba17224a9c40922d9225e049802487630e4c1d846958726102c34a461b8cb601ac0e145278c3652521d7c527160626241d785db15b9113605980b900490ed67fe908701ea45da1d7c3af076a25cc58743b5875e11342ea85df112e10040a08793105a1fd4319818d15de15e444d85a3076a14a4235865b134d0ed632187f10769225e41681af12d50ed65568ac3146e29ec30a83b51bed113622788971386071453f840d0bbe175454c8af51136254c51e865f116e22fc4ac88e711c6547c2498ac90f462ac47f2844d298628740658b2710a1225e20c81af112d2146319815b00d6015c428484d8bb6209c57343b588a2113c1da43af875e185c3f78451089e21344a985db0baa26344e489b1136a226c413899d134626ac3208663076b23fc484888f108e0ed432f495187c2185c4a88768931b07142ea85db0c2e2b745778a7b0af252345618a5308764b6c552484d8c8a1fbc30b8187089e114444788ff035e149c0ea8971104e2b3a1d7c3af0baa2bba1d7c5db0c86185c3f78451089e254c33188ff1202223c4a683af10061dd456e86330af2169c32186170cc623fc22784510fde223c1da81871212211c4de884d038a197c53d498b861224624c3c06b2985260621687d116c525fe4138a7e92fb0bd41d6497b91fa0bc48fe49778b02055409593c692eb1fd42bc87931f4605024b9c821162d25be29381d6889b113422786410a95225e564855b112d25ae29381d492ab1dd43b049538ab62b0a4a2c4010c720c743b3804b0a7a120c359891892232c0c293c527105e29ea225c44b089e2442427c4f500710a164a6886513060a14478477f8ca64dfa293c527152a1dfc2ac8ac28eff209458b840d109e26f43bf8ac2909f20ac5878825162e149c54a81c71312251442785d715dd213e3128579109e52341c88a52893b126c24e8677001211fa4a2c5dd15b9249623f8822921f01dc94148dd8c4619c244bc9c30efe2b223f9c6e3198d1f3e23e847b001241e23bfc0d70efd15061ef8393284238ca293c5270fe615042a98563155a1f3c0e3898890ab053c44b45278a4e26f2428c47328f9092e125824909d51fce3f9882b161d1fce3f9885110aa15042938add137a103483e8a370ba20aa41c88aef0716294c433c30b154d21463f9885110ab209458b48518a82189420684a30d0e2ab44f88369015244bc51b89b705de1e6c38c89468fe7262429381c713791a1e23586870eea47c4aa887190fe64b92427c40d07c20dbc14286f68a8320942a0481b8eea2014400c71923e11506417882b0a4e29fc54289a314ce200432687ef0896114422781850c4a223c46e854114c6155c40d45418c4a)))) (q (q (ReplayFast.packedGroup 6 0x78402b811b079e183c43e868106721d5c2e485a50eba1dd43d187db005e13344f489bb02f127a6a8f895d12c6253447193f7092610ec6be49e58cc2075410286330af2196c1fe818d0fea183c04b84fb0e4e0502102c2050c2618546c149d5816e01aa4e9c6070b8927262bf85c8840b08140b549ab84ce0ff40c686f3243a0ab40d6829b0bea17243e5876e92c3099c17c89d28fcf10ec4e44221a4de4ed491841bf837206fc330856b128a18e43fa865b07fa063411089190e4e1f9c0058009016e278c27d80e70ece183c13389ab0afe129c17782d520ce4eb41c587e912c11f9e48c872d0e4e25cc31c87f5031a21f49ec86c300e6172a110c1b9037e19842b5894507fa06343c482210016002405b89e301ce1d9c13389ab094e0bbc16a9067275a0e2c3f38961887213ac45f8d53171921f632d80df13aa0782110c9610fae130c0f042058cc2075411086390fea196c0c6856b040a3c3443e815502b606ec361800b016e278c3b380a113ca26fe4a286390fea0ff40c687890f221dac82f803909f61bec30785bb09ce347a43ec9bf11fe2564321865b03860f0c1e284050852205407587a313be24643b9872d0e4e00e44df88ff12b2190c40a87a30b96125468f4221840a3c344a286390fea196c0c686610ad608840aa815b03761b0c00580b713c61d9c05082f910fa279648c8727053213ec253860f0afe419a43ec6390fea0ff40c687890f221dac82f803909f61bec30785bb09d617cc43e42218cb6070c1e183c5085203ac4ef822093c702dc4ebc03d0ecd21f66a982112a21088631c87f5031a2464396872712e6275c48c87270e5a03ac321877300721bec11086c313a60bbc2e584950fd6354c1c5887c8443126411086e893bf0ff43c487910fae20242e5829509861c5c01c84990d8602dc0fa82b48d8704fc01280b10ecd0a964da8918840b06e40df89df27b208144b08918840b08144d6829da72e04fa102c7270c721fd432d818d0ece02c436182a5040a0a74073860f094e01c4033857f062e27861cf825092c30ff43eb88090b96130c03980e7267e02c44b0876693bf06fc31c87f50cb60ff40c6826705f226ac4e9876703c216043078309123227763eb84c293b70c441bf47738afe1dca4ebc01b13ab160484949d387fa519a4e8c5d91a4915ee058857a936f184c4db49cd8c2e18546c949cb916e23fc32f849319ad272624985db1af1271e1779506938b342c6cb86ef1b4d270e1f0951a9383349c2598c72937f124c2ed8d28937b1bbc69e49bb8ab6157c69349b78c2a361a4d9c06d0b951bbe1c786ee93631e84358933e923717ec83389190cf6246a4d6c015001204fa4d5c18d04ce1bcc08884a6933f144c2b5499d8582264641681ea909b44649bb46c190560b022fec223244507ae160882b03d515ee05b802483d736d40eb81d5260a0b040f58d451362213420089ab188a36ec321840d091a224430988b71b522564247846702821e7440b87250bbe1b046b4812d08d6490c4d685fd0af610a40f081c300722c9c10a86f909fe52cc273484d935626446228dbb1b121854246476d8afa21322c2c82905b32c9c10a41ff8eda045c2c241eb9b6a26cc4cf826705de0b041ff87f5136235146dd840d03d62dcc1ef86190ce226746728ef32416343c04d83912a7107ae6dd840d04ce0b0429c93051b121854249951112121cfc423865f19ca1e540ff81f324160e9416c951d03d526ce0eb8db5058226cc29c89b1136d05ce0b98438936f3514982818d1b763624321840d0926185496e890907b6211c67291d503a2343a4dac72d0e4e00e24d9cdb5136232ac6dd86bd1b3526c641082c0935726ac62249af8e8e1d0445946af9bce492435749ab85ee35124cfccab05ea35124afd49712bd266e38c9344916722cc39148f389e623ca41dc83b11e5266630b8663248e23f2437c4b910de385a4cbc86523cd25b62b09470909307cca5c82568ef3191442484b8858336e4160877911d60d844d5882512da0bdc4cd8891116e47ac4cc496d87c2311c4cb899f116e47ac4b649ab86c20b044758825188a071c4d588b910ca3b4c5b949ab85ee541c6dd49a98c3a52524cfc40d2a0e197c17b8bf512222e224b6c96d1711265e600828317110b061b088eb0ef220944cf842f058207344cf818f25721cfc4cb83e11b3636ec206864d06d2205c59c8ce512ba0e2c1fb8566932f2dd420689a912ca211c4cb49a996ea242c5b049a78c9a2ce2160c8eb06c21de441289a9133e269c17783e11a1e2dcc1c882c10c4a19c40f98ce4934f0d844758825134e26a620684071a21269e1b0877911d620944cf83e1086e22e44a68865116e25645768dbb1a1e366c5b9864d287a205c3a386250ce24ddc4788e1b0f4e1d0449bc69f11b71e1c49b88da93471fe495f499f838e267a4d0c26705f23c024cfc3e1133b36ec5e4828325e2343a4cdc40d08162f2a4cccd9b1eaa2f224cbcaa50cbe2d240e88b4291672484459499580fe50b23bcc8eb06c232ac4128f2d116e25646dd8dc91b350cb6196955a875f0ebc3bc48a7875e229a376c3af0dd9001e1d78006907f0ebc41f48b3875e22ca479c3af11e519d61d7867491b70ebc46d4833875e20ca41dc3af107524f61d7893c931f09a410a48eb91d635124b6cc47106a30c2475c82f06c1) (q (ReplayFast.packedGroup 6 0x355455f8cc8853b26dc2e540c980a21f0c2618f45085a19643fb83fd031a198414e871702ba1a942cd832f233a06b42fb81b90e620cd48728475099e03243f582ab0f421dac97692a8855725041558ea081931b7c1fe818d065a258495480c90eb10cb636f894105560cb219ac33509ae48f219ac08309d50cbe02887c31e8a19642168661053a166c36f86a502b6130c3fb83fd031a1bc419a853d256a012c8aa87eb065e556a19ac7c3098610b43fb870309d600f402a813f27ca0f5c19a87ea8de31984028829d0d4a057438b84a50f86130c0ca827509fa27946a1846f037200f402484eb01421fa417786f10ab6233c6d18d3319ba36541c9873a8de30adc4b4918f02fe3ff22cdc15d0e2e130c1fe818d0b8a4fac2fa81ad03721cc4098859a8d4b057438b87c309863d1421686590fee0ff40c6856b0c6e46744f28d430b3616ec36f89ef0c1e1d6428989a08b37522c361831710f90a763e184c31e8a10b432c83fd133e17242e588290dbe125c2bd81ad053a15ac2cd923d00960eb43c8459b8af60ff401e86f100aa0eb40f9859a853b0ff44cf81ad0b9215fc2e5829d11ca26ea2b0c561261d16468e291c32196469c2c886a50ec607ba4dbcf45276a20a24dac3a50fd5219e1cc8866933f17d4887498b8e2e0752472c72f0e5200e246cc9cb004921f682f85d8909307dc17c80390e523c0237cc26724690a768ce812b1a860ff40c68073053a0154838434d8f2a1d8214ecd43233a02f431b83fd031a01cc112805509ee1e2415a872f0e5200e424a80010ada02c629888d90a690146028829d034219840ea8977016202dc012834d00ce01c41d28848869b0ff402886f9053a068433081d50cb6070c1e181f3069a1f941a247cd8ab6157c6bd47918906439435686b31f311e2600194a8853b014437c866103aa0a74418472d89f225ca14ec6392a4a1c9c3968973128226d43b381310f2a1fd44bb865b031a0a7414a84990db2089402a87eb0f9a026237cc66100a2075438b897702b606ec0dc86f88e63056c035805501311be637c88308e2f02c44ea46f98c725494393872d12e625044da87950fea06343b38131044a015404c93e527d61b643f540518cc2075437c8051017a467438b873110611c5e02886610f1220c237cc9f300a11bc62fa85811e911b0e95a803d09cd176637c86ff00710f162ef85db1ac90eb621486f0867b271466f405180a205aa152c55b1b490a6615a823d0565032618b905e80a319840ea805107fa18e40d680b1016e01ac32d8673133e1b0c14e8073053203240e1429d8b96522c3eb87c705490a6605880b700d618e43fa865b031a126403981c3078a0a643eb898b0b710a6614a89c9136a246438b8791067906fe3ee85ca80a30a640d080510cc2075432d83fd031a0a744d6899f0d8621f400580490852099c1d682b503864fbc4d1872d0e4e00e424a88e5136e06fc3208d970bb2357a4cfc6390fea196c0c6801b0b02130c30787d709f61c9c48c487d8cc2075432d829907fa0a7408d81c3078a01440758945135a26dc2b581a10d861bcc4f1804905de0ad44ef923d0e5a1c9c4b985cb25221fac1c5887d11cb27446a0487d887222fc471843b1b2e17746af429da98621f40a04299834219840ea865b02ba05540ad81bb053a1b0c0058049075a099c14c43ad8c721fd41fe818d094e0ad418b87270afe424a14cc66103aa05540ad829d0d86278c0dc856b01420bbc00589450376057431c87f500a2196c0c6923d11ca522c18b84a7053224643f189bf0be6322c10883ad1abd23962dd850b806e183a14ec66103aa06e40dd815b02aa057431c87f500a2196c1fe818d0af2375c307805509da129c08a83170ed6171434189190b461c644cf845b005e455405087eb05de0e2c6c8855f0c2a142c47288df108e240421c843b1a6d046e4d693d905390146330811b00a220c24f9c18d0cc2075432d86370af227bc05e8dd7233a04b44f289f1a9861d5c37189e893df521c45749e98af207044b98477248527960ad81b900d6272e02a937480a3467405e81d500a21e2439849bb8cb626ea398c7610e62196c3eb89bb8986172495a93448f1346740ea8051135a1d8439880bd0c6e0ff40c6815d02aa06ec2fd86c3256a417c4f1946929461e243c884e7040b125401c40518ec21fd48ce86370cb606342bc8dd70c1e13dc27a806b00ae014424c8756823719840ea89bb02aa05740c682051bae056c02a81bb07fa06e403580b10132182c1eb83170d061dac32d81150236185431985790ad617142d1802f01420be46bd89c18d7a32424ddc11b0c2a185c10286430cc207544dd8cdb1a5a0f6c1c9840d086a22dc4ac88150f46530a4ddc2050af219840ea865b07fa279208dc661106219840ea811b02aa05740c682051bae056c02a81bb07fa06e403580b10132182c1eb83170d061dac32d811509da18cc2bc89190e3215ac2e285a308b600bc8aa80a10fd60bbc1c582f91396240448488df108e10e44dd850b1381272e249843b1af5046e33081d50cb6046c0e18429080a08142bc86430b921e8c40a896312b2238c249843b139627024f2c1410b9221f6396872712e5046e33081d5040a196c4f2811b0eae18cc2bc83fd031a01cc07380970c1e000c8a4933e8237375c31985790cb60ff40c680e101be) (ReplayFast.packedGroup 6 0x1f8c3ee86fb048e0acc05d84bc85670ac415688e507961dca05ac269044601440718661016a20b415984d5839e10fc9b142b385fe0e9c1f88069284602140fa902d04a60ab43979341077a073c32d926f056615e44dd426984460144071866109aa209c13487dd0e021bec3ae857f039e06e45fc426984d2073a0c8c191251d1356111805101c6198417f856d04a3028405ac0bb016a073c21f861a825704ac0e7422380a20bfc41680e307e2088c3808251048e1354a658feb0561135611182511c0e091c37d87010fc60144330882d01c60bfc1d3800107e238bc0e7843f0cb63c340e1815b284602142d4834b007618ec4d982b10933183c22bc70f0e650ea60e781b929850946330805101c620b41d3856f04461f8c38086fb04a21f740e781b923ee172a128c2ff00020fc40508e2f039e10fc2b9865b1e1a070c936825103e607d4442873d136603042d480932435088e028866101c6088a195c88d2686172a111c1cf05fe0e9c20f82230af2523419581b90eae530c039888d1bc63d8412c432b8cb6070c0ad82b304b23d8412942b38cb64d0493785c48447088c134829b80ce454a134c2ff07e20e9c20f81b90cb6063c739825900e2039c9378269052f171c9f789e28447107c32d82ff074e20b478681c302b604ac042803b03ea0ac49fc887920d504ae20f865b03863c3417f83a7105a39cc256825903ee22349a089ba81c701444168051104e1984071802912820e8c11180eb052e071405e919d1a8622bc074812b0f820a64100897300720acc2b6829b01410ace24c85d92a66172a14dc49900d2172a14bc7cd01c6226c6c280510052209c0e289c5172e27544e581430be1088e224805083d30acc35a82ac81c70634028882707e2088c0e280bd0c6e467421f8449088e04740718267145a0ab438c87290e5e07a4001829b12e60c0c08886f30af20a5c0af85e11346517ca3280cb250e212439f81430c1e1b5431e87eb0eea1684298855306564bc4a7981b30bca185c43a940f1b4d0cae22b85e50c2e2f545e08b9d231615341d488e911420caa22bc663120222844a687ff17aa2e7473283a906550a5e2fd922d2abd038e0288223088e112421f919d038a1984074829701c6375c096879105324eb403c93ee81c71f2c074919d08ae012401e80e30ada134e381825a88af04fc3c88ff8852f088c028882701d622bc0e280e9088e112421f919d0c6e02f40c683f10cc20a5c6eb812d0b360a6439d85ff27461cbc43780a10ada147c41e84970fc6139a1c1c55b066b176c6ca429780a2209c07588af052e1f1c3de897311ca4f7a14bc9ad24d203a433082950b96223414b856d09a6135412c42978a6214d4050804b09a2501a111c0510706107417d8267136e063441383f1088e0cd431984570f96268c0af89ab25b219a414b922b0ff6014a0afc22302be4eb222bc7cd0bf61cfc22b8645139a1064a288e6512c6185c30a887725c6340a4e6c6450f9a27a447f89cd0cc5115e5e98bb708ad17ee20e82fb04ce06341f8867d0a8a0ab415981ad045e0a6c2fd944f0fd50cd6330856b0f9a014419a87cb083a0bec13383f113ca4b0c37989ab266e057c0bc49ab84ce4cbc15682b30d6a1ccc386945e866b36143e68051104e26ac39f83350c8a198c47f89e9a3d64b8c01843359b0a115c19a49ab883a0bec13383f125b2151444192c313561bcc8a849e584ce17824f1c60726360f5a22bcf3f00610e0e22b8dd700a226dc413843f088e1f3407489c5172e27444e587cb13aa050c1c193ad052a172c1e5831124de125c4efc0250af602624eac6450cc623fc8f594f316aa035c65049d18c2e185464949cb8c8a198c47f91eb25c631bc2648c62938b1f344df87790c2e18546c749bf977e1af45e9445788ae176c65249b38afe4c6c82f803890df0054034806d0b961dbe4b9876f20bd12f604280691365115e4db84570abe363c5da8d8310de336222bcd85136e014441387791b0a12f45da833508ae24045cd8a5517a1038e05b80e3014126eea4c87ea8db722343ee86db29a2172a25ec4bd0cc623fc8f584b9178926de0e28050933f0f9c1f28b5293170c14090944892d3132c25f8ffc92b7102c17a8fd7097123662bc903a896731dc2598d4090ff176c69e44b3896634c243ec5f51dd11e460af815705311d7601c80eb115d1cee2bc85c500ee4dfa398d1df1e591bc632084ef0aaa152a308c2f51db116de41e887f04ed0706308865b031e2db45af8579107a27bc2cd85b703811a962bc948c8b371f1c4f4446384ce256a1dfc7dd27d50cd62ed8bc6865f0104917432d832242b2028c05129d10aae2ed8bc48533236405a802481931fdc13383be80a3014433080c90bf21f0c32c85790b8a01dc0c687f70c66183c6eb83fd10420aac24a832d025a015c02a857b09ee13e40e091490b460a64231432d87fa262c0d642ab8cb215e42e28077031a1fdc319860f0eba4f4c0968f511e8a058214ec6451bdd095e8fd87811ac503260288821019104c682a900f01de4242064c66103aa01443e1865907fa3d1426180c9053a1c5c0ae815b27a6522c2e293eb0bea06e439881ad037219842b68f45085a1fdc1fe818d284604c4024831720be0f5c13393ff0eb2528412b838b0096028417785311b0a347c2f991fb087222fc471843b1aba))) (q (ReplayFast.packedGroup 6 0x5ce1f0897a820f032c1e640c78c2e270a019c7cd0065030e63c806185e6304a019c02900c205cc0198211018e0bcc63c405f80be037435e80c28067018401980cb00521984180856b125a041c30a8d2a820f34cc3208a8d020d05ce030803301d2032c0148821041a538c39f80dd087623fc47383cd1a55037669a80dd18e90186014849f0cc200a4019806101961984180856b125a43d412b81730c2a27046c841738c8210ec0838909108e05ca12bcda504ae18546bd4257891a30d2030c0e90b5e203c3e193ff060215ac24f915d230e1b4449690f506ca01843da8943285650c2061c0c318f50846a908c7c841f475460440c398ea2f6c0618c7281bb349ca2a8c0c818f303435e8bda818719044cc409192821e6401c408989f2549a02fcd4f18fa305ca2a8d2e80bb369c61c90dd1afd00cea7490390cc200cc418820f0122178431c84010fea03ac32d818f094a15ac01483010f9a017c06187030126183c2bc831d09c2223402e849f018d017e3e68661006620c410780910c7210043fa80eb0cb606bc0c784a50ad600a418085af0ece084412b805f093e1c0c04080c709c2050423880570b3a13e439b405fa102460c823917b22ba0ea402f80890a8e0b1406e88d284af1b6c11b8d8109c21fac2d08944842319842b580290602083c3e680eb094a223426884d700ba127c063857908ce168a063d5090bb612ca02ed081230645748bb917f00ba1b34162869b018d024633088310cc215ac0148301014248f41da89448067196c0c7820f0cc215ac0148301101e1fdc41087c3085a4ffc414820d0e72084401981a91276069c01d80910342183c381851f0af216ec27093b7090500ce01483010cc215ac10887cd0cb612942d782570b8a15e4019849f10fd00ce823917b22ba0ea48c391810da6234446a924b11ea00cc3d991770ec6038c8c24257892a1d6438987150132020c03542118142196c0c781a91276183c2bc85bb09d2138c37f8f8e841f1984a7481d51aa619842b5802906020bac1078821080218e412b85e1010a004c00a8c1100d2186c3b387570b160c4c09f87952a3a091c1918210893f0bd417b8be6842303ac8bd918322ee45fc255821084af083c17586610ad600a418080a104ae0ed60d0867284af19842b58301014218e420088211aa60c7419180eb23063fc4108420f85d6196c0c78d530cc215ac014830110621f0c2168829041a095c9659423007600fc02082b70b8a17d42bc8323035a36141fc820e8647347c2ef9218841f1ce43429047216646048bb820f0a120c8c5ff8c2b0fc2302a12bc66110621f0c01483011aa615ac05081a1035224ec0d380910a3e0c6444d91d11a3e0ed43db921904ae42cc24f918685d719840148301111a17ec41882eb0bc2509a175c6390cc215ac01480a118224a0c9488745123254943f282ea8bf720a410685f182b64f4a112c2250ecd178601d89d68b4b2cac4cf8bec8b171f7c2e5456f84a644ec12c454d8fbe1722170c6591ea21f44170451f93c60cf226ac15d0fa225aa25ec94d2796265a22ac57b0342514a20fc7c70dd10abe4428ddb055d0f3632092b087534574991917a8707202c393909285c30b841c2437382fa3f0a19ec7f711150cae355891485ff420c8b880f51fed0bee2bc82ff05f60212189d22f26de203217fc041007a169217dc06900da4bea159c15712450a6e3eb85a684434db42b98220852f07dc12a400d803600349ec861a8443473c0b041c18ff2239446541798b1e3f0a071c0412a6902ee98b85c480e301c403382588053038c3308029039d02d600184ac8053014405d822102f2111c06580e3105a02d40e0841d05f600a4133882707e21c0c14b807b0106078415f84c324761f5c3e388e5107a28b404d83830206215c48186630876190c19e429791ee099c12c825b05c2086c0fa858b115e48ec01c41798176088406f805105f6099c41680e307e205e4a4e8a2d03d20ab4399870d045a19f20bcc2210176014405a826701c2037c330856b0f9a111c0dc841d07e21c0c91e84ad00064a9c0c881788443196c0c7805101761074014882707e24b643348f0d03861b840aa922d04421d52128c9bf172d04ae99d817f079902ee02883a7016a20b407183f10cc204ac05d825101020a5c3e5841b06e61bac9d68313075208b44d842978cc201444168251010602041f882ff074e02ec381832b04a607cc0fb845501d24f6432d841f00aa1dbc4f185c884a30bfc1d380bb0e0639cc12c825b00e207dc19587cb08361bac18983a90f4104ae05a870300a20bfc1d3882d01c60fc433082510256020404182971b0208b4936832b0fd61a0c33b8681203a0a649fe810f04ee1e8214bc051016a1984071812b0106020417f82510e060e9c129800303e607dc22a81cf07e2196c20f81c302aa1dbc02a92250fd509a633b906a82570bfc1288703074e0964446812a84a33c340e7412b8e06139c274856b08d604aa111c60913c504560bb8fd0817706e40e740b580a2038c1f8866105fe02d4014841d022a02ea110c3170f7104561338e2f039e196c0dc8221052d02ee334821904ce17841d3841d00520bfc000882d07e238bc0e784d507ae278c32d811502aa0c5c3b585c50cf61a243f59293047608bc1288f04816b09a414d82690446014417f83f1016a) (q (ReplayFast.packedGroup 6 0x8962058806808b01140038d2a83c7196c21485790c6647bc2e285a309861cec0999155067207843f5826d28b10526330804503a9025602294e880bf0e4465d4045808a001c0e2802918522d74a398d7a808b011441380071b2101160198007057200a45da8c291552190c3e685ab105a363a003c55f008a00cc0038821104e017c04a81490196007c21e80ab05ee078c42c414980be0f7430a86611e1a075c0ca82f721ba233c1438da2812b2e8439f8821104e00a404a80cb186a190415e8466812b00a43308f0d03ae30d432084671212211c1cd405f8052304c05580951a9501162af805f000e1854022814909ae0f7417b8d1b080e4b743208da48293185478680cb09ae0bdc05581051b4a215c440404580be1854486835500be185432186631212211c222890110ca544439f8029000e00cc9c38b290736233c8ea82ef22ae2fdc1d287950292011406f8224873700c45528c4e86ab017c0038615006605741cd83dd06a90e6e30a86430cc6242442384450052219c5fb43558c86548c33187a31212211c519838b28c9017e3e6800706aa07146a6800700be0d541cd80ab0926240446f8007038a10046998e470e32050443f439b838a00a4609435580be198441681d683670ea416d8aa280bf017c3308831038a001a02fc05f015602545be94710c86370a02fc0290366017c59186af182d06ce2818029189e1abc594414988520ba4a3d83cb1d6e186a00fc15d003d05161cd8354815b0f745dd83b3015901962bf8ea6800f34ec0038555000e2f4c01486150c86198c4848847028a2e9c0328b8a828b00a430a86430cc624044a6882d0799001e3e68145006600a430a8645000e198a0a2c0330cc2075430a86450cc600a46cc84b28207085c4e782e704de0e1c3e98754800f0ae42af86451206215c48088df11fe239c8f586151b4a2c4c62884ef1eaa035c80b86f101560ecc0d981030d96143c4258149028a01f437a8927000d15562aa8bbe8a8f0e64889411b8732046a259c8ff120247ac43292e30965147e19680248a2b1c846e144d5838a2f52056cddf015a4aaa252c4170fe25362019c03309aa129441689d0894b129426a80330a2a209c64a4515894a135428f85150065147e252802909aa2f7c5999473191914560e28b910992323226ac4d50c2e129401985150c2e1af44168d7c89ab129401987cd09aa209c6c844d5882e13547324515904e20b46c944d58e9635ea252c7cd094a135428a80ab1966025630a80948a2b13540148be689ab129401984d5104e140ca2a8dc28a07209c26bc02918a1135601486150c86198c480894d0ef20f3426a945528e207145be44d5989e1abc0e28b28897b19043218bc2879b2f4447e8b8a857b23fc47383cc8577177c6af41ab857606ac84082bd20f512ce4678ddf180912ae2ed8db0894b20b4019449f96ca2cec3a58b7e8577460c8b482bb211d12461ee83e11855123602a89de89070e4c346443d85ee10f2233c6151bed030e24f80c2879b15541e6446187ca262a19fc33f0f11117e30089d2876b1ff447543a988361cd2191c02913390c862689434863b108c40f419988460662189c6b706410b161f6849083630e340d8429387ba0a4a148c3df0ded083e205856482370fdc1484107897e1452019c7cd00650376230845f107500ce0199038812b266447e87210bd6415a02fd4e31a5a353c5a98c150c863a4a02ec391003101460918c0e8067017c019805d012a014464a8c9313a2103432186631212211c32f8aa518ae219c6304051881201446bf8d7d018e190c30b82ef05e2198c612890112122534423949527ee197c38c8775128e335a028c64100a2037433186171856261c6c940dd91fe24244ac88471b920184616409580ba017c01980951926274464686410cc624244238aa518c213542ed8c8e812b017402f803300a235ec32080dd0c2e0f8404a40dd8c82102432d8c2b07ba0bc403092dd116e1f0c10685e51b0a239c39f8579285e152204ac40925ba0bc4614405d80be00cc028810700ba02545f08ca1193e190c4cc40958c2a19046fb8909108e02541f08999154a2fac5ec840d2a46197c21a842502ba1e8c7888bd6812b32dc107840d0cbe219c62e405d8c2a037404a83130cc6190c02e40959b4e025461b410780a200cc02f811b020e2f8486e8c9e820f18543208df711fe24244738847020e083c4cc82c4841f2fa463683dd2821046e028803300be083c6d185db0236437461743139212211c796420f8c2a19041078df707c20f7447f890911ce211c08382f523aa301a175c3f709790b165528bd8841f102430a86411bee4b7447f890905e2239c4238107086a0e44602405f80be083c6488d910d7a35ea107c20f0c2a014402f8033196a24345f3420f8c2a014402f803301ba369432186631212211c0308c3481bb102430a864112fe37dc48488470cbe01845fd82f510ce083a030c40900c102561ee82f12a350186178889080bf0254a7440338066018401480dc806700cc028806100bd00ce320806129c6198c47f88e70066041c695411b89aa00ca083c65b1ea23c3439f810680c353a402880950cc203ac2b58d3318f20c04162806123050256200865b031e00a40198f5109aa3c347988095268e3b6c08d8766858b1d2c6a642578246330a108c3dd0a05) (ReplayFast.packedGroup 6 0x25dc6a181e1164e186a1b0c67b0cee1f52131c5d5133a1abc13181db00c219840e788271136176c1b046af80c219840e7869b91360aaa348c6170c2636ba227c5db1b5d0d866ca80ed1b61076e62d806104c6209c5cb85db0bbe1754022882d0d2232cc1f7866106c232d434d81db089e0ea459d469b8bb6177c3bd8871194a1e6c31782c5107a2cc2348c82d0cc217542ed836111363292346c6170c26329a131d03900c3098c62d806104c601140e2882d0d2200a434646918cc217542ef85db06c22cec30c8691087632942288c7e8d232404432947517cd1a362ea8caa80c3098c0308c788cd3087c458430d8ee20c5a131c30d00c2098c31dc8271989185639f820c84c70c3413145e783f653c21a9c9391c36026c4cd430d861a209c1a945378196186a1a9c3530619136e2d78d3886a7175433081d7074a208432e842d06c20c8c31d80070c2a08344bb87c30602030c6a1863727fe179c1a9815b110601ac226937504e213dc3ac85350a6e52842b684db04b118ee33083610c2a00c231ac74b1a650fee3d78cee869b37245b2430d861a01841a68d4d0d7a34ca1a6c1c5069a1af45b2434d838a2dfa186c06107f60114186874d0d7a0d344168c16861b186421d8901129a219435e874d06190fee022863b0bb617546ca863507f6063c147899c8c7719842ed85d50bbe0d846ca8da30b6e356a186cc511b860fb449c8983100624cc402429f88f211dc14f415382a60c3230ac397130118062be812f282d17fe2ad8c9c8bf72cf45f49473193d15de2ad8cdc86bf156c5b2420b80764d5a0b5cb8112e22d9a09ac79b026a15da030c061008a05ac410820b18b6098e1318cec841718d4212839906160fec3ca9525068e1cac392809f256e08bc3f5416b82d60184330820b19d501860b5806119d6316c131882119d9098e35e8cdc80c3098c1fd842f031e011431a834d1042030c03085d503d6196c2ed89751949018603088bf11c610bc1018635031e196c4ba835e80c347540308c0486bf0a346d8861308763692146c6bd0669098e65981d91b86175421781eb041a1cfc4be8da283b31af46d1416b82d607641318c5a83b3102402284fd0ffa198417a8f2d0f02216c45b88b9117e256444c889311c617540ec83610646219c786865b17ee33b406584d70e7e4d7a131c7fd0cc2082e43385d506c1077638388b282d7185c0b588cf18d6477404a8c0482d717ec30b87fd085e198455285d5117e0d8419188e30602030c0b5880f27fe1f0c0ee843b1939077655284070722397430b86bf0d3e175445c83e10fde0e94784915b22e62074105835f0ec620e4131893c82d710bc3fe816a83b731942288c5e83b31a7c1f086170c86205ca8f86630bb61d243a187630f0e24c449a8833124207740ed81d90e4648e417880f3051917ee30b85fb18aa3cb445f88e3087632f22fdc40707c2185c62d82f5072210cc45f88e3087633722f6c65917421f0c3a9873b001d150631285408bd70c141f188b90bd6228496345eb8fde22dc45c88ad129a2c222f3d3b90cee48ca2f1c71925ed159e29992bd08ee213a22cc4591171100e20183d688cf159c4b484668acf12ec26284c71ffd159680484b52005157e025847e8aab043c98f40218042425c0ba8fbc886342540ba8fba80a71c4c02940db8ca2036a194c4b300710a3e32d897484fb1bec01c419b880e0f7421888b9030a048418288a110ca066c0cb83250652179c145827d051d151e49887848a070e44281450f916e17b4a704503881a230226bc4272749077e0ee81df115912ce2118217073e027c98c449b8c4e169a1acc3ed06b10cee19d849a89273c340ae8ff48923188c1b74467a34e1304804433b867610f2109c8c5042510f636f926f05cd10d60c683fd0191078e1fb81e2881f198441381d683df1a9c0f743d58c2e52521d9c44924e50ea61cc856683330fdc0c7842507320c2ca0a8d15068e417c100833f013e0662085c10b11dd0e6e39f869086ab102432f4327829e103a15ec2f519690a1e3d1831d17cd080e2ea81ea83c707cc37c4199931e3a120a4c5d11a79046e4b082bf13c904260c8813e812b1754191405f8baa2672022c5d5000e2672019c1d107aa046a003c095000e00cc022802900be19644108ba10f86124439f87cd073600c41c88407108a22fc47181090bca36140a48579285d05262488435116e22fc47388e30212178c30b85491af9042633186411af5017e0148045012a001c1cd805f0406100431c87f5031a15e444d87930ce6050414385a329221cdc387859d0cb60af40cc405f800e00a402284910736017c6c281090292176c6c3414986aa0e445ff8cff0ab6243202fc149000e01141cd805f021310342038d0480bf001c022839b012a226c02f8029092210d445f88e30212364c4b88d7e8213011400380951136017c0148491086a22fc47188bd10ae22e44a688a1116e256401987f10c86547c40b87a30e7e078c3ba87691a0630ac66d8d7d060a0b7417b855b08760c9c2f4817b107209f4084439b8066007c0a44355886a22fc47187e6857b00c41418bb48407176c6c1419983322ee46828645100d017e1c9805e833310342058bb882af1f2c211818d07f20e640cc830b1282151c0af87b90072055c0f694bb040600941a3826d067d0a1e1ee83db17e1))))) (q (q (q (ReplayFast.packedGroup 6 0x5e0d180170d7a190c00e806104a20ca42ed8d95105a076430b8663001e2d92194c8ff1202256443283d10699094600e81c50347005c35e801d00c2068c5b2801d002e1af42ed8d95000e0ca402241a3882e18641e8867110c618d40d14017803a0184003804504a21ff42ed83e7002e175419182c1078a10541e885b710ca24042ef89711abd105630b87fd000e01140b58b67165a240448180d905e6253442b899510061d7c5ad43c5800e0f145b74017803a071400b440f800e36c21eac32307a909461288016854b001c15243d598a651cc6d340178cc2075c00b8007008a0074194c6610baa07ac14ec831080206ca146c0071a99005e00e8061000e36c43098d4d1b4a0f6c00b4251800e20b46e140178c82102417a801683b716dc63f401d800e0944058801d051a2854194832317ce076c65985ff0b09076e0ed8c9d0d2a0a72194c3291966185c2648c9c8653076c443829d905a31e2146c01d000e32d200ec29d003a185c35e829f1b45007625c829d0d7a21c44a680450ef2154c14685d5003a15dc6d1856107ce17ba00ec991003a158214ec00719da0a7430b8dc30b5620b46a6429d882a001c14e8da4853f198440940078162103c003882119d60f8430b829f07aa2fdc17b84f3173615dc66e864108764b744808909080e2534423876908721dd41c58601032a233c25987c50ea61d4419487010fd513ce0038ceb0c2e13ca1eac8270cc2075c191863f000e20846758617081e0a7c2bb8663120225341ea80450e32268227bcba10ea206343fb827309ee17b2279d4db19b9103e003863a853f001c0308d3a800f001c207400f89e61582003c0951a761974003818d104e1fdc00780450726176c2f885d5053d17c605c8439117e238c29bc9711b290a7e0f5857904e613dc14f400f9a7619740c688270fee011429b85d5001d14de410844e840710ec6d1400f83d61f0c139820d0e7613d427b93eb0dbe003a082c2f71715001e0c687f71a76197408287c3041a001c10182730bf213dc9f588510be1080e413887e820b209c10140b985ee30f2059c09b017202cc29b8104853f063c32c87f704e60a7caa8925f023a1dd44a84601816233745a2947317ed17ce786815d088e0b8213dd4e71815018e06b806304f517665d988351ab916ae1ed839312b5095e12b85898242049c5a744b38cba135a189c51706250e863d783a0884f0e7c21344638cf612ca186c18f08c501963de80648233046418645858ca216aa1c1c7f507051476361813e83df00d40f743538aa6198c4808865129a0d4c1ac44f38aa61a1c3e644bd8d0a0ada0fec31703f912b62c4885c89571c243a784f31255109e21587c51d8d0fbea28873f06b50cde19b9382859f0b3c5714389884e0e220f2c7d703ca3d121f4c6e328390f3688485b323790f1662094731b2d0ef61a68b3a8743257c60e43498eea1baa19ec3cd17690cde8f68852866711340d642db8bb21faa167c7f110390a762ad80d705390a8e32284bc8427532417640b1816240e402f8213059e0a8c413889b0d22176c25584c91b290b3e10980b1059e17545e442cf81621a6a151c82d0cc202c40ea428fa7d614c2131d1d70ea9084e0588ec081eb416c07a90b083db084c46286d7118502c602280b10632098c0f6805f0f3610a40c7865b08a2180400081e105b609ca0f6c79b11f506ce318818f051d05a610d86fb04b102c60588044816b0b9c17186d503e102c618c82630cc202c40d980b5089205a40eb41b3904e235c0eb81b91a86161205ac0b5038a05a640c8795106102d61cc830b031e10a40eb83ef0f7207b41a483471a2a4b9c00181b3074102c618c82630162198422480b481630c6413186610162209c05ac1d70d5e017a058c5d50cc20c64131899d0d5e075c1d183ef0cb602d400080b10f8e1f740b480e10372331c2b685c7054617d4302808527d21b320b4c0b501621f743eb831904c62674357866103ae20b45b683a308524d8c0ad856f02d2341c25641698632098c2149363118e1f1c4a0866103f6051c116897303e21c44956873f0ada15842f983c50bb63cfc67a40b18cc20c64131899d0d5e075c1d180b101c206e42e5926f252215ba058c0010cc20c64131899d0d5e075c1d189410cb60c8c214818f26c6056c0b487eb0df61c040f8803905c60ba427a822f27a615b41a585c5273617d40584169905a0e8c1f789410f321f8c369856f043602440f881fd255a0ccc9e984ad0b8a02149f48041268902d6330831904c6267435781d707460fbc214818f0e0605a406f80e1016a020c0f082cf09861ee43eb939112e505a6381899d0cc20c6413186af03ae0e8c32d8429031e4d8c0aa81690fae170c2de83370106186c09d826d27aa0d2a19bc4ad09ce13a4001851d066d05a64ce831904c610a438186af0cc2075c4168b6d07460fbc4a0832321ae1fac3ba833d0106186c365947b01361cfc2ed86b516d60ef4431886d12b2255c0b488f1082634621dec3e9127230fa19ec429031e12b419e800324fe07f2137c26f05d10e861cb8d5883f307e462683bc867b086c37e8258816b0e841f780b505450a7e2bc818f0c5e0cf427a829e85b713dc30d42a381c2037c214818f04b6096416d81f905451b4e3888c3a8d9b010429846cb84da4dd235acb7f18a251cc6d246af8852) (ReplayFast.packedGroup 6 0x74e00381d28667001c927432b800e2bfa194c0071b790c8e0038cf685ff001c6b342fd800e36d216cc007175d0b1e0038bcc858b001c69042bb800e351a159c00719d10ac60038c488557001c5ab42a7800e367a152c007195d0a8e0038d8a853f001c5bb429d800e36aa149c0071a250a360038dbe8503001c6b74251800e35c20fac007199d067e003882f19d1046e003819f19da1064674811b19ca276443b8963105620bc6e38ceb198a1e8c0fa411b800e067c6768ce9039633144158ceb07c20a0c66087cb023607d60cf8ced07c20a0c660868b18b647ac43b88b712c6541c3f6945105de0e2c1cd419f800e2094674411ba7063372038c28519c10166328840b0722052c14192e307561eea00bd2b905f2046c00b820307760be44f28217073e1c0c0388379057e067a00bc11b25720be410183fd0776099c90589e5042e108c0fa8251065611fc213839f057e515c9f980170fb21cf42d4826705f2482c1408da90bae0162140c5dd00b1094617c81f504ce108c12893370109094610b839f04b107d64f292b902360be410183bb03ea0ac410b826924ea09444bc838884a3002c00493da833f085c9a98423002e4b1202cc19f25e20162102c66b0c1d046e102811b073e0be44f2932f00de01c43ee8e7c840b279410282a705f2085ca6589e0840b0be495c89e5042e099c047857323fe4cd4a4e823503ea4b3435582548407099c451921c83b71e7c185839703f6179c1a583d9072905ae2e394470b91043635592cc82071fe43fd803881c352b45aa40c7880e0e3403040b99fde45c407e904481670bfc07c81011f6501561fe80550af60ab2058c0071cdd028e17c8db6812b1efc435406187ce10cc56285e90bd5017e17b872101560a4c47e4045800e028a014c74b1b45005e3e58ec6801f18d463c40078162001c02f8029001e190c00b8095008a2fdc4b680c719a100a6003802919d5005e00380171689017e0038060801f02cc003c029000e011402f80b90baa0b0430c864301c218bc1628901001e198a070d07d07a221944808536818f18bc30c846b06a61a1a05cc61907a22194480820280bf011400386430052017c1f385d50582005c2ed80b9018e177c5ac40c78c2e005c41e877506be496440140b9802e2daa02fc01716f9001e0148017000e011402f80b920fa175419182c1078a16dca759473057502e600385d507a9017e0228017000e54045c085d50bbe185c1f382c116b620f43ba94fd02d500a641694e9002f005c022805f034600a405880b90baa177c4ce865b19a209dc3b6885102660eb205cc029016201862ed8ce080bf017c01480b101722e6c30b80290162018205cc029016202ce0038cec80c3132466e405f805202c414f8cea805302cc0818061008a005c02f802901c2190c22288b7117e2564471943d0f4602e408681a30bbe076c2b08d732432031a0edc65b10a24dfa0d1c0df164d0436321810d0cc6185c5e840e180be00a40038061072602e46e18c511b4a0bdca8c89708173017c0598045080206cc7118060816701840d18445117e238c2ed80b30a6e36ba059c1a30c86018422285db00be00a405c839307b62ce445b8959287a1b2445e8857117222840588045002e19843fe94b10852038456c80311b2a0c143d3855b0e8202cc3b3811d05ba0c9435388330a8d068e2ed840e82072414030c0610206190c02281a30c2e0f9c2ea85df133a07140ed82ab021a198c480894d10061dd441e8bb083b71754022899d0bbe068c1f38617020613240ed82510062356c1c783050409094608182510345076e03085d5008a26740d183e70c2e0fcc0818643002e09440ed88ff1296198c40188050aa620042b042518c2e132419a41a380c2040c02281a30baa177c4ce8323038a0a04018838f060a20b45e88c4f04a235ca102c2050ef50a0600b882d1b322f42128c77b07c60816163815e83b725648f58637113a2d54a288dc70196050c39f87a3164e17f402b82b30665068e030882d089d057e13b944b10790186330800700c21ff4418406180c221fc6a58045080240e40af81b31339057e08188ed006101860af8d4b008a005c200848f0f3a40e40a08725013e01820afc0b1008a005c81c84db133a352c070cf0d01c2057431b86610f9652349f784c3052a15fc2268767256a4d14298872b0e4a08142b64103851a040c1f385db0c2e001c02285d5076a071420782a50546198c480894d10061dd441e85df1ae9040e1468007020620b468e84d5060a0e3c00380450c6e1dec2ed88711b6622842ef8d770baa11ac191899d28fa314c41e811d07c61b12081c007008a005c416839d0baa0c8c4ce81c50f96057c2ed8db3000e198417e8523020648ac9199287265e4e8a030c39f057e0b64a32401d857e0b4200bc01d00c2005c022828103460a742ea83d106460b0443285fb1202176c2ef897103b6094214ec01705022cea0d1c82d03450a0600e81c5034700740308281053a111445c886507a2068c45b895907790a760d18017003a018463a8b2f0c320f44432890108750a060d18017003a018400385d518fa32b459f86190ce255040ae85db0f96530c6544251802e1a3421d8c9683b307dc04f41a3834617540038045003a198419181eb01860a7400b85ff003a01846528613050231e20d1c007196a)) (q (ReplayFast.packedGroup 6 0x54c0bf80f502ea01fc140829f008a01c409083e503ae0ecc0a280fb233503d6022873d03ae11240e781b901e9054e0e78015053e0e7c0a981d702fe01fc140807b008a01c40908449037203d4224804909a5054e00a829f03ae01fc140804500e20bf4217814512ba219449781ae828b054c3d18827051a19240a28815082e0a920a9c42f024206bc1a49204802b0a7c022807102420bf400a8393057608040d7829d104e0d7c90285d3061e0a343ba895d0c92074c0a982fd073e175c140808308e61bac38185a91226383a0e9c827051a19240c7882d083601140a9873d0bae16a4140846b08e21bac0e9809f06ee0f420a9c14501cf0a946e482a6802b0a7c17e804500e21744090839f03ae11240e783f702a60054009801b0272039c42f8865125e076a073c2fd073e06042da85b3218e42fc3e4925a802b0a7c0228071073e04842e883f7042a076400a8311184e0a9415380e701b220a400380eb2109076609c8025010201b415384870501064610a89db0049054e1cf829f008a01c409082fd0ba2075c22483f7039e110421f8fef1bea3efc39e813900360054188819102a6309c152827d04d61f740ec825a87ef009c2078fef1f7e012c02480431fe63f8c1fb8fa4881f009c01d803d007e010481490b1214a42f41fbc0a90d5211a489f43f388163d5415343d989de155c286405384da51ec04c82e3245648b402943d5887a50fa1e8c3f120bd0d7e14f828d058e01c417e862506bd0f161e2817b02e23e821e2d02302ea3e7a1cec3bd124909ee061839c809f013c84b8177216102ae055827b014e2d3212bc2570b122d021dec8230096552a16bc07102420b5a1ddcfdb02e23f121dad3e922710ea61fe8f78873b0c0401040ab815202ac594439b82ce4b2c27f8eaa872f102412f845904210e5687e81751fed0e361c684c7098a12bc802438d8aca132c25b91b6801f003c6a643898d6e18aa151c34f1a5620bc151434f871232441a78b5d054620ac6c7838d1b221a2c928438985460d3c5ae9251071a36441c48d89110e054403889111a010e3641282a287130a8c1c4834f16ba0a8c928838d0af20a8c329834f16ba226c41580711b1e0e4c24087ec871b360c151834f16ba0e346c783e1104a0ec46c88071072a34041419250872b0d3c5ae886702ae2ed43458c90871b20ac151434f85460d3c4158d8e869f0a8c1a7807106d20e264128d90869f065421781cd0712219445c834f10ce112c6804389869e0a8c4c19377023a08746c1434f9b120a8c412882b1b22363c20683690c4a0d3c03884a305de0bd46148c9107ee00cc27294af1a010d3e1b48071081a18942518c2907ee36241ef843728b622e43d783a91a010b5e038812716d50b4e206937c850f15e42c0813e843b1e6caa54201a0fa06be0d782bb03b720b419441af905e20ac6a54153842a3fe4012411b872e0c2c212818f07ee066482f82010f1a027c33482d6816b08ec05a408b988a022c5c5811b056206bc6098287038e2ca44128c511056313c1f0840d0c92054c61e937710c621944ac88b9287a10dc3d1831d0185054e1cc830b190a0ac44158c4f038e2ca431281af18262094628840d0f36054c1a7802503b60874a1e88170f461cfc18e808901860b4a10ec2b1035e304c4128c5107c210344ae896510ca211c4668939086e30a404d80c3057e1b2a0edc79b073208743d1809f287a451c0ed42878562071c15881af182601c44128c5116520da41c641af83920ac208dc08b17160ac41c482b101162e2c08d81c91825046e08d88651172112c602411b85620e344c1811b024201c208dc983023a31146f38c29024630f43cd8eab0bae307a045cc450562061c325811b16520a1c60983df08160534a9781af10e221dc0388865129a258c4159377189e30f43f78625275624e4313879b023a169c2b8885d01160894602408b81160ac44158c4f0816192c4f6882506160e64628831b102a205c4788e1b17ce1e943d587090d3e140407688f2850f20bc158411b8562046c0e58c128237311432582b10816276443b8963104a20ac4438c51189e046c0a888150d160a1c0184389838e2ca20d7cb29035e30f4415907d189d06be5948121035e31144128c51083219441c493ab071b20ac62743898286052c3bf87cb180906be0d7882518a106be0a6864b035e2ca4090841927561a5c627435f883255221a9c1190c1d06c60a5866f0a1e06c21a6c6770e0905be882919302de432a1a2c34502fe05f47dc43459fa605ec84c4263a4ea098a179cc510a2a3642159c3cf00060d1213ec2f3056108763f589490e0209f20fcc1f904e200920cfc64f036901c61598071105633aa038c2b3033e2e6c0e48cc50566067c5cd80711982071c5a2834d154a087445c407185662094676835300e2316c6e48cdc86a70acc0cf8b9b038e2d140e48cc5069a257410ec66d043901c6159882519da067c5cd81c9198a10340e38b450c4a128c5fb807119ca1924a1b8816869b338403885d119c9087615986270c4a21944a683592a1a4e1c70d8605013631a466c407185662094159819f173601c40e38b4480e30fb4676819f17360acc0e48cc5081a01c4660948d0af233849bb88651172184400f8c5a80e30acc1c8844b055201c445c419f833e046c2904007800e087219ac0071a2d) (q (ReplayFast.packedGroup 6 0x2d62046c1c50119029e11b805f00ae08e41b88075040e0e2c5b886e70dca0e3402c865b0b8a15e4223807c811b0724155407d800e071c6918b5900fa0aa46b0407d880e103467e405982860e2c0b081170b8a18f432982d904a20c8c19a92e310e622a41b3830503ea0e8c02c82c480cb49bc1c6406186460b1444a81f480af24fc02b805f904a001a02bc239046e13a402b8371040e050c1c5805f047208dc274805706e2081c0a1838b0d8233e41d08d7480bf0bfc19183a104a1015e11c82370719007e3b187070f5a24da00ad215068900363d78c4307560b4a003c007085e06bc3f7801f00ae0ac400a8293001a0b1c2088187000e0c14030948510e250ec02f40618fde007c02b82b107c60054149800d058e052c2088187000e0e3c18282a508921074413828d09162d5439f887110e622a41b3910d1071015e003805700bf209c1464057802a0a4c00682c7029610440c38007085e007c1c783050fe2122c5aa873f10e221cc0d788a907ce0d9c41c8207058619f4152400d801a209c003400d802a0a4c146801f000e071414f8185054e00341528dc912ba219445084a508c20ac43ba801f125e38cc194862300ad0036146801f002a0a4c153864d0826001c0e2829f07ca048400687a3102a257443288a1125e21ec0cb846106520a8c053877507ea0ccc494400d801a0a3202bc76105450036003801f002a0a4c47682fd08920a9c326865b08261fc40e2829f07ca04840c2842f071e0c140d78201125e18942e9829d10c6122438c8959115a09fc39d84c3102e0974158873f22b20fc411a4007803e0aec00a8293080e197c45b91eb000e0fcc1634007802a0a4c00f82bb001a0ac417b838f03360a7c02b84010c72101c32f88b91142001c15283db06320cac410828d11da0bf432d82a70c9a2ce416987410f46017c14e812705ba17743ba878305021bb448c870309861fac03081ad216a3e04296824a80c31c0c48c813f0a3a4ad42f08495247a15ac28980ae80bf100431c87f50852063c0a08673036615e43a29491123604b403281fc80af0054149801f0576003415882f7071e066c14f8407000e0a94194883100be0184377865d05461dd414e84f705fa015c75585d70501015e418865d002a0a4c00f82bb001a0ac417b838f03360a7c00382a50652017c15186ef053a13dc17e81a3026604b402b85d7075a2e5403b82810e0611ac273400d800e0a940c782bb003e005414984070cbe22ec43088b7114a239c1c78319001a0bf40a788ed06620a343d187f70cba20847a282a706521cfc32383630dde0a7c14e83fd0c6610d408c889f0c1e06b4276811d0b6206042a880f70a91003600382a5002a0a4c15d8407003e196c006807d06520d8c377820d0f860a7c14e896b07fa13dc38b82f9040501f6410800d854e0aec00f80150526101c32f88b91142001c15283db071e0c6414688310c9a0c3459c82d30e7e1e8c006829f0a7201f448c84c30ed501f6133842907fe088c32d818f0706037c933400d880e0e3c29f846112aa0a8a003c01f05760f6c00a8293071e0ae403e82c7001a0a341538007134d01f600f801505260bd40d8400d85760bd415d807d011a0a9c216818f0fee0ae400f80d9001a0d5445b8899041a0ae400a8293080e007c18c873f25520b3418b825d094e0f5c19483fd0161023613a801f07b600541498407071e0c1419582fd029e0d5442a8895116e22e445d88bf0f521ec447388a1129a218441083290a82174414f829d07fa18cc07382a30c42149c35f869f0e360ebc42080f5023a047c09281ad114e026c13084f1019e023207ac32509620602073c01f0ba20a743d18f450e7e0054149814f071e467408e82a70b62060432380d90a9e154403f85530bca17bc14040b18a820a7a03ec2bb002a0a4c00f82b105e206c416380e7085a1974058825f05720f6c203838f060a0cac10888b71132229407a82fd029e0c9c1b387a30f6208247a288210e7e0ca49af87ef072e1bbc03080cb22621c7414e8775075e070c0c4818b107e0e6c180807d1bd503d645b889905760054149801f05620bc40d882c701ce101c153861501b24d7a073c2bb002a0a4c00f82f104be0ae41ed838f051a084445b8007059102c615882a301620a3415d82f104be529c15340b185460aec00a8293003e0ac41c7817310420ca200fc04500e1005600a81d5104e0a3400a82c701ea209c1468015058e36641524015803e209c00f882105760054152804500e2102400f832909660ec41b1873f053a0a7c1cf801501620a94022807106aa22dc44c801f0f8a124c4ce88bd10ae239c1c982a70c8e03644ca8dcb131a0b2c140834f0562081c6eb83850eda4a540ac8298802b0e7c00f801502ba0b847864015808a01c400f801505760e4c32e839f05fa20843e284d706521d441d882a7053a07944a482db050215b4854855924d500560e285f30029007e0738145003e00520a2c2a501ce0a7c1468425008a01c41cf8121002a3c340068f3103ae0a9c0758007027210bc6e490c312ba0c3c0d740e7851a011403881c50576103432f88b712b2039c0e28145003e07aa0a2c39f008a0a340e282bb00e20f6c1c9840d0cbe22dc4ac8649167250f439f87a3042e10941c2838103720db207ac0ed054d005617e829f073e01140388121002a) (ReplayFast.packedGroup 6 0x131c02e41a18bae01720cec4b700b9066e25a805c833312bc02e4197895201720c8c4cb00b9062e262805c831310940c8417f8052370a0b9c68908c505862de81fe82bb0f041594045905601120acc103046501968668065205504ae25d805c824b34f40388d4b20fa2d4208ac145072902ee9bf8579017503ee2ee805c81431ef44e4409f8b6616c487d407fa1e616d48be407980f2043c05980770cda13ac0258025013e4b9c88f862d038e4d4404a865300fe1faa04fc079016601dc087866d09d6012c012809f0b4202843f540b38cda047a050c00b00261cf40e38094813f01e495d866d25a6047a03cc82f021e00f403480250326209403c844302720e943cd92bb012a195c1bd866d0372027c27f882312821f1c2388103007213e42ce409f80d20e9495d80950f36043c01e80250326219c185819906fa028411f83011dfa0d1c17683c12456064c04f84f90b3a1632050c37d074a043c9ad81fb067e07e404f4095821e05843e5935080f3043c03c839f012901e60878079012b071ca5b407980f21f2c0e3894e80f3071c3f5862d00d2043c01e802503264d4432980a1027e0a1c04a831f0f2e125408180790071028603493510ca61fac316810f007a009441783f902ae0d0c03f93eb08be0284129830101d21232050c193043e0dd4138809080ff1e640c984950b760244081807989f2183a02dc07f00b900be0b98158805b1b9c03c81e6802b49bc266822b0dce00bc114822f0142005401692150166016c095402d802a028404d926f099a08ac373802f04520e5407d802d1fdd03ee080817521e10056050926f099a08ac373802f045208bc00a814502fa05fc02d8fc2802b028493784cd04561b9c0178229045e00540be817702fe057402d8115017303e47d7405b83424e6c02d846b1ce6031200ac015014349bc266822b0dce00bc1148079014202e492d8125028a045407f81010dce00bc93784cd045608a405c80fb023a062405041258b3e220a05cc125017103ee09580fb024b0494a7d40fb8316040407d94cc831705f47e180ff1f3d06260bb818a82e705dc1a24015a4de08ac373802f031205dc00a402da4de133411586bb0dce00bc11480b31f4a065c235921502b205cc0164197a6f648540ac418ba4de1b9c017807903163e7c1508fa08317062490a8fb88313023c35d93cd005a11ac0b9c1f31cd505767de8fc301f23eb20a0c041028105661a2817102ea3efa08ac17f022905160bf814482a7054c0b8817b1fb1054e84d81751f85053e23384eb00b905365d3814d1a8905160bb8fd8828348bc1c4847e824f04840918bf2824b040407d904a803f193400f40958f16025208fc4e9071a017207ac76303dd03860f6805c819f117402e40cd8c5e18941f68865129a0d640ce8e1b0c0a178a02ec0a700ba348a057c15d1e1a1d5c3f994c2814f20bc00340998af2452202ec05f1aea029c02e80991b8e38dc4b280d7108e214c60d40998132029c02e840d170e2ea44f58022814f02645d880070f460384058805d184210340c386510d1602bc86e83b7066e22dc45c8c7f23d625640538283113a2d5440b865319f2032c06681430e7e1b2491184ab0efe49bc6aa85cf0ae214ba057c0e10d1602c402e8c2118362f7441a828323d621dc67c88b712c6541c17783ee8133017460f800701c2103401188b910ca3b4c057405d816235cc003805d16b2071c5d883e100ba2d640c68001013209d432884d9044a033c67c405d81ea33e402e88b9000e10bc07a8cf9116e256460e81eb050a219462c8d6081eb0264073c07101b30e64408409981b202c4206865f116e47ac2ec80d907622ec4206865f116e47ac1ed8007013220d46aa40d981b203860588d7281b3001c20681c706c62d6204cc40d0cbe22dc4ac8393085e19444438dc70132083a067cc1f00e2480c64340c188f201aa058c82b000d007e1c8840d07c20d8c154857505220b4c00f8b38814f20d42298d568133050c3d1877f03d501d60ba909c80cb142428390c880b3046420140578e623722029c23700ae08e41b88075014e49b4118805909d6014c30583d302061acc2368475119602640b092c300c902660aa806b03c20264062808d838e001a03ec70f0659014e1b8807500a605840038239046e016427480570b86170427580a700fa18a4236832d09ea00e43f2831480fb08e411b805909d2015c029837100ea05849619269000e1704053822b046249b404692c9003618b4aa6832d077201f2046c2210352545c0d3832d06124f42029c00706e208e411b805909d2023402b85bb0b8213ac0e380b100a61d9406080930409014e02b8059046e08e427584e90b8216ec1b8808d000e02c403a80a724da089c1188053001606e403e820480a70dc403a80a70462015c9368155044e017c03581e100a502c623786290a5614a4a04806a811b063c9b68e0a80fb13ec389826e80cb545c0504059846e08e4032805880c311fcab1847c80b349bc1b88207028601641d3806080b3015c02c837100be0e2c3ef831f039201f202cc08d06e201d402f8057040e050c02c87a301622e7c0708cfc81630e2c1b588ab115221dc45d80b108222d540da864f1abd02c6223844b174902361b8807500be015c103808d0fbe0162046c371040e050c04680af00c3011403040af838e)))) (q (q (ReplayFast.packedGroup 6 0x2f433680148007086c10c82f907fa000c08186f9119607043598289079e11542e180b680fb001c32983fd0c5a0634307832d050e15ecaa64055800e194c10d821905f225841fe8267038e18b40c6822d0df24f4402a858124ea0c24aa185448093001c008821b1056086417c821712c20ff40e3862d031a012432980a300fa08dc11d822d0fd64f4402a86b10b02040c24c40a3800e194c316818d233a07049348287052a183a03ec049012a005600382f90022072c1fe81c700fa1c0c91e811f002a1be426993dd021e014c350407d800e194c31680111056086417c896107fa099c1578001029e08bc38093d100aa01f43994049814600440e58049012a02e2024c00701460124008821b10560ff4316818d047608b43f586f927a21ac405e873302061c3c0b440b9800e071c10b816504320be41fe8267017202f437c893f045e047a05cc02f0172053c91e913d021102e6157853d1405028e0038049002220ac1fe862d031a08dc11582390df24f4405e80a3038a053c0169149021d028e051852d127e02da051c007017a18b40c686652291012600381c70022085c0b2821912c20ff4133818d0c0a181c08c83d705be1234089857d2a9a46740878049046e08e404b4049800e00bc11d893f14020212008c00701ca012405c8011233a19b408680a30e021f8c1ce81f48023001c05c865301ca00440e3810126da49dc143866d03fd040608080070092039405c86530b921f7408641018172258414340b9839607ac02480e501460682024c00701ca00440e581170cda01243f4814e8093001c8ce83fd2a9a0be413381c7055e043c38184e9000e0ff4aa6862d0fbe1f942d3954b0afa07ac0b2857b004201cc08080490171045e00381cb05f20ff413381c7022e4f741568245000e03940a7811f05f2099c1fe81cb038e4f74156800312c218b40c68133258601cc09f92870b2e05a6333860e8267001c08f82f907fa487441283c705cd045e00381170e06158c00380e505f20954001829712c202c40e583fd038e18b40c693dd0cca487410182690e660b9c38792c30c1e04fc1438597283a02da08bc00703960be44b080e507fa099c0e393dd055a487400184df048a02dc2b48231050e0cea087c52d21ca4f42072c2f9000e072c09981eb0022043c1fe8267038e06544b080e502d23c0490e93d127ba09e4121824705c6013c1e1816f037a0204003866d022e03e20dec007010a15ec9e790e5140105be036890682d3001c07280b107fa099c0e381690df202f413c82e30856510a0b4c00701ca25840e5813303d600440878169273a4e7c4bc807f0cda03e20b4c007048e090c00180e5026602c4316818d0102241c4bc87eb0cda199ca1c831309c10396003896102660ff413381c705ce0b9413c83c92a9a0ab412182470cce001c03380e5223e4e74943862d031a1674307859914020fa43f54133800e004408783fd04ce071c316818d0ca604cc01e82870b8e1724036944f08aa0be4156921d000625e4307928705cd04ce17c800707fa55340e38279233a00440878267032a0b8c1e1845500da172c04087df0b96045e00387dd0cda06a40b788cf00e20e3c0cd9190821f001c1fe8267038e059408b94b705f2194c08792c32a9a0b9c17183c9113d043617c82588213172c070c1a103d50046003882b0022467400b40b789ce038204ac66d000d01262da81711f950046003818d04ce108c1fe89a3038e18b40088133016e012401e804b056a531404a87e9012f07940034095800e012c01e8009084604240de80950fd619b404b82690db20a3a04bc26711ca025a084c0090016108c1338385275a1f2411480090466025e08682128023001c1cf818d04ce108c1fe89a302124d3400b89e505f202f411a801100de025c336816925ca4fd2084c39f031a099c21183fd13460e141bf87c9079e042400b8235800e02f4472866d0acd08ce94284a101c108c6003862d031a144c367422984ce239407286dd05d902ce0598006844f01b4034858a844b00248a54223819a22e20e5c1cb000d040603d815302020082110c2f51965064611081a30322470a110d0130316403210fd1c3035a46aa10ac1a3033204ac7fd421184223dc40c88dfe8423068c0c58e02841f35249fa416780d2059a106c20d025606b48bf420da2ee062c8bc40df81be44da0b9c173002d027e04f87df00fd027e8b785b321e101fe04f807e82cf189c04282fb02cd08263149408840f463c02e8ff683a71b440e94205840a3ff40ce919e840b017410242018b72472a0d4c1a9054507d648f81f50402054c7fe9317040b065c8014201833204ac7fd8fc1262e05c47ea41f98abe1674009c67703f2004c94141ff8b8a1f7408f41fd8fba02ea0fcc67908ee13ea093c127165107d60bd805d0322068c864891f219507b6840812b20fd04261338423240604220b9c2f9073e27940b98217057e40b41bc86fb11c9079e2be85a6822f045ca5b41e58cda053a07cc1e501f20f342da85b1220507960f285b50b6241820f2d08b0b66418a05cc0b91fb1076e0c58fa883b33e9c0c8905081e303e407881d7a09a06b482841d58ca609ca0e9c12906ca4f120e7ccef02962e9a0e2c2370472047a0d9c6270d7106c609591b080bb130402e41ad897e01720d4c55d00b9069e2ac805c8347) (q (ReplayFast.packedGroup 6 0x124080857902661cec0c9833908c9067e2b4801282df2d540cf8da48103020c040802482af017c5e941459a121a4c6ca4131828a075205fc14f02de1382021c0432a7602fa07bc13102ae408407b8faa83a704045b884970206147a0e1c04900722394aac41bd80fa064a0d9c10308da00020d6c2a919c5066e271819a804300840a980ff0789068e36385ad0eb6245c7f486990d3a1f94873419d8b6a02ca0cccc7b1a6a353c40d8d2c831701dc08f416da916107c01c4013829e004c08f407f8d06243c05040378a6606f403f91bf262e00da0b5cdb116fe0aa46a6407582f601d207ec0fd20b9041e363810681fb3eb407e90188257075c0c5812b209d0566080816a81e703cc07b81da82af04c407980fd1f6d04a6058809d814e027409482a30aae368c5df81cb0406056416090dd186a017c6d183e1032a36943458283193a233c0ab800282b30a8c2ab8129177e072c101840b1b460f840ca952f23d6017c45b8da50cbe1a2c1418071193a24444674129811a02e404ec2030546155c5b2938710ca22e46d1895321ba112c64e8c35002e3422043c3fb1a99018606481c280bb0eb4075402b86e63fda005c0490dbe098a004c009033a002a004c009012a002c0d191b88017002404a90070332402a004c009012a04ac02e900a8013002c0d9808703ce0184004926f22d6012404e81a3238214440fa802b02523f3c4ce85b5221504a6368809d0202183c2dd910b06ca04a444488f502da0d5c869936f23990026030800b0366021c04e91bf25224c5c0049339006e071a030c1b3235e4c5c88091bf0b5e49bc8b2800b0092021c04e80370b7200ac0e987630fc646ca01bc7dd0529002e0d9808703ce027400591af0db2331c844856903d1002e24e8101035a01840058009250600dc33b847b0b2a0562043cf831ea61ab404341e981ee46a20f3c1b32002404435691bf2522002400a93ec8367027402d90011c12062c80581b3202a4dbc7e381e9009214440fa802b03ce040430785bb02e23f720f4c6b7131211fc0058009093a00dc0f441b38316402c704809d036600ac2df81f50dc6472c0d69283001201820fac0490a2208020d9c18b2016382404e876303660124288926f1fda079c2d781010c1e16ec0598fdc83cf26747e785b51fb906ce704809d110a3f9c3e7858703de3f1c24e8101035b07e441b41a1869a50fa0c1c3df167105162bc95148283062c0d183ba819f14a401340b38ec6074a01fc0e511b100b686481ad2195009e01380b30fba00f42e580950232247c0cd806903520214053802c807b06844ce4027819e025401e8027101209a4a1f4027819e025401386770d6650fc0a74027819e0254013803d8026053a013c1a921aa033c04a806d03061ccc39b83ff028202140d88027007e00f40a282b683071a04a1f414581f616440d691ad01ea4322067c0950fc61fa4067912103ea4c5c0d48144819f1aaca76922f02b2002489e40b3812a065c19780b2816b069c0cb819b014e06840f58205005b066c1048197049e00b401e803b036617d42bf82a301f6060c3ee85cb016a07341d487670e7102d60cd8197049a079c127802d0e0206e40dd80b502fa033c86441b380221f740cb418382fa0192009c013044a4a42009c005093a00042bc810101ca0844307801308fe157c00481b2800b247c23d800508fa19dc0c1811e8413040407282fa80ff066c01d807f040b021403481be80ff066c01d899d033609349ce808500d21f7407c807e8337085410240c585320b9c0614093817e031404981bc832f065c0c5819a832f065c0cc812b2341065e0cb91a6819f329417a80ce832f065c8db419b833606b48cf410b8c3e042c2c94207a90e02220d9c0e503660844005850a832701240c9921684070a8c0ffc5571a6502660808098839315e40e441b1843e062c0d841fd83ca1c2c09941f5840e04ac0d18ff28133039404c41e982021652016c1e9033200b20f4d18f032e46420f3c1e7033204ac8ba41e7a2f6065c8bb40cf9a7a033c15140078412001a0b3c167000d0796aa7800683ab247400341b38366001a0e4c8c9000d071e0ea80068283050400341c5843a001a03cc079000d07069268006837b40fc00341698936001a0b2c3bd000d0186030800682b30e74003413f850a001a099c77f000d04b63c7800682330c7c00341179046001a089d54b000d043eaa68006821b4d9c0034109a4a6001a080c653000d039631380068193195c00340b98392001a05bc563000d028e335800680fb199c00340558c5a001a024c629000d00b6095918c802b001c32981fc8023279c0034003800e004410d821707fa18b40c680490006005403e87d506c21a2402a81590df200b4332822f045a047a02ac0070022086c10b80030092005403e87d50d120d8441581cb07fa02f402a822d1e0901f600383fd0c5a06343fb865506a6032202ac007043215ec0e3821702ca086c1fe862d00aa08ac11c87db27a208cc296812d03cd005600381c70022085c00181650092086c10c81cb002a15ec41293dd203501569ee802e802b001c3058605002220ac17c83fd04ce1be490e81e9045e08b438787330a2e08c40a74003800e0124008821b1056086417c896107fa099c02f87bd00aa000c03e8015243a07a44728456802b001c008805f00aa) (ReplayFast.packedGroup 6 0x55c018804517a22a9445c894d11be22dc4738959108e0f843f78407177e26e42178dad1216193460e87a30d921e9c3a081eb11362f1430e89a927ee1a7c0ee867509de155c02a854b090a00442e585711106269404a8e6880ab0344132830701a2034c06e883f014a0f62014c40b005222dc8f5938300be05bc6d2814b113a00c406680d48053102c32f8071008a00a40188aa523aa368c17782212706019c0f981e3026a3af443882a30252026c6d7871911be13bca3040298816197c038804500be033418583990b0603540148da5057a370c0b18cb48053180c44e88711c5625343ba80550d1600a202accb3194a18749fb4047814e07340e58ba700be353404380db039603c40588d4b182601545d3805f1a9a00c4a1d8871129a073c245873f02a207ac079811d07d601fc023807b00b602dc03b8703247a34f45b8846d0c3a07c401c88050e324ab2023cd33174e017c6a68031287621c44a6815103d603cc08e81cf09160fac32887f1030e0654023889b025a34f404d861d00c654f429d84ac808f01f46998ba700be3534a1d887712c6371c3d18871114205440f58071008e1bbc1828d3d02be4dfc0d3800902ce02547fb407f80fa2504a45857f00e201fc0d289bc80ab072c0588d4b0396017c6a68ba71222085c1cf807112ce252c70b8d3d00aa050c9d6814c80ab01f406f831107960e7c10b86510832063402a81b5091621dc39f8963017a371c3d18e7d0a4a01bc01ac579006903ce5d3805f1a9a194420c8031039e0544a1d81eb10e221dc4a689631b8e1e8c079807b00b601dc3818d3d0c3a385ca9e80710eea26d2079c19528820e2c023889b1a7a187407d953d0e0625ba078c1cb174e017c6a680670396036e63c80ed1a65021e0e582a303fe021a066c18d0199021e0d782a303962e9c02f8d4d0ca210643f88187031a188469980d701b613bc7aa88b51c6e31e4438887518261e8c001885d108607442b8854b010e121400881ea81d30b441208e7c81bf0e7c18d40bd873e085c1b6831a80cf02f403340cf993a34240e88c34819b074400140c9892a1b64047c209033d001e0128299011e001a062d4d7269e01d2060c44b012a088a059c0950199019e0f1800280c3019c034806080b3181c02c409f81ca0a6a04ec0b70d0d02160728464804315e40104077816e04da03ac4e1032d01ce21480de80cb01248eb405d81ca168a02cc60900b1014e03e86070d46040a026c12902a5011e038838f119d01060a187a30b6a04cc0f5403da06201e4815403ba62e4a440398060806b108c1c082ed079e4a1c307402792b21034326881703be26ba010c0c903260302009c00900be162c0588027013a1f7c0808497014e4dfc2a68581006a053c23780a1092a11b401c803b004a09c49ba81c30c12181c01e808d01d2004c16a82df00424f9414340138012162c0588027013a125c080854d0b0200d40a7846f004a028424a846d007209c402f80a70fbe4dfc01d9375038600f404680e90572004c11e83a5050e1f943ef85af008201340238fdf02f6427a026c0751fb5011e004804702f6068c21840479f723f847e6858f01e901060ba81711f9610c40598fc8802700242c580b1004e027424b81010a9a160401a814f08de0094050849508da00e4138805f014e1f7c9bf803b26ea070c01e808d01d2012414a8535078e0b941dc8013021d00f60e6931f075a09ea01dc02504e2113429681cd00ba4ab201ac1010012162c0588027013a15342c087df052a4dfc0538049092e1254050805f0716134443e853100161c64472809b007609242268043041608dc1d281cd00c203141738405006a003c24f8575090606b201ad0b902e243da013c101004e162c2a687e50fbe002426883a5046e020c1218287056e00f4020803502e243bc883810721fd010602390d0807b432c0b89104804f04042a6814f02a6012c009c3a5050d00263f48009012a047c1d3801303d6065c020808500d24e74124838b0fbe03e404f40138fd2002404a811f032e01041138084801300f43f483a5012a0024009824906420824121806d010a4fa49fa81c10fca009c0d881a9076a0adc25e82a300ca03ec4c94013812a1fa400980950fd208440a7800902020e9402487df0fca00040ea832d0c1e4ad42dd81530fd202540a783a5020201243ef80010fca075400482110c1e16ec19692b50281011e84d90cf033a42ba004c101012a02c41cf83a5074e1fa41c586050c1a182c3ef87e50a9a014c03b80f101e6025c026825505de011c07b80cf0011011e305860d0c0a14aca8b8047112d03de04b804d00ee050c30580b100be004c0ea92830cee4fb4025936d011a169407b81a71b4a0b5c69992d71176218402d818081ef0adc0ec828b024e016c7e140f380ee09241908209048602149f493f526da02340d08533035200b425e812681e3040430280950a9a014c3f287df0c1618341cf83a500be1fa407980270a52146c0ea814f0016220c12483d501f604ac07881ed01fe06ac65240f181e20832079c1010c0a02542a680770fca1f7c1cf83a50fd203cc12483b5010903ce009809700ee17dc30581d50a32220c94181470cee4fb402583a901e603dc0bc40f381e605e616b80fc81e7064407981d901de05e207bc0f7032203cc3b181d9056e03bc0f78fc283ab))) (q (ReplayFast.packedGroup 6 0x27c3cb878b08e6130c01281188063048c69e4027831e02540138129011a02e4019803d21ca1c0c1d2834b01c641d4026802b0eca06e4018403d817202340948095031e009c019803f0e0600f201fc1550b024f1a01ec0b9011a008c04a818f004e028c01e81290066053c03a803f002605743f5834b0b7207ec3968080807f01d496989b4807b04a4019805f031e1dd43f287d70fc60574261814f00ea12540488081007a13e4834403d816204a40418037001e0664075801f240900ce01f803313ba00f201fc0290aaa133c1908013022900f633f811d0066130c08887df0fba38ac055904b02ee00f2019c443247900a63478555009604c2013c941016202643cd803f038a0594238812f004a04640f287df0fba01e2012c57901ca032424b803900f60092011c08d01722d4200fc25702fa0e948cb401da45617340054019803e1f5c41e4017800602e40f58647001a03840a4800d0006023405c8b51002e04a415184ef003202c46a540198c4602a40c287ef1bce218c434886d111e23844ab85710a1a23c422d877500b9005e001808d01722d4404e81ae801b000c04680b9031e014c058801700be00645be8b7f0c9a015c59d8429003a02dc00688cf004607ac013846b0e0601dc10b839f017e018404180730311009e5bf807f00e2074459482f728b61e8c18e40238d4a219c03f8070801b0f845bf8391001a0b4c0f587a3003e2dac03f861d00e21afc3ba87031369007e41e827702661f943f18078803b0064004805b034e007400f80af0412233c04a83911fed007e04680fb16d5007605c80e08033023402f84fd016202e400e8023003201fc00f80710722009c68d886701c10066046805f017202c400e8023003200a435280e08053030468d40198c4a0024206864d06d2006425180710f4650f44ae8045027e022a011c00107be02c405c8dc3081a19340198daf00321e8ca1e82d312ca0e4c1c8884700e23464011802880670004154861f07260e4425180711a3200a608d8c4e8033193402d83df00521e6c038812107260b4c00c88bb10c201040c0402980121fac00a80e0803b0f7c02f80291b86103432680330306006416982a90e7e05fc45b87a31b5e32cc4ac80770106007468c8c1d03d6114413b84c3027100ce05b8393072201c468c870310ce07ac2e88daf08d616342a1402989fa027403f8071003e0e440138db11a36219c2e881ea804f18943f783df030a103402b84a30052048c9bb92050ba6218c3be8777004d00a661e8d0d02e6329200fc07f00e218941ef81850682007c206864d03060d7400c82d305220aa43a3869f11721d8c16781dc803f31446d8816b109a101c17782bd0066346a00bc00300a602c40468017054600a486e8b29011627b402f80a510ce314400f8c0480530a8c6278b7d05ee02b45dd840d00be0bca00bc05f000602c404682a300522dfc0508953002e32d2014c2a30006014c058808d081a206c0148055002e2cea02ac18f11ba44bc03881d101b20882014c00300a602e40588129005207ac323800d0546206c68c88cf18d610841b4871900e207cc8f2400d87220032014c003011a017c052886705460284206802916fa021c68c40298006023402f886705460284326840d00ae01544678c6b084200a4897842904ce1c6439f82ef252e0ba202ac003011a017c43380a100ae18841f087ef0c9a1034277831904ea0e44a0886bf0a7e0b4c4d388b71172261459d87a30d921e9c39f874111ce229446f894d100a1c7c46d867500aa152c242845f0b9623e40a181b90606312c1b640a196fe028468d40a580be029435280a5054601c4053862101662dfc68d840711b902ce038839307b615e432682d306d21e8c46781330d7e1dd404240a787262df46e1862302420dba052c2d7054601c41c9807f16fa12446e1407f87622dac1b48db080a7000c0468b6500fe029405880531b4602ec45c80b3014d02ee2258d08814f10340a2405380a602c403f8da306d2039a052c00300fe10340298275031e02941a882a312a623740678070814b103415180871a1102862038087872214fa029c05300ff017c6d24053881a02c461a84a30c4a368a018c17b299a03bc07e40118022014c4b984f5006101a605b8069029e047c5b8846f0b7606cc0de802480d301a40c5407d80fa05b203dc07d040d01be03e80a080cf01f405d406380fa1532023c07d065900de03e83ac806301f43074003808e000c0318b8b00ce008c45c894d006202c419e40318006018c5c58067004622e44a688b712b204145df9413164202c402f8bd117a61934a1e88170f461cfc0188bc5076218744d480712a7a1c646a18775006b0e943f580950e064ce401b4031977e017c5e98e43172e06341ee842f006a00c428181eb113604642bc813300e249dc0b48775018d00d603e804905a239f410b80e9073e01bc1c3803480cf10340ab4063a782102c058805f00c630d46d28da307ba214c328868b050622dc64e803123d625640db943d102e032c3d1873f05a1018e06b9383066e47ac6288c4f116e03b430183e12a0e2a945f3873f05de0d6c0184003885e000c0e6404592ba25941758847138d00a62068817030625744b2902f0716211c03889c705d5000e0148bbf00062e5c02f8bd300ae02c45e84003805209d415c80cd0006) (q (ReplayFast.packedGroup 4 0x23405c818f09ba0c8400885710b020024075842903c200dc0308f0d0532186c0b080c50d9609b404d8059006a1dd40189205021634fa004c0490006063c0088581003202e40d780810062174c90287190eea02244b9807d046e1faa003c003001a005c0028001003202dc011805f00121c0c03a801d0006002c33d80b700ea125424b8019011a02e404181af001e043404981f7000e2774759400f8e3223945c980510ba5002e05b8075092a0064024808d0172040c041800b00de004c01c84f500ca22bc0238109008600dca4f80c3009d002e2dd81bd00d5002605b923c800300140c78001001208240e384f50b3627c40338021012d002604a81a70012001404680b901620054012802b001614141a58124801700240468015004a02c402f80b9005a4fa429981c10c0a05640dc81bb0066065c00580270342499c007801e806700ec1df402d82b601b40df81968057091c11f822d028e065c036856e804b016c0154015841e352400a8555263e16040ac401583364a440a740058046023405c8129004a002404a80150062001405a8027041e3524948819e804f016c01591210059005600a808e804b04a404680b9012a009c012813d0af200cc08b808503fa018c08a40338fca1f5c3f1807902650096058818f024a15e404c81130392) (ReplayFast.packedGroup 2 0x1a000c05c8d33001a000c0468017000a000400c80070012002c236846f016e012409e80290276250424a84cf003600e427a81d28017000c381800b098605543ef802e801702dc0348013005d0026001800d002e0014000800708da11bc22d80b1003202dc024802300be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38592 : (runProg 6 (evenMask 217) (s38592,get4 s38592 0) p38592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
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
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h44 h56 h64 h72 h76 h80 h84 h103 h108 h120 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3180 u64 64),Z6843,(R u1 Z3 1)⟩,⟨Z927,Z4384,Z927,Z927⟩,⟨(R u93 Z1536 93),Z5448,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2320 109),Z6000,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3495,Z7110,(R u84 Z177 84)⟩,⟨Z1105,Z4548,Z1105,Z1105⟩,⟨Z1762,Z5544,Z1762,Z1762⟩,⟨(R u113 Z2511 113),Z6180,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3759,Z7357,(R u8 Z372 8)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4694 u56 56) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1934,(R (R Z5676 u56 56) u120 120),Z1934,Z1934⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6434,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4162,Z7662,(R (R u12 Z586 12) u16 16)⟩,⟨Z1408,Z5192,Z1408,Z1408⟩,⟨(R u109 Z2122 109),Z5797,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,Z6654,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 (R u124 Z3291 124) 128),Z6899,(R u65 Z31 65)⟩,⟨(R u84 Z972 84),Z4420,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1583 93),Z5471,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2337 45),Z6048,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z255,Z3564,Z7202,Z255⟩,⟨Z1134,Z4599,Z1134,Z1134⟩,⟨Z1815,(R Z5565 u103 103),Z1815,Z1815⟩,⟨(R u49 Z2528 49),Z6246,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3813,Z7503,(R u12 Z471 12)⟩,⟨Z1323,(R (R Z5069 u56 56) u120 120),Z1323,Z1323⟩,⟨Z1963,Z5712,Z1963,Z1963⟩,⟨Z2754,Z6474,Z2754,Z2754⟩⟩,⟨⟨(R u80 Z708 80),Z4210,Z7735,(R u80 Z708 80)⟩,⟨(R u84 Z1450 84),Z5253,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2182,(R Z5830 u103 103),Z2182,Z2182⟩,⟨Z2997,Z6715,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,Z6956,(R u65 Z65 65)⟩,⟨(R u84 Z1028 84),Z4466,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5493,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2384 45),Z6084,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3619,Z7240,(R Z295 u72 72)⟩,⟨Z1160,(R (R (R Z4634 u56 56) u103 103) u120 120),Z1160,Z1160⟩,⟨(R u44 Z1833 44),(R (R Z5594 u56 56) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2576 49),Z6350,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z511 u76 76),Z3855,Z7531,(R Z511 u76 76)⟩,⟨Z1352,Z5116,Z1352,Z1352⟩,⟨Z1987,Z5737,Z1987,Z1987⟩,⟨Z2801,Z6524,Z2801,Z2801⟩⟩,⟨⟨(R u80 Z759 80),Z4246,Z7803,(R u80 Z759 80)⟩,⟨(R u93 Z1488 93),(R Z5290 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2233,Z5868,Z2233,Z2233⟩,⟨(R u124 Z3030 124),Z6754,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3434,Z7059,(R u1 Z102 1)⟩,⟨(R u29 Z1056 29),Z4515,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1730,Z5523,Z1730,Z1730⟩,⟨Z2435,Z6130,Z2435,Z2435⟩⟩,⟨⟨Z343,Z3675,Z7312,Z343⟩,⟨Z1193,Z4666,Z1193,Z1193⟩,⟨(R Z1865 u108 108),(R (R Z5634 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2614 113),Z6384,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3884,Z7588,(R Z559 u76 76)⟩,⟨Z1376,(R Z5166 u103 103),Z1376,Z1376⟩,⟨(R u8 Z2048 8),(R (R Z5770 u56 56) u120 120),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2893,Z6578,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4338 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1504 29),(R Z5423 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R u44 Z2263 44) u60 60),Z5968,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z3087 124),Z6777,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3195 128),Z6857,(R u65 Z19 65)⟩,⟨Z953,Z4394,Z953,Z953⟩,⟨(R u29 Z1555 29),Z5453,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2324 109),Z6012,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3503,Z7132,(R u1 Z195 1)⟩,⟨Z1112,Z4554,Z1112,Z1112⟩,⟨Z1782,Z5549,Z1782,Z1782⟩,⟨(R u113 Z2515 113),Z6192,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3764,Z7375,(R (R u8 Z379 8) u16 16)⟩,⟨(R u29 Z1267 29),Z4704,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1943,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1943,Z1943⟩,⟨(R u49 Z2693 49),Z6449,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4175 u56 56) u120 120),Z7679,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1412,Z5216,Z1412,Z1412⟩,⟨Z2146,(R (R Z5803 u56 56) u120 120),Z2146,Z2146⟩,⟨(R u124 Z2973 124),Z6668,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z3300 128),Z6906,(R u1 Z36 1)⟩,⟨(R u84 Z1016 84),Z4429,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1593 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),Z6056,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3575,Z7207,(R u8 Z262 8)⟩,⟨Z1139,(R (R Z4605 u56 56) u120 120),Z1139,Z1139⟩,⟨(R u44 Z1820 44),Z5571,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2532 49),Z6256,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z478,Z3823,Z7509,Z478⟩,⟨Z1330,(R (R Z5098 u56 56) u120 120),Z1330,Z1330⟩,⟨Z1967,Z5718,Z1967,Z1967⟩,⟨Z2770,Z6482,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z712 80),(R Z4222 u103 103),Z7743,(R u80 Z712 80)⟩,⟨(R u29 Z1468 29),(R Z5269 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2186 u108 108),(R (R Z5839 u56 56) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3015,Z6725,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3341,Z6979,(R u65 Z69 65)⟩,⟨(R u84 Z1032 84),Z4479,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5499 u56 56) u120 120),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u45 Z2394 45),Z6092,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3637,Z7249,(R Z299 u72 72)⟩,⟨Z1170,(R Z4643 u103 103),Z1170,Z1170⟩,⟨Z1837,(R Z5609 u103 103),Z1837,Z1837⟩,⟨(R u49 Z2586 49),Z6355,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u12 Z517 12),Z3868,Z7540,(R u12 Z517 12)⟩,⟨Z1356,Z5132,Z1356,Z1356⟩,⟨Z1998,Z5745,Z1998,Z1998⟩,⟨Z2805,Z6538,Z2805,Z2805⟩⟩,⟨⟨(R u80 Z813 80),Z4251,Z7809,(R u80 Z813 80)⟩,⟨(R u93 Z1492 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2238 u108 108),Z5907,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3034 124),Z6761,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3455,Z7084,(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R Z4524 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1737,Z5527,Z1737,Z1737⟩,⟨(R u80 Z2476 80),Z6137,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3682,Z7318,(R (R Z350 u72 72) u103 103)⟩,⟨Z1198,Z4672,Z1198,Z1198⟩,⟨(R Z1869 u108 108),(R (R Z5643 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2626,Z6402,Z2626,Z2626⟩⟩,⟨⟨(R Z563 u76 76),Z4130,Z7608,(R Z563 u76 76)⟩,⟨Z1383,Z5173,Z1383,Z1383⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5775 u56 56) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2927 113),Z6586,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z883,Z4350,Z883,Z883⟩,⟨(R u29 Z1508 29),Z5429,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2301 45),Z5980,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6807,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3232 u64 64),Z6869,(R u65 Z23 65)⟩,⟨(R Z959 u20 20),Z4402,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1565 29),Z5459,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2329,Z6020,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z226 65),Z3527,Z7150,(R u65 Z226 65)⟩,⟨Z1118,Z4568,Z1118,Z1118⟩,⟨Z1789,(R (R Z5555 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2519 113),Z6212,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3771,Z7490,(R u65 Z440 65)⟩,⟨(R u93 Z1292 93),(R (R Z4716 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1951,Z5697,Z1951,Z1951⟩,⟨(R u113 Z2714 113),Z6454,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4186,Z7697,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1419 12),Z5226,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2156,(R (R Z5813 u56 56) u120 120),Z2156,Z2156⟩,⟨(R u124 Z2983 124),Z6680,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 (R Z3314 u120 120) 128),Z6924,(R u1 Z41 1)⟩,⟨(R u84 Z1020 84),Z4450,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1627 u16 16),(R Z5482 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2361 109),Z6064,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z281,Z3594,Z7227,Z281⟩,⟨Z1144,Z4615,Z1144,Z1144⟩,⟨Z1824,Z5579,Z1824,Z1824⟩,⟨(R u113 Z2553 113),Z6272,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z502,Z3842,Z7514,Z502⟩,⟨Z1341,Z5105,Z1341,Z1341⟩,⟨Z1972,(R Z5725 u103 103),Z1972,Z1972⟩,⟨Z2780,Z6494,Z2780,Z2780⟩⟩,⟨⟨(R Z745 u16 16),Z4227,Z7756,(R Z745 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5273 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2197 44),(R (R Z5849 u56 56) u120 120),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3019,Z6736,Z3019,Z3019⟩⟩⟩,⟨⟨⟨Z88,Z3385,Z7010,Z88⟩,⟨(R u84 Z1036 84),(R (R Z4498 u56 56) u120 120),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5505 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2398 45),Z6114,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u8 Z304 8),Z3644,Z7270,(R u8 Z304 8)⟩,⟨Z1175,(R Z4648 u103 103),Z1175,Z1175⟩,⟨Z1848,(R (R Z5613 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u49 Z2590 49),Z6364,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z531,Z3876,Z7544,Z531⟩,⟨Z1360,(R (R Z5144 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2003,Z5754,Z2003,Z2003⟩,⟨Z2828,Z6550,Z2828,Z2828⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4318,Z7844,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1496 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5946,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3044,Z6767,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3462,Z7089,(R u65 Z126 65)⟩,⟨(R u93 Z1088 93),Z4531,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1752,Z5532,Z1752,Z1752⟩,⟨(R u49 Z2492 49),Z6148,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3729,Z7332,(R u8 Z356 8)⟩,⟨Z1203,(R (R Z4680 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u45 Z1880 45),Z5663,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6412,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4142,Z7635,(R u44 (R u12 Z569 12) 44)⟩,⟨Z1394,Z5178,Z1394,Z1394⟩,⟨Z2083,Z5782,Z2083,Z2083⟩,⟨(R u113 Z2939 113),Z6606,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z908,(R (R Z4355 u56 56) u120 120),Z908,Z908⟩,⟨(R u93 Z1528 93),Z5434,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2312 45),Z5984,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6821,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3242 128),Z6884,(R u65 Z27 65)⟩,⟨(R u84 Z968 84),(R (R Z4408 u56 56) u120 120),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1569 29),Z5464,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2333 45),Z6034,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z244,Z3536,Z7177,Z244⟩,⟨Z1125,Z4583,Z1125,Z1125⟩,⟨Z1811,(R Z5560 u103 103),Z1811,Z1811⟩,⟨(R u49 Z2524 49),Z6228,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3794,Z7495,(R u65 Z452 65)⟩,⟨Z1307,Z4730,Z1307,Z1307⟩,⟨Z1957,(R (R Z5703 u56 56) u120 120),Z1957,Z1957⟩,⟨Z2734,Z6462,Z2734,Z2734⟩⟩,⟨⟨(R Z693 u16 16),Z4200,Z7709,(R Z693 u16 16)⟩,⟨(R u124 Z1443 124),Z5237,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2172,(R Z5823 u103 103),Z2172,Z2172⟩,⟨(R u124 Z2987 124),Z6684,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3321,Z6949,(R u1 Z45 1)⟩,⟨(R u84 Z1024 84),(R (R Z4456 u56 56) u120 120),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5487 u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2365 109),Z6072,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z291,Z3615,Z7234,Z291⟩,⟨Z1148,(R Z4627 u103 103),Z1148,Z1148⟩,⟨Z1828,Z5588,Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z6280,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3848,Z7520,(R Z506 u76 76)⟩,⟨Z1347,Z5110,Z1347,Z1347⟩,⟨Z1976,Z5732,Z1976,Z1976⟩,⟨(R Z2784 u120 120),Z6512,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4237 u56 56) u120 120),Z7771,(R u80 Z755 80)⟩,⟨(R u93 Z1484 93),Z5284,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2229,(R (R Z5858 u56 56) u120 120),Z2229,Z2229⟩,⟨(R Z3024 u60 60),Z6748,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3397,Z7039,(R u1 Z92 1)⟩,⟨(R u84 Z1040 84),Z4510,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5514,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2420 109),Z6122,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u8 Z310 8),Z3651,Z7308,(R u8 Z310 8)⟩,⟨Z1184,(R (R Z4657 u56 56) u120 120),Z1184,Z1184⟩,⟨Z1856,(R (R Z5621 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2604 113),Z6372,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z555,Z3880,Z7559,Z555⟩,⟨Z1369,(R (R Z5153 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u8 Z2037 8),(R Z5763 u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6560,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4330,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,Z5419,Z1500,Z1500⟩,⟨(R u44 Z2253 44),Z5960,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z3080 124),Z6771,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,Z7093,(R u65 Z130 65)⟩,⟨Z1098,(R (R Z4538 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1756,(R (R Z5538 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2507 113),Z6156,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3738,Z7340,(R u8 Z363 8)⟩,⟨(R u84 Z1228 84),Z4690,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z1917 109),(R (R Z5668 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z2662 124),Z6420,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u12 Z579 12),Z4150,Z7646,(R u12 Z579 12)⟩,⟨Z1403,Z5185,Z1403,Z1403⟩,⟨(R u109 Z2110 109),(R Z5789 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2953,Z6614,Z2953,Z2953⟩⟩,⟨⟨(R u84 Z923 84),Z4366,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1532 93),Z5441,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2316 109),Z5992,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6837,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3181 u64 64),Z6848,(R u1 Z6 1)⟩,⟨Z929,Z4388,Z929,Z929⟩,⟨Z1552,Z5449,Z1552,Z1552⟩,⟨(R u109 Z2321 109),Z6006,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3496,Z7120,(R u84 Z183 84)⟩,⟨Z1107,Z4550,Z1107,Z1107⟩,⟨Z1763,Z5545,Z1763,Z1763⟩,⟨(R u113 Z2512 113),Z6184,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3761,Z7362,(R (R u8 Z375 8) u16 16)⟩,⟨Z1254,(R (R Z4695 u56 56) u120 120),Z1254,Z1254⟩,⟨Z1936,Z5678,Z1936,Z1936⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6436,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z618,Z4172,Z7663,Z618⟩,⟨Z1409,Z5208,Z1409,Z1409⟩,⟨(R u109 Z2128 109),(R (R Z5798 u56 56) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2966,Z6656,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3294 128),Z6901,(R u65 Z32 65)⟩,⟨Z979,Z4422,Z979,Z979⟩,⟨(R u93 Z1590 93),Z5472,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2338 45),Z6050,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z258 8),Z3566,Z7203,(R u8 Z258 8)⟩,⟨Z1135,Z4600,Z1135,Z1135⟩,⟨(R Z1817 u103 103),Z5567,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2529 49),Z6248,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u12 Z472 12),Z3818,Z7504,(R u12 Z472 12)⟩,⟨Z1327,Z5091,Z1327,Z1327⟩,⟨Z1964,(R (R Z5713 u56 56) u120 120),Z1964,Z1964⟩,⟨(R Z2757 u56 56),Z6476,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u80 Z709 80),Z4211,Z7738,(R u80 Z709 80)⟩,⟨(R u124 Z1452 124),(R (R Z5254 u56 56) u120 120),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2183 u108 108),(R (R (R Z5833 u56 56) u103 103) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2999,Z6719,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3335,Z6960,(R u65 Z66 65)⟩,⟨(R u84 Z1029 84),Z4467,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u80 Z1649 80),Z5494,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2385 45),Z6086,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3620,Z7244,(R Z296 u72 72)⟩,⟨Z1161,(R (R (R Z4635 u56 56) u103 103) u120 120),Z1161,Z1161⟩,⟨Z1834,Z5601,Z1834,Z1834⟩,⟨(R u49 Z2577 49),Z6352,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z512,Z3857,Z7533,Z512⟩,⟨Z1353,Z5121,Z1353,Z1353⟩,⟨Z1989,Z5738,Z1989,Z1989⟩,⟨Z2802,Z6528,Z2802,Z2802⟩⟩,⟨⟨Z776,Z4247,Z7805,Z776⟩,⟨(R u93 Z1489 93),(R Z5291 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2235,(R (R Z5871 u56 56) u120 120),Z2235,Z2235⟩,⟨(R u124 Z3031 124),Z6756,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3451,Z7066,(R u1 Z103 1)⟩,⟨(R u29 Z1057 29),Z4519,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1733,(R Z5524 u103 103),Z1733,Z1733⟩,⟨(R (R Z2459 u16 16) u64 64),Z6132,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z347 u72 72),Z3677,Z7314,(R Z347 u72 72)⟩,⟨Z1195,Z4669,Z1195,Z1195⟩,⟨(R Z1866 u108 108),Z5636,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2615 113),Z6388,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z560 u76 76),Z3885,Z7589,(R Z560 u76 76)⟩,⟨Z1378,(R Z5167 u103 103),Z1378,Z1378⟩,⟨Z2067,Z5772,Z2067,Z2067⟩,⟨(R u49 Z2895 49),Z6580,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4340 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),Z5424,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2297 45),Z5974,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6795,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3198 128),Z6858,(R u65 Z20 65)⟩,⟨Z954,Z4396,Z954,Z954⟩,⟨(R u29 Z1556 29),Z5455,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2325 109),Z6014,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3505,Z7143,(R u1 Z201 1)⟩,⟨Z1114,Z4556,Z1114,Z1114⟩,⟨Z1783,Z5550,Z1783,Z1783⟩,⟨(R u113 Z2516 113),Z6194,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z406,Z3765,Z7383,Z406⟩,⟨(R u93 Z1281 93),Z4706,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1945,(R Z5686 u103 103),Z1945,Z1945⟩,⟨(R u49 Z2694 49),Z6450,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4176 u56 56) u120 120),Z7680,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1413,(R (R Z5218 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u44 Z2150 44),(R (R Z5807 u56 56) u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z2975 124),Z6674,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 (R u124 Z3302 124) 128),Z6909,(R u1 Z37 1)⟩,⟨(R u84 Z1017 84),Z4442,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1594 93),Z5479,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2358 109),Z6058,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3578,Z7209,(R u8 Z263 8)⟩,⟨Z1140,(R (R Z4606 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1821,(R (R Z5573 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2549 113),Z6258,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z491,Z3824,Z7510,Z491⟩,⟨Z1332,Z5100,Z1332,Z1332⟩,⟨Z1968,(R (R Z5721 u56 56) u120 120),Z1968,Z1968⟩,⟨Z2777,Z6484,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z713 80),(R Z4223 u103 103),Z7745,(R u80 Z713 80)⟩,⟨(R u29 Z1469 29),Z5270,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2187,(R (R Z5843 u56 56) u120 120),Z2187,Z2187⟩,⟨Z3016,Z6729,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3363,Z6984,(R u65 Z70 65)⟩,⟨(R u84 Z1033 84),Z4486,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5501,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2395 45),Z6102,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z300,Z3639,Z7266,Z300⟩,⟨Z1171,(R Z4644 u103 103),Z1171,Z1171⟩,⟨(R u44 Z1838 44),Z5610,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2587 49),Z6356,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u12 Z518 12),Z3873,Z7541,(R u12 Z518 12)⟩,⟨Z1357,(R (R Z5134 u56 56) u120 120),Z1357,Z1357⟩,⟨Z1999,(R (R Z5748 u56 56) u120 120),Z1999,Z1999⟩,⟨Z2807,Z6540,Z2807,Z2807⟩⟩,⟨⟨(R u80 Z819 80),Z4252,Z7810,(R u80 Z819 80)⟩,⟨(R u93 Z1493 93),Z5302,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2239 u108 108),Z5935,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3035 124),Z6762,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3456,Z7085,(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z4527,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1749,(R (R Z5528 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6138,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3684,Z7320,(R (R Z351 u72 72) u103 103)⟩,⟨Z1199,Z4674,Z1199,Z1199⟩,⟨(R Z1870 u108 108),(R (R Z5648 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2628,Z6404,Z2628,Z2628⟩⟩,⟨⟨Z564,Z4132,Z7618,Z564⟩,⟨Z1384,(R (R Z5174 u56 56) u120 120),Z1384,Z1384⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5777,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2928 113),Z6588,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z905 u20 20),Z4352,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1509 29),Z5430,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2303 45),Z5981,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6809,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3233 u64 64),Z6871,(R u65 Z24 65)⟩,⟨(R Z960 u20 20),Z4404,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1566 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2330 45),Z6022,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3528,Z7165,(R u65 Z227 65)⟩,⟨Z1119,(R (R Z4573 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1791,Z5557,Z1791,Z1791⟩,⟨(R u113 Z2521 113),Z6214,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3773,Z7491,(R u65 Z441 65)⟩,⟨(R u93 Z1293 93),(R (R Z4717 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1953,(R (R Z5698 u56 56) u120 120),Z1953,Z1953⟩,⟨(R u113 Z2719 113),Z6456,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4194,Z7706,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u12 Z1425 12),Z5229,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2161,Z5816,Z2161,Z2161⟩,⟨(R u124 Z2984 124),Z6681,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3318,Z6946,(R u1 Z42 1)⟩,⟨(R u84 Z1021 84),Z4452,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1628 u64 64),(R Z5483 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2362 109),Z6066,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z282,Z3595,Z7230,Z282⟩,⟨Z1145,Z4619,Z1145,Z1145⟩,⟨Z1825,(R (R Z5582 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u113 Z2554 113),Z6274,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z503,Z3843,Z7516,Z503⟩,⟨Z1342,Z5106,Z1342,Z1342⟩,⟨Z1973,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1973,Z1973⟩,⟨(R Z2781 u120 120),Z6496,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z746 u16 16),Z4230,Z7760,(R Z746 u16 16)⟩,⟨(R u29 Z1474 29),Z5275,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2198 44),Z5852,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3020 u60 60),Z6737,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3392,Z7011,(R u1 Z89 1)⟩,⟨(R u84 Z1037 84),(R (R Z4499 u56 56) u120 120),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5508,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2409 109),Z6116,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z307 8),Z3645,Z7278,(R u8 Z307 8)⟩,⟨Z1177,Z4652,Z1177,Z1177⟩,⟨Z1850,Z5615,Z1850,Z1850⟩,⟨(R u49 Z2591 49),Z6366,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z550,Z3877,Z7553,Z550⟩,⟨Z1362,Z5146,Z1362,Z1362⟩,⟨Z2030,(R (R Z5757 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2831,Z6552,Z2831,Z2831⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4322,Z7846,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1497 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 Z2247 44),Z5954,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3045,Z6768,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3463,Z7090,(R u65 Z127 65)⟩,⟨Z1091,Z4532,Z1091,Z1091⟩,⟨Z1753,Z5533,Z1753,Z1753⟩,⟨(R u49 Z2496 49),Z6150,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3733,Z7334,(R u8 Z357 8)⟩,⟨(R u8 Z1204 8),Z4686,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1894,(R Z5664 u103 103),Z1894,Z1894⟩,⟨(R (R Z2652 u20 20) u60 60),Z6414,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u12 Z573 12),Z4146,Z7641,(R u12 Z573 12)⟩,⟨Z1396,(R (R Z5179 u56 56) u120 120),Z1396,Z1396⟩,⟨(R u45 Z2084 45),(R (R Z5784 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,Z6608,Z2942,Z2942⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4356 u56 56) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1529 93),Z5436,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2313 109),Z5986,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6829,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 Z3243 128),Z6887,(R u65 Z28 65)⟩,⟨(R u84 Z969 84),Z4414,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1580 93),(R Z5465 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2334 45),Z6038,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z247,Z3540,Z7180,Z247⟩,⟨Z1128,Z4587,Z1128,Z1128⟩,⟨(R Z1812 u103 103),(R Z5561 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2525 49),Z6240,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z455,Z3797,Z7498,Z455⟩,⟨Z1316,Z4731,Z1316,Z1316⟩,⟨Z1960,(R (R Z5704 u56 56) u120 120),Z1960,Z1960⟩,⟨Z2742,Z6464,Z2742,Z2742⟩⟩,⟨⟨(R Z694 u16 16),Z4202,Z7710,(R Z694 u16 16)⟩,⟨(R u84 Z1444 84),(R (R Z5243 u56 56) u120 120),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2179,(R (R (R Z5824 u56 56) u103 103) u120 120),Z2179,Z2179⟩,⟨(R u124 Z2988 124),Z6692,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3325,Z6950,(R u65 Z62 65)⟩,⟨(R u84 Z1025 84),Z4462,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5489,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2381,Z6078,Z2381,Z2381⟩⟩,⟨⟨Z292,Z3616,Z7235,Z292⟩,⟨Z1154,(R Z4628 u103 103),Z1154,Z1154⟩,⟨(R u44 Z1829 44),Z5589,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2558 113),Z6284,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3850,Z7522,(R Z507 u76 76)⟩,⟨Z1348,(R (R Z5111 u56 56) u120 120),Z1348,Z1348⟩,⟨Z1980,Z5733,Z1980,Z1980⟩,⟨Z2785,Z6514,Z2785,Z2785⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4238 u56 56) u120 120),Z7773,(R u80 Z756 80)⟩,⟨(R u93 Z1485 93),(R Z5286 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2230,(R (R Z5859 u56 56) u120 120),Z2230,Z2230⟩,⟨(R u124 Z3026 124),Z6751,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3399,Z7042,(R u1 Z99 1)⟩,⟨(R u84 Z1041 84),Z4511,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1712,(R (R Z5517 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u109 Z2421 109),Z6124,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z320,Z3668,Z7309,Z320⟩,⟨Z1186,(R (R Z4658 u56 56) u120 120),Z1186,Z1186⟩,⟨Z1857,Z5623,Z1857,Z1857⟩,⟨(R u113 Z2605 113),Z6378,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z556,Z3881,Z7567,Z556⟩,⟨Z1370,Z5156,Z1370,Z1370⟩,⟨(R u8 Z2039 8),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6564,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4332,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),Z5420,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5962,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u124 Z3082 124),Z6773,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨Z141,Z3489,Z7099,Z141⟩,⟨Z1099,(R (R Z4539 u56 56) u120 120),Z1099,Z1099⟩,⟨Z1759,Z5540,Z1759,Z1759⟩,⟨(R u113 Z2508 113),Z6160,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3741,Z7341,(R u8 Z365 8)⟩,⟨Z1229,Z4691,Z1229,Z1229⟩,⟨(R Z1920 u103 103),Z5670,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6428,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4152,Z7652,(R u44 (R u12 Z580 12) 44)⟩,⟨Z1405,Z5186,Z1405,Z1405⟩,⟨(R u109 Z2115 109),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2956,Z6616,Z2956,Z2956⟩⟩,⟨⟨(R u84 Z924 84),Z4370,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1533 93),Z5442,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2317 109),Z5994,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6839,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3182 u64 64),Z6850,(R u1 Z11 1)⟩,⟨Z934,(R Z4390 u103 103),Z934,Z934⟩,⟨Z1553,(R (R Z5450 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u109 Z2322 109),Z6008,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3498,Z7124,(R (R Z189 u72 72) u76 76)⟩,⟨Z1108,Z4551,Z1108,Z1108⟩,⟨Z1765,Z5546,Z1765,Z1765⟩,⟨(R u113 Z2513 113),Z6186,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3762,Z7371,(R (R u8 Z377 8) u16 16)⟩,⟨(R u29 Z1255 29),(R (R Z4696 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1937,Z5679,Z1937,Z1937⟩,⟨Z2681,Z6440,Z2681,Z2681⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4173 u56 56) u120 120),Z7664,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1410,Z5211,Z1410,Z1410⟩,⟨Z2133,Z5800,Z2133,Z2133⟩,⟨(R Z2967 u60 60),Z6660,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R u124 Z3296 124) 128),Z6903,(R u65 Z34 65)⟩,⟨Z980,Z4426,Z980,Z980⟩,⟨(R u93 Z1591 93),(R Z5473 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2339 45),Z6052,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u8 Z260 8),Z3572,Z7204,(R u8 Z260 8)⟩,⟨Z1137,Z4602,Z1137,Z1137⟩,⟨Z1818,(R (R Z5568 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2530 49),Z6252,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u12 Z473 12),Z3820,Z7506,(R u12 Z473 12)⟩,⟨Z1328,Z5093,Z1328,Z1328⟩,⟨Z1965,Z5716,Z1965,Z1965⟩,⟨Z2768,Z6478,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z710 80),Z4214,Z7739,(R u80 Z710 80)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5258,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R Z2184 u108 108),(R (R (R Z5834 u56 56) u103 103) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3011,Z6720,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3337,Z6971,(R u65 Z67 65)⟩,⟨(R u84 Z1030 84),Z4470,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u128 Z1650 128),(R (R Z5495 u56 56) u120 120),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u45 Z2386 45),Z6088,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3632,Z7245,(R Z297 u72 72)⟩,⟨Z1167,(R (R (R Z4636 u56 56) u103 103) u120 120),Z1167,Z1167⟩,⟨(R u44 Z1835 44),(R (R Z5604 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2578 49),Z6353,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u12 Z513 12),Z3861,Z7534,(R u12 Z513 12)⟩,⟨Z1354,(R (R Z5123 u56 56) u120 120),Z1354,Z1354⟩,⟨Z1994,(R (R Z5739 u56 56) u120 120),Z1994,Z1994⟩,⟨Z2803,Z6534,Z2803,Z2803⟩⟩,⟨⟨(R u80 Z806 80),Z4248,Z7806,(R u80 Z806 80)⟩,⟨(R u93 Z1490 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2236 u108 108),Z5874,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3032 124),Z6758,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3452,Z7082,(R u1 Z104 1)⟩,⟨Z1065,(R Z4522 u103 103),Z1065,Z1065⟩,⟨Z1735,Z5525,Z1735,Z1735⟩,⟨(R u80 Z2470 80),Z6134,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3679,Z7315,(R (R Z348 u72 72) u103 103)⟩,⟨Z1196,Z4670,Z1196,Z1196⟩,⟨Z1867,(R (R Z5639 u56 56) u120 120),Z1867,Z1867⟩,⟨(R u113 Z2616 113),Z6392,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z561 u76 76),Z3886,Z7592,(R Z561 u76 76)⟩,⟨Z1380,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1380,Z1380⟩,⟨(R (R Z2077 u103 103) u120 120),Z5773,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2916,Z6582,Z2916,Z2916⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4342,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),Z5426,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2299 45),Z5976,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6798,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3209,Z6860,(R u65 Z21 65)⟩,⟨(R Z957 u20 20),Z4398,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1557 29),(R Z5456 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2326 109),Z6016,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z218,Z3506,Z7147,Z218⟩,⟨Z1116,(R Z4558 u103 103),Z1116,Z1116⟩,⟨Z1786,(R Z5551 u103 103),Z1786,Z1786⟩,⟨(R u113 Z2517 113),Z6196,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z429,Z3767,Z7390,Z429⟩,⟨(R u93 Z1286 93),(R (R Z4714 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1946,(R (R Z5689 u56 56) u120 120),Z1946,Z1946⟩,⟨(R u113 Z2708 113),Z6451,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4182,Z7688,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1414,Z5224,Z1414,Z1414⟩,⟨(R u44 Z2151 44),Z5809,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z2976 124),Z6676,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 (R u124 Z3303 124) 128),Z6918,(R u1 Z38 1)⟩,⟨(R u84 Z1018 84),Z4444,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1595 93),Z5480,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2359 109),Z6060,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z267,Z3589,Z7213,Z267⟩,⟨Z1142,(R (R Z4607 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1822,Z5576,Z1822,Z1822⟩,⟨(R u113 Z2551 113),Z6260,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z492,Z3830,Z7512,Z492⟩,⟨Z1335,Z5101,Z1335,Z1335⟩,⟨Z1969,Z5723,Z1969,Z1969⟩,⟨Z2778,Z6486,Z2778,Z2778⟩⟩,⟨⟨Z722,(R Z4224 u103 103),Z7746,Z722⟩,⟨(R u29 Z1470 29),Z5271,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2188 u108 108),Z5845,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3017,Z6731,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3368,Z6993,(R u65 Z71 65)⟩,⟨(R u84 Z1034 84),Z4490,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5502,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2396 45),Z6106,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R u8 Z302 8),Z3641,Z7267,(R u8 Z302 8)⟩,⟨Z1172,(R Z4646 u103 103),Z1172,Z1172⟩,⟨Z1845,Z5611,Z1845,Z1845⟩,⟨(R u49 Z2588 49),Z6360,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u12 Z519 12),Z3874,Z7542,(R u12 Z519 12)⟩,⟨Z1358,Z5139,Z1358,Z1358⟩,⟨Z2001,(R (R Z5749 u56 56) u120 120),Z2001,Z2001⟩,⟨(R Z2809 u56 56),Z6546,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4314,Z7834,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1494 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2240 u108 108),Z5938,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3037,Z6765,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3458,Z7086,(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z4528,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1750,Z5530,Z1750,Z1750⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6140,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R Z352 u103 103),Z3688,Z7323,(R Z352 u103 103)⟩,⟨Z1200,(R (R Z4677 u56 56) u120 120),Z1200,Z1200⟩,⟨Z1871,(R (R Z5649 u56 56) u120 120),Z1871,Z1871⟩,⟨(R (R Z2649 u56 56) u60 60),Z6408,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u12 Z567 12),Z4136,Z7625,(R u12 Z567 12)⟩,⟨Z1385,Z5176,Z1385,Z1385⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5778,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2933 113),Z6592,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4353 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1510 29),Z5432,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2304 45),Z5982,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3105,Z6813,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3234 u64 64),Z6875,(R u65 Z25 65)⟩,⟨Z962,(R (R Z4405 u56 56) u120 120),Z962,Z962⟩,⟨(R u29 Z1567 29),Z5462,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2331 45),Z6024,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3531,Z7175,(R u65 Z232 65)⟩,⟨Z1121,(R (R Z4575 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1799,Z5558,Z1799,Z1799⟩,⟨Z2522,Z6216,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z446 65),Z3774,Z7492,(R u65 Z446 65)⟩,⟨(R u93 Z1299 93),(R (R Z4718 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1954,Z5700,Z1954,Z1954⟩,⟨(R u113 Z2720 113),Z6458,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z671,Z4196,Z7707,Z671⟩,⟨Z1440,Z5230,Z1440,Z1440⟩,⟨Z2170,(R (R (R Z5819 u56 56) u103 103) u120 120),Z2170,Z2170⟩,⟨(R u124 Z2985 124),Z6682,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3319,Z6947,(R u1 Z43 1)⟩,⟨(R u84 Z1022 84),(R (R Z4454 u56 56) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5484 u56 56) u103 103) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2363 109),Z6068,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z283,Z3613,Z7232,Z283⟩,⟨Z1146,Z4620,Z1146,Z1146⟩,⟨(R u44 Z1826 44),(R (R Z5583 u56 56) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2555 113),Z6276,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z504,Z3845,Z7517,Z504⟩,⟨Z1343,Z5108,Z1343,Z1343⟩,⟨Z1974,(R Z5730 u103 103),Z1974,Z1974⟩,⟨(R Z2782 u120 120),Z6500,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z747 u16 16),Z4231,Z7761,(R Z747 u16 16)⟩,⟨(R u29 Z1475 29),(R (R Z5281 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u44 Z2199 44),(R (R Z5853 u56 56) u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3022 u60 60),Z6740,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3393,Z7014,(R u1 Z90 1)⟩,⟨(R u84 Z1038 84),(R (R Z4500 u56 56) u120 120),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5509,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2411 109),Z6118,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u8 Z308 8),Z3647,Z7285,(R u8 Z308 8)⟩,⟨Z1180,Z4654,Z1180,Z1180⟩,⟨Z1851,Z5616,Z1851,Z1851⟩,⟨(R u113 Z2602 113),Z6368,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z551,Z3878,Z7555,Z551⟩,⟨Z1364,Z5150,Z1364,Z1364⟩,⟨Z2032,(R Z5761 u103 103),Z2032,Z2032⟩,⟨(R (R Z2834 u103 103) u120 120),Z6554,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4326,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1498 93),Z5312,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5956,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3051,Z6769,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3464,Z7091,(R u65 Z128 65)⟩,⟨Z1095,Z4534,Z1095,Z1095⟩,⟨Z1754,(R Z5534 u103 103),Z1754,Z1754⟩,⟨(R u49 Z2505 49),Z6152,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3735,Z7335,(R u8 Z359 8)⟩,⟨(R u8 Z1209 8),Z4687,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z1905 109),Z5665,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6416,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4147,Z7643,(R u44 (R u12 Z574 12) 44)⟩,⟨Z1400,Z5182,Z1400,Z1400⟩,⟨(R u45 Z2095 45),(R (R Z5785 u56 56) u120 120),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2946,Z6610,Z2946,Z2946⟩⟩,⟨⟨(R u84 Z921 84),Z4362,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1530 93),Z5437,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2314 109),Z5988,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6830,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3254,Z6889,(R u65 Z29 65)⟩,⟨(R u84 Z970 84),Z4415,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1581 93),Z5466,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2335 45),Z6040,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u8 Z250 8),Z3542,Z7182,(R u8 Z250 8)⟩,⟨Z1131,Z4588,Z1131,Z1131⟩,⟨(R Z1813 u103 103),(R (R (R Z5562 u56 56) u103 103) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2526 49),Z6242,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z459,Z3799,Z7501,Z459⟩,⟨Z1321,Z4732,Z1321,Z1321⟩,⟨Z1961,Z5707,Z1961,Z1961⟩,⟨Z2743,Z6470,Z2743,Z2743⟩⟩,⟨⟨(R Z695 u16 16),Z4203,Z7725,(R Z695 u16 16)⟩,⟨(R u124 Z1446 124),Z5245,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2180,(R Z5827 u103 103),Z2180,Z2180⟩,⟨Z2989,Z6713,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3326,Z6951,(R u65 Z63 65)⟩,⟨(R u84 Z1026 84),Z4463,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u80 Z1640 80),(R (R Z5490 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2382,Z6080,Z2382,Z2382⟩⟩,⟨⟨Z293,Z3617,Z7238,Z293⟩,⟨Z1155,(R Z4630 u103 103),Z1155,Z1155⟩,⟨Z1830,(R Z5590 u103 103),Z1830,Z1830⟩,⟨Z2574,Z6286,Z2574,Z2574⟩⟩,⟨⟨(R Z508 u76 76),Z3852,Z7523,(R Z508 u76 76)⟩,⟨Z1349,Z5113,Z1349,Z1349⟩,⟨Z1983,(R (R Z5734 u56 56) u120 120),Z1983,Z1983⟩,⟨(R Z2786 u120 120),Z6516,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4239 u56 56) u120 120),Z7774,(R u80 Z757 80)⟩,⟨(R u93 Z1486 93),(R Z5287 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2231,(R (R Z5864 u56 56) u120 120),Z2231,Z2231⟩,⟨(R u124 Z3028 124),Z6752,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3410,Z7045,(R u1 Z100 1)⟩,⟨Z1042,Z4512,Z1042,Z1042⟩,⟨Z1723,Z5519,Z1723,Z1723⟩,⟨(R u109 Z2424 109),Z6126,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z326,Z3671,Z7310,Z326⟩,⟨Z1190,(R (R Z4659 u56 56) u120 120),Z1190,Z1190⟩,⟨Z1860,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1860,Z1860⟩,⟨(R u113 Z2612 113),Z6380,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z557,Z3882,Z7570,Z557⟩,⟨Z1374,(R (R Z5161 u56 56) u120 120),Z1374,Z1374⟩,⟨(R u8 Z2043 8),(R Z5766 u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6570,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4334,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),Z5421,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5964,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6774,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3491,Z7107,(R u12 (R u8 Z152 8) 12)⟩,⟨Z1101,Z4546,Z1101,Z1101⟩,⟨Z1760,Z5541,Z1760,Z1760⟩,⟨(R u113 Z2509 113),Z6164,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3756,Z7345,(R u8 Z366 8)⟩,⟨(R u84 Z1232 84),Z4692,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1924,Z5671,Z1924,Z1924⟩,⟨(R u84 Z2664 84),Z6430,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4154,Z7658,(R u44 (R u12 Z581 12) 44)⟩,⟨Z1406,(R (R Z5188 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u109 Z2116 109),(R Z5794 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2963,Z6620,Z2963,Z2963⟩⟩,⟨⟨(R u84 Z925 84),Z4376,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1534 93),Z5444,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2318 109),Z5996,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3158,Z6840,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3183,Z6851,(R u1 Z18 1)⟩,⟨Z936,(R Z4392 u103 103),Z936,Z936⟩,⟨(R u29 Z1554 29),Z5452,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2323 109),Z6010,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z194,Z3500,Z7129,Z194⟩,⟨Z1111,Z4552,Z1111,Z1111⟩,⟨Z1770,(R (R Z5547 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2514 113),Z6188,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3763,Z7374,(R (R u8 Z378 8) u16 16)⟩,⟨(R u29 Z1266 29),Z4702,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1940,(R Z5682 u103 103),Z1940,Z1940⟩,⟨(R u49 Z2682 49),Z6444,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4174 u56 56) u120 120),Z7665,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1411,Z5212,Z1411,Z1411⟩,⟨Z2136,Z5801,Z2136,Z2136⟩,⟨(R Z2970 u60 60),Z6664,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨Z35,(R u128 (R u124 Z3297 124) 128),Z6905,Z35⟩,⟨Z988,Z4428,Z988,Z988⟩,⟨(R u93 Z1592 93),Z5474,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2356 109),Z6054,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3574,Z7205,(R u8 Z261 8)⟩,⟨Z1138,Z4604,Z1138,Z1138⟩,⟨Z1819,Z5570,Z1819,Z1819⟩,⟨(R u49 Z2531 49),Z6254,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3821,Z7507,(R u12 Z475 12)⟩,⟨Z1329,Z5097,Z1329,Z1329⟩,⟨Z1966,(R Z5717 u103 103),Z1966,Z1966⟩,⟨Z2769,Z6480,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z711 80),Z4215,Z7742,(R u80 Z711 80)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5264 u56 56) u120 120),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R Z2185 u108 108),(R Z5837 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3012,Z6723,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3339,Z6974,(R u65 Z68 65)⟩,⟨(R u84 Z1031 84),Z4476,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5498,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2393 45),Z6090,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z298,Z3633,Z7246,Z298⟩,⟨Z1169,(R Z4642 u103 103),Z1169,Z1169⟩,⟨(R u44 Z1836 44),Z5606,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2579 49),Z6354,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 Z516 12),Z3866,Z7537,(R u12 Z516 12)⟩,⟨Z1355,Z5128,Z1355,Z1355⟩,⟨Z1996,(R (R Z5743 u56 56) u120 120),Z1996,Z1996⟩,⟨Z2804,Z6536,Z2804,Z2804⟩⟩,⟨⟨(R u80 Z807 80),Z4250,Z7808,(R u80 Z807 80)⟩,⟨(R u93 Z1491 93),Z5297,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2237 u108 108),Z5883,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3033 124),Z6759,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3454,Z7083,(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R Z4523 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1736,Z5526,Z1736,Z1736⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6136,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3680,Z7317,(R (R Z349 u72 72) u103 103)⟩,⟨Z1197,Z4671,Z1197,Z1197⟩,⟨(R Z1868 u108 108),Z5642,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2617 113),Z6396,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3935,Z7607,(R Z562 u76 76)⟩,⟨Z1381,(R Z5171 u103 103),Z1381,Z1381⟩,⟨(R (R Z2078 u72 72) u103 103),Z5774,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2921 113),Z6584,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4344,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2300 45),Z5978,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3093 124),Z6801,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,Z6861,(R u65 Z22 65)⟩,⟨(R Z958 u20 20),Z4400,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1564 29),Z5457,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2328 109),Z6018,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3525,Z7148,(R u65 Z221 65)⟩,⟨Z1117,(R Z4559 u103 103),Z1117,Z1117⟩,⟨Z1788,Z5552,Z1788,Z1788⟩,⟨(R u113 Z2518 113),Z6200,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3769,Z7489,(R u65 Z434 65)⟩,⟨(R u93 Z1287 93),(R (R Z4715 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1948,(R (R Z5694 u56 56) u120 120),Z1948,Z1948⟩,⟨(R u113 Z2713 113),Z6452,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4184,Z7689,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u12 Z1416 12),Z5225,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u44 Z2152 44),(R (R Z5812 u56 56) u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2978,Z6678,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R u124 Z3309 124) 128),Z6920,(R u1 Z39 1)⟩,⟨(R u84 Z1019 84),Z4446,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1606,(R Z5481 u103 103),Z1606,Z1606⟩,⟨(R u109 Z2360 109),Z6062,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z272,Z3591,Z7219,Z272⟩,⟨Z1143,(R (R Z4608 u56 56) u120 120),Z1143,Z1143⟩,⟨(R u44 Z1823 44),(R (R Z5577 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2552 113),Z6264,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z495,Z3837,Z7513,Z495⟩,⟨Z1336,Z5104,Z1336,Z1336⟩,⟨Z1971,Z5724,Z1971,Z1971⟩,⟨Z2779,Z6488,Z2779,Z2779⟩⟩,⟨⟨Z724,Z4226,Z7754,Z724⟩,⟨(R u29 Z1471 29),Z5272,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2189,(R (R Z5848 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3018,Z6732,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z87,Z3375,Z6995,Z87⟩,⟨(R u84 Z1035 84),Z4494,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5504 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2397 45),Z6108,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u8 Z303 8),Z3642,Z7269,(R u8 Z303 8)⟩,⟨Z1173,(R Z4647 u103 103),Z1173,Z1173⟩,⟨Z1847,Z5612,Z1847,Z1847⟩,⟨(R u49 Z2589 49),Z6362,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u12 Z522 12),Z3875,Z7543,(R u12 Z522 12)⟩,⟨Z1359,Z5141,Z1359,Z1359⟩,⟨Z2002,Z5752,Z2002,Z2002⟩,⟨(R Z2810 u56 56),Z6548,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4316,Z7835,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1495 93),Z5306,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2241,Z5942,Z2241,Z2241⟩,⟨Z3042,Z6766,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3460,Z7087,(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z4530,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1751,Z5531,Z1751,Z1751⟩,⟨(R u49 Z2490 49),Z6146,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3715,Z7324,(R u8 Z354 8)⟩,⟨Z1201,(R (R Z4679 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u45 Z1873 45),(R (R Z5659 u56 56) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6410,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u12 Z568 12),Z4138,Z7634,(R u12 Z568 12)⟩,⟨Z1386,Z5177,Z1386,Z1386⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5779 u56 56) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u113 Z2934 113),Z6596,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4354 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1527 93),Z5433,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2305 45),Z5983,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6818,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3235 u64 64),Z6876,(R u65 Z26 65)⟩,⟨(R u84 Z967 84),(R (R Z4406 u56 56) u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1568 29),Z5463,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2332 45),Z6030,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3533,Z7176,(R u65 Z233 65)⟩,⟨Z1124,(R (R Z4576 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1800,(R Z5559 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2523 49),Z6224,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3793,Z7493,(R u65 Z447 65)⟩,⟨Z1304,(R (R Z4719 u56 56) u120 120),Z1304,Z1304⟩,⟨Z1956,Z5701,Z1956,Z1956⟩,⟨Z2731,Z6460,Z2731,Z2731⟩⟩,⟨⟨(R Z692 u16 16),Z4198,Z7708,(R Z692 u16 16)⟩,⟨(R u84 Z1441 84),(R (R Z5231 u56 56) u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2171,(R Z5822 u103 103),Z2171,Z2171⟩,⟨(R u124 Z2986 124),Z6683,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3320,Z6948,(R u1 Z44 1)⟩,⟨(R u84 Z1023 84),(R (R Z4455 u56 56) u120 120),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5486 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2364 109),Z6070,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z290,Z3614,Z7233,Z290⟩,⟨Z1147,(R Z4623 u103 103),Z1147,Z1147⟩,⟨(R u44 Z1827 44),Z5586,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2556 113),Z6278,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z505,Z3847,Z7519,Z505⟩,⟨Z1345,Z5109,Z1345,Z1345⟩,⟨Z1975,(R Z5731 u103 103),Z1975,Z1975⟩,⟨(R Z2783 u120 120),Z6504,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z748 u16 16),Z4236,Z7770,(R Z748 u16 16)⟩,⟨(R u29 Z1483 29),Z5283,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2209,Z5855,Z2209,Z2209⟩,⟨(R Z3023 u60 60),Z6746,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3395,Z7029,(R u1 Z91 1)⟩,⟨(R u84 Z1039 84),Z4506,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5512,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2412 109),Z6120,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z309 8),Z3649,Z7307,(R u8 Z309 8)⟩,⟨Z1181,Z4656,Z1181,Z1181⟩,⟨Z1854,(R Z5617 u103 103),Z1854,Z1854⟩,⟨(R u113 Z2603 113),Z6370,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z554,Z3879,Z7558,Z554⟩,⟨Z1368,Z5152,Z1368,Z1368⟩,⟨(R u8 Z2034 8),(R Z5762 u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R Z2835 u120 120),Z6556,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4327,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1499 93),Z5418,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5958,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6770,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3465,Z7092,(R u65 Z129 65)⟩,⟨Z1096,Z4536,Z1096,Z1096⟩,⟨Z1755,Z5535,Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z6154,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3737,Z7339,(R u8 Z360 8)⟩,⟨(R u8 Z1215 8),Z4688,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z1906 109),Z5667,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6418,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4148,Z7644,(R u44 (R u12 Z575 12) 44)⟩,⟨Z1402,(R (R Z5183 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u45 Z2096 45),Z5788,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2952,Z6612,Z2952,Z2952⟩⟩,⟨⟨(R u84 Z922 84),Z4364,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1531 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2315 109),Z5990,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6831,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3263,Z6893,(R u65 Z30 65)⟩,⟨(R u84 Z971 84),Z4418,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1582 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2336 45),Z6046,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u8 Z251 8),Z3543,Z7185,(R u8 Z251 8)⟩,⟨Z1133,Z4596,Z1133,Z1133⟩,⟨(R Z1814 u103 103),(R Z5564 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2527 49),Z6244,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u12 Z462 12),Z3800,Z7502,(R u12 Z462 12)⟩,⟨Z1322,Z5063,Z1322,Z1322⟩,⟨Z1962,Z5710,Z1962,Z1962⟩,⟨Z2751,Z6472,Z2751,Z2751⟩⟩,⟨⟨Z696,Z4206,Z7733,Z696⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5248,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2181,(R (R (R Z5828 u56 56) u103 103) u120 120),Z2181,Z2181⟩,⟨Z2992,Z6714,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3327,Z6953,(R u65 Z64 65)⟩,⟨(R u84 Z1027 84),Z4464,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5492,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2383 45),Z6082,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3618,Z7239,(R Z294 u72 72)⟩,⟨Z1158,(R Z4632 u103 103),Z1158,Z1158⟩,⟨(R u44 Z1832 44),Z5592,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2575,Z6288,Z2575,Z2575⟩⟩,⟨⟨(R Z509 u76 76),Z3854,Z7525,(R Z509 u76 76)⟩,⟨Z1350,Z5114,Z1350,Z1350⟩,⟨Z1984,Z5736,Z1984,Z1984⟩,⟨Z2787,Z6520,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4240 u56 56) u120 120),Z7789,(R u80 Z758 80)⟩,⟨(R u93 Z1487 93),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2232,(R (R Z5865 u56 56) u120 120),Z2232,Z2232⟩,⟨(R u124 Z3029 124),Z6753,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3433,Z7054,(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),Z4514,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1729,Z5522,Z1729,Z1729⟩,⟨(R Z2433 u103 103),Z6128,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z340,Z3672,Z7311,Z340⟩,⟨Z1191,(R (R Z4660 u56 56) u120 120),Z1191,Z1191⟩,⟨Z1863,(R Z5631 u103 103),Z1863,Z1863⟩,⟨(R u113 Z2613 113),Z6382,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z558,Z3883,Z7576,Z558⟩,⟨Z1375,Z5163,Z1375,Z1375⟩,⟨(R u8 Z2045 8),(R Z5767 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2839 u103 103),Z6572,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4336,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1503 29),Z5422,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5966,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6776,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3493,Z7108,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1102,Z4547,Z1102,Z1102⟩,⟨Z1761,(R Z5543 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2510 113),Z6172,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3758,Z7354,(R u8 Z369 8)⟩,⟨(R u84 Z1238 84),(R (R Z4693 u56 56) u120 120),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1931,(R Z5672 u103 103),Z1931,Z1931⟩,⟨(R u124 Z2668 124),Z6432,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4156,Z7661,(R u44 (R u12 Z585 12) 44)⟩,⟨Z1407,(R (R Z5189 u56 56) u120 120),Z1407,Z1407⟩,⟨(R u109 Z2121 109),(R Z5795 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2964,Z6624,Z2964,Z2964⟩⟩,⟨⟨Z926,Z4378,Z926,Z926⟩,⟨(R u93 Z1535 93),Z5445,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2319 109),Z5998,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3179 u64 64),Z6842,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38592 ok38592)
