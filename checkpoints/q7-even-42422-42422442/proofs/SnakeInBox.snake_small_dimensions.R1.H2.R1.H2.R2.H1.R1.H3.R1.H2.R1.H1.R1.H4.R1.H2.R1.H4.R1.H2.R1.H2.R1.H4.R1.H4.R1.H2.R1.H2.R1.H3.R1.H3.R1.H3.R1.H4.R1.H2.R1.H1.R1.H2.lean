import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s22086 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819754099167117364) (lf 90117) (lf 90117)) (node (lf 90673421238059478307651620) (lf 9298167914032467279916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114362699792520) (lf 828752501791981604) (lf 114362699792520) (lf 114362699792520)) (node (lf 140204444672243) (lf 8781713118765142343716) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 5033287691) (lf 1008893184392282128) (lf 5033287691) (lf 5033287691)) (node (lf 12282405043) (lf 7896107283534492270646) (lf 12282405043) (lf 12282405043)) (node (lf 5839167561) (lf 1130537660042870852) (lf 5839167561) (lf 5839167561)) (lf 3178761)) (node (node (lf 47832447049751) (lf 9297942725255005323292) (lf 47832447049751) (lf 47832447049751)) (node (lf 136902151184565) (lf 17047683198) (lf 136902151184565) (lf 136902151184565)) (node (lf 942147) (lf 8707655911099364409352) (lf 942147) (lf 942147)) (lf 3293509)) (node (node (lf 1400995) (lf 105563719991326) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 698139315632504846) (lf 17114325175) (lf 17114325175)) (node (lf 15906676909) (lf 828740403741523982) (lf 15906676909) (lf 15906676909)) (lf 1335312))) (node (node (node (lf 1089541) (lf 1144014369366499382) (lf 1089541) (lf 1089541)) (node (lf 8707655931444491223180) (lf 7822284274044454305838) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963874826322060) (lf 882796796832153638) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 9372063017957968232630) (lf 9002839867066505691184) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 774704907278172292) (lf 136351521865744) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322573477) (lf 7822320312737077985344) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056415) (lf 129752774836328) (lf 2056415) (lf 2056415)) (lf 3375389)) (node (node (lf 1237141) (lf 105563585773596) (lf 1237141) (lf 1237141)) (node (lf 1564843) (lf 9372081019704308629600) (lf 1564843) (lf 1564843)) (node (lf 7852597349) (lf 6493893502061884063756) (lf 7852597349) (lf 7852597349)) (lf 3539291)) (node (node (lf 6912598055) (lf 1117010365935960094) (lf 6912598055) (lf 6912598055)) (node (lf 680003) (lf 137998239596558) (lf 680003) (lf 680003)) (node (lf 16040960209) (lf 7305649325995941199894) (lf 16040960209) (lf 16040960209)) (lf 10469531676))) (node (node (node (lf 13221666949) (lf 14362001475) (lf 13221666949) (lf 13221666949)) (node (lf 105015240155303) (lf 9371900848231422787630) (lf 105015240155303) (lf 105015240155303)) (node (lf 1744981) (lf 1130512369932877872) (lf 1744981) (lf 1744981)) (node (lf 8389566573) (lf 9076861048134287851600) (lf 8389566573) (lf 8389566573))) (node (node (lf 44531361898509) (lf 1144024264971190288) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633159703) (lf 9298167925027583557696) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980386013) (lf 5239505895649074839560) (lf 16980386013) (lf 16980386013)) (lf 3326251)) (node (node (lf 1269907) (lf 9371900838335818137628) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 882790748243132424) (lf 4094074909) (lf 4094074909)) (node (lf 7047274567) (lf 7674638245168773726220) (lf 7047274567) (lf 7047274567)) (lf 3342703)) (node (node (lf 7046832167) (lf 7084360466799689891884) (lf 7046832167) (lf 7046832167)) (node (lf 12027736550504451858498) (lf 1130517865612050452) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9224480056519836713138) (lf 7674593222366639472676) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1144003926154002462))) (node (node (node (lf 13355786375) (lf 1135030262339436640) (lf 13355786375) (lf 13355786375)) (node (lf 4362477615) (lf 8265042163909842763828) (lf 4362477615) (lf 4362477615)) (node (lf 1761367) (lf 138001058168888) (lf 1761367) (lf 1761367)) (lf 8523849825)) (node (node (lf 1220629) (lf 138555109113872) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 9298167929425630068808) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321375) (lf 6125057697579801018376) (lf 15101321375) (lf 15101321375)) (lf 3359035)) (node (node (lf 8191210140077751713934) (lf 9371720695450234617886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 698136016963354636) (lf 4362592311) (lf 4362592311)) (node (lf 16040943819) (lf 7305649321597894688782) (lf 16040943819) (lf 16040943819)) (lf 3359103)) (node (node (lf 3154485291) (lf 8265042159511796252716) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 882790749182656534) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905641205941) (lf 9002839860469435924516) (lf 136905641205941) (lf 136905641205941)) (lf 1135001672419401772)))) (node (node (node (node (lf 1204357) (lf 954870335466537012) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 9372080991117006307372) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027415693) (lf 891802896575283236) (lf 14027415693) (lf 14027415693)) (node (lf 140204444672215) (lf 8707655927592038826022) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7453250302387237781643) (lf 864785690750451728) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 16644489270) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 189122443133000) (lf 108862053875782) (lf 189122443133000) (lf 189122443133000)) (lf 3195149)) (node (node (lf 10256777044239291965446) (lf 98966515908636) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 499755) (lf 9298167936022699835476) (lf 499755) (lf 499755)) (node (lf 1990885) (lf 7305793433487435923464) (lf 1990885) (lf 1990885)) (lf 3227975)) (node (node (lf 6778363941) (lf 116558836432926) (lf 6778363941) (lf 6778363941)) (node (lf 9371810785588483047582) (lf 738668412469018638) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16980484325) (lf 891790798524825614) (lf 16980484325) (lf 16980484325)) (lf 16644333584))) (node (node (node (lf 4630585349) (lf 963875879145463872) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 9298023799943902789678) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 91269867831334) (lf 1712209) (lf 1712209)) (node (lf 16712122612) (lf 9076861030542101807152) (lf 16712122612) (lf 16712122612))) (node (node (lf 25840603750411) (lf 1008906378532012048) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702322458773) (lf 117660629778496) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 134150821412968) (lf 1728667) (lf 1728667)) (lf 3490077)) (node (node (lf 1515671) (lf 9298023790048298139676) (lf 1515671) (lf 1515671)) (node (lf 1466523) (lf 698136016694919176) (lf 1466523) (lf 1466523)) (node (lf 7315693637) (lf 6051198665889813790732) (lf 7315693637) (lf 7315693637)) (lf 3228003)) (node (node (lf 127005338427527) (lf 9298167906335885885470) (lf 127005338427527) (lf 127005338427527)) (node (lf 1728707) (lf 698140415546802196) (lf 1728707) (lf 1728707)) (node (lf 15973843152) (lf 9076536757075279380502) (lf 15973843152) (lf 15973843152)) (lf 1008913529384468508))) (node (node (node (lf 1006706695) (lf 2031651) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221903) (lf 9371909855430677545006) (lf 131403519221903) (lf 131403519221903)) (node (lf 7852433429) (lf 138000521297968) (lf 7852433429) (lf 7852433429)) (lf 1139548161054572732)) (node (node (lf 26939175837705) (lf 2031632) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730988573316399126) (lf 117661166649416) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2072797) (lf 7674476113383164837896) (lf 2072797) (lf 2072797)) (lf 3506477)) (node (node (lf 10478164980977407000588) (lf 9371909845535072895004) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107741) (lf 936833943771676680) (lf 8389107741) (lf 8389107741)) (node (lf 6912794663) (lf 7674728317161321299980) (lf 6912794663) (lf 6912794663)) (lf 3309941)) (node (node (lf 3825606693) (lf 1116991675177533484) (lf 3825606693) (lf 3825606693)) (node (lf 118210990497927) (lf 1130533258775068692) (lf 118210990497927) (lf 118210990497927)) (node (lf 13724936101522781667380) (lf 6789194542823244169252) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 819749701120606252))) (node (node (node (lf 11208417415) (lf 139654621061246) (lf 11208417415) (lf 11208417415)) (node (lf 3288702993) (lf 138550545711156) (lf 3288702993) (lf 3288702993)) (node (lf 7986667543) (lf 1130534360702631992) (lf 7986667543) (lf 7986667543)) (lf 211114554818624)) (node (node (lf 10537312403) (lf 86871887822876) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558581) (lf 123159530176596) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843297) (lf 738665112659066888) (lf 1843297) (lf 1843297)) (lf 3506491)) (node (node (lf 1581215) (lf 9297942726354516951070) (lf 1581215) (lf 1581215)) (node (lf 4228309039) (lf 747682759690207244) (lf 4228309039) (lf 4228309039)) (node (lf 68726792478765) (lf 9076536752677232869390) (lf 68726792478765) (lf 68726792478765)) (lf 3211649)) (node (node (lf 11611234443) (lf 16644407340) (lf 11611234443) (lf 11611234443)) (node (lf 4899512329) (lf 1062934734277804054) (lf 4899512329) (lf 4899512329)) (node (lf 139104664330421) (lf 7674737337554715590692) (lf 139104664330421) (lf 139104664330421)) (lf 819750800632234030)))) (node (node (node (node (lf 1204359) (lf 1144013269854871604) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 100067235512366) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906513093) (lf 1062939682415673380) (lf 15906513093) (lf 15906513093)) (node (lf 136905775308983) (lf 828753597881057318) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 24740957921293) (lf 900815587817930768) (lf 24740957921293) (lf 24740957921293)) (node (lf 29140480991253) (lf 8265105215404137693238) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608356753915930) (lf 1130534361642156102) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408145)) (node (node (lf 12282224791) (lf 1116991674103791644) (lf 12282224791) (lf 12282224791)) (node (lf 1007667) (lf 1117015867252277334) (lf 1007667) (lf 1007667)) (node (lf 1990887) (lf 891787499989942280) (lf 1990887) (lf 1990887)) (lf 3178833)) (node (node (lf 810742502000967812) (lf 138549069316126) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575601) (lf 828747553117241358) (lf 12953575601) (lf 12953575601)) (node (lf 69826438324271) (lf 6493992585651732906004) (lf 69826438324271) (lf 69826438324271)) (lf 139646432993296))) (node (node (node (lf 4630814725) (lf 1144019869408149568) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060943) (lf 9371846805035894243374) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101206729) (lf 1130534359494672422) (lf 15101206729) (lf 15101206729)) (node (lf 16712106168) (lf 1098979471933636664) (lf 16712106168) (lf 16712106168))) (node (node (lf 783713206178758790) (lf 900825483422728208) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 139650862661696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321749) (lf 1071986464089030764) (lf 6510321749) (lf 6510321749)) (lf 3440927)) (node (node (lf 12416360585) (lf 9298059818845317169180) (lf 12416360585) (lf 12416360585)) (node (lf 2056347) (lf 1130485978969063432) (lf 2056347) (lf 2056347)) (node (lf 15906676933) (lf 6493992581253686394892) (lf 15906676933) (lf 15906676933)) (lf 3228009)) (node (node (lf 1035927981061849222) (lf 9372080983420424912926) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295834821) (lf 1130494775867523092) (lf 14295834821) (lf 14295834821)) (node (lf 15839396016) (lf 7305739397988488773654) (lf 15839396016) (lf 15839396016)) (lf 819744752982736926))) (node (node (node (lf 1543626759) (lf 17046986878) (lf 1543626759) (lf 1543626759)) (node (lf 8781442908838841073806) (lf 1135043457217167406) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134705007206597) (lf 1107982275759226928) (lf 134705007206597) (lf 134705007206597)) (lf 8523800687)) (node (node (lf 10035244958226898321416) (lf 136353669611536) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 135802102669479) (lf 139651399532616) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510338135) (lf 6493893499862860808200) (lf 6510338135) (lf 6510338135)) (lf 3506479)) (node (node (lf 10537312397) (lf 1135043456009207836) (lf 10537312397) (lf 10537312397)) (node (lf 16980123837) (lf 1062934733338279944) (lf 16980123837) (lf 16980123837)) (node (lf 16577781959) (lf 6051198666989325418510) (lf 16577781959) (lf 16577781959)) (lf 3449251)) (node (node (lf 7046897701) (lf 100067101294636) (lf 7046897701) (lf 7046897701)) (node (lf 8486466154191170060422) (lf 1107970730417373204) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905641320661) (lf 792723701350400036) (lf 136905641320661) (lf 136905641320661)) (lf 11543273516))) (node (node (node (lf 40133315338245) (lf 136349911056400) (lf 40133315338245) (lf 40133315338245)) (node (lf 11879702701) (lf 8265105214304626065460) (lf 11879702701) (lf 11879702701)) (node (lf 135804116066455) (lf 936856485035114564) (lf 135804116066455) (lf 135804116066455)) (lf 3260675)) (node (node (lf 12147990677) (lf 7084324429206577840156) (lf 12147990677) (lf 12147990677)) (node (lf 1405158271937331252) (lf 123159664394326) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 794717) (lf 6789149491433807593480) (lf 794717) (lf 794717)) (lf 3440961)) (node (node (lf 1843393) (lf 1116991674238009374) (lf 1843393) (lf 1843393)) (node (lf 8523341871) (lf 882790748511567884) (lf 8523341871) (lf 8523341871)) (node (lf 1639370194860933164) (lf 7674593210272011567118) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 94568939094032)) (node (node (lf 8633859947400709554314) (lf 1117009267363840044) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 1130537656955863062) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150688575524852891828) (lf 9076689887159191650340) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 954870335063883822)))) (node (node (node (node (lf 1335435) (lf 1008913531129298998) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 9297978763947629002798) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906611397) (lf 792724804284579878) (lf 15906611397) (lf 15906611397)) (node (lf 140204310323383) (lf 1098969576328986662) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 95118293049477) (lf 819754091852234768) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 9371954895824997842998) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2056413) (lf 138002668781648) (lf 2056413) (lf 2056413)) (lf 3293461)) (node (node (lf 118208171532435) (lf 8264961085922410414108) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 1144050659156279382) (lf 1548459) (lf 1548459)) (node (lf 1925283) (lf 1107960283043528712) (lf 1925283) (lf 1925283)) (lf 3211609)) (node (node (lf 8412526040113556504708) (lf 1117009266424315934) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 1130512367651176462) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114718439) (lf 9076861015148939018260) (lf 17114718439) (lf 17114718439)) (lf 810737553593761820))) (node (node (node (lf 10000375941) (lf 963880277192015907) (lf 10000375941) (lf 10000375941)) (node (lf 91277957880799342247591950) (lf 138550143057966) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14430150867) (lf 1130504673351368752) (lf 14430150867) (lf 14430150867)) (node (lf 2089211) (lf 936856481612562500) (lf 2089211) (lf 2089211))) (node (node (lf 95668115988614) (lf 136352327270416) (lf 95668115988614) (lf 95668115988614)) (node (lf 34638441930775) (lf 8265105220901695832128) (lf 34638441930775) (lf 34638441930775)) (node (lf 6241820701) (lf 1108015261108060268) (lf 6241820701) (lf 6241820701)) (lf 3309861)) (node (node (lf 237595) (lf 16644276252) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 792718755695558664) (lf 4362575917) (lf 4362575917)) (node (lf 15369543845) (lf 8781388846397831544844) (lf 15369543845) (lf 15369543845)) (lf 3260781)) (node (node (lf 2617548809) (lf 8264925065921484406828) (lf 2617548809) (lf 2617548809)) (node (lf 14295801989) (lf 1130504671472320532) (lf 14295801989) (lf 14295801989)) (node (lf 16443662547) (lf 6494001601647080685604) (lf 16443662547) (lf 16443662547)) (lf 963857187447529502))) (node (node (node (lf 4765048839) (lf 1144030862041055299) (lf 4765048839) (lf 4765048839)) (node (lf 1450033) (lf 1116992775226048564) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364884) (lf 891813891691561016) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1148555360443678910)) (node (node (lf 1543675923) (lf 1144031961552699408) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 9298113886230101524552) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376054815) (lf 639585920856735752) (lf 6376054815) (lf 6376054815)) (lf 3408183)) (node (node (lf 34636696838159) (lf 7084324430306089467934) (lf 34636696838159) (lf 34636696838159)) (node (lf 12684992669) (lf 1098963530357309448) (lf 12684992669) (lf 12684992669)) (node (lf 7449976939) (lf 6493929531958414721038) (lf 7449976939) (lf 7449976939)) (lf 3391869)) (node (node (lf 7046832137) (lf 105564659515436) (lf 7046832137) (lf 7046832137)) (node (lf 57729259987013) (lf 792718756635082774) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104933028069) (lf 7231952429390097743908) (lf 139104933028069) (lf 139104933028069)) (lf 1008900885470511148))) (node (node (node (lf 13490004101) (lf 783713199668314128) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 9371954894725486215220) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 1062957274601717828) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326211)) (node (node (lf 14295670933) (lf 9371720694350722990108) (lf 14295670933) (lf 14295670933)) (node (lf 12953526455) (lf 16644833376) (lf 12953526455) (lf 12953526455)) (node (lf 876645) (lf 9002758780282980319240) (lf 876645) (lf 876645)) (lf 3178821)) (node (node (lf 352291) (lf 7896026205547059920926) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 1062934733606715404) (lf 12953575583) (lf 12953575583)) (node (lf 15906726061) (lf 792711606722494478) (lf 15906726061) (lf 15906726061)) (lf 100066497314832)) (node (node (lf 59926672416805) (lf 1117010366875484204) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614601) (lf 1130494776941264932) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826975031351) (lf 9076734923155465437220) (lf 69826975031351) (lf 69826975031351)) (lf 1135002774548742190))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864790088998453300) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421184014633310388236) (lf 9371954890327439704108) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114362699776136) (lf 828752499644497956) (lf 114362699776136) (lf 114362699776136)) (node (lf 136905775538391) (lf 9076861023945032040484) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 9597722763) (lf 1134993975837704208) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 8265042165009354391606) (lf 12148170899) (lf 12148170899)) (node (lf 6510272585) (lf 1107993270875504708) (lf 6510272585) (lf 6510272585)) (lf 3211529)) (node (node (lf 10256632915856606773254) (lf 9371729701549977747484) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622837) (lf 139654889193596) (lf 16711622837) (lf 16711622837)) (node (lf 106994141370981130044981282) (lf 7674674271766769500168) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342661)) (node (node (lf 1466531) (lf 8265042151815214858270) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 1130485979371716622) (lf 12819226783) (lf 12819226783)) (node (lf 2072813) (lf 8707691943194918322190) (lf 2072813) (lf 2072813)) (lf 116559171977232))) (node (node (node (lf 872488965) (lf 12886237248) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486540) (lf 7896071250339426730030) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472298791052) (lf 1130511269750145062) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 9150697582724241866934) (lf 7305793455477668479024) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1171471) (lf 1144013269854748688) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 8265042170506912530496) (lf 103916265447589) (lf 103916265447589)) (node (lf 1826971) (lf 138004547862632) (lf 1826971) (lf 1826971)) (lf 3391773)) (node (node (lf 10134659209) (lf 7822284264148849655836) (lf 10134659209) (lf 10134659209)) (node (lf 1564827) (lf 1144052860461236348) (lf 1564827) (lf 1564827)) (node (lf 7047258181) (lf 7231763265011608305676) (lf 7047258181) (lf 7047258181)) (lf 3318163)) (node (node (lf 6912663591) (lf 9298122870339612098590) (lf 6912663591) (lf 6912663591)) (node (lf 1614019) (lf 1062934733740933134) (lf 1614019) (lf 1614019)) (node (lf 16040960177) (lf 7674584207470803320854) (lf 16040960177) (lf 16040960177)) (lf 963856087935901724))) (node (node (node (lf 13221798021) (lf 15033720928) (lf 13221798021) (lf 13221798021)) (node (lf 97318524477583) (lf 8265105211006091182126) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933397) (lf 936845489918836784) (lf 5704933397) (lf 5704933397)) (node (lf 114852565098911132447113276) (lf 1108015258624950376) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 26939175854089) (lf 14227767312) (lf 26939175854089) (lf 26939175854089)) (node (lf 93694038668630720082395158) (lf 9371954901322555981888) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810645) (lf 6051162634893771505672) (lf 1810645) (lf 1810645)) (lf 3375405)) (node (node (lf 1269899) (lf 8265105201110486532124) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 1130511267736879112) (lf 8389107765) (lf 8389107765)) (node (lf 7047274535) (lf 792710507210866700) (lf 7047274535) (lf 7047274535)) (lf 3482023)) (node (node (lf 3825524745) (lf 7379508371979579588652) (lf 3825524745) (lf 3825524745)) (node (lf 12027664485213765386246) (lf 85222084116500) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 2007157) (lf 747687705076613156) (lf 2007157) (lf 2007157)) (lf 1144001175226966046))) (node (node (node (lf 10134610055) (lf 1144037461594194016) (lf 10134610055) (lf 10134610055)) (node (lf 3288719377) (lf 116560312827956) (lf 3288719377) (lf 3288719377)) (node (lf 5839151127) (lf 1062950677531951160) (lf 5839151127) (lf 5839151127)) (lf 8523849793)) (node (node (lf 46732801187861) (lf 139654620758032) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 9371954905720602493000) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114587351) (lf 6493992579054663139336) (lf 17114587351) (lf 17114587351)) (lf 3391803)) (node (node (lf 1302685) (lf 6715398556030482104350) (lf 1302685) (lf 1302685)) (node (lf 4362592303) (lf 698139315498287116) (lf 4362592303) (lf 4362592303)) (node (lf 16040943787) (lf 7674584203072756809742) (lf 16040943787) (lf 16040943787)) (lf 3383707)) (node (node (lf 7181033515) (lf 9371846803936382615596) (lf 7181033515) (lf 7181033515)) (node (lf 5436416069) (lf 1130511268676403222) (lf 5436416069) (lf 5436416069)) (node (lf 136905641074869) (lf 9076626836764408348708) (lf 136905641074869) (lf 136905641074869)) (lf 1144008874291871788)))) (node (node (node (node (lf 1335429) (lf 1008905283517022260) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 7084360467899201519662) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906463941) (lf 1130512369127571492) (lf 15906463941) (lf 15906463941)) (node (lf 140204444672183) (lf 9076590809066900946982) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1155085) (lf 1008900880973791248) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 138550679928886) (lf 1482805) (lf 1482805)) (node (lf 189122443116616) (lf 138001997692998) (lf 189122443116616) (lf 189122443116616)) (lf 3211535)) (node (node (lf 10671546515) (lf 7822230220953321111580) (lf 10671546515) (lf 10671546515)) (node (lf 516147) (lf 9371954912317672259668) (lf 516147) (lf 516147)) (node (lf 1876163) (lf 7674728314962298044424) (lf 1876163) (lf 1876163)) (lf 3260743)) (node (node (lf 88255274414894044026257412) (lf 117658348077086) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 747682759824424974) (lf 1581121) (lf 1581121)) (node (lf 139104127590573) (lf 936826794798612494) (lf 139104127590573) (lf 139104127590573)) (lf 138549404860432))) (node (node (node (lf 1409392645) (lf 1008911880586788928) (lf 1409392645) (lf 1409392645)) (node (lf 26941189349415) (lf 9371810776238875213870) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750363153) (lf 137999850209318) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905708437688) (lf 891813888269008952) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 9961448974183116652550) (lf 136351656099856) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 123158187999296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056395) (lf 138005084799080) (lf 2056395) (lf 2056395)) (lf 3522845)) (node (node (lf 12416376969) (lf 9371810766343270563868) (lf 12416376969) (lf 12416376969)) (node (lf 2056371) (lf 698139315229851656) (lf 2056371) (lf 2056371)) (node (lf 7852564549) (lf 6493920523659648335884) (lf 7852564549) (lf 7852564549)) (lf 3309923)) (node (node (lf 819750800901554310) (lf 9371954882630858309662) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1613893) (lf 1130485979774369812) (lf 1613893) (lf 1613893)) (node (lf 15973843120) (lf 6494001593950499291158) (lf 15973843120) (lf 15973843120)) (lf 774708756708950046))) (node (node (node (lf 1543577607) (lf 2031683) (lf 1543577607) (lf 1543577607)) (node (lf 96218744414351) (lf 1117015864567922734) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 1062946279485440048) (lf 64327135043605) (lf 64327135043605)) (lf 1139548160517701820)) (node (node (lf 44531361882121) (lf 16912449552) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957927) (lf 123158724870216) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810589) (lf 630578721601978376) (lf 1810589) (lf 1810589)) (lf 3359023)) (node (node (lf 10478164998020038606868) (lf 1117015863359963164) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 1130517864806744072) (lf 12953559221) (lf 12953559221)) (node (lf 16577847527) (lf 7674737324360576057356) (lf 16577847527) (lf 16577847527)) (lf 3252619)) (node (node (lf 3288637449) (lf 9297969755648862617644) (lf 3288637449) (lf 3288637449)) (node (lf 1035945575462789314) (lf 1130534358286712852) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13724904574675183108148) (lf 7231916400593078714404) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 864785697394393132))) (node (node (node (lf 13355901063) (lf 1144052854756982908) (lf 13355901063) (lf 13355901063)) (node (lf 35737416605713) (lf 139650057355316) (lf 35737416605713) (lf 35737416605713)) (node (lf 65426780905495) (lf 1130537659237564472) (lf 65426780905495) (lf 65426780905495)) (lf 3162371)) (node (node (lf 12147925139) (lf 8264852999531353325596) (lf 12147925139) (lf 12147925139)) (node (lf 3825655861) (lf 16644735060) (lf 3825655861) (lf 3825655861)) (node (lf 6510338129) (lf 8707601867903835865096) (lf 6510338129) (lf 6510338129)) (lf 3350935)) (node (node (lf 1843359) (lf 9371729702649489375262) (lf 1843359) (lf 1843359)) (node (lf 4228309023) (lf 1130494775330652172) (lf 4228309023) (lf 4228309023)) (node (lf 68726792429613) (lf 6494001589552452780046) (lf 68726792429613) (lf 68726792429613)) (lf 89620666875920)) (node (node (lf 15772000427) (lf 138550008840236) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 1130533258909286422) (lf 57729259970569) (lf 57729259970569)) (node (lf 9298276040563618513108) (lf 891802893152731172) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 864786796906020910)))) (node (node (node (node (lf 1335431) (lf 12215148598) (lf 1335431) (lf 1335431)) (node (lf 130304007577765) (lf 7896026214343152943150) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027366541) (lf 1071946881670430756) (lf 14027366541) (lf 14027366541)) (node (lf 140204310421719) (lf 9002839861568947552294) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9887652990688889487364) (lf 11677319184) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64324987412517) (lf 1117010367546572854) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827037) (lf 1130537660177088582) (lf 1827037) (lf 1827037)) (lf 3457297)) (node (node (lf 14429708439) (lf 9371756723147742019612) (lf 14429708439) (lf 14429708439)) (node (lf 94905178124558540946620442) (lf 9298167937122211463254) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1892547) (lf 936823496263729160) (lf 1892547) (lf 1892547)) (lf 3244369)) (node (node (lf 1026919682631049378) (lf 139648580960286) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953559225) (lf 1130504671069667342) (lf 12953559225) (lf 12953559225)) (node (lf 1648378493627318318) (lf 6789140490831622602772) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 734173611149213724))) (node (node (node (lf 9463472261) (lf 1144019866924638272) (lf 9463472261) (lf 9463472261)) (node (lf 61026049777679) (lf 117659421818926) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712329) (lf 1098969578946330662) (lf 1712329) (lf 1712329)) (node (lf 1024123) (lf 9076861034940148318264) (lf 1024123) (lf 1024123))) (node (node (lf 86871016292486) (lf 12885426192) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002857885867424645268) (lf 8265096213702441074752) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389402717) (lf 1130534364192292972) (lf 8389402717) (lf 8389402717)) (lf 3473695)) (node (node (lf 1515657) (lf 9371846795140289593372) (lf 1515657) (lf 1515657)) (node (lf 9224227824150015983770) (lf 738675560167014408) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906676901) (lf 6789140486433576091660) (lf 15906676901) (lf 15906676901)) (lf 3309929)) (node (node (lf 8486322024707295297670) (lf 7084333445201925619756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369576645) (lf 792718756500865044) (lf 15369576645) (lf 15369576645)) (node (lf 1990771) (lf 828744801788035094) (lf 1990771) (lf 1990771)) (lf 864777994370547742))) (node (node (node (lf 2617368583) (lf 17046683715) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715651726) (lf 1144050656471924782) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134704470204565) (lf 1130538758212337712) (lf 134704470204565) (lf 134704470204565)) (lf 115457101795695841518534718)) (node (node (lf 10035389090457605750796) (lf 1135023662652096528) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 135802102669463) (lf 7896161336625625464904) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523620447) (lf 6789041405042750504968) (lf 8523620447) (lf 8523620447)) (lf 3391797)) (node (node (lf 12684861581) (lf 1144050655263965212) (lf 12684861581) (lf 12684861581)) (node (lf 12685058221) (lf 1130533257969762312) (lf 12685058221) (lf 12685058221)) (node (lf 16577781927) (lf 6124985643284297842702) (lf 16577781927) (lf 16577781927)) (lf 3187075)) (node (node (lf 7046733833) (lf 8264961094718503436332) (lf 7046733833) (lf 7046733833)) (node (lf 1035945575395639430) (lf 738675561106538518) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905641320629) (lf 8707655926492527198244) (lf 136905641320629) (lf 136905641320629)) (lf 13087637548))) (node (node (node (lf 4899086345) (lf 1134992876326060048) (lf 4899086345) (lf 4899086345)) (node (lf 12953460911) (lf 1117010367412355124) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568553951430) (lf 1130517868833275972) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3285391)) (node (node (lf 14295474325) (lf 94568469331996) (lf 14295474325) (lf 14295474325)) (node (lf 106115288719541) (lf 16644751446) (lf 106115288719541) (lf 106115288719541)) (node (lf 794705) (lf 7674593206973476683784) (lf 794705) (lf 794705)) (lf 3473729)) (node (node (lf 123158188507292) (lf 9371756724247253647390) (lf 123158188507292) (lf 123158188507292)) (node (lf 8523341855) (lf 1130512367516958732) (lf 8523341855) (lf 8523341855)) (node (lf 1639378441399517228) (lf 747675610448707598) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 95668450738192)) (node (node (lf 1417261) (lf 9298113870836938735660) (lf 1417261) (lf 1417261)) (node (lf 7047028745) (lf 1107970730551590934) (lf 7047028745) (lf 7047028745)) (node (lf 9298262528114529304756) (lf 936838889426518052) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 1008901984982138926)))) (node (node (node (node (lf 1597579) (lf 136351656992822) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 9371765740242601426990) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906414733) (lf 1130500274633703462) (lf 15906414733) (lf 15906414733)) (node (lf 140204310192311) (lf 9076861025044543668262) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10537246853) (lf 900818886352863248) (lf 10537246853) (lf 10537246853)) (node (lf 93091568025198314593337364) (lf 1135043457754038326) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810587) (lf 1062963871671484496) (lf 1810587) (lf 1810587)) (lf 3162391)) (node (node (lf 118208171532423) (lf 9297978754052024352796) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548443) (lf 9372081014206750490710) (lf 1548443) (lf 1548443)) (node (lf 1990819) (lf 9076861008551869251592) (lf 1990819) (lf 1990819)) (lf 3277145)) (node (node (lf 1368103) (lf 9298113863140357341214) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 936833944174329870) (lf 565315) (lf 565315)) (node (lf 16040911023) (lf 6125057705276382412822) (lf 16040911023) (lf 16040911023)) (lf 819744752848519196))) (node (node (node (lf 11074117765) (lf 963880284506996808) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122169870) (lf 139649654702126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309199059) (lf 882802294390292528) (lf 16309199059) (lf 16309199059)) (node (lf 2056435) (lf 9076861041537218084932) (lf 2056435) (lf 2056435))) (node (node (lf 783713206178758790) (lf 13422362640) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772698647) (lf 1117010368217661504) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369885) (lf 1130538762238869612) (lf 8389369885) (lf 8389369885)) (lf 3162407)) (node (node (lf 253979) (lf 138548935098396) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 1130500272620437512) (lf 4362575901) (lf 4362575901)) (node (lf 1892455) (lf 6494001588452941152268) (lf 1892455) (lf 1892455)) (lf 3162479)) (node (node (lf 7046750245) (lf 1116988376642601004) (lf 7046750245) (lf 7046750245)) (node (lf 15369543813) (lf 882790749048438804) (lf 15369543813) (lf 15369543813)) (node (lf 16443662515) (lf 6789149506826970382372) (lf 16443662515) (lf 16443662515)) (lf 963857187447791646))) (node (node (node (lf 9597689991) (lf 1135024762163740739) (lf 9597689991) (lf 9597689991)) (node (lf 3288719405) (lf 105565196386356) (lf 3288719405) (lf 3288719405)) (node (lf 1098995421161226388) (lf 1130512370469748792) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1148555360443547838)) (node (node (lf 10134659219) (lf 136354475016208) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 1117010368754532424) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523603999) (lf 8707502788712033533960) (lf 8523603999) (lf 8523603999)) (lf 3424567)) (node (node (lf 10551816850382935736334) (lf 94568603549726) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091053) (lf 1130537656016338952) (lf 16980091053) (lf 16980091053)) (node (lf 7449960491) (lf 6125057700878335901710) (lf 7449960491) (lf 7449960491)) (lf 3416479)) (node (node (lf 7046897673) (lf 7896071249239915102252) (lf 7046897673) (lf 7046897673)) (node (lf 5436416071) (lf 1130500273559961622) (lf 5436416071) (lf 5436416071)) (node (lf 139104933028053) (lf 7305739405685070168100) (lf 139104933028053) (lf 139104933028053)) (lf 1008913530458210348))) (node (node (node (lf 109960357789828) (lf 810734797835190288) (lf 109960357789828) (lf 109960357789828)) (node (lf 3691421747) (lf 105565330604086) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553853078) (lf 1130533261996294212) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3482023)) (node (node (lf 7822230220957683957892) (lf 95667980976156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136902151184567) (lf 138553498501216) (lf 136902151184567) (lf 136902151184567)) (node (lf 942181) (lf 6789194527430081380360) (lf 942181) (lf 942181)) (lf 3195205)) (node (node (lf 417827) (lf 8264961087021922041886) (lf 417827) (lf 417827)) (node (lf 17114341567) (lf 1098963530625744908) (lf 17114341567) (lf 17114341567)) (node (lf 16980484331) (lf 9002803819577788989454) (lf 16980484331) (lf 16980484331)) (lf 105564055535632)) (node (node (lf 59926672416781) (lf 9298122878036193493036) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455598217) (lf 792723704772952100) (lf 114912455598217) (lf 114912455598217)) (node (lf 13798732086116386258998) (lf 1062939679261524004) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 1135002771931029550))))) (node (node (node (node (node (lf 1106053) (lf 12080930868) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 1135043457082949676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1925323) (lf 1130504672546062372) (lf 1925323) (lf 1925323)) (node (lf 136905775538359) (lf 6789194543922755797030) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11476770955) (lf 1144001175226662928) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 9371846809433940754486) (lf 16308936883) (lf 16308936883)) (node (lf 6510256201) (lf 1130538759554515012) (lf 6510256201) (lf 6510256201)) (lf 3260681)) (node (node (lf 10256777031044682629126) (lf 7084360458003596869660) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711688377) (lf 1117010369559838804) (lf 16711688377) (lf 16711688377)) (node (lf 1892581) (lf 828737105206640648) (lf 1892581) (lf 1892581)) (lf 3162439)) (node (node (lf 1351717) (lf 9298059819944828796958) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 738668406630473742) (lf 17114325167) (lf 17114325167)) (node (lf 16980484269) (lf 7674728318260832927758) (lf 16980484269) (lf 16980484269)) (lf 116553870237712))) (node (node (node (lf 1409359877) (lf 12885450816) (lf 1409359877) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 8265006131814288850990) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970471896088716) (lf 1130512369261789222) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 9372063017957162926262) (lf 882802290967740464) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 17043571204107) (lf 12214255632) (lf 17043571204107) (lf 17043571204107)) (node (lf 101716973625493) (lf 9371846814931498893376) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728715) (lf 130852286480488) (lf 1728715) (lf 1728715)) (lf 3440925)) (node (node (lf 12416376981) (lf 8265006121918684200988) (lf 12416376981) (lf 12416376981)) (node (lf 2056383) (lf 698134917183275016) (lf 2056383) (lf 2056383)) (node (lf 7047258149) (lf 7674485122781442850828) (lf 7047258149) (lf 7047258149)) (lf 3514795)) (node (node (lf 88859811120685952352403462) (lf 9371909846634584522782) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 1098963530759962638) (lf 1630403) (lf 1630403)) (node (lf 16040730801) (lf 738672809240461334) (lf 16040730801) (lf 16040730801)) (lf 1008892084880695324))) (node (node (node (lf 7231862348606289805445) (lf 15033172035) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403519221927) (lf 1117010367009701934) (lf 131403519221927) (lf 131403519221927)) (node (lf 7852433477) (lf 1130517867491098672) (lf 7852433477) (lf 7852433477)) (node (lf 1139548161054703836) (lf 9076870070726705397868) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 44531361898505) (lf 14362001424) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855654) (lf 1135043458425126976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353237) (lf 6124949611188743929864) (lf 16980353237) (lf 16980353237)) (lf 3391789)) (node (node (lf 1286173) (lf 1117010365801742364) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 891797947497889800) (lf 4094009373) (lf 4094009373)) (node (lf 7449927751) (lf 7674674273965792755724) (lf 7449927751) (lf 7449927751)) (lf 3195253)) (node (node (lf 7046897703) (lf 98967589650476) (lf 7046897703) (lf 7046897703)) (node (lf 12027736542807803314182) (lf 137998642249748) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 68727329169461) (lf 8707610890496253411364) (lf 68727329169461) (lf 68727329169461)) (lf 783720904101576748))) (node (node (node (lf 11208351879) (lf 1144037463741677664) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622097) (lf 123157382692916) (lf 35737416622097) (lf 35737416622097)) (node (lf 7986667591) (lf 1130533261190987832) (lf 7986667591) (lf 7986667591)) (lf 8523620417)) (node (node (lf 10182981046450943836164) (lf 1144052852273938448) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651826838) (lf 1135043458961997896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967038111) (lf 6789140484234552836104) (lf 14967038111) (lf 14967038111)) (lf 3440955)) (node (node (lf 12953313437) (lf 95668115193886) (lf 12953313437) (lf 12953313437)) (node (lf 4362592287) (lf 1130484879725854732) (lf 4362592287) (lf 4362592287)) (node (lf 9224444023324234301610) (lf 738668411193950222) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408255)) (node (node (lf 90068884478223274941366282) (lf 117659287601196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 85222218334230) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104664461525) (lf 7674728330355460833316) (lf 139104664461525) (lf 139104664461525)) (lf 1144008871808360492)))) (node (node (node (node (lf 1597573) (lf 1135006073083625524) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 98967723868206) (lf 95119232770189) (lf 95119232770189)) (node (lf 13624713357) (lf 90170356203556) (lf 13624713357) (lf 13624713357)) (node (lf 136905775440087) (lf 7305739406784581795878) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 24740152582155) (lf 1135001672419213328) (lf 24740152582155) (lf 24740152582155)) (node (lf 31339638579237) (lf 139650191573046) (lf 31339638579237) (lf 31339638579237)) (node (lf 778333) (lf 1062958374113345606) (lf 778333) (lf 778333)) (lf 3244303)) (node (node (lf 14429642899) (lf 7896017197248293535772) (lf 14429642899) (lf 14429642899)) (node (lf 516139) (lf 1135043459767304276) (lf 516139) (lf 516139)) (node (lf 1876131) (lf 882780300735184904) (lf 1876131) (lf 1876131)) (lf 3293511)) (node (node (lf 99517413499013) (lf 123155906297886) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 1130494775464869902) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16980484269) (lf 9076861011850404134926) (lf 16980484269) (lf 16980484269)) (lf 138546787147792))) (node (node (node (lf 4630618117) (lf 1135012670153392192) (lf 4630618117) (lf 4630618117)) (node (lf 26941189316623) (lf 8265042160611307880494) (lf 26941189316623) (lf 26941189316623)) (node (lf 184723389874192) (lf 1062940781927301158) (lf 184723389874192) (lf 184723389874192)) (node (lf 136905708437688) (lf 9076689898154307928120) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 96217938911371) (lf 1135007169977434128) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 16644571200) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1663131) (lf 135250333057128) (lf 1663131) (lf 1663131)) (lf 3359007)) (node (node (lf 1220745) (lf 109961632350236) (lf 1220745) (lf 1220745)) (node (lf 1400987) (lf 1130484879457419272) (lf 1400987) (lf 1400987)) (node (lf 6778560549) (lf 6051207673089068548108) (lf 6778560549) (lf 6778560549)) (lf 3178857)) (node (node (lf 1035927981531652258) (lf 1135043456143425566) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11953940559313576148996) (lf 738675560972320788) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130857723101360) (lf 6789149499130388987926) (lf 130857723101360) (lf 130857723101360)) (lf 783715955963707422))) (node (node (node (lf 2617319431) (lf 16912769148) (lf 2617319431) (lf 2617319431)) (node (lf 7010555477762724118670) (lf 9298167915131978907694) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762974726246480931749908) (lf 1130533260654116912) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9335178535360133824700)) (node (node (lf 44533509398541) (lf 17046683664) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015777091751) (lf 16644636744) (lf 105015777091751) (lf 105015777091751)) (node (lf 16980353181) (lf 6051171642093026263048) (lf 16980353181) (lf 16980353181)) (lf 3408175)) (node (node (lf 10478164998020038606860) (lf 9298167905236374257692) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 85221278810120) (lf 12953559213) (lf 12953559213)) (node (lf 16040911047) (lf 936825695286984716) (lf 16040911047) (lf 16040911047)) (lf 3277175)) (node (node (lf 7046832165) (lf 9371756731943835041836) (lf 7046832165) (lf 7046832165)) (node (lf 963880284776317062) (lf 1098963531162615828) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13724936101521842143284) (lf 7305703376888051138596) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 900814494413422636))) (node (node (node (lf 13356032135) (lf 1144052852273938499) (lf 13356032135) (lf 13356032135)) (node (lf 4362477585) (lf 8265096207105371308084) (lf 4362477585) (lf 4362477585)) (node (lf 135804116164807) (lf 1130538758749208632) (lf 135804116164807) (lf 135804116164807)) (lf 3195139)) (node (node (lf 14295408787) (lf 9297870667660967264284) (lf 14295408787) (lf 14295408787)) (node (lf 4362543159) (lf 138552693194836) (lf 4362543159) (lf 4362543159)) (node (lf 794719) (lf 9002749773083725561864) (lf 794719) (lf 794719)) (lf 3375425)) (node (node (lf 1581213) (lf 98966650126366) (lf 1581213) (lf 1581213)) (node (lf 8523341879) (lf 792718755963994124) (lf 8523341879) (lf 8523341879)) (node (lf 1639378441399517284) (lf 6789149494732342476814) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 85766403489808)) (node (node (lf 11745452171) (lf 139649520484396) (lf 11745452171) (lf 11745452171)) (node (lf 7047094345) (lf 1130534358420930582) (lf 7047094345) (lf 7047094345)) (node (lf 9298276040563618513076) (lf 8707755005684329529380) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 11678277678)))) (node (node (node (node (lf 1597575) (lf 12214362166) (lf 1597575) (lf 1597575)) (node (lf 103915728511117) (lf 8264961095818015064110) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832771213) (lf 1130534359360454692) (lf 14832771213) (lf 14832771213)) (node (lf 140204310421687) (lf 936839988938145830) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 95118293049483) (lf 1008901980485435408) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339638464533) (lf 1117015865104793654) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810643) (lf 1130538759688732742) (lf 1810643) (lf 1810643)) (lf 3178773)) (node (node (lf 14429642887) (lf 100066027552796) (lf 14429642887) (lf 14429642887)) (node (lf 1564861) (lf 9371954913417183887446) (lf 1564861) (lf 1564861)) (node (lf 1892515) (lf 1062924286098735112) (lf 1892515) (lf 1892515)) (lf 3424597)) (node (node (lf 1026915284114751620) (lf 7896161313535881281566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953559217) (lf 882790748645785614) (lf 12953559217) (lf 12953559217)) (node (lf 17114718443) (lf 7674584206371291693076) (lf 17114718443) (lf 17114718443)) (lf 774708756574732316))) (node (node (node (lf 11074084997) (lf 13423108168) (lf 11074084997) (lf 11074084997)) (node (lf 91276186993368266130636814) (lf 123156980039726) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1843409) (lf 1130537658029604902) (lf 1843409) (lf 1843409)) (node (lf 1040507) (lf 7674737355146901635140) (lf 1040507) (lf 1040507))) (node (node (lf 95667109314694) (lf 954868679756480528) (lf 95667109314694) (lf 95667109314694)) (node (lf 1499191) (lf 1117009268706017344) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 1099008061853302892) (lf 6510321693) (lf 6510321693)) (lf 3490079)) (node (node (lf 101165137297544) (lf 117658213859356) (lf 101165137297544) (lf 101165137297544)) (node (lf 1548349) (lf 747682759421771784) (lf 1548349) (lf 1548349)) (node (lf 16443547845) (lf 7305649320498383061004) (lf 16443547845) (lf 16443547845)) (lf 3195245)) (node (node (lf 3288653861) (lf 95669054717996) (lf 3288653861) (lf 3288653861)) (node (lf 125908377215173) (lf 1130500273425743892) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986913395) (lf 9076626829067826954262) (lf 7986913395) (lf 7986913395)) (lf 10940039198))) (node (node (node (lf 4764852231) (lf 963886874261880867) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715618958) (lf 9372080992216517935150) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098999269653364932) (lf 882806692436803640) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140204310388927)) (node (node (lf 10035389090457605750792) (lf 1144030862041055248) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 135801968418983) (lf 8265096218100487585864) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510338079) (lf 7305550239107557474312) (lf 6510338079) (lf 6510338079)) (lf 3424565)) (node (node (lf 8117414155484147122316) (lf 9372080982320913285148) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 1071941932593037320) (lf 12685058205) (lf 12685058205)) (node (lf 15503777959) (lf 6789068429939049660430) (lf 15503777959) (lf 15503777959)) (lf 3219847)) (node (node (lf 3825606665) (lf 9297978762848117375020) (lf 3825606665) (lf 3825606665)) (node (lf 1646665) (lf 747682760361295894) (lf 1646665) (lf 1646665)) (node (lf 139104664576213) (lf 8781442902787499622436) (lf 139104664576213) (lf 139104664576213)) (lf 954857689941966892))) (node (node (node (lf 9740205138888510980100) (lf 1144000075715018768) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460909) (lf 1117015864970575924) (lf 12953460909) (lf 12953460909)) (node (lf 999917328870719638) (lf 107762542248004) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293443)) (node (node (lf 12147925125) (lf 1116987276057215004) (lf 12147925125) (lf 12147925125)) (node (lf 12416639157) (lf 138552827412566) (lf 12416639157) (lf 12416639157)) (node (lf 123709958095056) (lf 747672311913824264) (lf 123709958095056) (lf 123709958095056)) (lf 3522881)) (node (node (lf 303139) (lf 7084369466302363254814) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 936833944040112140) (lf 12953575607) (lf 12953575607)) (node (lf 16980484331) (lf 6789194530728616263694) (lf 16980484331) (lf 16980484331)) (lf 98966985670672)) (node (node (lf 26941055131685) (lf 9371900847131911159852) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614661) (lf 1130538756467507222) (lf 114912455614661) (lf 114912455614661)) (node (lf 9298276040562678857908) (lf 8707800041680603316260) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 1008913530592428078)))) (node (node (node (node (lf 1335443) (lf 1135007172595253302) (lf 1335443) (lf 1335443)) (node (lf 6936768500368374268044) (lf 7379562416274619760686) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472298791108) (lf 828753601303609382) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 9372063017957968363734) (lf 7305739412282139934768) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 11610988677) (lf 12080021520) (lf 11610988677) (lf 11610988677)) (node (lf 93091568025196665124454420) (lf 1144050657008795702) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1827027) (lf 1130537660848177232) (lf 1827027) (lf 1827027)) (lf 3277079)) (node (node (lf 118209782210711) (lf 9371765730346996776988) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056381) (lf 1135043460572610656) (lf 2056381) (lf 2056381)) (node (lf 8929278100447367282850) (lf 6051171644292049518604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359067)) (node (node (lf 3691372583) (lf 9371900839435329765406) (lf 3691372583) (lf 3691372583)) (node (lf 581699) (lf 1130517865209397262) (lf 581699) (lf 581699)) (node (lf 17114718383) (lf 6493992586751244533782) (lf 17114718383) (lf 17114718383)) (lf 900809546141335580))) (node (node (node (lf 13221601413) (lf 14228414548) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122137102) (lf 8265096203806836424750) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16309215443) (lf 1130511270421233712) (lf 16309215443) (lf 16309215443)) (node (lf 2056427) (lf 936857581124190278) (lf 2056427) (lf 2056427))) (node (node (lf 9346855575561) (lf 963880277192015888) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508503) (lf 9371909865326282195008) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101305045) (lf 1130537662861443182) (lf 15101305045) (lf 15101305045)) (lf 3260711)) (node (node (lf 1286299) (lf 139648446742556) (lf 1286299) (lf 1286299)) (node (lf 8389140541) (lf 828747552714588168) (lf 8389140541) (lf 8389140541)) (node (lf 7449944167) (lf 7674593209172499939340) (lf 7449944167) (lf 7449944167)) (lf 3244399)) (node (node (lf 3825606695) (lf 9297942734051098345516) (lf 3825606695) (lf 3825606695)) (node (lf 8412670170696942895236) (lf 1130511268542185492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577880275) (lf 7231871364596804927524) (lf 16577880275) (lf 16577880275)) (lf 1008895937332641822))) (node (node (node (lf 10134560903) (lf 1144031961552699427) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622125) (lf 8265006135112823734324) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002017000365523092) (lf 1130517868027969592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1148555359906676926)) (node (node (lf 12013723795) (lf 1135030259721961488) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 9371909869724328706120) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321431) (lf 9002650693891923230728) (lf 15101321431) (lf 15101321431)) (lf 3473719)) (node (node (lf 10551960982613777399830) (lf 8264916051025648255006) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091037) (lf 1107970729612066824) (lf 16980091037) (lf 16980091037)) (node (lf 16040960235) (lf 6493992582353198022670) (lf 16040960235) (lf 16040960235)) (lf 3506557)) (node (node (lf 10920724719606016802824) (lf 8265006130714777223212) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 7047028807) (lf 828747553654112278) (lf 7047028807) (lf 7047028807)) (node (lf 139104933028021) (lf 7674674287159932289060) (lf 139104933028021) (lf 139104933028021)) (lf 136350985904172))) (node (node (node (lf 1006739467) (lf 819741997224149008) (lf 1006739467) (lf 1006739467)) (node (lf 3557187603) (lf 8265006136212335362102) (lf 3557187603) (lf 3557187603)) (node (lf 9076798001593970114710) (lf 1130534361507938372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3514795)) (node (node (lf 1237015) (lf 8264925057125391384604) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 139653010145376) (lf 16711622839) (lf 16711622839)) (node (lf 942183) (lf 7674638242969750470664) (lf 942183) (lf 942183)) (lf 3227973)) (node (node (lf 1351843) (lf 9297978755151535980574) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 1130537656284774412) (lf 12819292335) (lf 12819292335)) (node (lf 16980484325) (lf 7231952417295469838350) (lf 16980484325) (lf 16980484325)) (lf 109962102112272)) (node (node (lf 59926403915789) (lf 9371909854331165917228) (lf 59926403915789) (lf 59926403915789)) (node (lf 114362699792580) (lf 1130500274499485732) (lf 114362699792580) (lf 114362699792580)) (node (lf 13798700558169410289718) (lf 1098968476817358884) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 1144009973803499566))))) (node (node (node (node (node (lf 1138821) (lf 12080144436) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307602444) (lf 1144050656337707052) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663115) (lf 882795697320525860) (lf 1663115) (lf 1663115)) (node (lf 140204444672231) (lf 792724800862027814) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 11476787339) (lf 783720896249823248) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 123157516910646) (lf 16308953267) (lf 16308953267)) (node (lf 189121772027976) (lf 1130517868967493702) (lf 189121772027976) (lf 189121772027976)) (lf 3326217)) (node (node (lf 10256777044238822162438) (lf 7379508363183486566428) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1116998273120780468) (lf 1117015867118059604) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1925349) (lf 9076626821371245559816) (lf 1925349) (lf 1925349)) (lf 3211591)) (node (node (lf 3557138469) (lf 9371846796239801221150) (lf 3557138469) (lf 3557138469)) (node (lf 17114325151) (lf 738675560569667598) (lf 17114325151) (lf 17114325151)) (node (lf 1941677) (lf 7674737325460087685134) (lf 1941677) (lf 1941677)) (lf 123156241842192))) (node (node (node (lf 2483101701) (lf 954868679756505152) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488437388) (lf 1116998272381616174) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472298741900) (lf 1130517866820010022) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 9372058511608756486326) (lf 891809490222497840) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 25840603766799) (lf 963870381587218448) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 116561118134336) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056403) (lf 138004682096744) (lf 2056403) (lf 2056403)) (lf 3473693)) (node (node (lf 1237129) (lf 1116998271173656604) (lf 1237129) (lf 1237129)) (node (lf 1466539) (lf 1130480481410842632) (lf 1466539) (lf 1466539)) (node (lf 7852630117) (lf 639588119879991308) (lf 7852630117) (lf 7852630117)) (lf 3162467)) (node (node (lf 127005875364007) (lf 1117015863494180894) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 1130537656418992142) (lf 1663171) (lf 1663171)) (node (lf 15906513073) (lf 8781388851895389683734) (lf 15906513073) (lf 15906513073)) (lf 1008895937198424092))) (node (node (node (lf 1105927) (lf 15033983072) (lf 1105927) (lf 1105927)) (node (lf 131404458762415) (lf 9298122879135705120814) (lf 131404458762415) (lf 131404458762415)) (node (lf 5704818709) (lf 96767425970224) (lf 5704818709) (lf 5704818709)) (node (lf 1139548161054703804) (lf 9076897092324469669996) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 44533509398543) (lf 15033171984) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104730989123407855638) (lf 1144050657679884352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832803997) (lf 6493884492663606050824) (lf 14832803997) (lf 14832803997)) (lf 3457325)) (node (node (lf 10478020865789331144716) (lf 9298122869240100470812) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107757) (lf 1130512367248523272) (lf 8389107757) (lf 8389107757)) (node (lf 7986798663) (lf 9076626823570268815372) (lf 7986798663) (lf 7986798663)) (lf 3277173)) (node (node (lf 7046750217) (lf 8264952087519248678956) (lf 7046750217) (lf 7046750217)) (node (lf 98531217821732469624815622) (lf 1062934734143586324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13724936101522781798484) (lf 9002758795676143108132) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 810742501865848876))) (node (node (node (lf 13355835527) (lf 138555109433468) (lf 13355835527) (lf 13355835527)) (node (lf 4362477613) (lf 16644472884) (lf 4362477613) (lf 4362477613)) (node (lf 5839052823) (lf 1071957876786708536) (lf 5839052823) (lf 5839052823)) (lf 8389402689)) (node (node (lf 10182981059645083369476) (lf 6420178592157042720796) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515577) (lf 1144050658216755272) (lf 1515577) (lf 1515577)) (node (lf 17114587295) (lf 7674584199774221926408) (lf 17114587295) (lf 17114587295)) (lf 3473723)) (node (node (lf 15100797085) (lf 8264925058224903012382) (lf 15100797085) (lf 15100797085)) (node (lf 8523358271) (lf 738675560435449868) (lf 8523358271) (lf 8523358271)) (node (lf 1941613) (lf 8781388847497343172622) (lf 1941613) (lf 1941613)) (lf 3506559)) (node (node (lf 11745468587) (lf 123156845821996) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 137998776467478) (lf 7047028805) (lf 7047028805)) (node (lf 139104664461493) (lf 882795693897973796) (lf 139104664461493) (lf 139104664461493)) (lf 810743601377476654)))) (node (node (node (node (lf 1138823) (lf 1144013272338382900) (lf 1138823) (lf 1138823)) (node (lf 103915728511141) (lf 8264952088618760306734) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906463885) (lf 137999715991588) (lf 15906463885) (lf 15906463885)) (node (lf 136905775440055) (lf 7674674288259443916838) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 24740152582149) (lf 864786790262095888) (lf 24740152582149) (lf 24740152582149)) (node (lf 31339638579221) (lf 8265096208204882935862) (lf 31339638579221) (lf 31339638579221)) (node (lf 1007709) (lf 1130533262130511942) (lf 1007709) (lf 1007709)) (lf 3375377)) (node (node (lf 10671546503) (lf 8264952078723155656732) (lf 10671546503) (lf 10671546503)) (node (lf 417835) (lf 1144050659022061652) (lf 417835) (lf 417835)) (node (lf 1925351) (lf 7674737322161552801800) (lf 1925351) (lf 1925351)) (lf 3342663)) (node (node (lf 125906229502117) (lf 16644292638) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575609) (lf 792718756098211854) (lf 12953575609) (lf 12953575609)) (node (lf 1957999) (lf 6125057704176870785044) (lf 1957999) (lf 1957999)) (lf 139648916504592))) (node (node (node (lf 4630683653) (lf 1135012667535679552) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060967) (lf 9298059828740921819182) (lf 61026184060967) (lf 61026184060967)) (node (lf 1513262256791027728) (lf 1130533259983028262) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16712122552) (lf 936849884542795832) (lf 16712122552) (lf 16712122552))) (node (node (lf 96217938911367) (lf 1144014369366392848) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 138551351017536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956932425629850) (lf 138005219033192) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408159)) (node (node (lf 1515669) (lf 8265042150715703230492) (lf 1515669) (lf 1515669)) (node (lf 2056363) (lf 698140414741495816) (lf 2056363) (lf 2056363)) (node (lf 16443613413) (lf 6125057699778824273932) (lf 16443613413) (lf 16443613413)) (lf 3211625)) (node (node (lf 1035923583015338118) (lf 1144050655398182942) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115941660810297348) (lf 747682760227078164) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15973613744) (lf 6789194535126662774806) (lf 15973613744) (lf 15973613744)) (lf 810737553727979550))) (node (node (node (lf 4764803079) (lf 16912449603) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959783715651750) (lf 9371954891426951331886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704470319301) (lf 1130537658700693552) (lf 134704470319301) (lf 134704470319301)) (lf 2089087)) (node (node (lf 44533509398537) (lf 1008922871206674448) (lf 44533509398537) (lf 44533509398537)) (node (lf 101717107859607) (lf 138551887888456) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 6124958618387998687240) (lf 1826911) (lf 1826911)) (lf 3457327)) (node (node (lf 85837127663780156267462668) (lf 9371954881531346681884) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 137997836943368) (lf 12953559197) (lf 12953559197)) (node (lf 16040911015) (lf 9076861010750892507148) (lf 16040911015) (lf 16040911015)) (lf 3342711)) (node (node (lf 3825508361) (lf 7084369473998944649260) (lf 3825508361) (lf 3825508361)) (node (lf 1035937878814244998) (lf 1130537656821645332) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104933028083) (lf 7674638258362913259556) (lf 139104933028083) (lf 139104933028083)) (lf 11544059948))) (node (node (node (lf 1122313) (lf 711654505045000208) (lf 1122313) (lf 1122313)) (node (lf 106114751783085) (lf 1117009267900710964) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804653068487) (lf 1130512371275055172) (lf 135804653068487) (lf 135804653068487)) (lf 3219847)) (node (node (lf 10537312389) (lf 9371657643955939688476) (lf 10537312389) (lf 10537312389)) (node (lf 4362543157) (lf 139652204838996) (lf 4362543157) (lf 4362543157)) (node (lf 6510321745) (lf 6494001586253917896712) (lf 6510321745) (lf 6510321745)) (lf 3408193)) (node (node (lf 1843357) (lf 8264952079822667284510) (lf 1843357) (lf 1843357)) (node (lf 4228243487) (lf 828747552983023628) (lf 4228243487) (lf 4228243487)) (node (lf 13429788191944845590572) (lf 7231871352502177021966) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 89620801110032)) (node (node (lf 15772016811) (lf 8265096202707324796972) (lf 15772016811) (lf 15772016811)) (node (lf 5436416009) (lf 1098963531296833558) (lf 5436416009) (lf 5436416009)) (node (lf 9298276040563618382004) (lf 8781541981979301953572) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 954858789453594670)))) (node (node (node (node (lf 1204363) (lf 1008906383028650038) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 1116992774823395374) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906513037) (lf 1107975678689460260) (lf 15906513037) (lf 15906513037)) (node (lf 140204310323415) (lf 1062940778773151782) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11610988683) (lf 1135002771930857488) (lf 11610988683) (lf 11610988683)) (node (lf 93089501971846011145191444) (lf 9298167919530025418806) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810635) (lf 114359612014672) (lf 1810635) (lf 1810635)) (lf 3277077)) (node (node (lf 14429905047) (lf 7896026204447548293148) (lf 14429905047) (lf 14429905047)) (node (lf 1548467) (lf 1135043459901522006) (lf 1548467) (lf 1548467)) (node (lf 1990891) (lf 1098953083654569992) (lf 1990891) (lf 1990891)) (lf 3178841)) (node (node (lf 1026919682161262724) (lf 8265096195010743402526) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953526449) (lf 1130511268139532302) (lf 12953526449) (lf 12953526449)) (node (lf 16040943791) (lf 738671709728833556) (lf 16040943791) (lf 16040943791)) (lf 783715955829489692))) (node (node (node (lf 13221568645) (lf 13423370312) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122169894) (lf 16644423726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206729) (lf 828759098861748272) (lf 15101206729) (lf 15101206729)) (node (lf 2072827) (lf 891820485338775620) (lf 2072827) (lf 2072827))) (node (node (lf 95668115988618) (lf 1008911876090232848) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339772796967) (lf 9371900858127027437632) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369941) (lf 1130537662727225452) (lf 8389369941) (lf 8389369941)) (lf 3522847)) (node (node (lf 1269787) (lf 123155772080156) (lf 1269787) (lf 1269787)) (node (lf 4362575925) (lf 1130494775062216712) (lf 4362575925) (lf 4362575925)) (node (lf 16443547813) (lf 7674584201973245181964) (lf 16443547813) (lf 16443547813)) (lf 3244397)) (node (node (lf 3825524773) (lf 7895990184446622285868) (lf 3825524773) (lf 3825524773)) (node (lf 15369674949) (lf 828747553519894548) (lf 15369674949) (lf 15369674949)) (node (lf 16577896691) (lf 9076861016248450646038) (lf 16577896691) (lf 16577896691)) (lf 10603749406))) (node (node (node (lf 4764917767) (lf 963886881576763476) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 8264961099116549947444) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990909030104334484) (lf 1130511270958104632) (lf 990909030104334484) (lf 990909030104334484)) (lf 1148555360443678942)) (node (node (lf 10035389090457605734408) (lf 136353803845648) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 135801968418967) (lf 1117009269242888264) (lf 135801968418967) (lf 135801968418967)) (node (lf 8523604055) (lf 7674485120582419595272) (lf 8523604055) (lf 8523604055)) (lf 3359031)) (node (node (lf 1302559) (lf 6420241643651337650206) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 1130534357481406472) (lf 16980091061) (lf 16980091061)) (node (lf 1621353597059760200) (lf 6051207674188580175886) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3375485)) (node (node (lf 7046897713) (lf 9371765739143089799212) (lf 7046897713) (lf 7046897713)) (node (lf 4899528773) (lf 1130494776001740822) (lf 4899528773) (lf 4899528773)) (node (lf 139104664576181) (lf 9076590807967389319204) (lf 139104664576181) (lf 139104664576181)) (lf 963864884028997667))) (node (node (node (lf 13490004103) (lf 774706000279355408) (lf 13490004103) (lf 13490004103)) (node (lf 105564995961004) (lf 9298167918430513791028) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108007568553951382) (lf 138001863475268) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3318163)) (node (node (lf 14295408773) (lf 9297933718055750565916) (lf 14295408773) (lf 14295408773)) (node (lf 136901614297269) (lf 139652339056726) (lf 136901614297269) (lf 136901614297269)) (node (lf 843877) (lf 8707610875103090622472) (lf 843877) (lf 843877)) (lf 3547567)) (node (node (lf 319523) (lf 100066161770526) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 85221547245580) (lf 12953575599) (lf 12953575599)) (node (lf 1941739) (lf 7674638246268285353998) (lf 1941739) (lf 1941739)) (lf 98960543219728)) (node (node (lf 26941055082509) (lf 8265105209906579554348) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 747687708499165220) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023543) (lf 8781587017975575740452) (lf 2023543) (lf 2023543)) (lf 136351120121902)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144014371850010678) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 105564793733166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990906280788394124) (lf 1130504672680280102) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 9372063017957968363702) (lf 828759095439196208) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 11611119757) (lf 954862082686615568) (lf 11611119757) (lf 11611119757)) (node (lf 101716973740197) (lf 109964048269376) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827019) (lf 1130538760359821392) (lf 1827019) (lf 1827019)) (lf 3326231)) (node (node (lf 7896026205551422750854) (lf 7379562406379015110684) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 1144050659827368032) (lf 1564851) (lf 1564851)) (node (lf 7315726437) (lf 6124958620587021942796) (lf 7315726437) (lf 7315726437)) (lf 3391835)) (node (node (lf 3154436103) (lf 8265105202209998159902) (lf 3154436103) (lf 3154436103)) (node (lf 614467) (lf 85221681463310) (lf 614467) (lf 614467)) (node (lf 1144045712696983726) (lf 6789140491931134230550) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 10940022812))) (node (node (node (lf 11074183301) (lf 14227767363) (lf 11074183301) (lf 11074183301)) (node (lf 97318524510375) (lf 9298113871936450363438) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134419) (lf 891809493645049904) (lf 14430134419) (lf 14430134419)) (node (lf 2072701) (lf 9076861042636729712710) (lf 2072701) (lf 2072701))) (node (node (lf 26939175854093) (lf 1008916274136809488) (lf 26939175854093) (lf 26939175854093)) (node (lf 30239992635415) (lf 1117015865775882304) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843421) (lf 1130538762373087342) (lf 1843421) (lf 1843421)) (lf 3457321)) (node (node (lf 1302683) (lf 9298113862040845713436) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 1130504670667014152) (lf 4094074925) (lf 4094074925)) (node (lf 7986815079) (lf 6789194529629104635916) (lf 7986815079) (lf 7986815079)) (lf 3285391)) (node (node (lf 3288653833) (lf 9371729710346070769708) (lf 3288653833) (lf 3288653833)) (node (lf 1630279) (lf 1130512368053829652) (lf 1630279) (lf 1630279)) (node (lf 16577880243) (lf 7305658340891777351716) (lf 16577880243) (lf 16577880243)) (lf 1134993975838007326))) (node (node (node (lf 11208302727) (lf 136354475565152) (lf 11208302727) (lf 11208302727)) (node (lf 26941189365777) (lf 9298023803242437673012) (lf 26941189365777) (lf 26941189365777)) (node (lf 1098999269653250196) (lf 101165472481336) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9408965512754617893054)) (node (node (lf 7748434236364146507923) (lf 1144037459110920208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1117015866312753224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114603743) (lf 675614717875765256) (lf 17114603743) (lf 17114603743)) (lf 3211577)) (node (node (lf 10551960982613777399822) (lf 9297933719155262193694) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 1130538755527983112) (lf 1564735) (lf 1564735)) (node (lf 15906726059) (lf 6789140487533087719438) (lf 15906726059) (lf 15906726059)) (lf 3539325)) (node (node (lf 1400875) (lf 9371810775139363586092) (lf 1400875) (lf 1400875)) (node (lf 4899528713) (lf 1130504671606538262) (lf 4899528713) (lf 4899528713)) (node (lf 136905641205973) (lf 828752498369429540) (lf 136905641205973) (lf 136905641205973)) (lf 1135001675037114412))) (node (node (node (lf 5033271307) (lf 864777994168942608) (lf 5033271307) (lf 5033271307)) (node (lf 7717953587) (lf 109963377180726) (lf 7717953587) (lf 7717953587)) (node (lf 6510272597) (lf 1098986071620747332) (lf 6510272597) (lf 6510272597)) (lf 3547567)) (node (node (lf 30238650327059) (lf 1116988375568859164) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526453) (lf 16913465468) (lf 12953526453) (lf 12953526453)) (node (lf 942187) (lf 792708308187611144) (lf 942187) (lf 942187)) (lf 3260741)) (node (node (lf 1368227) (lf 9371765731446508404766) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 1107970729880502284) (lf 12819292319) (lf 12819292319)) (node (lf 1941733) (lf 7674674275065304383502) (lf 1941733) (lf 1941733)) (lf 109964249595920)) (node (node (lf 90671650296583557193433100) (lf 1117015864433705004) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 110514207752328) (lf 828752495148040219) (lf 110514207752328) (lf 110514207752328)) (node (lf 13798732086115580952630) (lf 1107975676206317604) (lf 13798732086115580952630) (lf 13798732086115580952630)) (lf 1144009971319988270))))))
set_option maxRecDepth 524288 in
private def p22086 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b72092c66d0e0d00066f98ce703b63774000804f1e4637a2000c21519ce37cc0ed8ddd038e3704000806d1df237e47908da308d23c9c6e7817f0aaa06bc1228df71cea0ad4781869f0dd61d3c27e4001877a36546f98de90a820e7467383e11e5e11841e387090e961a3438287530d02071c6e081db1bba049403480651bea11e46b180751e66000411480aa824b37cc67381c71b82076c6ee8ef9024a11e21decdf31bd215041ce8ce707c23cbc23083c70e0a1d4c38b86810e0e1d5437d81c71b8205fc0ed8ddd1e4e373c01284011dbe01d46f283a31bea3be423c82cf0d32121c0d585050882090c1de4df59be6339c0e38dc100ca37d47854f2f9be6339c0ed8ddd02523cba799c17f05a2154c0d64f2f9e5e368a10acd951be6339c0ed82149e6305fc0d881af05960902797cdf319ce37a41f084011e5b119c5644ef982fe3be276fc39b0a463b7a795c15702e5396672c838c9e0b0e747824ef388960ebe1cd83ae836701a40bf82db036537d66f98df51de53ca60e28dc09e4f37cc0ec8ce69e4305fc7904f23809a3c8c0bf8dc09e4b05fc1688e749e4701340258dc11b463c861678e749e3f019c7414ef98aa63be2237c06d1d0111b6237846c879f0e941e74d37898611621e7c3d5079d0ef66b183bd017a00f469b47358eaa1cd278ec52b0896172a39ec74b0e791b863b186e106253c6e06c8f19888e00bc0734f178892121a1e1c39d07853b7623582bd1db93c560bf8e7488bf1844171445b88b6125422f4f138c2211e2788c3a307793c3e0558ed90e113c36019807a8d371d4c34d44fd8ca213f2785cd63017a34da784c6fb088e1d5438c848a9e0f15642b84f0588ce0f1a781c0d9020d144e2898515003d11b623684ae9e0315141e24eff8c02147277ec04f1de90b6616a82d906651d260bf81b08b8f00a42228eb50b8e1c063a487009df7020c05a4ef985a206c22ffc6a30d5d17ee0f7833289fb17fc27e85fa9def00a475a4ef5873a151c23283c69de73bd4673805f1de6370277ac1c700e637040368de90a820e740348da3008e119c77583c6842b04bc6ee420b842a082c1994ef3838a04cc6ee4eeb8e1a3bac2ab4ef1893e10726fac51f1bea148c20d8de49ddf152c3138eed8a2e167a775c7230e653ad61cd852b088a0eba23dc3a507ee3ad223cc479093a11ea774c06d1d113b9e21c84769dcb16dc29a851c9dc704b46ca4edf888e0eba76ecedd1dbe041a37ac3a30de93b861ce83c7020a3b7e76b870a9dbb151c23583c685cb154403083d085c70b8c18f82e49db7196c2cf4ed98e961a321e5c3a507953b5e39f869c8567019c1e742b185660c5c1584e7580da39d252fc11309ca11da4e5c0f3098e11624e0c9cb14be0d1c4e049cb867a0cdc19c89ca9dab126424983810cb517d630586768bdf05f401d81908a1317d428485ee9da710c425f84268d8f1d0c3634ed183c208ea767c53903313b3604180a08c4b16dc29a85ec8c43188428886248367154c0d94ea786ee3a9a765c0b503d2020c11246db8ea21b6a764c43b0b813b1e38387458eaa1d12762c08301653b0e0c081e9003d3b06009851c9d7f15241e2c39d07891d1e39f87469d7b05fc2a7851c9d7708b44494eb98e0a1d4c34040178022005a75bc1e704991c563a887149d6b00dc1de45bd8a3a18ec2de84ae875b0e6c1d643c1873a0f02759c7530e0916e631d85b89d630e6c29183e5075916e62dc84ae8bd317a43244eaf822613940b0465d89ce0e1c32e4ead8c72138c30d865a9d57196416882549d5310cc2d845d58bca175428e4ea783ce09bc1294ea58c720dec32e464b8992192a751c6370c92192c2db852f0a393a8613985aa8cdf05f401a8537054e065a336c0030cde19b21e9c06b07a511c631c86010cb612742e043d3874a11c42a883d28e370e1432f46859d2a1a1234cc17f059e06c233bc3810cb1114633b8698889f113c22884ae849713a40b94087810e092c0584017802e02ca339c6730e36121a32fc6390cbd3a7e1d1817d0086007a74ec439095d3a6e22084868e771d4c39d47498cee1d2274cc461090d3a5e0a180888483090411f83329d2b1cfc38d43cd874a0f32749c3a5079d3a261d28e889d2309cc747c37707313a3631c865c9d1718e40d9854f0aa6197a744c555079d03de2a981b081db03b407b801e9d0f079c1294e858986115a741c3a507a53a061d2855507a539fe0bf8555036539f637f86978e7e1a5a39bc74b0e6d39ee26083571cf318dc3254e778eaa1bea73ac55503611b163ad86c49ce70d3472f4e71890e39be37d87550e3139b636a87510d49196631c86589cd71bec3aa872e9cd304fc0a180b29ccf079c1274e658cfa1d72731c54b0c3d39860c081830665397e0f382229cbb0c64127464d8c6e0d6c2c6864c9cb7016c03d8007016539461b08e508cf719ec34980d29cb31bbc351c75b0d451dfe37786d38eb61b4a1d3c3a7075212ba3bec77f0efa007a72bc3470976392a72ac1e706a60cca729c1390976052a728c27b058d1bd629a83bc8d771d4c35d40b7816e003c05c467f8cfe1bd2367c7430d9d1b2e3b186ca81b7036c00f4e4f887211623acc75b0eb1393637686ad8ec61ab235ac7250d691d863b187608e4f140c39687530e4d19f633e86a89c9704e4048814d01a63926351875b0d21) (q (ReplayFast.packedGroup 6 0x3642ab872909f2029c2c9442d8e860f0c3848713085d0226099808885ab0a1c3a7408981121cc43a6423f83de1472044c133000210b4060808100be1d0c03f83d5024e1cc46048c0b1bd60ff46f78da11a6a00dc29e87111be2154c0d7874906fa08fc16a82d90416054c05083b3083602246f685b30c0a147c35d85591096212439347118bee11a43178af288871cbc2ab442d8102017c2168e811bd510b6093808100be1d0c03f83d500021cc46f784430aa606bc11487110859110e6d0844311890f0e02a8dc10786119c6d347318102017c74047118a7a1c44389873b0e62164c27c8556810b158c04281f095031bac336ce6b0aad10be279842e80a715241ce805302ee0364017866d014a1ca215cc2b908591c96223848681cb119c7814081810203946ad44eb9d2a1c2a081cef508ca040a040c07f01020ff41ea800109d6370c6df80550a820f14759872d0d7637140938d9b0e4a030420d8d2e8e4b118c6df44eb826613aa38cc4c10c8913ae040807f07aa13ac6ef8deb0e4a1c2c76b8053024e04b46d28d9708ce2a0235dc51f0aad13ae040807f024e0f5400081c51bb6367c39284670e163a54279848888c7119c46241038e163a5424440818102370c03f83f71b7a00041ea8103025a363a081c4f31a39020604080e59aca07140998d5e815315347414081826601fc1fb8b8900020f540938081025a377c6d282bb1b2e036401784471bca0e6c02981770e321c5c73b866d0d361aec1d7810309ee02a40d24081800201fc1ea83f71712049c0298177038a04b46cf8bff18060e6c6c980d9005e1bac22386f90dfe19ac34b8e95010201f478d80e50916121c1a084b5029a13ac2318dd98dce1a8268ecf090dd52e266f381c51bb12e160168eb0959311a46eb45278a4e19042e64a8185763c0a082c02f1d6901fe082805f1e1a01fa395c4651b5104160998de90e56049c09681051abe35940e28d5a820b04146cf8f2d1bb504160828ac91502119c6df4a8180a20aec0e28deb1b2e1c94233870b1dae3c0a082c1051b4922ee5198101142120e624e84f48e971d2c6ef8dbb03823722277c05f0e85110e23384691be10ae638986fc820b07146cd407f824e22ec68e872b000235946ab8b8517122a046b0839d00ae119c2a08839078e1c1c3858ed71d2a122427584ef025a04cc6a88d5f01b200ac78181050cda0ae4243807f02be110c56dc6b709212a066ab806105ca0f446b48d5b058211a45408adb05fa0b8a45dcde90e56049c0008ac91bea22ec6fbc4671a5937d669a88bb818222ea6f9c4530de937a603083cc9bcb13cc2454ddd89ce05823aac4df09e91cae000875500c21caa3b1c4071d2d1d6e6048c0b095d000e76b80028eab00041e6872a8ea7031c0608d308e9b1d346ed47518c6216dc317474d9b9a075c6f5474b8e9637440de8dc28e9707140eb8db88e8709142a781ae8e7f1a5c001472b87da0f6c6f543d18aaa0f42044c143011102e603180b88e53015c77045c787d2171a391c3811d551c861a28e4a8e3f05fc745470587463b922f4c6370bd1052e09c814a82b704ec0ad415f8276057a321c6330c85062e0ba818a829b04e40a6414f8272053a0a3c139028d052609c81488def0ba4728415d827605720d2c17703490f1e1ce83c68ca718d432946eb87ce1c1235bc6f70d6d1aae37b86aa83cb1bac0f246798dd619e2343c6eb0d0d19d639186748e1b1c8c38646bf8e861afa349c7430d251b563a886d48dcb1d6c37246718eb619c2373c7630dcd1b5e3b186d68e3b1cfc3a647138e961c4a344c7550d1119ae3a9866a8a071cac28146e98e52140a248c72109211b9e38e84908dcb1c7c24843138dd20c4a371c6e506251b0637383128ce31b8c18941e58d820792001c671000519ae33580028ceb19d400146798cf2000a6e7c54d0795370602a8f0085cb0e941724da387be3bf2159c3a50565358e0be8ece8e9f18ec764472580b23afa37dc13f1d5d192e31b864a8d3301a434c408780ca021a06fc14101bd170631d85c083e306040f846578c72195a32dc6390cb506be0bf81ae835b05fc0d64155827a05520ccc17d0331065e0be8196832705f40c9419582fa06520d5c17f0355159631e85648c9318dc32446478c6e191a322c6370c890f461d283d08513060c144419182fa06420b0c13f02c103de03480f68cbb0e04756464d8c7219721e7c06d1cfd06c6264864c8003000409381b0817305fc05c811103550ef62db8626836337cc1de8ddd00021d3c6d181b100a2358c02b8de90aaa1c94113c05f02fe090c0d741b1877a00043a7805f03621bec2aa83ce8443088418c82268e9f0ef43a74d9587ce3b7a3a7cdc11be607146ee46fb9be637747948001036201842aa8e930e9e06c400083f71bca37cc291817f036215540008061035e09146fb853d0aae1cbc3aa86fb0e0a3b8a673c0611d251d3e6f98ddd0e4b075c6e74705805e3b7a354c0610d3f1534749469d80c23a22346c6a906261c9437444fd80be3be20d8c001025a06c41dec13300010856271871a836337cc6ee8f291bd237cc6ee83dd1b2a15041ce800102fe017c1de8da301b2119c10a83c71bf21c2c2a9873f0d3a3c0c15a81b0877b049c0004089880e0e8c0bf81a7048a08fc121851d0112106c2b240f782fe0b6c07b4215873a) (ReplayFast.packedGroup 6 0x1b9273ac57d0aea1472738c5d70bce1472735c5110a0a17c2728c4b51bf5392e134807301ad026e29a8c031e22026c0aa4207894a127c23b4203840e0c241014dfb868a02440a64deb86ba19226e2c4cd1bd533ae6758dfb038e3712723c38504ab1824271865a84a3095419082509c8b16747204e4381e6115a720c3851d1938fe2608e789c77154c0d64e338b8a0a6a714c3511cf1386e03281aa9c071b5414c4e0189c63a926ffc533032937e637086c3040137de2ee82ac9beb14cc0c94df38c16196a368c6b50da137c60ce82349bdf0c3c14c4ded8d9608ea6f5c35d1cf1379e2ce85f49bcb17743244dd38b0215e428e4da786b6369a6dfc49f084514c62988f109b7b12942114db781f211626d4c6db0d61369e2608d8e9b4b153c0d64da18b3a0e141278d9f80ca094a6cdc1b91c0d366607882ae9b2f10e423a4d93833a0b126c7c5851cf11b0613d819d0d821b3c11b4d8d8aa20f2a6b4c321043d359e1bb82529ac309ec3704d5f81c6053a6abc5370325354601f81909a9f01ac1e64d2f8d261aca245c44709163a5401786ff084d0ebe223802f1ce20eba68dc0350329036e03180da99770e1c273865a8e9b019c34f4219804a0fa4213405580aa346c10c874c97ff14e469742cd8b760a22165c03f0a6e0aa40cb4219843238a4721805503b2346a10cc2190a9e015468d8cbb197209140d781ad001e001472181db03a638cc70182cd05962ffc19982090ac607c269cc5170a0e17c269ac2a7032d34be0218f109a5b39ac1d64c0b84863bea601c0411be52e262308e8290930a940cb472981f20aba341c4050ac9086672282191c860084002800700aa346c0e381d903a6386c7148e03008600fc01d8e3b1b32353c1f586831c7e015468d87531b1a090c05a46838a46015468d83eb03a6380c0ec8e2903b638cc0e38e1b197632e45c485551b1a3cc402480bd041e0a8c03a81930d0614dc73b8ef31c8d086672280551a3632ec65c82191a9e21243948e031c86071c0ed81d907c2386c7198e29180638fa394c0550e52346a424c0551a3632ec65c88491c7e390c0e381db03b2074c70d8e331c52380c601c06d0aaa3cc45ffc20f054606425c4c06700aa346c0e381d91c3638a412188d78aaa06ba424c0551a3632ec65c87531b1a390c0e381db03b2074c70d8e331c52380c0328243035606bc16582cd0a0a065c0ca82a304120cca3a9c023017a090210cc0551a360864701872983a6390a120c0490e51086602a8d1b048238cc10c874d9c36071c721424180aa346c0ed8e428433015468d8cbb1972086471481d91c85086610c8211032a17bc2828507053e3cc4120800f035a07c416683328e53370475c807484330a8c10c47278a6e065a384c49308ed16b61a98e5e884f111c1d742198432064202ac4271c8601540eb8e28857314e40cb41078642088a02ac5ad1c36017c02a81070e9a38ec1f38e42820f390402a83ed1c8501562d68e1b09de391402f87291b1a0ae471f80551b821c2476c81071a9e01f43a98e41018202ac11481ab056a1c9a3a9c5ad1c36017c3a68e3b025a36640838d4f00561ca46c684ef1c8a0ae471f8dc10e0e39dc6ca8e428e9b00dc1fd807a820f1ca46c685ad1c3613bc72282b91c7e37043838e7700be04b46cc803300f6041c1fd8e430dd638ea083c5ad1c36017c019874d1c86049c0998db71c66041c0e882b51c0606ac138874f8a720652393c727020f1ca46c685ad1c3613bc72282b91c7e37043858ed7025a366406c81068e9b16b470d805f006601ec15c83fc820f01542338106857316b470d84ef1c8a017c0968d990572353c019807b07ee38ec721853d0d3b148c54042b98b5a386c78a82b500be04b46cc87291b1a01f401582b907f20f4403d8461006e00d408b8e3b1c0636dc1cd817500a2000e06c8003020d0ae62d68e1b025a36643948d8d1c82030434e83f71c76390c15c86ea8e7b08440ca45ad8b5a390a39dc71308ce19ce339870a824b036403e802b073a04943894731806a0642395c02f0736036439f8f1a8e53109c02d8cbb19721ca470180351c86071470d8227048614140d58195032e0a04107820906660dfc05b472983a2390a393c1271b6d16b60e28427826638ca210c421092e109a2a2c8d711b6022623f88d08103161c2d6407f8102017c044807f1d02358203fc089010201fc1ea87271ace15140938d5700ae119c389870b1dae017c09681331aa2357c78182b5057a1d242a98d688e4f017c1ea854f0e920ad409681271aa2355c02b84671e063b5c38587130a823592389c0571e0916ce2da8eb50bfa1c7437f44f988ce367a044c133011110b61ba839882131b1c36040898212022402a8001077e01fc1ea83fd085a031c3a98dd10a820f14759872d0d76106c6e9442f80aa37041188f0e885b10b404488c508ce049c6d2442d8112042409388c508ce36740eb8d9e8213020402f812d01120efc3a1800100fe0f541fe8127021210b21e1c553035d042602a83c30e163b5c0848ddf1b4a365c2338f03056a0af43a485531bfd0426060842f0a820f0c759872d0e161c7476b87090e7a1aec2ab84f909f60424114859308363802084c055035e06ac2a982b50b66119c0848711814e28ca2d9cda90e5617f2217c54107863acc39687090e7a37dc6968d391a52))) (q (ReplayFast.packedGroup 6 0x50c0a08e9f1822328401b81d316a10f66650883b19420f6464683a50282050c77e801f185a05f463843d9994204f40a183d9107602841088c1103a63c345a8483b806600ec5a881d318210f666508ebf1936104c63c83d918960efc650832d063604f425184a9028607645a880330142049c10f8be908ea20ec61d4ebf9df63bcc75f8c1119423c1476f805f1e013c166508ebf182205fc780c1bb18593bee77d8b509dfb05040a1817f00da007a77dcebf1db33b646084ef38852126c256841c9dcb2d4476cc1d31941092612480b69d7f10a425681410936050c7728ebf185a3b645bc832d06463bcc5d18efb1896093475d4efb807604f40a18efa9de73b645bc803b027a050c7798c4b1df708440504ef380b62d4475f81bf18593afe76c8b7908523bcc02f8efb0422312c75f8b509df700ec256849b0e9e1072779c1430852126c25681411dcb3a7c20e4ee3848602c205dc243017530ee0a0814318753b6621484ad0936022c2114eb983b63282755c2a508b131c60dd8c109827136c0af4bd9985a2e6e0e38ca08177050c09f806501752e3e46d88e30cca22e25bac4a306463a325b7cc4707c230fa5b4c06d11ad284e377838c92f3128c254885780da15547908ed88fe3304c0e98ca48e7f1cfc3f880bd01822d223f8cb25018a2dd239fcb2916c2032c5cd4725827a04fc0b9422f845e30640ec8c28845f06fc1174463967207dc2318b4500da1fc459a40e78e7e039a231c3bf085e07dc25184a90e4a2cd40348b2f08ea118a392c7f1167110be217872510ae02fc0618b2490af1c9421781f710ae2c945b08065037e2da242bc725085e0324594842f019207dc0328725166a10bc3f8c1c116991c9621781f700be016c0998725017e2e440de8b8a8e4b2dbc0de8b68885f07dc19684a3064612a45b6842f171e02f459c805d00be01845ec824d187e11d4233813318322f641918329027e30dc16e82bb12f2029c509442f80b6019459c8c19045f071c62341f783f231c42088725045e10bc3f8803503ee1c940eb81cd026630023f8c1f7085e1c940a08143003e075c289c3a50946126c254812d024e04cc22b8bb708ea2f7462a8c59088e112e233885683ef10bc2258edf03ed112e392822f82fa05fc75541f783ee3ae463841f7885e1c940fc822f1cd23294392832d0646094c5cf823116ee10bc392832d063606bc2898035043a30340fb89b4845f329463a832d02820c8c24d84a9028630a4127822f1d5606f42998035032e317c00f866f054a32a422e8bc308961fc2638cc71095a126c217817f1dbe107a76ccef91db13b8617e81170c220b8276fc14102860e8c01b801e9d77031c75d4c7198e23aac3924c71895a050424d814318e130ee0be8035003d10be3928c3b085e2d3425681410936050c0e58c0d18e33a7c20f47cf8b9e1702217c42f18762d3439284a3095206fc0ea8c711852317c2aa8f211db110be61d8eb9065a0c8c64487cf085d3b760ea8c5e885f30ec5a68eb9194a1c945bb8143027e0f7c21780bb173d3ae62d081f89cdf003428e4c71837e07546148ef918bd0fc673783eb07e231c2737cb4907ca2d0261dc72503b230ec628872498870f745a24c3b987605040a18e9f07e60f9c5a0442f80fa02fc2174c3b8e4a05040a18c3b18862d0474f8c51839a2cca621c1d90e4930ee39281d903ae148c5928b3d005a07340e08b33166a30ec3758eb516560b2c5ac4c3b9df22d7429f866c97670aa407d4725988e1c9461b8bb303b62ce25d9cc470e4a30dc5d9817d18a12ece6238725186e07e46218e6f0282050c00f83a3074a30ec61f8523025a049c5d98bd908ce0eba737c03518a307445fd47259cde311c0fc8725188604a45ec8141028604cc628801f07460e9461f83ff1077119c41d4c5198a2311a737cc470e4a04a40a084a302860ea400f8c5182fa05fc5fd81bb18311c9662384a309523b7460c8ef918a23b7c5ec84770e4a0f541ee83d1187d1c96234872502662ce2392ceb90282050c0e98bfb1d3e00fc61d8bb3043239bc3924edf8282128c254813f059f0b3c08f8f2108e5310e1f383ed187610446214edd8376071c5fd803516713b6623b8e829d73148c2928c3b00862fea026c04f009a012c61f8c191e422f622e3c5db0c91144e0a081430a2507ee29585c683f307e40fd8eb9187600dc59c80431d9f2fec0e98c469d7312b424d8eb89d9339a45d14ebf83b23282049c07d017e024a75cc3ab08493ac60e58c0c9d5f0fac1d64ead9d5a010c01b8b329d5b2d0401a8c068f9f39a412941fb83f61f3c7568b3303b23032756c7cf039607345a64e8b80963c0a3e7c49b095a07e401b842483f312b40a0849b028607e40fd8bfb084a0e8c00f817f183206ec62341fb895a050424d81431d3e10920fcce8b0f9e07ec0a1814103f22d9c74f87d3893612b421247cf86360cb4111814102861f4c3e7801e9d573aac0e681c117ed3aae60681b518513a2e7458141028630b4755801f02fa3ab2755c31b065a088c7458c2d1d563ab60da8c109d57142c0ca4e8b895a050424d814302fe007c1d184248bd313141ab85e88ce711943398ef49d130a9c0c94e7f8aee15fc28e43a987520e9423a411d89ca184408e84768de31b6c37845618c7a046e2b084ae8233046408d801e8dcb134c31a8139096a) (q (ReplayFast.packedGroup 6 0x11dc5aa84690ca22362025c18b009602ec594404b8316012c10b8039007a105c5958b4116920fc4279848a8097028c2d3873e804f00140368217168a310c5928541024a04bc595402587b2062c225804108a20094025800500ca144c01380bd042e2dda013c3d90316112c0208451004a012c0368c8907be01942898c0d004e09042d187f080970f640c5844b008211440128c0d004e012c25184a91df232b423b8143048a1a0403a83d507be0f4464442459d66368c7408c8882870f640c5844b0082114401283a90a2602f40628b77082e325a020c141094612a409f806901ee0b3a012c1d30316112c1ec824507e60094002803d0e862d9c3f8804112f23022020c75307522e1a012c04b03a6062c22583d9048a01045d6802507460fcc0bf84ad0282128c24d84a902863bf400f875b00ca150428987130e1e1a1c03a80bd042e2d9a020c3a307e605fc25681410946126c254814300823bf400f875b00d215045e984670e261c2c74a8e9b0a621044200424583a6112c6038245025e2eb2122c3f303a612b4251849b09521bac22386f90dfe3acc74a846b182e3be4799806d00ca09143ad85131b821fc2235c3f31b4630242438f2108d22f4a1ecc18b0a160eae1ec83ab08d50f6659e83d91699142e018803b0086169c28543f587ea2d3459a81c51679142e256849b083d114e2858b33166a06dc59e4217827a050c10b444b88a6112c5a6452d8e023c72289cb9f03a62e1a228cbe503a62f4a1fac3f508a1142e28581cf03862fda285cc1d03723002235cc5f03a630021d5c1db0755114e2298c2903723032229c1c703a62fda228cc5f038e3072225cb3503762cca1fac1db038630a21ecc1d103b62cca1d5cb4d039e30321d4c143027e3b8a10bc217014107e6299821b0329062e093812d026607e401a818b0752317c60681b718510ea61d481d1038a2fda1d4cc01037630720c5c033006a00dc010818b07522f745db8005006607dc2778c670a7a00dc62a80211b2a0f9c37c8eb30d361c4c62c88d71e2a3a0412182b508c22e440288f028753001401a806f03a22f4c5d68ead0a460f9c1d7846108ce3a04604418b86360ca41558be51786317c6068b7701b20a5463a852d178604f424d84a908ae3c642238451113e242c35c8091031507e609981410636126c19484a902860ea45e18c5f075607e41558c0d036e0a54614817f00be3b7c00f8c7508ae111c40443ab8266317c1d58c47037a30a21d4c13307520eac1ec8c19038a30da1ecc1d7038230721d5c141028605fc02f8edf003e07dc1d2841707fa01ea1d4c1330282050c0fc83a903a206ec60e817f00be3b7c289801e875312b40a084a3093612a40a18bd3175a30040e28bf702fe017c76f801f08ae301c1d283a9088e112c3ad439d846622ec4b241f9806a00c2029c46b146500c61098dfe80073afc64d800307aa014c63c81f9182200c4296839d16a20fe46508c8d0a820744631812b17d21c4c3838e77084e04c45e3439d9db207e60298c7900060f541ce8005004200ec01a803f03f22d445e383ab191a328437583d90e061a1c0e38075185a012446b824317450f661ce803516a2001401d8b79017a3b221d5c39d000600d41df805307fd0e76650817d00a631e40018ebf19360504251849b0952050c1ce8b5107f232341d58cb508aa11141ec80770246007c5f483a908950f6675f8c9b00060e745a883ab00a631e41fc8c8d0a82148c0be83d502820c6c1948143178e00bc21386f91d661c4c5f4805d003e142c0cb812b055d0eae0018ebf19360e745a883f9191a014c63c852307aa19bc63182cb178e0ebc0e2846508ce30b465c80f717d10e761ce8c8d074a3bf45ec439d80a601bc00183bf07fd01ae29b8d3480a73afc64d883b1d7e326c00183f5191a0fec5a8804f194215041ea81410946126c254814300a6304474f80430a7201ac5e38bd903b601940348c6317462fa423a8d3508ce049465a845908922152035c05300d63042038c453176501ae29c80431d7e326c00183fb16a232840ed8197054a318a029cebf1936000c1fd8ee480070f643be80031746019c02d87cc80071df41ec800317d2017403587cc8007014c63c8ebf1936000c0388b51004620ea038c003073a1df40298c791d7e326c038841316a22de4015879c873b0f6403087d3191a03f461684a306460ca4254813308ea318c16e84670576229a001c3d907562d440308c8d073a1f4c616817700a631e40238ebf1936104c5bc807d026604b46318bc708ce0aec001483b88262de23e9c77d07b201b402f87cd991a0f7c5a8477d80a631e41ec80471d7e326c1d58b5100b6017c030805d174630b46468be9082604b40bb854916f204945e343ab9942014c63c83d9000a126c25481d303b630446318539032e34d47558f1080a71df41ec84a309520eac5a8805b00be018402e8ba3185a32345f484750a92119c38988bd0e0e014c3cec12d178d0eae3be83ab07b2128c24d84a9173630b40368069191a2fa475c8c63025e11d45e3845708ce111c569477d8efa0fa45a8477d87b201841eb8c8c87b30f643e983d916f232841968141063604f40a183a31d3e089441d801f1cd2312c34f8c8d07ba1df43ce80910f99312e5d1817f185a0cb409e83231962095c119877318771e5c04887c49077) (ReplayFast.packedGroup 6 0x24623d4c2ed15291e9e6c9830f04691c7e21980808d9b0cf414285b706660abc0ef80e104761b34351871e8f3b35ac0e28d788a5b0e1c19e88d90c9a18c42ca85990b861784296835306aa1f6c3ce84bb0abe1aac3af86430ace09dc754479d8c9a16543d487a7024914b665d86090c9a16641c388d90bc216540128e8309ce04fc31c8e610f3a1c140b0812707fd08362da852c82a30d4c106815096ab0d4c2c0818f04491e7632685990b2a0494012879c96a32d0457c4b4d86a60e041408639027a03c421383330556063c1068155098e17ac288861505be0b845a4c069035d2d1603281ae914f1f5c52589ff12960d8c0f088a70abd2d06305862e967b0bb41c64b398926055259ace670aa620ea0adce4d02b5085610a8af89667130c34b4b2f87621082595c2810b3a0e1431c827103ce39543be8da11cd1085657e87d314ca2cac10a82590b3a039c2fa87f1067a1d7c33f832d071908560a186070b3a39042498215070a236419e86310b862cbc1aa80f102aa2ccc2d3841b0e012cce21985a8965f10cc38085a90746159c73f864309761e9a595c59d086616ba594c36306ca259a38fce53129506ce0d9871f00ca03fa592c2ed14292b4e04581f8865b0bb4543432787661c0211fc32706320cb411f40ad815a007a4cac2850b8114b6296810492f30ab4157803f03291f6e3ec87db0a39242e2f0863091b30a142e98470842b182410a48d78506007a45ec2ed1031043e273810f02c122ee273812102c1229e6f686a0913f08d415f815a90bb132c0aa46958c321a5242ac64d02e520ee12787cd04a520261c286390c32185411fce61047e0cca3f8c36506c225ea3ebc26504d626e23dcc3630f711f4e39e8a648f9b01943a447b986c228523d1c0250a3a1e7600d80b48efb0e14743475b850a0cca3a9c3a3074a0ff23a7c0a702bd1d0e080815a8e7f292c05389a68e7b0c0c57c470f8e1e28d2395ca4b152a0d8c6f8470f814e2632381ce4d07191c0620183fd00c23a0a35dcd011c121ae602f81aa8d2f0ec420e429f853e0cca32fc4e7070e197a34ac6150a391a2e26c815e8d130d940af468589961a12343c359013e088a342c359013e04bc0aa46818dda0e3233cc1eb0ac919ae01d873c8b1b040426c815c8abf12ec6fd45318762116a292c51d0a16069e0d382de8a27157c199450b8c0a183c28e44af84761b2c376415182a20aaa245c163135511f61a98271031e11ae0f3821e88c7165c2cd851c845f0ddc117407587e601d2228c3e71a39112e29e86ba885f10e4721442786aa3662017c02f084d07960bc81e484270d5c10941f9869207e220cc0651815014e0308052882f14dc744440b87d23bda055c53301550fc6021874e87b30d4471f43d1899a37aa1e2c06d07a10ea60218d62865337bc0ff42d38c0a183c73f42cf89be0e0432d4245897e10d427a4241867209ac1c6409b8996026a118c4b91bf5039e2ce864c80fb057c69780d4805701f401580e6845f09cc72e83988437124c24e82198bc636da10bc11106fe0b72109c5dd0c8d07e625d814c8397161c11141998c1218aa0bac58d0c950566079815482870e142ce8658826f181c77f4125870e139c326865b0b323bfa07fc3871bb902ee1b0825d03c20e3418982b7046902ae01d821b0331024e2058419095d01d6291866d1ded014e1fc8f0c809b013402981d9038e35aa029cd79037e35ca026cccf19a2070466c404b827e02dc39f4049818e224a018c0651d89009600a8ec08007000c0128075045e024c02081f700da01d4049804103ee0124117806500d20cb425183230952012c0ec8c8917ca2e7c026803104a6329423e8cad0462014a025c04b00e9024e76781d91d6101d60c5846316722d340208c50809b157419484a9045e012402581d9039632245cf8c0d009e030c299804103ee2ddc00a8005004601f475e8197032a0a9c0f985c11e6608a4055868b0d12024a025c04916de30fc623804d03a615045fd83c500821c3c2178b6d0d0e008c03a40498092076c0ec8c3680933b746234041807607e2018c32d06463ccc6cf8ef8804f010c01840258006062c0a0813f07b200940c285330062084c01f8e89000a008402181930516009c0208ead169a2cac5ac852307ce109c22386ff0d2e3a543a38f1b1e3a2cbc2da8b5d05a63a6408f4041808201240948be48093071c0948bd4808301045e18ca918ea14ac07f4041838e0fcc5d78c3300963082013c003004a14cc109819305160f647448031008600fc22d8021000a00ec0c282590316128c19184a9008202ec77c87430cbe11dc013812500922e7c5c08ba5172a0fcc025c04b1ded04965f28be117522fcc0928bee809301242348cad19062f4429180ff8432012e73e8f1a809304dc09e813f009205e40bd87d70f461ee442e834502b218d46fc404980922f440258b7e8093012422d813f02862f0c5e68bbb16c60fcc29f8ef7088a16cc1cd807d0e06265407f86788287012c5bb8b7b16e204961f98ef70b6a14b2025c049017a01f43958c7518fe0fcc78b868500e9009e25184a908ee00847568b2b164a2cbc5948b5d07363c6c22380d900fa0144234869510aa19aa012c3d90316112c0128b33169a05d4292804b0316010459780bb16520144013818b00822cbc251832309523be43a1865f16ba)))) (q (q (ReplayFast.packedGroup 6 0x76c6244b2b99a2331c0608cfc8e37334438d81db1af12c966778d6b017a34ea46ccd6b19a2070c6ba48bd816e35aa3d4cd751ab20aec6b5476984ea15ca35dc553168919a60fc8e4901a1197e66e864119b515ce2c88aaa86130a0430582de8593163c74641e38b222b0417f859115820d4c0f18375042b09d41cc41e3917a26a42c88ac106a607cc54b836b11b20e641bd83771642293410a8285014e098c35786b30d621a8c36786db0cd2078c11e82350ed21944184830f02da1cd4164894d01fa197c2b987a90b0e1aea46cc59104ea2b0246bcda51c76196245ec59102d22b0245dc253049a153c453c05f0e9116461c5806488fb182c65d42378b0211f20f1c1e30b2208da44fce3b079e06ac034847890cb0a144d44215842a2a5a42ec6c70d6521562ee8630908f0d5c0ba48198a96189a3fac5f70b1e194a3d4c06f02691cfe2ee83d08e5717741ab84c90c91109e2c2821280cb019421341258c9a1654092465f81c203e40a584b9161119562c28dc4874f0e9c75141b3870e139c6d281b30cbd193e136838c884f2bec1e4c357065b160c3254215833a2932032c66300ca0bd418182e7067a0a2c10a8adf152a2c7c039836104da0e3437986930792252c1aa80f116ba109c073832c884f058c39f43c9867a09b454a8361071a1bcc35f86ef0d461bb4365855f03f227fc045835303d6161c525819d03ba061411281df046e1cac2c7864d0e7d01963318064831f04541e4847880cb1ea40c780650c9e2bf42ce8281084e0d5407882ab0a6e195400681948c9f01943d48163067a0cb657e826d0fe2167472084cf09c62634543832d15e20e34080864e8f530194331817301ce2bf23d3c495094a10923d1c12701fe05ca0c7c743031d1d3e0c188d68e870d4c07880ba83d709c40f3874e831f09b403286630e860d4c1408b2b10c6219458f818f03d605ca3a1c27103ce1d0c3a7c3850b3a2cd40a14743867a253c54c82ed0e860d8472c474384e207e404585870b591b362498dbe85c70b8c5b48f1283d704fc1bf811105c2142c31e81eb0665063e1a9818f0bc20ab215bc13b0d5a1b2c44f86e085631c3c609428589b61d3a0adca030abe253a032c06502a3198c57e410f80b601ea085cb3911f902ee04f885c810b23ac05388fc80cb02ec2c780650216043c14083810b2a18e40b9813d06aa03c421383331cc20aac04281f10a6e055400d86951da9043e1c082810222058c07f82e10146182c453410b946a01940858af9150e18bc387860902b62d9a085c7b900ca1f5c05d858f02c62a1c51a833d0c6621544f389370d421a8c0f081390d961b843778237056e0e32032c63f06a6042c140806507020a041a9863902e604f40788b4d0666182c0a88ed502a9042e1a980bb0b3216540858173027a03c408787f30fea292c158851d050a174c157410f816e1c3c1a985990b2a2be4158810f063e0aac157817d0ba6369428e8819117a06746b6410f86a618e473088d9108e1472085c0bb02161b3451a410b870e0d4c31c813f1cc202ec27385990b2a028c42381610df622ec087810b0f460a143a182b10a391e8e1a983330556063476146cd84ca0e1c31c813f02c61ee42cc85950b1e0cf436686fb0f460e3465d86090f511e8e1a98e610dda1bbc36586a30476077c19982850f462d5404581f9126d1b36132838706a618e409f8e6102c61ee42cc85950b1e0cf43d386ed071a32ec36688d9117a2c92366c6cd0c451e9e132838706a618e409f8e6109ce1ee42cc85950b1e1b2c11d81df06660a143a18edb0bee1e9c592c90b0a391e9e3d388188563063c2f082b08e870a142cc8623197502ee05d85f515f1056e59286ec81771934387815b150e19343dc874316da195c26780bb146919ee33d86b281770cf43198b6f0d661ad4367898d027602ea5b7c15f13192db63a1864d0f721bb43568b6d12ce057c267865696db1bb43568657131a138c5b147438c9a1d0c57c8a350c122d9e19e8633131a04ec5b186b30d6a1b3c05dc0bb13cd2c963568b6313191d0e32687b90dda1ab457c8609164a259c3a18a42964b2be430486ed0bee19343eb87b916492d8e2968af096a325742af88ea950726e42af88fc8fb71f6c4e9485593ce157c49b415b82b6193432b849302e60d4c078809f02a9056e136864d0e1e056a327ce4d02b9056e57c86090bee0a2c32782150c9a1ee419e885501e2056c1a987b9164a1a3c3768b5115062d7603980d1011621725a8c33d16792c9635687a712f614b454847a78dae1b2c0ce82ed0f4d056e50a896714862c94080815b07192ce6475852d1285202621c89ca8fa70dbc0af414182820a0c72a40af846a0c3c16440ad815e02b238dcd751c36381232ac281027a0d540788427055614dc40481950e3600ec59c452d814e0dbc3454065870218e409f821702220ccc07f81e900ca02d210ac7d314ca2bf410a8b510a5a19523cec6c70d4d195638786550fae2d7457c862f0c0e02dc13b81ad0f392d7605b82771ae9195631c835316ba1ea431786310c0e18042f08173027a03c445e8b630b2a1954730851c96c704f41a9863916c639847468dd30a3a127c33c4b6386a60c7c19082ab02fa374c28e85ab0aca084424b815496bb02dc3878a8715f218bc30381ad1ada2d660ce8a348a5b14b457c47db8abe) (q (ReplayFast.packedGroup 6 0x21625d8349010a07e23a1c223043e173601d87268b932a5458f85f9162113ee2e684fb0b9102f66a28d03017a35fa2c8cd3f0b2235d239ec4db06e6057238dc373182511762618425094a11722b9c6a10abd144e5ad864116a501961b0838c801315cc03282730011019638d851300ca0c0c55f471b85fe144a387c4390dbf0ec474246cb9056198c43146bb830205fc127461d9b520b0a018c2530062093a16fc2ab05be065230cc05b1d89144e28985728c1f17e432945fb850217842e985248bd718f42fd45a38872130c1d8845480d30fd4034824c8a270024283c34b1d1d12a631d875a87eb094c126854f0e910fae1ab8de48787130c74e42c985922c721d3ce61074d0eae5958b45017a03146a043a7899a04f46e283a70aba1932164c2c9163d002600482ff0ae50bc61c08df285bf0aac29b82ae80130024032800915550b263318abe855b0a8414242058fae081451242a18d6a0c4a11dc2ad0a6625e2004c16d00110816132825f13b907c63ce8204835f066c16f41ab83c207fa08fc4e502c103e630582e080132be431880090ae5034e2a8861e8013034c00440f586de1ab4365815f0476133c16440d386960cb2065c79d03fd02960e88e06810b1aac5a6404b86f60e62004c169001100860488668801300241a5808505020dd4155804b0042048414087690d760b82025c0090696021414082ab01f20dd40528639025a04843b482e10c32185430581af0bd6003c28381f107560cca010c0a5019602141ba802101ea047c387800906960a0415580f90e3604b4090876905c205fc5b485530b6e06bc00a82f101a6012c2008c03054206ac2f5850b0c7a144c2d440d3885210cc06942f199a235d40e78d5c81eb0dbc1b889aa804302940104085801202141bd88d70e1e02dc51a80f5150d021605b80848543168c21040d381a6035403989e1012224ba0d5c52f0b51056e6788ce103a233d2042c009014a1c3c04287db01ea06b40d58e3b00d21ae428281350a2203e4085c62f0bd503d60ce8d6d1ab607446b940cb82d20294004834b0196042c14082ab01ea028400781210ed20f0c170410b8196022c00480a50e361c3c15088d7016e28d454382f115f2056c12a8b63021619a44d442f18d661a4c0ad80d08553166432c42a180121c3c052808b0e3602143ed8369023e03441548007000a02c415042a98116029438d80850fb60da408f80d11d9a028400782a18356056e0ce8d6d039e356a08fc68f0d5a047c4328b20823f1a44351868f0d5a2d44142815a810b2854527836d0109032e05280090e360d2c18f835f06f60dd415580f51d9a028400781ab0e1e0214052837506f61f6c1c881210f5102165268a4f12ce2a0c2ff8c12801305a40528537055206540038005006a00ec3a1800d05420fc40be80b10012021438780cb023e06bc2a786190cb1047e16f86150d2a17ac2ca8ea5093a124c22b4085801214dc0528195000e001405882a9006a00ec3a182a107e2061438d834b00420214065811f035e144428785eb03e20ac419984a90936115a158c4a70932115a08fc0a50ed20b7c08b85b70c3a143c0f883f5023e2e4c199411f87ea047c5c6833281970e2c06581af0c1e18ba065c2b50516032c6c08d5508a235f2065c2f10dbe39dc065811f838a070c66c40cb9aa635bc3758d728043293c4b383730561002629b80a5032a001c00280b1006a06ac004870f14962a1c0ce88d91ad900260528537032a00d401d8007000a02c415480090e8600841f881850196095408f8134819706ac39e871b07d6159c2d38847010a1f6c0ce80ca908f293447e89b91506024435386c704050fae0d5871b108e02143ed88d91b0636046698d7d1ada147c2a183eb1a5a155a3edca970fb62a644bd86a106e21ab414248d9833a35cc0ed8cce810b021405389a916a225741a486a70122078436381fe8197347c6b880cb199d211e50a8a4f06da0ac23a1c37506f206ac05883910e7b1c6c592873d11fa26e40488d3f0386331a39ec71b164a067439e47418122348239ec97b014e2362158ca4d149e259c1588a828e37098c13489b885830b046e88d9b19fd0b0616081c703a636e22f3c1b91a79164e1b5807c874f18dc65d864d09ce152c1d34591817a33ea2adc26d04c628921c7cd6907310b0667181bb19dd0afe1bb826f073108561bd821483c70d4c2f3858b0c8d0296423873d014a16441bb8aaa839707540ec81bf1c21029639e80a506f60e1c3a1817283470d2472940a58b222aac39e838f0e7a0dd4052819b16da078c1a98e1b0d720dd41bc835f064205b415f870f04c61c6a052cb6d0e7a0de41ba835f0642078c1a980a5142a25ec54c82850d5e1a8c0b681cb1231029639e837916da02945b7835f0642078c1a9816d03460afe527896716e20ac635086ad0561079621e86030ba626520d1c26316b902965b6873d06f20d7c19081e306a606740d18a4f12ce05b426d813b0c6607cc47e8b7106921a8433e86ad0ec2304c0ae80a505820afc32983130ab6164c0f2874096e323f40e5c1f90116072a5b7c73d06f202da5b6c3910e792d9e25484a308e91da614082dc8e7b1cf43b44b5d8e1e35aa5aac19d117b029c45e4b4d8ebe190a3b4c59115561da41a98398968b334469080cb1aed2ce659a8b3f03ae2d3a59acb3b1872) (ReplayFast.packedGroup 6 0xf6c5ce40498546011c192832f00b6017c126822d0092224c13681bd143e0bfc62e405d80d60a8c0238325065e016c02f824d190e2e646128ebb1881011e035804719160a8c035805f184a071402e404787ba011a02ec06b07aa12642538c37187e2ffc3378eaa808f0a8c02d805d00be011c03586e918562f9c16e82290b7a152415d81a50d7a3b5c09680e517890b762d28be718562e8419284a102c20cac2538ca702660b7423a839c8dd30a8c02f8c49026630ac0de8c6085470f54151441188220f8c1eb8c86882331bc1ed8c7280d70f542088bc300d516f60998c608a0312ac24c80271822108a208c3f3189631dc0be8539134630ac1ea8bff0f5210442808caa88230a9c2084501894e170c69b82a50823070c63041778b4e30f2035cc4b169e2d0c1f8806b0a3e161c5a9406b969e311c035850118962d0c0be853913462cdc1ea8bff08821ea41458b4f18aa1ce43a381c50b962cfc1538b5a80d705f46258b430a72268c59b8177185215345ab84a1074a126431e84ab066216f45af853b00862d3c1f68b4b082231545a987370ab21ba42da8b5b00d6071459f4c55985215345ab83f103e610447838b5298970f9c6254c51966e070459d4c4b87d22d3c1ea8bc29887169462149a38c7a18ec1d289a281a718ec31c80d2988f0fb45a54c438c7a0cbc19286390a9a1d34126859e80e3010c03840238046147c7574c3f87ba316a61bc3dd07ce31ba619c12717cd30b66138059190d30a631e863b02fa0e8c29c851c984315042a18c24983b148c2908c809833017c1514c179dd61c4a2fec3011d21151e23285470bf9304e15285ee8b9b0a9c2e64c1184220fc2606c467090d302e252849708a930260078f0c980f130c22a438f869a0e3a601c4bf1de213d2600c3050c612fee0d185ff02b92fde2c1828e97e70d441964bef870a19622bdc57b0d052fa61a0814a86130bdc184458b86b6162a360c3690d810ca619f832897cb0d140a64be1822e3c4a5eec31505c11f4e05387d297b30eac06180bf018e33225eac0cf019a3302007c00f000a02824d1c5550a39266e4d1847f13352f360e981b91c292ce612f89de956f099413589be954b2a942428ab6966b05f45e6429f85820a7c6248b3b156b071c60d41d583aa2cd2390c4b50e41075659c81d503b231820e5c1cb15692f4e01e8f10979b060410f487f90fe09b45e64999933211fc4d041cb83962f4c0e081d719e12f4e0e58cf5037a34125e8c5331a352f3643b826710fd2246448826d04c62872448c8b104c22242258c4b3096a12c449f4bc786760ce419e88f697870184151c03500f50a7e151829e82b72f0c5e68bc70376074c0ad4bcd9786076c0e2815a978f33940e38dba97872f0c5e381b7039e056a5e3ce11037234125e1cddf1b86070c6744ab5956a381470381db19dd2ad655a8cff038a33ea55ac1c70386387a141cab5157503ae14180eb01bd223e08984749113097c5114887910e22244d98269111d221e136888680c7018c02d813490ff2564134887e97770da46c94ab588fe2ad2443c26104ce221a446c339067a2232444c26304b622225a8c011000a03ea3adc5d10eb50a3e262828e90cb0d9c1b289aa81bb04fc06e8160885f0fc46fa85ef0841000e24d886500050e9e13d8b6e85b3131c2174087810e0b6200dcb510036147206ec0dd06650b5e1c3813d0c720d741d340dd85ae0372415c361105507fe00381fe976f04cc1604bb3800e0014059402585de2afa00dc025003602c25d7c06b0a6e39ba5d6c36f00f9162e2c58ba98bb2191a1b5cd571bea1912163c36b05d609ec1634ba585f20e6206ec0dd051316fc1444ba384f62e7e1b582c697370d0425c8d5e847b04e409d88ea829f14bc2f94109827208f4084814e81770d6405d4b9586ee09bc5a24b9382660ffa5c6c1330c5d135e0dd8d1286db0db426b445d814e01f2142c37105090ea66ab8df50bde0ea46a8845c97030d4454bc375152d2dfe13d829a96f70d442e34b79866e0ce44e342c38c060b0a5bbc5c30c512dc6301860d1ba50b0e3068e7e845708ac16145bd8aa216f25b7c1e1067e19c2343c5870d0d0a861a18642852709ec15042798d8a19c41498200835f1abc35986710d9e09e40d7823496db119c70e4b6385d21c0a415c2e910550a6e1a0829b0fad2d762ff852c96a3006400980b08c4b189422c4b4d86d23582423c3410fae39b44234b45860a0e62597c5850e86191a4bccabf12f22a5214cc27b0531183e33189a8877b18bc1de863089af135c3074b2b8ace170c321477f84f60ba43bf4b258bee11e20bac35b02e92186308862e8d971b2c4304a9785f60e622e3c4c50b8d0a6e071829a950702d40b049b98b0619124bcc2e914e925761b083671531236670186e28b1313242c448658ace38a22c4c589061f1764322428f8bb619120ffc0050169042614a828f021207fa11ec33f04790c362db8e6b0c3d0a4614881fe851b163c2d541f583ea1b8211ec6a10d4e1b84363830f051a07fa11cc23d061a08e2171c611022e0b8a431c433165d20ae41586f6908f038c719482b8de20e323edc5df0c611f5e1a084b901c6052a2c6c36b0b191ea602182b8858f040426c82c71b5205723bfc38d0efe0a623b4c76914ae0bbc53e476985d60bb452e429b9cda0a6a3adc5df0a39))) (q (ReplayFast.packedGroup 6 0x1242d28b4303b230f2017c02d008200bc011805d00d6324462d81d7020901ae0248b570b4a075202ec06b00922d5c2d28b3b02ee0172035c0350a3e008c0238b4701ca39dc39785570a7e308427e8c94805f010401a8023008e01bc0178075017201aa082c5a5188101ae64984990c6e129c1ff845500d501d601181a4805f00b4020802f0172041465e81311862150c03a41319e2a0b4465f853f00e904162d2817703b22ad2017c02d008200bc2d281db18d100be03781d4805b01040988195005e07540208131005e065429e8035005a041473b81bd03b6315c63586eb05962ee20dec041006a04c4017853d032a00b40828e7703b6102c62b41058a7a147c0238442805b00d428f804708862d0c01a851f0ace011c73b8745005a2c9c108866b0bde14dc1458b5b088a144c27d402f837a065429e80350a3e011c017872f1cee07cc05c8177044e2d0c5ad802d020a2c9c1068b2c844f02e473b80350a3e011c0e38c23186a00b40828b6b176208361088c12817318ec31b80b883e72cec0bb8ab4805f00d428f802e837b065429e80350a3e008c0238c6f18822d1c0d2866d008e00b45b982110b9a17bc64982a5020a2efa0d2c1db18b5065601a851f0046011c0248c6f1882112c3978e770e8a00b43758b73177e084416585ef19260a2c222852682ef128425388568263010401a856704b20a32072c02318de011c3378c93020a04c45df40358046011c0728c6f191e14cc2d38c41191605dc5a38035032e0a2c0eb81c118b6309427e866f054a3254649820d177d05de64585a703b23102072c17d01ca328c29985a71346312461581bf025701245a740e5874a18f431d817d0256153428e85330b4a03947748c42825704ac2d38c7b196614f42d3804916a600a4023863d0c7605f40d281c7185e155478a8699175e0ad41688beb196e015423485b2825705f409589a30a663ba4072c3f901c904ae02e8c1b038e01240de405d8382076459b804987f22f0a011c023008100be0238556805b00b41d64023808e18ec31b802f004631dc5a7804f009214dc16582b1178a17cc22382a7026a19cc6308caf038603dc6154049804631dc0178b4f077e0ffc02384990c6e129c22a8cab088a102c56c86f90dfe3acc74a8da3181a32bc5f380f7185606fc62485a70c82328a011c541005e011c0118b43038e07646118c3d0b4a169c63e8c7b08961cb47598da30e26321407b8be2804701242a0802f0c7618dc02e8023017314dc16582a7056217ca011c02f0a82012402e8523008e008c29985a7007e02e45ad8b2d0cda041205cc1d900ea313a011c4a70932115401783bf07fe011c01180b916b6076462740b9817203965a981d91899008e2a0802f004632dc03a8b528047129c24c8455005e0efc1ff8023025603945ad412b808e02e631b806b888a190456c4023894e126422a83bf07fe011c31b85a500462d6c222851315b1008e023806b197a112c397872d1cee3acc0118dc116fa10645d3406b8a8201d202ec1d5167e169c02e807518d50176255849900b901262a0802f008e12ac24c82e703b607140ea8b370b4e012402ec5370cd61092024cb4305ce0efc1ff8499094e11545ad84450e762b5c59880f70c5900be0238035005e14dc165866f032a0124035852300ba2ee40e281d717622ed42d384ef04222f245e58b65089600b4696406b808e00bc165866f0092150462b8177038a075c6118c3d09de31f4225872d1d661c4c6e08be3172e090c05c405d808e00bc16580490a821a72024cc77178a111c0938be708ce1cec27b83ae805f011c0178c77195630cc2958467075e04b45e2402f808e150460e8049190200bc3898bf1025601240238541183a3204017871317e231ac0e281d7186a313c07b85a709de32dc0f98cbc805f011c383870d1cee1ccc0178bcf026231ac0e281d7186a313c2d384ef196e112c65e4049983a15040238c170092307402e812717ae07145ef405d8a82011c02e812b02622a045d5405d82562f8a024cc1d0a82129c24c8455008e089c02487130e161c7402e8445089232145de85b50a8e0ad415e88a718ae141401f405d88ce12841df84a708e618a4582404989420efc253849908aa30741138473009204ac5fa84650c5218dc58b8b050b8a11142248a73054a2ef2024c4a1077e129c24c8455183a089c23980470c5a01240eb806b0b4e13bc151805d0e1a1ccc225822c809312841df84a708e631b40248c5680d701ac62942a38c5a12841df84a708e6126422a85a709de01740f9822d997e012463e41f3983a00d4023831d0656112c6e085590e5e1cd41168123055e06440f98570845b0c9419582e11706090c35c42278a82011c27e855301ee08b43898bdf03ae2f6c277822717da37045c1422d8a82011c775417798ae31ec0eb8176837b2d4c2d38b3a807f00fc42441a598ca076c5a940e5838e30d2035c4a70932115425083bf0bee11cc61e8049189d0176253849908aa12841df8473196e31ec02a8049888a119458240418956126420f80410839011e024804700d62d3c1ef8c8a8093011c03583f307ba2d1a023c06b008e1ea40248c371915012603580470f520f5c61b8c76808f01ac02380490a021042024c04700ba01241ed8c4480930a8c02f804700ba069402d804901c906961ed8c2681cb) (q (ReplayFast.packedGroup 6 0x2c409d837506be00740fa816d0a26206c280827b0c6a1abc5b787dc83eb04ec00e81b506ee004c00c837901620dd4005816d0142144c0fa87c90ef2142c3cd45138016006405087c70eea1e64285c25f014e1d020fac635027606d41af827b03ea1abc142878b0ee22dec289878283eb06d41ba835f0a3a2dbc5bd850a803b06d41bb80190c6a0dd41af800b003a05f43e287f90fce1fa43b9833f04f614845bd816d0fde03ec3cb80a10462024407181f48a430ddc3fb451f82e21fca28ec81d0fbe0e9c40641f58d4234a40fa8d2a8a2709ec09d833f0c6a07845b786e10d5e1a8414287d70ed5142e0da837706f60de43f187c70f561f143ea87950fae1a8435682850ee11406142878883ef217c0fb8866872710cc34b41f78cc221a20e6c7e30cc21f620dac1f702fe05f40da8c4917fa06ec60d41b582fe05f40e681b5181d07de1c981f689ff05fc0be8d3b198e06e469841f78302060c0fb8332872705fc0be8393014907de0058013003204f405081f689fb0d3413a8587166913de0b8849b109a13dc41144fb8bf22e7a27bc24509be198c42844e7886e16ba255c27b108d126e0b7849a894f002c00c81750141126e00580191b4e028424cc4c1048a10d42c18dbe890f03f439e445f822e117a23dc5db1c9d11c63388a1288d719844054463830605f440d8df710010656138819488bb137c722445989aa136c57e44558c0e18041c0828e88970ba45d144498aea11247468493093e39e418c856488930c541908e79092e1592223c3af0ced111630b808287570ba45bf40c987562f645ea8cd701923492221c009117d094e00488da815b094c35d80ac85eb0a0417a82ae83df07bc2bd442d8c2e184c16e427984f20a8220fc4d50fa507c604881f11ca1020e271865680f301e403b801e80731924249849b0cb6398409b400d810600e400644198a1e0bdc14085110a0a0e92167c60b059d104603383cc881b0344724814c81b7171c1478317062a11c432c8599070100ae0d1802b03f1003600680da881700343a743ff801a1d6a161c00d05850f960068b70877f00342fd40ad801a02b211fc00d047d04960068124875f003434a4137801a04da169c00d05a50eb60068dd2874b003429243a3801a118a1cec00d0a150466006811881db00340764381801a39d2198c00d1cfd0cae0068e708613003476142f3801a175216ec00d0a39007e006801e85a3138c304865681a7008c06982d11809034e01181d1038a2fe2020c4a10c72129c069804085a307440dd8c1e8573043c03f4103809e0f7c08141cd804607340e08bf8836b07340da8c2a856305542068456800718dc00183328087010c1f885ad0571080e0c382028393137c32b40298a4600a203ec06f00f902963a580a5039207340da8e10814b0ac40db80a4855b04ec31a837305590b2e1bd86588577159c2d4421f865e087a158ce050376387a095c34b02550a9e1828e90854b09a40c38d30843f008c10f42a38cf6057a00ac26f002908b61a5822c81f30bf407c41a5870a069214fc38704a90a3618c804a8487139c1c380e7150508b61808398844f0dbc22e420d8d5a1f4a0fdc5831b8907ce1ad8d8e83b30d8c1c641d78bfe1f5a0eac4c5037b161471441a58b3a094a0cac58508d505de1bd825482630d740aa412b85e610b207cc281070203e201fc4e5111d0036006803f106d042e0538263175904161c0830881cb09bc73940b989821d5202cc5f30c6100561bb8eb6801b01641ea8015001a01ea02cc05907460e94035c3df07e60fa471b4059874a0e8c02c805d87ae0f7468640599a120f9c688404984e216b2023c34b0bf900fe2198752805f137c1224029970a0f943364023804600a4017803f18ba140462281d7193100fe014802f00461ea41458c290a720fc402382a7007e32745e084490a02326429080810a9a153c2a58c87185a012464f402f886610d401780230f52011c31b863917fe178c56f803595ce1984572402f804614e424c84a7005e00fc22c8034805f008c017803588662ffa017c0230f520c7419587288053008c21480290a0200b621485ae805300b401a8029004630a42a7805d005e009c035402f985e0714632402d80b200b401185390932129c337802e80eb0fdc6f440598852008c1f88539074618f431d8bff0a02016475e871e80b310a4011850117fe0fc438f80230a7200b423d8c290a9600d4014853b07e2011c31d863700b219bc085406b9872071460d405d8382075c60f405980b2161c65b40598a42155c2c3872d191e30bc02a8eb300b23bd2024c5b51dea3b1c2e5403580520124011402d806a10a431e8023074618ec29c802d1d7a16ba016c023005a00a4024c3f10b0e328a016c0230f5200b462840298ace00d4014404188ea188201ac02308521402017c03f08b100b6037832f06620c940ea81d9053d00a621485b08047008c020802d005204ac6454029805a008c645802d18ee00a463081c3185605f44d18537195601b42aa80470816111437f8e951712121a014c041006a00b40148ca70ab231dc29480b91956102c37e87370c8215b2014c02d18ee00a402080350a520e94023863d0c76126431b84a702fa15342d2851d189214dc6558455088a190475a81fb11a61bf427f82690e6e15ba016c041004600b40178c6f18fa) (ReplayFast.packedGroup 6 0x11fc41344659b8a0f442ba80b5088b1664222445582ee2092229c85b02ee20ba223c84f0cce02e2221c4d515b6107a218c59905a110b61c386fa88330c14317440784d6004a1ffc78d0cc21e4214bc297030e1f9205cc84502e202e441243e582d21f0a1dfc00f07990ebe2e781828173212c05c84bf086a00bc122849f075e160c5fb858909322f4c20e43af90a6198c42743a58aa20aca1cec4c109e90d763518ad2817302e40b587b681730e741ae843101710d764298431075e0d741ce84db0c6a04ec1d0839f02ea0e943e884b91bb208c21d7c39d098213d424e883f07621b7c096840286bb0e7426084f5093e136c31a813b07420e7c196858306ba0d5c599876d0eee1e143eb84b91bb10e76017884f073a198c42943ad8c3611e21d2c16f0f4103b620380ec873b05c441242c985920e74333866516450e76164839d15890e8e00488dc873b1984563439586ce18d40f0833908e10e060f382710e850d3e1b4819d04c608d2198c43308050cae4df866513650c0653a8b070b8a2c72072c58701c90bce23484651b610b7e2218a6083db07b474b40db9b6211946da40038006036a16ec0030a410b4e0018454801b000c00642c38006111a03cc00300f1093e001842c849b000c20c423380060ffa112c0030585085e00183e483ef000c1df4125800604920fac003075d04de0018136839b000c16941b580060eb20c5c0030749060e00183a28303000c1ce411980060462076c00301d905fe001838082fb000c198415380060caa069c0030e0902d600182f2803f000c16e401d8006007a00dc393094a1b7a001c00302fe05f40528133000605fc0be82c10036000c1278153000600743bd82670ee1006e00d800309fa007200dc4f701a60604130801b016a1fca0c0c0d30302006e001824d003506063f582630ef5034e0be817f00061402065c4dd1d0502d633387f8816733ac0598e1703723452059c1d3037633da00cc3570be1004e19b849a8017061c06540038026002c139800309ee006a009c00b030205fc2ce838504ae004c00c80e70165028623e81728017002c27b80a10cce210a050c0031099002e00582751045006e0e686ca8017002c00d8277072a0e441cb80030a1a05fc009851b030605f40508e61095a114c0c5807b025a06d40fb863105be0e4c2f940a184ee006400183970036028428c851502fe004c05a859f01a607d46158233174106d60b8827681431fe43fe86610a3d006e13b83950f02146428a850d0016146c00c8217094e06d4050801b060230ec112430184ee0e54253851b0a1a146428a81b50036002c00c821701420e5c3c0817f02fa0c043d580a717162e1c0db8b9086031e7c0488225844a2d8210bc13d069e129a0fac52518d206dc618400389ee085c0c081830006085c31b87251cc207d428e421782a6002c00c839506b60d743bd8277014212643c3817301ce0c020fac383042e09da0e6c1cd03ea20c2205c5af0aba16c20c6c18d081514ae2ed86288a5309c472f45238bc618c222ac5f505fa182c2ca859907fe18aa06dc4550bb6036a23dc3370a450efe17b83be8727130c1c9405d87be017222fc2fd08bd0c76262847a857f0d3415f423f864208fa10fc31d043d149e1fc86a88a4b008c60a4109868a042215bc369056d02be1b480ae874b0df41d2452386c21dfa1dfc37d077d0cbe17e8860847f0cbc11f452189c610b432d4513850e1702285c1e70d0d13fe07980ba849f0d6c12744a78302060c31c837b0665126e1b28b630b19093e2c28b34849b05fc0c0824e832b0d6c0ca42258fda029c3da415382a6085e1ad818102fa16141128dc5094d054e0058019042e02840a9832c842f126c10b8842848704bc22b421797e6142c29185210992143428d8243085210ac41a832d0b060d5c1ae8645084220143cf85c3076217c441e82170756204a121c523049a14840fd87950676004c00c86650fc606d465d83570bee1f1c12180fd022220ac3e4424d849a07ec3cf424d8a4609ac2908bf31ca202443538693049a09dc06b806f09fd093613580911ca21a9c34980d700de1c84051817f03020e0c12b824d0b4a144a291cbf31045148624d8bf30a3b07ec0b9451382fe05f466485e70001000e1c880028a1709b413487ca8a032edc052446b8116107c053867a85c70bf4171424f870a093a10bc17f03060bf410b44638c1218ba1bccb5d0abd06d609f81b4860319943c742ab899226e2127c59d049d07d6330882c839b199c332886a836b18e41c38e608263137412240b1899a04c200ec01d016205f4180817f014902c600e82ff0a3606d41bd83750a2a187c0e6801d06ee0c540c1817d055602c40bf817d0fee06746dc8e0b1c0a0af40e78dab024633ba058c1b506ee02c43fb41cd803a06d41ba837b103e0a2c18a81cd0602118c40e866102e2205a0e6c375103502c612d87dc803b00740da837b09ee073428081b506ee0dec05881f5101d02c600e84f7036a0ddc1bc850109ee0074058846a8a0313dc00e81b506ea0dec40f8661102d0de633087f2803b06d41bc801d06ee1eb43d587af03c20cfc1ba87b106be09ec1bd87c10c6a1dbc0b8816d0f7a1e4c09c868d1ca100760da837706ea0dec00e880f0fc6207c0fac7fd016305fc0be825b033a061c6dc401d836a0ddc009801906f2))))) (q (q (q (ReplayFast.packedGroup 6 0x17dc0a14195826e1664165403d8062065457984c10b06191421a8da70b122fdc2e78499180600f47888ea90b52060c13b43938aa21002188c35b0b8d06560ca8af0861f0d6c2c2838103610bc642e8284832b00c44628175065a07ec19a835705e20c3c554866515e6065457b430f93160fac25b8aa906ca13540af86650d5e1ab457989e50d461bb4728838d129224341748311122d0bc6554866515e616240928af6832b16742248e450926050c303860105e205fc18740ed90c60e4c00d800f01d901260d8819506b6160c294803b00921c9a178c13717dd0a46362833706c607841488b6e8133026400e4031918a145401882f104d227ea178c2f102e200c417888c50a2a11ac1a683ff1625021e073808688d7098c52344538aa6189a1f5c4530a3d00c6018817105e31454462826d155100c628a88c505e200c413489f68063231428a82f1006209a44fc4031918a145401882f107d60964330846b04d227f2235c2a706320c142ce814309220692178c0310a2a23141a682f104c6141c52142f180620d34235866100620d3428a8259118a0bc4182804b04c62922178c263148900c625481730a2a231401882f104d6199c4fb42f184d2276a018c4af027a12a40f3835905e214643318b150c720e1401845198cce0bc617884af8a2a231428d85150a322312254c515118a147429080e7095e12a2290c4af1571147e4db826513b5147628c851b84ca199c521451984c6288a1ffc2a702d2021c1ff8b1a829b0d040a6403180620cca28ac2b715e9134e092830312150ade15b8171056e2aa401784d2856f0adc57844a98cc62c5215bc667056e2aa42548af08a0f0a9c58844a995e619841d08af6892317d411786070f9911ae1538169010e1242223c26f05fe141a1c1c38309510bc62238ab8856f2aa415b816915e218cc46282f105fe0be42358a45134227e45398a9302760dbc28a446b918a09d42488a4513422a4c1bd88d716a90bc646282f1148a11ac0b6894488d7268428d89f885e30d3413a804b09210ade31988c5060a11ac0048a4314e20d0c0b4899f014e14644fb81e102da250c2af86a10d5a0adc3e982851522133c1788b148a330d342c3827502da0e64025894306422c541a9c22306a60a12235c305118a05a4330846b0a3228cc4c589e50a37082420f451982da24d228ac41f05270d1c0f0829288d70d342c38275063a012c1cc8add14922694190842b08d6088a286c4d51315140e0ce8239015e163c2fb82ca896f1c444c5420f8fa608262ff8e50817308241078332805702e401544a98172140a1c1c0b90ce90d7621b875486a70d74357431d84ea110a11bc2e7057d05061a6831c815b12dc2e282a0813b10dc2d84049870604fc2c3835303ce09c411b80490952087c04e8183028202b2285c67b0e3513de1fe85510e01134e3318af688ab09c4285444788aa111a257c0e7088d12b6132836303c212bc12044a784f62eea248c66116310aee2c782ba88e309d41164455870a16741388e6703ce050c55d85530c1620ea229c26b1111111e33086671579110e2c38ea887ff198458b43eb84c609a44db422b8d5e1ac433886db04550f9613a8b4487430dec2ce8273028617d45a28607073f0c6441d403183ce0e142ce82710286399c01885bf0aa606d429440878b3a2dd41c282711cce1df40a18639069a021c0f5431d84ea2a5a18dc30500950b762a88446852f138c18a831b1d1a158416e411b89c610e426286370c8a39e42f2831506360b7408d8e8c817302e44254161898a02d432240b987d60a5c18e83ff10da18cc0b080b9096a04e41d0839f060a1e4422187e50abe0f94350444382c202e425a813907420e7c0b482bf0f86110c3ff43ff863a02e41f5829702c20e841cf86610dca114c35786ab060a0ffc72887e102d20afc3df841f0ff50f961f286e688a7058405c84b502720e841cf863509a612421f2c4d507c90c765f9829787d60a5c05c88330c6a134c330882f063a2fdc238431d82c202e425a839f074204e437386a108a6058405c84b50bd20c7440180e117d1114e41387d70a32200a1f5c29701720fac26884d5094e1ecc0bb87ba87d70fac14b84f708aa12b4319829708c205dc22980030a1a209a256c29707d613dc22a8633017220944278b7b0959115622a8161027202e425a839f0742124435b88410b1a1eda27bc1691049111e74183d300ce03fa1f5c81507370bf45a043118c160bc424e82871daa17d42cc859502fe0c3c00f4287850e1f3a14bc0b90cca058419d8667096a04e41d0839f07d613dc22385150a3220443eb80e309da1a8435286e70daa1c54188839b065e170c41081b105d20a5a28cc1e504261774181817f0c1a18aa28ac3eb088e02e4333866509ee14363048161017212d401c88070fae1a9438a8b7707350fae28684ad017100e631b83eb04260d5c2ee8495092615f42ba8039026e0c7c2e086570b3205fa286c0b90cca199c2868bf710d91436001844689fb0c0c29144f789ee095418a884f0b8e20fa27bc85910da0a3c295857d0aea126e3068603003d11362ca8448873705841cd83a101c611320b0c49b01710466272811902c1126e24d87a089bb18bc1128ea889730ec4198449b893607ec42744ad908211fc41f44a7870e0954420449b82da199c41244719052) (q (ReplayFast.packedGroup 6 0x162422681370552007a06cc0d91d251116366842101a6196a0b0c44d197619342a58160852315d42be817f093610520bdc44d050e05ea0a3c6a317ca051c2478290872b1b44768438389b22bc216ac02514e907d613d86350d821b8c32886db177505ee2268161016a15f40bd817e82a711140a941a186760e520cfc19f03420e0a0bdc1f505a905e60bc817b0dc112962ce81430c0e20ea236c26d16790db61b6858c88231bb420844498b0216c2208c36304c22cf2128c25107950fa613d84fa872b1f5c1778e5886af17e422543298b860ca2161c25d05d209ec1ca428d9c720fa46894251882203662a68ee904a100ae06c802a839318240e442878a0a1664161423b84e616741464105884e08ea07cc5f5020a0a1c07c4215869a08520d5c25b03550a360d28723051908ee1ab85dd04260bdc140823a888f2544330895286db1ad43b3836c83d716742fa81ea888716344e7443d851e14ac2be8575030100561b986ad0ec21cf438d80fd01463a9c00a858f1e2a2c943294415887a1f3a101c2690405104e2ff8dfa8813281c3308a04875b166c2d743a7835209421a2c367135d0cce494866112550c3e43a866110e50abe1a48bfb03f2038404582af1656088a186c1390d1a37ea184c3710c6a0e9a158c61105f618ba143c54f169101ae03588cc84df09d41d6401d861200720f3c4a503cd06562878194849f0d9429f424d884e0c3a113c03f0891087e302828683e30df412641e7892e0ac20f2c34503e1054e226835703ca054c24a86470afa05fc127899483ab075416841e586ae054c32441d5886216542a141bd9452198451541b5967228aa02ec1e50bc2007a020cbc70aba270201fc03f0082232201fc03f00ba075402081770363079c466405d808206c402e84271191017602081e700ba010446641b180ba00fc1a6827508d606d40de81b1044e0c3410f83990252146a113c34d04ea2d1410fc321165d06d601f834d04ea11ac02e804102da06d40f3c661119506d645181b505d622ba0dac8e5115e235445184ab10e9017601f804102ee2322029c2e3113d010601f805d00a603940da81691d8a019c15f8129069a09bc235844706ee079c23c8041002e087a0dac2bf06ee09bc0f3834d1d4e00542a78699036a111c23583f51e2a11e4008821f85122d9c1994053844e014c2d3844280a7169c02e803f043e161c02985b0875b0d34099804a843f169c02e803f02d2161c1a6846b06be0c8c02640538b0e014c1a6846b0266049c0258479043e16aa1afcda50b5502f605e81c31ae10c96529866114a10c8e2bd8a36844f00fc0b480b6843f398c2a58eec842f2c043308afe808b048409380450131045e5b4889f022e0eb2029c0531786088202ec03f069a2e5401f834d0b4e017410f83990642109c5974149926612144a0405d807e0c7402e411d814e28e202ec03f0b4e0d3408e821f02d218bc10b838f016e16c42d583990642088c204808b0b1e00ec2fb835f064a0c8c54b81770826025c20a809908da089c21c84571b2e038409684cf09e213b402e806b0cc2194c3b286a3029224ea035c993014e28ea02ec06b00ba3352276cad10cc22b3a113c62f042e16ac2c785b1085217dc44f822704c6151c2428380844f072c03780d70d1e1a4427686ad0ec21a8c329853b03f226c41138a54843f0c1401f41b58c7606d410f45a784ea00fa0e0c62f038218c22c2c0010b0a07440db8e148b0b38bc0dd8e0e8ae325ac33089688adb261c330898480b31d4402c4547946219845174381947e198452041c18a6e126a08ec16d007d046e67e8cf30382344a00ec01d012a3a5a01fc4e9007e04745c7865d070216140d886550236170c2a388b911a222ac43883ab11410e0645c866711c1078e0f188b2823b00fc459803f023a162c0d885cf0ada078e33288cc823b232c33388b2807f0474556803f023a19942ab81b103c6175c5808083889a093c00f8599010500fe01f811d155900fe2b881b10b0a0d6c1c0811d0cca15c40d881f3098a34e424a85851b8a0d6c2748b01007e05ca2bdc0a7131d00fe65d842d049e14dc7658067007d15c608e856f8aae2ab22aec343068224a22abc66715fd04760ba811d0aae12a62548ab08aaf13a414f86090ab90c461f983e71a15047627485570caa05cc2ab858b0362173c2b681f3092a170c21383110caa199408e8a6b127a2bbc1d58a8c8adb10c4226801e8acb0bbc2ac45618cce15822acc3650ab1155e33385570ac3199458145578cce155a2aec55d02e5150e11985428abb02ec097862e8aaf0b442ca825506be182414f84310cba138c722855703ca007c2f086288aaf26445348a8b0aae28e22acc2650e06107a2abc265083e0cdc5b145338a6626022a4c4e31c89151e0d8844d088a054a2a1c6090c5114fe1b3836112fd14ee477841f120514e621c811c8a67029c50f447388ee11cc08a869e8a532d4409a43a58226139452f83a508e914962f986288a470ba4255452186b2007404a80ef02a9147e094862e8a3b0bbc176889888bf2f84774845e8a371254384451988aa02da283c43d08ed026608a8506812b025404c421d83ce09c410e45158872130c10c4507821a007225bc8e30cc22382257c9af0cc226b2254c661155d124613a846b86ea2e92224c17500610ffe0b6803c87d7) (ReplayFast.packedGroup 6 0x37ec04886a70d4a1b1c36a82990c82080a12dc991068623a44ad8977049704e412d40d382da00fe01f824b155900fe01f824b119100fe01f80d3049605ec32e82d7864e00f2069c03f05ba0b5c1da803d0c9a32ec2a5861302fe10b411380e703fe3b3422683870556111406984330f4e0e921dac2dd0c9a32ec2a5803f0496118431185b705550b7612582dd007a152451b82dd007a19741258337131e2a24174855885bb00fc16e817b04960c9e23f8aea85bb092c16e898f151228dc1f5844a85bb092c132898f00262a22125c137007f00fc2b741178d5a1bb4089c33705de193a01fc113007e391c3048117110e09dc14586291aae1402089c39b086210141258031022629ea11cc50508660c9a089c64d0b1e32ec2fb82dd01ce13a4241847f076a044c0ce849b04c61b74367823901461e8c55384b9082910162028667151632ec2fb81250afe039c33380310906147412c8ea911211476177851d00c910c60188163080a10c40a185f713020b1c53d443182c610140188a7b143e14544c04405806210c40a185f7080910c633384311321044e09288b1022622d21dac125143a2884089c113076a2e4a28ec6ed0dae28e424dc2eb094d10c614586670862225c456851d093510c6218854584da004a0ecc33705de0762218c667066e159450c44058cce2a2c225899080cb0cdc032429193aa19844eb40838862095418f8315080a0a445d480828a630d0c12dc25b0a61150e4768515123507d617581f48a63061c0f0863306d209ec1758df90c822362297c31717b91456175849a8a1f18cc5b7450d91de198447644fb923a198448d449b86de126a115c58d020204ec19b801305d209ec11542dd85ba32ea272c8f1030e241217ac2f511f111d62c18ea888e72aa421dc47f154d105654f848315510b46304847305a100961c58024836b2adc0da40b98afe3aa2011c02301710c3e1b2830e817b118405e438389aa0e0a143c50f050d10163018414832b14140ca41e980a2283a0d6c28b0359025e04b81e884570da4115411f87622fa40a680e101161014298852f023d101629886df087617b21e1c0a30b1e359a1bec29912e902c609780b085330cfc0c3829886ab3c54160429985d60a62187c37306de28aa17ac18712250bb61828112827f241c44d8e511385047e3d38e8482271f6c09240b58b060582049c43909ca044c23a8ee70aa204fc31b83c3080a02d42d18c07074a024c08f83150c8d0a063eb88a304622732104c2ed123905e639f817282bf0824296402b8eae1d74356867d02ba1ab4319813b02be05e401540f181e20d5409e828106fa0c3c17a44438886276a279c34b05fe3a4226ec47f1311109e2748544847f3c5420041f19e2a109c3a4418b83060a0417b81f1031605f411f868289a323bc4428dfb12c112a64a3858d123511c6268850c884f154c23c441d8ac212a20fbc1f10bc2174c0fb823f02fa060c34143a78986301c605841d087605f21b6c4951b790c3e2f581f68563166c1d3422592fe19844be420f8b1e0db20d6c0bd084e2fcc01840bd88e2109c02881e50b2a00fc1b784d502da2fcc05e86610666057c35786a30a9e232a05ec0b700d613ec17f816d007e2fcc1078515044a13541b7815f0d5e1a8c29d81f9011639442a184f3090a278c15884330c5e13744eb860d04b2164c0d680bc844b00fc5f9820f06de135418787d3014e1abc35986a30d9e089425bc6610a9d08964a088f9090a097c76889330b1e10cc112862e841f13542238409041e12da2cac03f02ee05b44648581927213543e986af0d4639444f440bd80de02f22bdca9d0cc22a6a2abcb0d0cc22c3a27dcbf30361089611285a889a7097c7684471884e07944c781770e5626443308992884f00f421384710cca199c1e4814b160511c61e4814b0951109e1e4856e8667029c4654199896612d44764051941a28dc02881990666198451d43938cc2240a199ca390bba30020ccc051146e0dec2388051146e0dec116825902da05dc0f2819912ca03e447d82b7112628442c686af0d46157c4da4199946e00e451c405180a2199c50f414b860610c40cc82d10b2a0172028c1e509d205cc51b873f147100ae028802b029506f62ab81bc83cb079427d833302d2282a199c169144e0c0c1998a2b0cc22154514433389a6289a141c8ff1ca226ea0f2c1e509f605a452d40a5814a1cc40e541e582d213ec0f2833309a60a0c2f481e509a615ba199c29f02d2054c2b741e589f607940b48aac83cb05a40f242138726189a0f2c4fb0666079421384a883cb22cc25489d90426078412f81e4866705a41998163124d0cce181816310aa0cca2aec47f09062a8229fc25f0a7d07962b381e48aaf19943338a5483d307a43b144fb89f6299c1e484fb0aad153e4f58e511275150e4fa855f128113ee27d872b0cca0e2c2a1803d14d6000c2a6c47f14c5150e14f8a6a8a7f07840f2453b92aa282472888e489f713ec295c66714d113ee2698560845f167411744f181ce0b22276cdf50b55071e0e38d5a893709ec0ce858d0202187213cc3430c661d6413c4311862233b46fe81c71b8d0c4618881bb03a633e2188ce190372345a146c49b06220a3224dc3e307da0fbc686448f9a260f746874243825e189412142a98a96007a09bc4c90b0619142e7832d062a))) (q (ReplayFast.packedGroup 6 0xc1410a817700160b4c27e82ed113221ec2c686af0d460264241813e8017002c00b8069049a00fc03180fb13b219944f640fb802e07ec005801700d2018c01f85830c960aac5fb8589062e0c5418c85c30b9e060c0f7801f0b5616a412c8429086603ec08581490cca157401e814d123e1214491414d9ca21c8435086a501461ab436a82570df606a40f8848706f905260a48aa5012239440c386a708f61a4c7258a8482170bf40c081a681f700fc16384851162199446040698216018e5f98017807e005c20e4035927e19844a04017836a002c1398377006a0a2c0b682a7060a053418b831902d2075c0188ee100d2005c5d980fb00c610643068749014901a61fa88bb00d214a20ebc035007e06f623f8aef0cc22bb201ac03f083a05b401a8223029b002c1a68271044e00fc0b482a708d612bc223857b096a163435786a3029a039604580e4806b00fc20e8035001600c40da8377054e0c5c7708319060a09cc20c87db0c0618340c1883a806b00d433081b5060a118404c8483159d06d601f8216806b00fc49e8035060a118401f809909062b4201ac25b096a002c139803f081237ec355875f090600d421980ed07620eb42b383a70b860a84591409988660a1a005c00b044e00fc04c866503be07cc262847f15dd026600582270132077c0f984c50875002e04c803f001606f41128665036a07ec48141b580160894332803f03c62adc04c832b096a37ec35186ef00ca286c0de81d7087a0b8c0da8a4080cb0ba403242258132287c005c00b03f6077a0dac47f0079002e00586650132276404c81b50016199449041b583c2078c19f800b06e2199431a84b50a7e0c342b3827b03ae02640ef828f154e29ec23f81b4844700fc20e400b807e002c4f641b585c600f2005c03f127a078419f81e3007e02640da84b51bf6024400541df807e026420e41d78132042e085803f1601047e580810b8cca2ab204cc16d0131034e2f78d5102a902660b4811f17e6078c01f830503ae00c411380990ae209e41178a3a81330b8c0f1803f0132143427d813b06de107c13d86af01a6198418488f681a7255428788f881330b8c0f1803f027212d41a0809901a618d4330810b0d421ab420f8225064e257a085cdfb0fae27ca069c341096a04e401f80d30d421ab420f8961044a26c40f0810a81a737ec3eb89f481330d0425a82e303c600fc04c86350cc20dc40ef822512be09ec06941df8cc212d40f1841f0d5e1a8c6fd89ea81330d0425a813905c600fc04c896109a208944d881e10d42042e3198b4c813310e42618341096a04e417181e3007e13541b7841f0d5e1ad43518dfb029a2fa429d829101160384319827b0e1e115c18989e30772077c21580b70ec6026409a806f0215075e5f9803f03ae088c13cc3931201088e5f9803f03ae09e4111847f070109e65f9803f063a120c2a3422397e600fc0eb8571023e0c140f18223045f19844de8e510d421ab408e871a844726fc72886a10d5a16342418a1b0a8e0a9407641d7823e2fcc0f1803f04f2075c286852d0d5e120c111831d1262198449942238eb204ec5f9803f0446198447b893104be08bc18484190866163c27d81cd839a16a2111c95511f2250449980ad04be08bc21982ba83af2fcc258803f0446118401f83250cc2266c0af852d03ae27ca192c32502be11fc4ce432588fe27d213cc11f17e600fc192850d04f2050428a84fa84f3078c5f9803f064a143429686af0d460dbc09d84b712aa23e4259825f03c2120c13c89330ace03b2192c11f17e6078c01f84b5064a088e1a6827504760c742c383210446022c0a686a10d5a107c241856c864b2fcc0f183250cc20ccc5f989ea8667057c29f856701da120c4c2432583c600fc192803f13d90c960af853f0ace03b42418986823f2fcc0f1803f088e0c9408f8169095d047e25a803f083e1abc3518dfb0fae10242ab8227096a00fc145841f0d5e1a8c08f848300690c9e0f08b4c86370bf416dc1810c5d078e01f825b17e6078a163c8b50cca2352152c1cd0c5d0a1e1d884f70c5d096e01f81b084970ccc44b40ff81fe04a43184159898e0562117c41f014e0dbc1ca40d383c20c3201fc0d302d200fa069c03f17e6034a0cac58d1511034e0ca88c907360654464803f06f6034c139831b06321292069c03f06f6034c11d819502ee092c11780308497220c43e887910ee21bc1a1824a84770d341f2422f912614544524195807e0a2c069819504b61974143803105060b1c0a1859d04e608ec5d98f1f05f23b3411782db09da0c9c4f48091054905f60a186150b3a0a1c0be8ea0864f23d40c382691b3a119c6e642c7807e034c0ca825b0506263c32e8031127227a40af8a3685070d34248425b84b6065414181430a9217dc01882c715110a0e01f825b09aa06540698327050600c4700858f146e1f4c1b780a70d661b3c26989e8850724e41cf8a170b1a1abc3518282873f057c4f44327807e0dec46b80b704b6065413a826f146e0b76053804c84b706544c7419984c635aa0cac39b007e06541bd81990b3a09cc1cf831a833300fc1828199007e08540bb803101a6096c4da8a39142223ec25984130b19096e0bb84710fa61abc1b7813b042a096c0af85430c662dbc13d891484b714544e8419981a6066401f821504b6239c4ab896312d2) (q (ReplayFast.packedGroup 6 0x58c003800907fe02c46e2808b0ace01a45c7808101662194136838d0dde1b140744095800607ec00483ff013607ec1648003000e00241ff854901e22024180809481e3138c31c813d0a12131c079843905b2113c29a829703cd03a600189ff040629d2034c4e308ca01a2022c0450177000c10240b380062de204fc00313ba09a445b409b92f219741644095910e09dc710408980060b52022c003116e222c12e88948073000c55188bf04ca28b201ac00315bd001e0b681630a32001a011c3110c8202ca003c455000d00761368080800f000c0b78655028200241ff8101000e1844044816301e1001e01c800907fe04041ac809f000e09c400e8129021a025401a821d0af2070200ec0d908f1001e001816f0caa050400483ff020200e404f845f0112058c1ac8389017604a40938121021a02540aa8497003a001c3b4855b0b2218ac1ac8159021a04f4166809b0046011205dc00907fe027c10380e90175027e01c800907fe040408a82070a360d64342809f09fe161c212809b0c59050600483ff02021a142314089800605bc04440f18ed2156c0408b2902821164078813f0d5a0cf434040398caa00e40b7814d81de02020a0c60f135503be0018151027d022645b808911b903a607780e9003900e600483ff0202138c304818f007204a4231403988ee081c28d843f007104060b7811681e3000c3e98a34801305b4001814102de00240b18003028205bc4408025029a03c4454810109b222dc3f8815f1116054c446815d0d5a1bb41338b3c82bf000c0a0816f0012000c0af816f116e022401281eb0299057e0a9814102de047a0a9c1410e7e05360a0816f015d050e3028512828305bc07c816d000600940a08081029a198c0a9815f0286122c00180e71319050e001817902861da42fb8ba3150d05e60018a99080e280a0afc00302a602040a08663029a045c012816303d626ac2a28a9882a7000c04081410cc6053408b80251152237c0f580e71c8a050c4458881093a17dc08086f70db21b4c14c85c30b8a272c467414d8006045c0408141004a198c6f38afc8293000c543414183f604fe0018afa823b15d418d411780062be2034c4cd027a0f446e28e6b081e01a205ec003157d00960b78003004a045c0b681630006009407c80090006009405e811d01f204fc4548003110222dc19e858d0d5a104209fc73f023d04760b680bd004a0474095c0030012018a08fc003074504760018a5d023a198c1cd8a78823b000c0fd8a76822f07a4004889481f7000c00440f98006299205ec025013202be00182528133000c53a402582c60092034c5b902fd00960b78025008f000c4c6402582de000c51a8047004a01a41a182ef00f900960b78003004a011c03480898cc6237a012c047004a01a40b78003112a18cc115839b115100960b78003134e01a4023808900060d0c525802500f9022600188da8107000c2e4408180062aaa034c16f000601a40fd8a4c80d305bc034407d84ca0d8c381852c80d3011c0318003131a0d8c08b852c80c7000c463405180062bf2023c00302de05b4555403f876209c425c843300ee020405483fc80731484003801c806b0d6404a8e5e8017220c0058968805b047412540179472002e05389908007000c005872b002d000e0018050802f000c01f400b805a000e0018063002e002c01c81530bd22662005c00b0006018c4b64017802e199c00180631321005e0318003002e2602001c157002e13a401a804702f2000c028c017023d011e001803f802e002c535866514b500d6001802d802e1072001c02d002e000c0a5803d09fa00e423f84730cce2bb2001c02d002e002c01a80030106153401e4035801614ac00b800b14b500b60168175006a00b401f85490bd2005c16b403f8016299a01ac02d0792002c0288035083e1abc351802d00d239440fd8910806b00b401a81530bd2109a01ac00b114100b62b7801797e6002c01f84f3002e079401684af09fa06f40d6402d806a00fc023834b05fe3a44044814104ea00b420c800b00a2029c1b784d51c76098c03e81ca805b09d40448141007e002c1a582ff1d2202f400b802d083230042e98818806b00fc1a582ff1d2206b400b808909fa00d423f89f50cc227ca044c035008e002c01f834b05fe3a44028841f0d621b6c35986cf0d5e1d6435180a706de06b426a8017081209d409583990af605b418f83210202111c25a82af04c6067405785f9164500d6023800b007e0d2c17f8e9100a206b400b815f02da111c27e847f0069011e00b81b0807f005c0058a6b00161984534401782da2fcc00b806306f6002c01f8177047600c40448047045a13f402880f904b202644ad841f014e1acc35886cf0db6274408085028133002c0288031002e018c26e81e1083e029c0af86b30d9e0d3c48a4089807e0dec11d800b138a002c031896d001600fc1d0805102ee00c400b815f121100fe00b8063001600fc17f84f3042a01442c0898e807f005c031837b001624444b8803f00d20a0c137808704ea014405b88d705b901a600589c8807f002c03189711ca21a84356841f00a21524018858d02fa296200bc017011223140348003007d01a600b808900d22312044c00b02a62272034c0170112002c2f4889c80c7002c07381e4802f23240bb8031002e00fe23f88c2802f) (ReplayFast.packedGroup 6 0xec034c5830b51007e03482fd0076007c2c581f3092e19e416d401f815a021c01d8bf30b120cb418b831506321a0c00f810b04ed02b62e7821f092a1912043c5ab007718fc0438055007601a62be811c807702b431f808700aa041403486371b8a0cbc17e86310c5e176401d8d8d030203c42b182f301aa000c1ad81f3092605cc1bf80dd03fe043a06ac069010e18fc02a85b105fa18c401d8bf304ed02b65f9817508ea0aac01d8276810f160c38c803b07b201a42d88da704ed01a631f8069086a0152034c4350b4a2e042d0828f08ea0bf43178611007a03c4240815e807717641d740158d5a1bb408c400786a211aa001c063069a09d4235816900060dec043826f057602dc46b804c8007000c06a80fb000e0d3413a8015060a0a9c11d8107015a1f6c2c3838f00d200ec0cb401581f6001c1a6827508d601540b482050132054408682bf09b60b9c1f48225002a1a8407281f881ab0d3413a846b050e0a9c1324003800e0d3413a846b00aa05a400180d5042a099412e828504761abc351858703f2022c03440d5869a09d4235822901aa161c1af40d5833a098c13a8169045203ec45e8207040a0bac1828e04800708a41a6827508d605a41bd82bb016e235c0a480030331001e03180fb000e058a056c34d04ea11ac02a816900c603ec07180ad0132081c153823b01aa07a2071c169069a09d4235806300aa08b412982a7047608bc06ac3210b0e0d4a056c34d04ea11ac02a834902d21f5c05680e30b8a1a8435285670d5a1b5406a8305054e0e3c0c2829d04f60854142828681ab1f5c35086ad04ca081413d8285053608dc0a840ad8fae399405640bb86320c5c1bb84db06e61ab43b0815d0e3603f405182e10fea359a05ac067015102ce0e981e6813f18fc16440938126077c19d817e81270cdc1a081ac810705b40224055827e018c5f9815300c604fc02a8bf302e501562c18bf301f6011416e80bb0106024c0ba832d0b1204dc155809f01660c5418c819305ae173c1c686ef0d4607c405a818303de007c2d4842908660114059838d0de61afc34986ed0dae09e40d3807301aa035c05186fb04ae00f40cd85530bf2077402a82c503fa09ec0f240b584ee0d7c280409397e603ec02284c90126039c0f980b4812703ec5f98083017601140ba82d7013e02640bc81a10459020e5f980fb05ba01142c18bf702c2024c18380830c4201540ba80ed0752378c0d8803503fa351c60480731a0d02ee5f98080816702cc0d6834103bd02d65f98089017603ec08980b50c9a32ec19682ab017a39ac2c785b7066a170c166838d0c461bbc21686a30146056425681c103ca23cc1d581b4822703ec05d8089024202640bc8139068202041c686ef0586041c0898100858709940d882c302a10aee1018046850300f40048172823f047c0eb414182d20502128c449030616ba04fc26d013d080e053815483e306a4140822683130d1c0c4856b0401051e07d8094822704e419b8091028d044623e84f0812b01140b9403f81f601140b980fb008a0a640eb81f1022213c407382fd022a0d9c13682ef02260684377822b0d8a14e401e803f037a0ea40488187040634cc04a8567001e03b41e6403f84e200fc6d7825116d9054e07d804482430aec0a9837102410aee1b38363020d0a5e18481e682b307a40ac87d7045d098616a829704c20aea0d3c2df034e068412d4279850609e40d0824c83b3129c37881d8861304f40e9c66301e5071e25e8755160506e60e38cd91ae606e46b241c7838e333c0dd8ccc838f074c0e3430180022f3426b8cf285e70bcc1f783ed07b63442179c48f07e60f7c71e42d185e638b2058ce13037602c2159c2d1092a1d5208cc36108d900161598e930796025c002811885ff06c40c38098815f09cc0aa4089815e0222176c0b7012d000e0018b5885c7000c18042df80060b7a081c00302050b76001876885b3000c432423d800608f216bc00312b90b56001855a859b000c3dc42c78006114215dc00311290abe00189668543000c52642998006253214bc003116d0a460018488850f000c50a42838006246213cc00314ad099e0018a7c84cb000c54a425d80062a6212dc00315a9094e0018996849b000c547424b80062aca117c003147908b60018b068457000c584422780062c2a112c0031621088e0018b12843b000c4c14217800623aa10ac00312f5081e001896e840b000c4d341f180062b020f3c0031545079600189c683c7000c53641df800629720ebc00314ed072e0018a788383000c4e941bd800628020dbc00313cd06d600189ee8363000c4ff41ad800624920d4c003129d069e001892e831f000c3d2417f8006243a0bcc0031295058e001893682bf000c5744159800623f20aac0031469054e0018a2482a3000c5254141800626a209ec00315c104860018ac2822b000c590410d80062c7a083c003149d04060018a0281e7000c57140f180062b2a077c003117d03a60018a2c81a7000c4f0409b812a026c0dd8db308ce38aa058ce191bfa06dc718409b9c1a119c6d6409589f2376a034c315020d014e0018b21129e2a6453c8523161501160b7808103f6132c0b7800907fe01a400380ef09c61824723865b0c5e011418a813301a6014c13b82c080d305bc03482c9012a00241ff865d060d01a6001809505ce)))) (q (q (ReplayFast.packedGroup 6 0x4ac0b28044815f387467d81051c3d02960b7812b010502860ca8af2813b0cec19c88f2812f028408b408f86761f5c0a886a3027901fe04882a280ef047401a811880cf000c095805d060a350c69f81db014a07446638c19000101762198c01083216bc20580b9026d016e00f814c809b198c02840438086015c033843700ae019c12c804d0266016c443808f00fd016e02b804d04b204cc033805d00ed010e0338057005209640218ec500b6025a047c4e70c6218bc224840b026d017600f845d09ce18c41d6809d0b2e0ef43a8805d0466053a026c04d018e096404780b31e2a046a026c2590099023e03780c3019e036c11f808e812f0cc420d809c811f06fc6b8404d81663c54026407f84da098c513407780fe09b4556404384d209b4014805700fe019c21b8259005e01dc021887f13be273c09884e7041e00f2021c58700863b4a03bc0570052096444380b70b0e032404b8ed304420db403b8127025a01e43d4818d01bd019e05a806704b2023c06480e30165023e05a8067005202fc030807b006e023c72d80af019a361401a8d8a817f02d40338029017e396c07b40bf818e02fc6a580f31a99023e06380bf011d02d621a805680cf015c21a80b500523b1403380b30066043a05ac05700fe00a412c80b5026600cc03d843501f203a422e82b104da04c41de8aac81f3018407bc0f71b1603c46c440f781ca03cc6c340b5816a015c03f802904b203a407c82b101ee04c41e540f981d2096406c80f7886a02ca074c26d0a6502d602b80b5019e10d406dc0e91b1502d602b843519ae039466c40af9a4600d4693408f9a9200d46a6407f82e2015e00e800304d206da029c4db0eca1abc32983c30e35002600483fe805305ac1368028809f198c029402982d20202006c2dd0956099a000c00119c600346e481db1ba100360008ce3001a03a46e8400d800200346e680291b3a013c0578ac8809f0004671812f1b2200346e680291b3a044c38b869b1d160ad41aa40299ba2000467182c103b603dc6e48dd71e42040c6e6400d8002013c671400181f200341fb8dcd1ba21504000802902221c2a014c001021603e2006cdcb1ba204b41638d908003015c230807f000203e40478dcd07ee02d46e88dcb1baa0b1c29e80291b2234c40068d9d09ee2b2202bc0f907f20fec6e88dcd1b960b1c6c8810101f237441fd8dcb07f237342a082c71b22048c6ce811300ae036a088ce950225040623381231b3903f615b805481f303e46e680f31ba103e667385551ba236e40e281331b9102be79282c0811f119c047404f81fa02bc027846702023672027c04f01f1040607b8db9038604a46e440f99ba2150408980db89d60442057c1031bad029e2db812b0be1023e0938d9c811b036c23382d080e701cc0b8806280e705c401cc0af007207840af403981f20a2c041811f01f201cc0b480af02ee05fc17c8375068618cc12c815f0282063c10b836f014e00e40d4865d07061f4c0d7860b02f100e6053836f068600e4156871b011e023413f827d0d5e1acc36286cf0312080411a8569033d01ce0bb811f01f20d0c14580af04ea09cc12c816902fe05840398397072206141b482eb033a36ec29881f511ae04020c2c28302820702039c42f0e6237d40c88d57086607fc03982bb0cbd05fe1458083047905de07c818702bf09d40db4141812206ac3ce855e81f304ac07c411f97e6047c13a8bf3037a0cfc0c380af0516057c0d586c90cfa1b0c356816105322f9424687d302810586145808282bf0244041829882bb029c068840d0d1e123410641538c6218bc09b85ae82970d241a388f28287198c125413d86c6284a09cc4bf0ea904de2db82a8823b38940778e26823303cc711411387aa0a42088c3d5078d042e1ea83c0806b0f9c01a407380e600d2084c3ef0069041e2408034820b0f8401a40fd87be00d2079c3dd006903c61ed803481df0f5c01a40e987e600d2072c3ed0069021e1388250804b08a4012402b897600aa016cb010cc62bfa005c02d001501f604380f104b203a412a8321062a391c0e4814b02ee182403e85a10c521d0c44340878c1218bc094814b03aa03a4304862909c603bc27a8e4703920b3c0728479010e0f3c29385a50a6e0b02078c0e906ba03be304851f0a3503b61f1803481d30a7c0bb8173029605dc02240199cf2006432240e58c06141a065c00302e501b62aa806d0195038e3a685ae81bb0c8c46440d5851a100c01a40d383ee0bdc01d890b0286062a021c043044102ce20082f3006902b62c38435180500d60568035153d02b60b880f080730bc40d54035807200bc01a407d89be0aca01cc03915a101963a88182807300e43318ace806b03bc07d838b008a00d403e4039803e2b3201ac035125a03bc01c826b05be157c3518acd0dde019453f80ad06c6379c07440ad81de00e413582df125a157c35186ef00ca29fc56684bb0c6600d404882410212379c0f080e8806b0e2c01a8296807300e403ec13d006b007c01a4039871618fc01c836106ce0d8c1b28a7f01e603a4088821c807324b456680d3007229fc1c5839b016500e616f8acd066e03bc1c582e9015a00f40e981eb01d200e403e838d043a1bb465d86d70bee129a056c2df0a46096c566838b03aa02ca043c01f0a4900ee24a8838803f18fc00f8055086a) (q (ReplayFast.packedGroup 6 0x60ba8007001210cc1b583f100022f4420140138096015a005c023116600bc01f88cc8013004c02580090056002c099803505ca18ba015c0090096008c01e80b3078a36346e78d4f0c5218bc2d48587082e0c04084806301ca11a466f400980460024018802f00590026015804b001200e401a801d0c3203dc019841b006e01ec00780dd04e216c201cc02b016500de015803700b602ca01bc02b00a6002c059402b809600241df85870096373c2d44025804600b2005c023006e04cc00586f50c61002e030804b005200dc1db821b021e01ec3d482b900be04cc096803b1a6e17442e18029043611040528025099e007c0028039008a03dc12c8067001601ac043818300820bd42d48567054a093c02384bb0c861d743af867d0cfe068c1c68295005625ca005c01f0cc6002c043805d030e29a2033c133014a009400f88b30a66021c0c184e50b52159c0338085155d019e060858480c3018402583cc805b00b4556406381ca042468c405d93b227ac33189ec80b702946044057804600f201ac05701ca00d202bc05701e203b471b40579c7203bc71e403581e600d471a4055860206e406080c51996330c0dd8cc4800339ec0004053815a0002028c1390001013e0698000809b01b4000404b8262000201dc03b0001011e0e3800080870e7400040398eaa0002017c02f000100c624c800080530914000402589c20002011c171000100760b58000802710d4000400d89ea0002003c4c10001001625f800080070184054400180c6045c00380010006001401c801f001a011c0a481b7027e379c54b82fb02da01440b180bb0ae50036002800700020ddc0018039056a004c012814501222d1402b831900ce003c76283f4800f05a40024001800a00040b480468003015c000800702aa0154001801d08b21f4c35786a3001a06da00ec05500fa03f400983790049004e00181b6800f080c000800302aa06dc002800706f601540f080f50d4200362af8024800f0dbc02a86330276000c07d826508b206c404c82930fa500060028039002616c40ab80b7000a004c01c800700020324101800300ae0be423581270aee15fc690852f005206040d84007800e0012000c0fb0156022c0ab80b70406001401c805702da0be42358d750002058c19a81cf0cd2057415040038006001607d8023003a00140448095001a015431f809f09e2099465d8155013217dc0ec4023817a0016040802300aa00140264023801a051a002c00505a6008c07d800500aa010c16e833d071a1bbc3518031016a04940b185df034603841db845a8063007c03e80310086015419e802301f60b741c686ed0d5a05242c680468047012c1b2836306c2008c0738de70429012e16c800d05ad01264e489f1173623ca022c40b02a500fe33188cb003e2322009c01300a202940ab806300ae10a400181b70052142c15d80a306e62fcc09f80730866058c0fc86a10d4e1a8c08b86ad0d260c1403382a70e7a035c0078319017601bc06c805302920af4057402980c60244012c0a502c5004e012845d025600fc02a863f0866004c26180630b3a0e140ab84290106058c0b9827300063a94165849d00520c640258b45048500a622e805700aa06940518028807f009422e812b010605f404b4025886a018c02b806301f6020c031842902c63cac0018203004a00a672b81b6804b018c1018433002610a402a817b0cba06f415082230706097c1b7802500fe058a011c2af050e003603b816900460224031800d059217a4262809903e6014405a802902c602f40d882ff06ce024412086ef05561b143698328804705a402d40078072001a006c169000b008c02a812b000a01740958045004601540b1803f001a092a01fc02300aa18fc0958045000a013a011c081000a04ac0318057008a024c011803f013202240908163071a1bbc351808e807f04ac002801f009200fc0eb805d8396198c0ef4049844e050c115403f800a008c095804502c60484031805703420202011c12b00c601140b18057000a020401181cb044e0684177830b108e043400f811480470204011812b00c60114049816300ae0d9c01f801f01120e3437786a300920174047c7d7045901760f1823103c900fe331803e804704ac04a40058046004c21980a70c7e0014039812b00ba0b8c284808f0b3a16ba011c023000a0a02009c0a70c7e008c0188063000a041c4c4822d0012015c1cd8163049a04ac2c681e30d5e004c351824b0abe000c0da40a780aa04fc5f981fb012d008e011865d00a9008e095863f004601f42718e4500e614241718005011f018c05b8057057635ea011c65d00fa020c011816280ef05a405a8096800b04ac0b48045000a058c04b807d00aa008e05e8265045a148c04c400582d204ac022809705ba05a40958045012e01540b180050496099c25581de800b05a4095803d00c6015c022809700aa008c09280e70126058c166838d0dde1a8c0ac855f03f208e40458005020e06d2011c63f02c6022405e84f1045a023c04c4005800605140658587004600142104023828a025c02a863f045206cc09585870f5232ec05383b30a6a0eec03b80ff021e008a03bc2dd00ed029e16e80550c7e0494053807785c60c1c0588de0800b08a4065864d1976152c1c3858708661694002822117fe098403b40b582ce) (ReplayFast.packedGroup 4 0x561768276800f000400486310c5e0294025846f07ee15441e98e83026a0044038815a8007000c0048001003e00740118013001610cc0258005005e00a424f8239000e005475484230b520964124801904e2084400b830f0d161acc34980d100de100402681b8803300240008023014a10cc025800f01521004099806504ed0056004804b000208e40178003086600ec00f80130016008c2bb8587063600544f58b03000a2abc545858d06ae1abc53486a3043208c457640158002002402582390aee0c6c2c38003003e008c00580a50029001e004804b000208e40148003003e008c00580a50866022c36685770b0e0c6c0038015925212a448d809d0029001e04889ea80070074000801f13210006017800100462ab2000c009014a10cc025802502ea000c0008133025e00dc007858305560f2400d8e6b1d0602ca001c08b0061000601a8009004a00cc0938001003a00b4009800b02ea09b400380a50096160c155832d079208e400c8317062a00ac2db808d05c2028400140378062009201ac009006604b4219803b0dbd00ce0008009086602ca016c365068900ae04e86af0d5a1a8c3768049071a0bbc53782311221000e17789708003009400080090866010c025804d000601d40ad4003801210cc06a800908660094025800300d1))) (q (ReplayFast.packedGroup 3 0x2c21185a9001e082c1238eee80171ea4004843308023c54005841b00a9004e005800908663aa420d80c8800f000418182fd001204cc00f8433009617cc1098628800700240008433009618c431787510a6a0114003840100a20014006849f0026000c27781cd08a5004e29a8005004e19ac21140038002002421986310a6a001c002800d099e127c0288401024e01bc02282590b861d44001803b003e00740118013014a0ec402c80eb00f200540278271030616a42b3841b03da028c00b89210cc6082404d40178046002c05280030296012c25d80210c861d5c35680170d12110a00bc003003a008c4b0866312b1) (q (ReplayFast.packedGroup 2 0x2e32001c009076600040018303001210cc099840105fa012c02880050972001c28885171e3e3a0c00980110c5216ec00580090866003425184a1093e029421185a9001e082c123859e80230024001813308660004200804b00a212e400385111e3e004c7418011000a003425184a1093e0c0c17e80a50512) (ReplayFast.packedGroup 0 0x480010866012c001840309ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22086 : (runProg 6 (evenMask 217) (s22086,get4 s22086 0) p22086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h39 h44 h60 h64 h72 h76 h80 h102 h103 h108 h116 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22086 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4422,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1117,Z5501,Z1117,Z1117⟩,⟨(R (R Z1869 u108 108) u116 116),Z6358,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z3026,Z7557,Z3026,Z3026⟩⟩,⟨⟨(R u1 Z207 1),(R Z4779 u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1281 93),Z5666,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2244 44),Z6560,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3351⟩,⟨⟨Z531,Z5113,Z531,Z531⟩,⟨Z1452,(R (R (R Z5836 u39 39) u60 60) u103 103),Z1452,Z1452⟩,⟨(R u49 Z2502 49),Z6824,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5260 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),Z6102,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u120 Z2773 120),(R Z7122 u116 116),(R u120 Z2773 120),(R u120 Z2773 120)⟩,(R (R (R Z4018 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨Z35,Z4511,Z35,Z35⟩,⟨Z1144,Z5535,Z1144,Z1144⟩,⟨(R u102 Z1973 102),Z6410,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z3048,Z7640,Z3048,Z3048⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4835 u60 60) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1342,Z5710,Z1342,Z1342⟩,⟨(R u109 Z2320 109),(R Z6654 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3451⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5140 u39 39) u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1490 93),Z5868,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2524 49),Z6889,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3741⟩,⟨⟨(R u20 Z943 20),(R Z5300 u60 60),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6148 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 Z2869 120),Z7311,(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R (R Z4159 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4627 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1179,Z5571,Z1179,Z1179⟩,⟨Z2136,Z6460,Z2136,Z2136⟩,⟨(R u64 Z3169 64),Z7810,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z357,(R Z4867 u72 72),Z357,Z357⟩,⟨Z1380,Z5745,Z1380,Z1380⟩,⟨(R u109 Z2358 109),Z6713,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3525⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5177,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z5990,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2578 49),Z6974,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3825⟩,⟨⟨(R u20 Z996 20),Z5432,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1786 u39 39),Z6204,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2942,Z7493,Z2942,Z2942⟩,Z4250⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4702,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1206 20),Z5612,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2189,(R Z6512 u116 116),Z2189,Z2189⟩,(R u64 Z3267 64)⟩,⟨⟨Z459,(R (R Z4901 u60 60) u72 72),Z459,Z459⟩,⟨Z1409,Z5781,Z1409,Z1409⟩,⟨(R u109 Z2412 109),Z6793,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3589⟩,⟨⟨Z776,Z5221,Z776,Z776⟩,⟨(R u29 Z1554 29),Z6030,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2719 113),Z7086,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3880⟩,⟨⟨(R u29 Z1044 29),Z5468,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z6254,Z1828,Z1828⟩,⟨Z2987,Z7519,Z2987,Z2987⟩,Z4363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4444,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1122,Z5508,Z1122,Z1122⟩,⟨(R u102 Z1954 102),Z6366,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3031,Z7573,Z3031,Z3031⟩⟩,⟨⟨Z244,(R Z4802 u72 72),Z244,Z244⟩,⟨Z1304,(R (R (R Z5684 u39 39) u60 60) u103 103),Z1304,Z1304⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),(R Z6578 u116 116),(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,Z3373⟩,⟨⟨(R Z537 u12 12),(R (R Z5119 u39 39) u103 103),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1470 29),Z5845,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2508 113),Z6839,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3645⟩,⟨⟨(R u20 Z896 20),(R (R Z5285 u39 39) u103 103),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1604,Z6115,Z1604,Z1604⟩,⟨(R u102 Z2777 102),(R Z7139 u116 116),(R u102 Z2777 102),(R u102 Z2777 102)⟩,(R (R Z4038 u60 60) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4531,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,Z5540,Z1148,Z1148⟩,⟨Z2030,(R Z6426 u116 116),Z2030,Z2030⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),Z7680,(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z314,(R Z4844 u72 72),Z314,Z314⟩,⟨Z1353,(R (R Z5726 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u109 Z2324 109),(R Z6662 u116 116),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3456⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5146,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1494 93),Z5958,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2528 49),Z6903,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3769⟩,⟨⟨Z981,Z5305,Z981,Z981⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6170,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R u120 (R Z2887 u116 116) 120) u128 128),Z7318,(R (R u120 (R Z2887 u116 116) 120) u128 128),(R (R u120 (R Z2887 u116 116) 120) u128 128)⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4637 u39 39) u60 60) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1184,Z5576,Z1184,Z1184⟩,⟨(R u44 Z2152 44),(R Z6472 u116 116),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R Z3207 u128 128)⟩,⟨⟨Z365,(R (R (R (R Z4880 u39 39) u60 60) u72 72) u103 103),Z365,Z365⟩,⟨Z1386,(R (R Z5762 u39 39) u103 103),Z1386,Z1386⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6723,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3533⟩,⟨⟨(R Z693 u16 16),Z5182,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1510 29),Z5998,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2591 49),Z6993,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3848⟩,⟨⟨(R u20 Z1000 20),(R Z5440 u60 60),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1800,Z6216,Z1800,Z1800⟩,⟨(R Z2969 u60 60),Z7501,(R Z2969 u60 60),(R Z2969 u60 60)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4726 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1213 20),(R (R Z5630 u39 39) u103 103),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u44 Z2199 44),Z6520,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩,⟨⟨(R u76 Z486 76),(R (R Z5065 u39 39) u103 103),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1414,(R (R Z5818 u39 39) u103 103),Z1414,Z1414⟩,⟨Z2435,(R Z6800 u116 116),Z2435,Z2435⟩,Z3595⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5233,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1564 29),Z6050,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2743,Z7093,Z2743,Z2743⟩,Z3888⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5485 u39 39) u60 60) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1833 44),Z6274,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2991,Z7531,Z2991,Z2991⟩,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4467,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1133,(R (R Z5524 u39 39) u103 103),Z1133,Z1133⟩,⟨(R u102 Z1962 102),Z6382,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z3035,(R Z7582 u116 116),Z3035,Z3035⟩⟩,⟨⟨Z261,(R Z4816 u72 72),Z261,Z261⟩,⟨Z1315,Z5693,Z1315,Z1315⟩,⟨(R u45 Z2312 45),Z6588,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3393⟩,⟨⟨(R u76 Z544 76),(R Z5124 u60 60),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1479 29),(R Z5854 u60 60),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u113 Z2512 113),(R Z6850 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3689⟩,⟨⟨(R Z930 u84 84),(R (R Z5290 u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u80 Z1640 80),Z6126,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2802,Z7203,Z2802,Z2802⟩,(R Z4047 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4550,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1158,Z5550,Z1158,Z1158⟩,⟨(R u102 Z2067 102),Z6436,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R (R Z3104 u108 108) u116 116) u128 128),(R Z7720 u116 116),(R (R (R Z3104 u108 108) u116 116) u128 128),(R (R (R Z3104 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4849 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1357,(R (R Z5731 u39 39) u103 103),Z1357,Z1357⟩,⟨(R u45 Z2330 45),Z6674,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3463⟩,⟨⟨(R u76 Z605 76),Z5155,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1498 93),Z5968,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2554 113),Z6947,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3795⟩,⟨⟨(R Z986 u84 84),Z5312,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u102 Z1749 102),Z6184,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R (R u120 (R Z2892 u116 116) 120) u128 128),Z7344,(R (R u120 (R Z2892 u116 116) 120) u128 128),(R (R u120 (R Z2892 u116 116) 120) u128 128)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4646 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1197,(R Z5584 u60 60),Z1197,Z1197⟩,⟨Z2179,Z6486,Z2179,Z2179⟩,(R u64 Z3216 64)⟩,⟨⟨(R Z374 u16 16),(R (R Z4886 u60 60) u72 72),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1395,(R (R Z5767 u39 39) u103 103),Z1395,Z1395⟩,⟨(R u45 Z2383 45),Z6736,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3542⟩,⟨⟨(R u80 Z708 80),(R Z5190 u60 60),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1530 93),Z6010,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2615 113),Z7039,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3861⟩,⟨⟨(R u20 Z1004 20),(R (R Z5446 u39 39) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1815,Z6226,Z1815,Z1815⟩,⟨Z2975,(R Z7506 u116 116),Z2975,Z2975⟩,(R (R Z4339 u39 39) u103 103)⟩⟩,⟨⟨⟨Z154,(R (R Z4765 u60 60) u72 72),Z154,Z154⟩,⟨(R u120 Z1231 120),Z5638,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2235,Z6538,Z2235,Z2235⟩,Z3323⟩,⟨⟨(R u76 Z497 76),Z5091,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R (R Z1436 u12 12) u60 60),(R (R Z5823 u39 39) u103 103),(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u64 (R u44 Z2447 44) 64),Z6807,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,Z3616⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z5244 u60 60),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1568 29),Z6062,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2757 u38 38) u56 56),Z7099,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,(R Z3990 u72 72)⟩,⟨⟨Z1091,(R Z5491 u60 60),Z1091,Z1091⟩,⟨Z1837,Z6284,Z1837,Z1837⟩,⟨Z2996,Z7537,Z2996,Z2996⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4496,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1138,Z5530,Z1138,Z1138⟩,⟨(R u102 Z1967 102),Z6402,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z3043,(R Z7620 u116 116),Z3043,Z3043⟩⟩,⟨⟨Z290,(R Z4826 u72 72),Z290,Z290⟩,⟨Z1329,Z5701,Z1329,Z1329⟩,⟨(R u109 Z2316 109),(R Z6608 u116 116),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3418⟩,⟨⟨Z551,Z5133,Z551,Z551⟩,⟨(R u93 Z1486 93),(R Z5861 u60 60),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2517 113),(R Z6872 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3726⟩,⟨⟨Z934,(R Z5295 u60 60),Z934,Z934⟩,⟨(R Z1654 u128 128),Z6136,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 Z2818 120),Z7285,(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4565,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1171,(R (R Z5564 u39 39) u103 103),Z1171,Z1171⟩,⟨(R u109 Z2110 109),Z6452,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7742 u116 116),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4856 u60 60) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1366,Z5738,Z1366,Z1366⟩,⟨(R u45 Z2336 45),Z6682,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3495⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5169 u39 39) u60 60) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),Z5982,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2558 113),Z6955,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3814⟩,⟨⟨(R u20 Z992 20),Z5426,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u102 Z1756 102),Z6192,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2927 113),Z7489,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4229⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4671,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1201,(R Z5595 u60 60),Z1201,Z1201⟩,⟨(R Z2185 u108 108),Z6498,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u1 Z408 1),(R Z4893 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,Z5772,Z1404,Z1404⟩,⟨(R u45 Z2395 45),(R Z6742 u116 116),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3574⟩,⟨⟨Z741,Z5211,Z741,Z741⟩,⟨(R u93 Z1534 93),Z6018,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2682 49),Z7056,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3874⟩,⟨⟨(R u20 Z1008 20),(R (R Z5456 u39 39) u103 103),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1821,Z6246,Z1821,Z1821⟩,⟨Z2983,Z7512,Z2983,Z2983⟩,Z4350⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4770 u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1254,Z5646,Z1254,Z1254⟩,⟨(R Z2239 u108 108),Z6550,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3327⟩,⟨⟨(R u76 Z501 76),Z5101,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u76 Z1445 76),(R (R (R Z5829 u39 39) u60 60) u103 103),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u49 Z2491 49),Z6815,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5252,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),Z6082,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u120 Z2764 120),(R Z7112 u116 116),(R u120 Z2764 120),(R u120 Z2764 120)⟩,(R Z4002 u72 72)⟩,⟨⟨Z1108,(R Z5496 u60 60),Z1108,Z1108⟩,⟨Z1851,Z6352,Z1851,Z1851⟩,⟨Z3018,Z7544,Z3018,Z3018⟩,Z4414⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4427,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1118,Z5502,Z1118,Z1118⟩,⟨(R (R Z1870 u108 108) u116 116),Z6359,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z3028,Z7559,Z3028,Z3028⟩⟩,⟨⟨(R u65 Z221 65),(R Z4782 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z5667,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2247 44),Z6562,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3352⟩,⟨⟨(R Z533 u12 12),Z5114,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u76 Z1455 76),(R (R Z5837 u39 39) u103 103),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u49 Z2505 49),Z6831,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5272,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),Z6108,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u120 (R u102 Z2774 102) 120),Z7123,(R u120 (R u102 Z2774 102) 120),(R u120 (R u102 Z2774 102) 120)⟩,(R Z4022 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4522 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1145,Z5536,Z1145,Z1145⟩,⟨(R u102 Z1974 102),Z6412,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z3049,Z7643,Z3049,Z3049⟩⟩,⟨⟨Z300,(R Z4837 u72 72),Z300,Z300⟩,⟨Z1344,Z5712,Z1344,Z1344⟩,⟨(R u109 Z2321 109),(R Z6656 u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3452⟩,⟨⟨(R u76 Z593 76),Z5141,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1491 93),(R Z5872 u60 60),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2525 49),Z6891,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3756⟩,⟨⟨(R u20 Z945 20),Z5301,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6150,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 Z2870 120),Z7312,(R u120 Z2870 120),(R u120 Z2870 120)⟩,Z4165⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4630 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1180,Z5572,Z1180,Z1180⟩,⟨(R u44 Z2140 44),Z6462,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3183,(R Z7835 u116 116),Z3183,Z3183⟩⟩,⟨⟨Z359,(R (R (R Z4876 u39 39) u72 72) u103 103),Z359,Z359⟩,⟨Z1381,Z5746,Z1381,Z1381⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6717,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3527⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5178,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),Z5992,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2579 49),(R Z6976 u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3830⟩,⟨⟨(R u20 Z997 20),Z5433,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1787 u39 39),(R Z6210 u116 116),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2946,(R Z7495 u116 116),Z2946,Z2946⟩,Z4251⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4706,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1207 20),(R (R Z5625 u39 39) u103 103),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u44 Z2193 44),Z6514,(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u64 Z3268 64)⟩,⟨⟨Z478,(R (R Z4902 u60 60) u72 72),Z478,Z478⟩,⟨Z1410,Z5782,Z1410,Z1410⟩,⟨(R u109 Z2420 109),Z6794,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3591⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5223,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1555 29),Z6034,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2720 113),Z7087,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3881⟩,⟨⟨(R u29 Z1057 29),Z5472,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z1829 44),Z6256,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2988,Z7520,Z2988,Z2988⟩,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4450,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1124,Z5510,Z1124,Z1124⟩,⟨(R u102 Z1956 102),Z6368,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z3032,Z7576,Z3032,Z3032⟩⟩,⟨⟨Z247,(R Z4808 u72 72),Z247,Z247⟩,⟨Z1307,(R (R Z5685 u39 39) u103 103),Z1307,Z1307⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),(R Z6580 u116 116),(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,Z3384⟩,⟨⟨(R u76 Z539 76),Z5120,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1473 29),Z5846,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2509 113),Z6840,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3647⟩,⟨⟨Z908,(R (R Z5286 u39 39) u103 103),Z908,Z908⟩,⟨Z1606,Z6118,Z1606,Z1606⟩,⟨Z2778,(R Z7146 u116 116),Z2778,Z2778⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4534,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1149,Z5541,Z1149,Z1149⟩,⟨Z2048,(R Z6428 u116 116),Z2048,Z2048⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7699 u116 116),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4846 u60 60) u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1354,(R (R Z5727 u39 39) u103 103),Z1354,Z1354⟩,⟨(R u109 Z2325 109),(R Z6664 u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3458⟩,⟨⟨(R u76 Z599 76),Z5147,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1495 93),Z5962,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2530 49),Z6905,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3773⟩,⟨⟨(R Z983 u84 84),Z5306,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1712,Z6172,Z1712,Z1712⟩,⟨(R (R u120 (R Z2888 u116 116) 120) u128 128),Z7320,(R (R u120 (R Z2888 u116 116) 120) u128 128),(R (R u120 (R Z2888 u116 116) 120) u128 128)⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4639 u39 39) u60 60) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1186,(R Z5578 u60 60),Z1186,Z1186⟩,⟨Z2156,Z6474,Z2156,Z2156⟩,(R Z3208 u128 128)⟩,⟨⟨Z366,(R (R (R Z4881 u39 39) u72 72) u103 103),Z366,Z366⟩,⟨Z1388,(R (R Z5763 u39 39) u103 103),Z1388,Z1388⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z6725 u116 116),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3536⟩,⟨⟨(R Z694 u16 16),(R Z5184 u60 60),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),Z6000,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2612 113),Z7001,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3854⟩,⟨⟨(R u20 Z1001 20),Z5441,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1812 u103 103),Z6220,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2970 u60 60),Z7502,(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4730,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1215,(R (R Z5631 u39 39) u103 103),Z1215,Z1215⟩,⟨Z2209,Z6524,Z2209,Z2209⟩,Z3317⟩,⟨⟨(R u76 Z488 76),Z5068,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u20 Z1415 20),(R (R (R Z5820 u39 39) u60 60) u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u44 Z2440 44),Z6801,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3613⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5234,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1565 29),Z6052,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2752,Z7095,Z2752,Z2752⟩,(R Z3978 u72 72)⟩,⟨⟨(R u93 Z1077 93),(R (R Z5486 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,Z6276,Z1834,Z1834⟩,⟨Z2993,(R Z7533 u116 116),Z2993,Z2993⟩,Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4482 u39 39) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1134,Z5526,Z1134,Z1134⟩,⟨(R u102 Z1963 102),Z6386,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3037,Z7585,Z3037,Z3037⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4818 u39 39) u72 72) u103 103),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1316,(R Z5695 u60 60),Z1316,Z1316⟩,⟨(R u109 Z2313 109),Z6592,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3395⟩,⟨⟨(R u76 Z545 76),Z5126,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1483 29),Z5855,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2513 113),(R Z6857 u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3691⟩,⟨⟨(R Z931 u84 84),(R (R Z5291 u39 39) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u80 Z1644 80),Z6128,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2810 u39 39) u56 56),Z7204,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4551,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,(R (R Z5560 u39 39) u103 103),Z1167,Z1167⟩,⟨(R u120 (R u102 Z2068 102) 120),Z6438,(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7725,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4851 u39 39) u72 72) u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1359,Z5733,Z1359,Z1359⟩,⟨(R u45 Z2332 45),Z6676,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3464⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5156,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1499 93),Z5974,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2555 113),Z6948,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3799⟩,⟨⟨Z988,Z5420,Z988,Z988⟩,⟨(R u102 Z1750 102),Z6186,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2893,(R Z7347 u116 116),Z2893,Z2893⟩,Z4211⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4647 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1198,(R Z5585 u60 60),Z1198,Z1198⟩,⟨Z2182,Z6488,Z2182,Z2182⟩,Z3237⟩,⟨⟨(R Z377 u16 16),(R Z4887 u72 72),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1396,Z5768,Z1396,Z1396⟩,⟨(R u45 Z2385 45),Z6737,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3564⟩,⟨⟨(R u80 Z711 80),(R Z5191 u60 60),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1531 93),Z6012,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2616 113),Z7040,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3866⟩,⟨⟨(R u20 Z1005 20),Z5449,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1817 u103 103),Z6238,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2976,Z7507,Z2976,Z2976⟩,(R (R Z4340 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4766 u72 72),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u120 Z1236 120),(R Z5640 u60 60),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R Z2236 u108 108),Z6540,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3324⟩,⟨⟨(R u76 Z498 76),(R (R Z5094 u39 39) u103 103),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1440,(R (R (R Z5825 u39 39) u60 60) u103 103),Z1440,Z1440⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6810,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3617⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5246,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1569 29),Z6068,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2758 u38 38) u56 56),(R Z7101 u116 116),(R (R Z2758 u38 38) u56 56),(R (R Z2758 u38 38) u56 56)⟩,(R Z3994 u72 72)⟩,⟨⟨Z1095,Z5492,Z1095,Z1095⟩,⟨(R u44 Z1838 44),Z6286,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2997,(R Z7540 u116 116),Z2997,Z2997⟩,Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4502 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1140,Z5531,Z1140,Z1140⟩,⟨(R u102 Z1969 102),Z6404,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3044,Z7625,Z3044,Z3044⟩⟩,⟨⟨(R u102 Z291 102),(R Z4828 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1330,(R Z5705 u60 60),Z1330,Z1330⟩,⟨(R u109 Z2317 109),Z6610,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3422⟩,⟨⟨Z556,Z5136,Z556,Z556⟩,⟨(R u93 Z1487 93),Z5862,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2519 113),Z6876,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3729⟩,⟨⟨Z936,Z5296,Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6138,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u120 Z2820 120),Z7307,(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4568,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1172,(R (R Z5565 u39 39) u103 103),Z1172,Z1172⟩,⟨(R u109 Z2115 109),Z6454,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7761,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4860 u39 39) u72 72) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1368,(R Z5740 u60 60),Z1368,Z1368⟩,⟨(R u45 Z2339 45),Z6684,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3498⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5170 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),Z5984,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2575,Z6959,Z2575,Z2575⟩,Z3818⟩,⟨⟨(R u20 Z993 20),(R Z5428 u60 60),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u102 Z1757 102),Z6194,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2928 113),Z7490,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4687,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1202 20),(R (R Z5600 u39 39) u103 103),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z2186 u108 108),Z6500,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z434 65),(R (R Z4895 u60 60) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,(R Z5776 u60 60),Z1406,Z1406⟩,⟨(R u45 Z2398 45),Z6743,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3575⟩,⟨⟨(R Z745 u16 16),(R (R Z5214 u39 39) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1535 93),Z6020,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2694 49),Z7082,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3875⟩,⟨⟨(R u20 Z1009 20),Z5458,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u44 Z1823 44),Z6248,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2984,Z7513,Z2984,Z2984⟩,Z4352⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4771 u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1255 29),(R (R Z5655 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2240 u108 108),Z6552,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3335⟩,⟨⟨Z510,(R (R Z5107 u39 39) u103 103),Z510,Z510⟩,⟨Z1446,(R (R Z5830 u39 39) u103 103),Z1446,Z1446⟩,⟨(R u49 Z2492 49),Z6818,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5253,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1583 93),Z6090,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u102 Z2768 102),Z7115,(R u102 Z2768 102),(R u102 Z2768 102)⟩,(R Z4006 u72 72)⟩,⟨⟨Z1111,Z5497,Z1111,Z1111⟩,⟨Z1857,Z6354,Z1857,Z1857⟩,⟨(R Z3022 u60 60),(R Z7552 u116 116),(R Z3022 u60 60),(R Z3022 u60 60)⟩,Z4415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4438 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1119,(R Z5506 u60 60),Z1119,Z1119⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6360,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z3029,Z7567,Z3029,Z3029⟩⟩,⟨⟨(R u65 Z226 65),(R Z4783 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),Z5671,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2253 44),Z6564,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3355⟩,⟨⟨(R Z534 u12 12),Z5116,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u76 Z1458 76),(R Z5840 u60 60),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u113 Z2506 113),(R Z6833 u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3642⟩,⟨⟨Z883,Z5275,Z883,Z883⟩,⟨(R u93 Z1594 93),Z6113,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u120 Z2775 120),Z7129,(R u120 Z2775 120),(R u120 Z2775 120)⟩,(R Z4023 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4523 u39 39) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1146,Z5537,Z1146,Z1146⟩,⟨(R u102 Z1975 102),Z6416,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3050,(R Z7646 u116 116),Z3050,Z3050⟩⟩,⟨⟨Z302,(R (R (R Z4841 u39 39) u72 72) u103 103),Z302,Z302⟩,⟨Z1347,Z5716,Z1347,Z1347⟩,⟨(R u109 Z2322 109),(R Z6658 u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3454⟩,⟨⟨(R u76 Z594 76),Z5143,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1492 93),Z5954,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2526 49),Z6893,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3763⟩,⟨⟨Z962,Z5302,Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6158,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2876 120),(R Z7314 u116 116),(R u120 Z2876 120),(R u120 Z2876 120)⟩,Z4169⟩⟩,⟨⟨⟨Z87,(R (R Z4631 u39 39) u103 103),Z87,Z87⟩,⟨Z1181,(R Z5574 u60 60),Z1181,Z1181⟩,⟨(R u44 Z2150 44),Z6464,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3205 u128 128),Z7844,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z360,(R (R (R Z4877 u39 39) u72 72) u103 103),Z360,Z360⟩,⟨Z1382,(R Z5750 u60 60),Z1382,Z1382⟩,⟨(R u109 Z2361 109),Z6718,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3528⟩,⟨⟨Z671,(R Z5180 u60 60),Z671,Z671⟩,⟨(R u29 Z1508 29),Z5994,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2587 49),Z6984,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3843⟩,⟨⟨(R u20 Z998 20),(R (R Z5435 u39 39) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1788 u39 39),(R Z6212 u116 116),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2965,Z7496,Z2965,Z2965⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4708,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1209,(R (R Z5627 u39 39) u103 103),Z1209,Z1209⟩,⟨(R u44 Z2197 44),Z6516,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z481 u12 12),(R Z4903 u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1411,(R Z5786 u60 60),Z1411,Z1411⟩,⟨(R u109 Z2421 109),Z6795,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3593⟩,⟨⟨(R u80 Z806 80),(R (R Z5227 u39 39) u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1556 29),Z6036,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2731,(R Z7089 u116 116),Z2731,Z2731⟩,Z3882⟩,⟨⟨Z1065,(R (R Z5482 u39 39) u103 103),Z1065,Z1065⟩,⟨Z1830,(R Z6270 u116 116),Z1830,Z1830⟩,⟨Z2989,Z7523,Z2989,Z2989⟩,Z4367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4462,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,(R (R Z5513 u39 39) u103 103),Z1127,Z1127⟩,⟨(R u102 Z1957 102),(R Z6378 u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3033,Z7579,Z3033,Z3033⟩⟩,⟨⟨Z250,(R Z4811 u72 72),Z250,Z250⟩,⟨Z1309,(R (R Z5686 u39 39) u103 103),Z1309,Z1309⟩,⟨(R u45 Z2297 45),Z6582,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3385⟩,⟨⟨(R u76 Z542 76),Z5121,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1474 29),(R Z5850 u60 60),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2510 113),(R Z6842 u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3649⟩,⟨⟨Z926,(R (R Z5287 u39 39) u103 103),Z926,Z926⟩,⟨(R Z1627 u16 16),Z6120,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u102 Z2780 102),Z7165,(R u102 Z2780 102),(R u102 Z2780 102)⟩,(R Z4043 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4546,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1154,Z5546,Z1154,Z1154⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),Z6430,(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7703,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z340,(R Z4847 u72 72),Z340,Z340⟩,⟨Z1355,(R (R (R Z5729 u39 39) u60 60) u103 103),Z1355,Z1355⟩,⟨(R u109 Z2326 109),(R Z6666 u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3460⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5149 u39 39) u103 103),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1496 93),Z5964,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2532 49),Z6918,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3793⟩,⟨⟨(R Z984 u84 84),(R Z5310 u60 60),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1735 u38 38),Z6178,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 (R Z2889 u116 116) 120),Z7321,(R u120 (R Z2889 u116 116) 120),(R u120 (R Z2889 u116 116) 120)⟩,Z4198⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4642 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1195,Z5579,Z1195,Z1195⟩,⟨Z2161,Z6476,Z2161,Z2161⟩,Z3209⟩,⟨⟨Z369,(R (R (R Z4882 u39 39) u72 72) u103 103),Z369,Z369⟩,⟨Z1391,(R (R (R Z5765 u39 39) u60 60) u103 103),Z1391,Z1391⟩,⟨(R u109 Z2365 109),Z6734,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3538⟩,⟨⟨(R Z695 u16 16),Z5185,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),(R Z6006 u116 116),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2613 113),(R Z7010 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3855⟩,⟨⟨(R u20 Z1002 20),Z5442,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1813 u103 103),Z6222,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2972 u60 60),Z7503,(R Z2972 u60 60),(R Z2972 u60 60)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4731,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1218 20),Z5633,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2229,Z6528,Z2229,Z2229⟩,Z3319⟩,⟨⟨(R u76 Z489 76),Z5071,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u20 Z1418 20),(R (R Z5821 u39 39) u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u64 (R u44 Z2441 44) 64),Z6803,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,Z3614⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z5239 u39 39) u103 103),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1566 29),Z6054,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2755 u38 38) u56 56),Z7096,(R (R Z2755 u38 38) u56 56),(R (R Z2755 u38 38) u56 56)⟩,(R Z3979 u72 72)⟩,⟨⟨(R u93 Z1082 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1835 44),Z6280,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2994,Z7534,Z2994,Z2994⟩,(R (R Z4390 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4483 u39 39) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1135,Z5527,Z1135,Z1135⟩,⟨(R u102 Z1965 102),Z6388,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z3038,(R Z7606 u116 116),Z3038,Z3038⟩⟩,⟨⟨Z281,(R Z4821 u72 72),Z281,Z281⟩,⟨Z1321,(R Z5699 u60 60),Z1321,Z1321⟩,⟨(R u109 Z2314 109),Z6596,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3412⟩,⟨⟨(R u76 Z547 76),(R (R Z5130 u39 39) u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1484 93),Z5856,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2514 113),(R Z6869 u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3710⟩,⟨⟨(R Z932 u84 84),Z5292,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u80 Z1646 80),Z6130,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u120 Z2815 120),Z7207,(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4558 u39 39) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1169,(R (R Z5561 u39 39) u103 103),Z1169,Z1169⟩,⟨(R u120 (R u102 Z2070 102) 120),Z6440,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7733,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4852 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1360,(R Z5735 u60 60),Z1360,Z1360⟩,⟨(R u45 Z2333 45),Z6678,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3465⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5166 u39 39) u103 103),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1500,Z5978,Z1500,Z1500⟩,⟨(R u113 Z2556 113),Z6950,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3811⟩,⟨⟨(R u20 Z990 20),(R (R Z5423 u39 39) u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1752,Z6188,Z1752,Z1752⟩,⟨(R u49 Z2895 49),Z7351,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4222 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4649,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1199,Z5586,Z1199,Z1199⟩,⟨(R Z2183 u108 108),Z6494,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3255⟩,⟨⟨(R Z378 u16 16),(R Z4888 u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1401,Z5769,Z1401,Z1401⟩,⟨(R u45 Z2386 45),Z6739,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3566⟩,⟨⟨Z722,Z5192,Z722,Z722⟩,⟨(R u93 Z1532 93),Z6014,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2617 113),Z7042,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3868⟩,⟨⟨(R u20 Z1006 20),Z5452,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1818,Z6242,Z1818,Z1818⟩,⟨Z2978,Z7508,Z2978,Z2978⟩,Z4342⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4767 u72 72),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u120 Z1242 120),(R Z5644 u60 60),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2237 u108 108),(R Z6546 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3325⟩,⟨⟨(R u76 Z499 76),(R Z5099 u60 60),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1442 76),(R (R Z5826 u39 39) u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6812 u116 116),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5247,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z6070,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u120 Z2762 120),Z7107,(R u120 Z2762 120),(R u120 Z2762 120)⟩,(R Z3998 u72 72)⟩,⟨⟨Z1096,Z5493,Z1096,Z1096⟩,⟨Z1845,Z6288,Z1845,Z1845⟩,⟨Z2998,Z7541,Z2998,Z2998⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1142,Z5532,Z1142,Z1142⟩,⟨(R u102 Z1971 102),Z6406,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z3046,Z7634,Z3046,Z3046⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4830 u39 39) u72 72) u103 103),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1332,(R Z5706 u60 60),Z1332,Z1332⟩,⟨(R u109 Z2318 109),Z6620,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3427⟩,⟨⟨Z557,Z5137,Z557,Z557⟩,⟨(R u93 Z1488 93),(R Z5866 u60 60),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2521 113),Z6887,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3733⟩,⟨⟨(R u20 Z941 20),Z5297,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6140,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u120 Z2822 120),Z7308,(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z4150⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4622 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1173,Z5567,Z1173,Z1173⟩,⟨(R u109 Z2121 109),Z6456,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7770 u116 116),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z354,(R Z4862 u72 72),Z354,Z354⟩,⟨Z1370,Z5742,Z1370,Z1370⟩,⟨(R u109 Z2356 109),Z6692,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3503⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5171 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),Z5986,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2576 49),Z6963,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3821⟩,⟨⟨(R u20 Z994 20),Z5429,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1762,Z6196,Z1762,Z1762⟩,⟨(R u113 Z2933 113),Z7491,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4689,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1203,Z5603,Z1203,Z1203⟩,⟨Z2187,Z6504,Z2187,Z2187⟩,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4896 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,Z5778,Z1407,Z1407⟩,⟨(R u109 Z2409 109),Z6745,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3577⟩,⟨⟨(R Z747 u16 16),Z5217,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1536 93),Z6022,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2708 113),Z7083,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3878⟩,⟨⟨(R u20 Z1010 20),Z5459,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u44 Z1826 44),Z6250,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2985,Z7514,Z2985,Z2985⟩,(R Z4358 u60 60)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4772 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1260 29),Z5658,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2241,Z6556,Z2241,Z2241⟩,Z3337⟩,⟨⟨Z512,Z5110,Z512,Z512⟩,⟨(R u76 Z1449 76),(R (R Z5831 u39 39) u103 103),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u49 Z2496 49),Z6821,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5256,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),Z6092,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u120 Z2771 120),Z7118,(R u120 Z2771 120),(R u120 Z2771 120)⟩,(R Z4010 u72 72)⟩,⟨⟨Z1114,Z5498,Z1114,Z1114⟩,⟨(R (R Z1865 u108 108) u116 116),Z6356,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z3023 u60 60),(R Z7554 u116 116),(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4439 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1121,(R Z5507 u60 60),Z1121,Z1121⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6362,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z3030,(R Z7572 u116 116),Z3030,Z3030⟩⟩,⟨⟨(R u65 Z232 65),(R Z4799 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),(R (R Z5682 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),Z6572,(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,Z3359⟩,⟨⟨(R Z536 u12 12),Z5117,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1461 u84 84),(R Z5844 u60 60),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u113 Z2507 113),Z6837,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3644⟩,⟨⟨(R u20 Z894 20),Z5276,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1595 93),Z6114,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u120 (R u102 Z2776 102) 120),Z7137,(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4527,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1147,(R Z5539 u60 60),Z1147,Z1147⟩,⟨(R u102 Z1976 102),Z6420,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z3051,(R Z7654 u116 116),Z3051,Z3051⟩⟩,⟨⟨Z308,(R Z4843 u72 72),Z308,Z308⟩,⟨Z1348,(R (R Z5725 u39 39) u103 103),Z1348,Z1348⟩,⟨(R u109 Z2323 109),(R Z6660 u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3455⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5145 u60 60),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1493 93),Z5956,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2527 49),(R Z6895 u116 116),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3765⟩,⟨⟨Z980,(R Z5304 u60 60),Z980,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6160,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2882 120),Z7316,(R u120 Z2882 120),(R u120 Z2882 120)⟩,Z4170⟩⟩,⟨⟨⟨Z88,(R (R Z4632 u39 39) u103 103),Z88,Z88⟩,⟨Z1183,Z5575,Z1183,Z1183⟩,⟨(R u44 Z2151 44),(R Z6470 u116 116),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3206 u128 128),Z7846,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z363,(R (R (R Z4878 u39 39) u72 72) u103 103),Z363,Z363⟩,⟨Z1383,(R Z5751 u60 60),Z1383,Z1383⟩,⟨(R u109 Z2362 109),Z6719,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3531⟩,⟨⟨(R Z692 u16 16),Z5181,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1509 29),Z5996,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2589 49),Z6990,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3847⟩,⟨⟨(R u20 Z999 20),Z5438,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1789,Z6214,Z1789,Z1789⟩,⟨(R Z2967 u60 60),Z7498,(R Z2967 u60 60),(R Z2967 u60 60)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4722 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1212 20),(R (R (R Z5629 u39 39) u60 60) u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u44 Z2198 44),Z6518,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u64 Z3280 64)⟩,⟨⟨(R Z483 u12 12),Z5059,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1413,(R Z5787 u60 60),Z1413,Z1413⟩,⟨(R u109 Z2424 109),Z6798,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3594⟩,⟨⟨(R u80 Z807 80),Z5230,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1557 29),Z6046,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2734,Z7091,Z2734,Z2734⟩,Z3885⟩,⟨⟨(R u93 Z1070 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1832 44),(R Z6272 u116 116),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2990,(R Z7525 u116 116),Z2990,Z2990⟩,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4466,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1132,Z5516,Z1132,Z1132⟩,⟨(R u102 Z1960 102),(R Z6380 u116 116),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3034,Z7580,Z3034,Z3034⟩⟩,⟨⟨Z259,(R Z4815 u72 72),Z259,Z259⟩,⟨Z1310,Z5688,Z1310,Z1310⟩,⟨(R u45 Z2300 45),Z6584,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3392⟩,⟨⟨(R u76 Z543 76),Z5122,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1477 29),(R Z5851 u60 60),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2511 113),Z6848,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3651⟩,⟨⟨Z927,(R (R (R Z5289 u39 39) u60 60) u103 103),Z927,Z927⟩,⟨(R u80 Z1638 80),Z6122,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2787,Z7202,Z2787,Z2787⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4547,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1155,Z5549,Z1155,Z1155⟩,⟨(R (R Z2055 u39 39) u56 56),Z6432,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R (R (R Z3103 u108 108) u116 116) u128 128),(R Z7706 u116 116),(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z343,(R Z4848 u72 72),Z343,Z343⟩,⟨Z1356,(R (R Z5730 u39 39) u103 103),Z1356,Z1356⟩,⟨(R u109 Z2328 109),(R Z6668 u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3462⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5152,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1497 93),Z5966,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2553 113),Z6946,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3794⟩,⟨⟨(R Z985 u84 84),(R Z5311 u60 60),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1736,Z6182,Z1736,Z1736⟩,⟨(R (R u120 (R Z2891 u116 116) 120) u128 128),Z7332,(R (R u120 (R Z2891 u116 116) 120) u128 128),(R (R u120 (R Z2891 u116 116) 120) u128 128)⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4643 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1196,Z5580,Z1196,Z1196⟩,⟨Z2170,Z6484,Z2170,Z2170⟩,Z3211⟩,⟨⟨Z372,(R Z4884 u72 72),Z372,Z372⟩,⟨Z1394,(R (R Z5766 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2382,Z6735,Z2382,Z2382⟩,Z3540⟩,⟨⟨Z696,Z5186,Z696,Z696⟩,⟨(R u93 Z1529 93),(R Z6008 u116 116),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2614 113),Z7029,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3857⟩,⟨⟨(R u20 Z1003 20),Z5443,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1814 u103 103),Z6224,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2973,Z7504,Z2973,Z2973⟩,(R (R Z4338 u39 39) u103 103)⟩⟩,⟨⟨⟨Z141,(R Z4751 u72 72),Z141,Z141⟩,⟨Z1229,(R Z5635 u60 60),Z1229,Z1229⟩,⟨Z2232,Z6536,Z2232,Z2232⟩,Z3320⟩,⟨⟨(R u76 Z496 76),Z5072,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u20 Z1424 20),(R (R Z5822 u39 39) u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u44 Z2446 44),Z6806,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3615⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5242,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1567 29),Z6058,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2756 u56 56),Z7097,(R Z2756 u56 56),(R Z2756 u56 56)⟩,(R Z3982 u72 72)⟩,⟨⟨(R u93 Z1083 93),Z5489,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1836 44),Z6282,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2995,Z7535,Z2995,Z2995⟩,Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4494,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1137,(R Z5529 u60 60),Z1137,Z1137⟩,⟨(R u102 Z1966 102),Z6394,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z3042,(R Z7618 u116 116),Z3042,Z3042⟩⟩,⟨⟨(R u102 Z283 102),(R Z4824 u72 72),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1328,Z5700,Z1328,Z1328⟩,⟨(R u109 Z2315 109),(R Z6606 u116 116),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3417⟩,⟨⟨(R u76 Z548 76),Z5132,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1485 93),(R Z5860 u60 60),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2515 113),(R Z6871 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3725⟩,⟨⟨(R Z933 u84 84),Z5293,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u80 Z1649 80),Z6132,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u120 Z2817 120),(R Z7209 u116 116),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4560 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1170,(R (R (R Z5563 u39 39) u60 60) u103 103),Z1170,Z1170⟩,⟨(R u120 Z2073 120),Z6450,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7735 u116 116),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4854 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1362,Z5737,Z1362,Z1362⟩,⟨(R u45 Z2335 45),Z6680,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3467⟩,⟨⟨Z618,(R (R Z5167 u39 39) u103 103),Z618,Z618⟩,⟨(R u29 Z1501 29),Z5980,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2557 113),Z6951,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3813⟩,⟨⟨(R u20 Z991 20),Z5425,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u102 Z1755 102),Z6190,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2921 113),Z7390,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4223 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4652,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1200,Z5593,Z1200,Z1200⟩,⟨(R Z2184 u108 108),Z6496,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z379 u16 16),(R (R Z4891 u60 60) u72 72),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1402,(R Z5771 u60 60),Z1402,Z1402⟩,⟨(R u45 Z2394 45),Z6740,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3572⟩,⟨⟨Z724,Z5208,Z724,Z724⟩,⟨(R u93 Z1533 93),Z6016,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7054,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3873⟩,⟨⟨(R u20 Z1007 20),Z5453,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u44 Z1820 44),Z6244,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2979,Z7510,Z2979,Z2979⟩,Z4345⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4769 u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5645,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2238 u108 108),(R Z6548 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3326⟩,⟨⟨(R u76 Z500 76),Z5100,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1443,(R (R Z5827 u39 39) u103 103),Z1443,Z1443⟩,⟨(R u49 Z2490 49),Z6813,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5250 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),(R Z6078 u116 116),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u120 (R u102 Z2763 102) 120),Z7110,(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩,(R Z3999 u72 72)⟩,⟨⟨Z1107,Z5494,Z1107,Z1107⟩,⟨Z1848,Z6350,Z1848,Z1848⟩,⟨Z2999,Z7542,Z2999,Z2999⟩,(R Z4410 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4510,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1143,(R (R Z5534 u39 39) u103 103),Z1143,Z1143⟩,⟨(R u102 Z1972 102),Z6408,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z3047,(R Z7637 u116 116),Z3047,Z3047⟩⟩,⟨⟨(R u102 Z293 102),(R Z4831 u72 72),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1335,(R (R Z5709 u39 39) u103 103),Z1335,Z1335⟩,⟨(R u109 Z2319 109),Z6624,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3430⟩,⟨⟨Z564,Z5138,Z564,Z564⟩,⟨(R u93 Z1489 93),(R Z5867 u60 60),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2523 49),Z6888,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3735⟩,⟨⟨(R u20 Z942 20),Z5298,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6146 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2839 u103 103),Z7309,(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4158 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4623 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1175,Z5570,Z1175,Z1175⟩,⟨(R u109 Z2122 109),Z6458,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3158,Z7789,Z3158,Z3158⟩⟩,⟨⟨Z356,(R Z4863 u72 72),Z356,Z356⟩,⟨Z1374,(R Z5744 u60 60),Z1374,Z1374⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6696,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3512⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5176,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z5988,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2577 49),Z6971,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3823⟩,⟨⟨(R u20 Z995 20),Z5430,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1765,Z6200,Z1765,Z1765⟩,⟨(R u113 Z2934 113),Z7492,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4698 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1204,Z5606,Z1204,Z1204⟩,⟨(R Z2188 u108 108),(R Z6510 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3263⟩,⟨⟨Z455,(R Z4897 u72 72),Z455,Z455⟩,⟨Z1408,(R Z5780 u60 60),Z1408,Z1408⟩,⟨(R u109 Z2411 109),(R Z6773 u116 116),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3582⟩,⟨⟨(R Z748 u16 16),Z5220,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1553,Z6024,Z1553,Z1553⟩,⟨(R u113 Z2714 113),Z7084,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3879⟩,⟨⟨Z1042,Z5463,Z1042,Z1042⟩,⟨(R u44 Z1827 44),Z6252,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2986,(R Z7516 u116 116),Z2986,Z2986⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4773 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1261 29),(R (R Z5664 u39 39) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u44 Z2243 44),Z6558,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3339⟩,⟨⟨Z524,(R Z5112 u60 60),Z524,Z524⟩,⟨(R u76 Z1451 76),(R (R (R Z5835 u39 39) u60 60) u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u49 Z2499 49),(R Z6823 u116 116),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3637⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5257,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),Z6094,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u120 (R u102 Z2772 102) 120),Z7120,(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩,(R Z4012 u72 72)⟩,⟨⟨Z1116,(R Z5500 u60 60),Z1116,Z1116⟩,⟨(R (R Z1868 u108 108) u116 116),Z6357,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z3024 u60 60),(R Z7555 u116 116),(R Z3024 u60 60),(R Z3024 u60 60)⟩,Z4419⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22086 ok22086)
